module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Randomized online list update in the full-cost model

Theorem 1 of Peng and Wu concerns a word fixed independently of the private seed.
Each response sees the current request and all earlier ones. It has no lookahead,
advance horizon, phase signal or stopping flag. Partial costs use zero-based rank.
Adding one per request recovers full cost. The auxiliary weighted model in Lemma 2
specializes to the original model when every item has weight one.
-/

@[expose] public section
noncomputable section
open Finset
namespace Update

/-- A list order is a strict total order. On a finite item type this specifies a permutation. -/
structure Order (α : Type) where
  lt : α → α → Prop
  irr : ∀ a, ¬ lt a a
  tr : ∀ {a b c}, lt a b → lt b c → lt a c
  tot : ∀ {a b}, a ≠ b → lt a b ∨ lt b a

variable {α : Type}
open scoped Classical

/-- The real indicator of a proposition. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

/-- One when two comparisons disagree, zero when they agree. -/
def gap (i j : Prop) := ind (¬ (i ↔ j))

/-- Partial charge for a distinct pair in a cheapest response to x. A reversal costs one
pair unit. An unchanged pair costs one exactly when x is its later member. -/
def fee (a b x : α) (i j : Prop) :=
  gap i j + ind ((x = a ∧ ¬i ∧ ¬j) ∨ (x = b ∧ i ∧ j))

/-- Weight each distinct ordered pair by the product of its item weights and halve
the sum. Each symmetric pair charge then contributes once per unordered pair. -/
def charge [Fintype α] (w : α → ℝ) (f : α → α → ℝ) :=
  (∑ a, ∑ b, if a = b then 0 else w a * w b * f a b) / 2

/-- The total weight of pairs ordered differently by p and q. -/
def dist [Fintype α] (w : α → ℝ) (p q : Order α) :=
  charge w fun a b => gap (p.lt a b) (q.lt a b)

/-- Weighted one-request partial charge from p to q, summed over pairs. -/
def cost [Fintype α] (w : α → ℝ) (x : α) (p q : Order α) :=
  charge w fun a b => fee a b x (p.lt a b) (q.lt a b)

/-- Reverse just one pair, preserving all other comparisons. An intervening item
would contradict transitivity in the new order, so the exchanged items are adjacent. -/
def Adj (p q : Order α) : Prop := ∃ a b, p.lt a b ∧ q.lt b a ∧
  ∀ i j, (i ≠ a ∨ j ≠ b) → (i ≠ b ∨ j ≠ a) → (p.lt i j ↔ q.lt i j)

/-- An order for every observed prefix, including the empty prefix. -/
abbrev Policy (α : Type) := List α → Order α

/-- The policy on continuations after observing the prefix s. -/
def shift (A : Policy α) (s : List α) : Policy α := fun t => A (s ++ t)

/-- Sum of transition fees for a pair along successive prefixes of a word. -/
def toll (a b : α) (A : Policy α) : List α → ℝ
  | [] => 0
  | x :: s => fee a b x ((A []).lt a b) ((A [x]).lt a b) + toll a b (shift A [x]) s

variable [Fintype α]

/-- Finite path of adjacent swaps, charging the weighted distance for each step. -/
inductive Paid (w : α → ℝ) : Order α → Order α → ℝ → Prop
  | nil (p) : Paid w p p 0
  | step {p q r c} : Adj p q → Paid w q r c → Paid w p r (dist w p q + c)

/-- Weighted partial access cost, charging x for each predecessor in p. -/
def rankCost (w : α → ℝ) (x : α) (p : Order α) :=
  charge w fun a b => ind ((x = a ∧ ¬p.lt a b) ∨ (x = b ∧ p.lt a b))

/-- An immediate free move may take x past any number of predecessors, including zero. -/
def Forward (x : α) (s t : Order α) : Prop :=
  ∀ a b, s.lt a b → t.lt a b ∨ b = x

/-- Legal service at partial cost c. Paid swaps may precede the access and follow
the immediate free move. The order s determines the access charge. -/
def Serve (w : α → ℝ) (x : α) (p q : Order α) (c : ℝ) : Prop :=
  ∃ s t u v, Paid w p s u ∧ Forward x s t ∧ Paid w t q v ∧ c = u + rankCost w x s + v

/-- Total weighted partial charge along the orders chosen by the policy. -/
def bill (w : α → ℝ) (A : Policy α) (s : List α) :=
  charge w fun a b => toll a b A s

/-- Full cost with cheapest unit-weight transitions, including one per request. -/
def full (A : Policy α) (s : List α) := bill (fun _ => 1) A s + s.length

/-- A schedule concatenates legal responses and sums their partial costs. -/
inductive Run (w : α → ℝ) : Order α → List α → Order α → ℝ → Prop
  | nil (p) : Run w p [] p 0
  | cons {x s p q r u v} : Serve w x p q u → Run w q s r v → Run w p (x::s) r (u+v)

/-- Infimum of offline full costs from p, allowing all schedules and all final orders.
The offline player may plan with the whole finite word in view. -/
def OPT (p : Order α) (s : List α) := sInf {c : ℝ | ∃ q u, Run (fun _ => 1) p s q u ∧ c = u + s.length}

/-- Unit weight for every item in the original list problem. -/
abbrev oneW {α : Type} (_ : α) : ℝ := 1

/-- Items preceding x in p. -/
def pred (p : Order α) (x : α) := univ.filter fun y => p.lt y x

/-- Zero-based rank of x, equal to its number of predecessors. -/
def pos (p : Order α) (x : α) := (pred p x).card

/-- A deterministic online strategy starting at p, with cumulative partial spending.
Every one-letter extension must be legal. The same prefix has the same response
whether the word ends there or continues. -/
structure Online (p : Order α) where
  order : Policy α
  spent : List α → ℝ
  initial : order [] = p
  zero : spent [] = 0
  legal : ∀ s x, Serve oneW x (order s) (order (s ++ [x])) (spent (s ++ [x]) - spent s)

/-- Actual online full cost, including paid moves and one-based accesses. -/
def Online.F {p : Order α} (A : Online p) (s : List α) := A.spent s + s.length

open MeasureTheory

/-- A probability law on private seeds with a legal strategy for each seed.
Each fixed finite word must have integrable full cost. -/
structure Randomized (p : Order α) where
  Seed : Type
  space : MeasurableSpace Seed
  law : @Measure Seed space
  prob : @IsProbabilityMeasure Seed space law
  policy : Seed → Online p
  finiteMean : ∀ s, @Integrable ℝ _ _ Seed space (fun w => (policy w).F s) law

/-- Expected full cost of a fixed request word over the private seed alone. -/
def expected {p : Order α} (R : Randomized p) (s : List α) : ℝ :=
  let _ := R.space
  ∫ w, (R.policy w).F s ∂R.law

/-- At size n one real additive constant must work for all common initial orders.
For each such order one randomized strategy must work for all finite words. -/
def CompetitiveAt (n : ℕ) (r : ℝ) :=
  ∃ b : ℝ, ∀ p : Order (Fin n), ∃ R : Randomized p, ∀ s, expected R s ≤ r * OPT p s + b

/-- A nonnegative ratio with a guarantee at every size. The constant may vary with size. -/
def Competitive (r : ℝ) := 0 ≤ r ∧ ∀ n, CompetitiveAt n r

/-- Real infimum of the set of competitive ratios. -/
def rhoStar := sInf {r | Competitive r}

/-- Fixed witness size in Theorem 1. -/
def population : ℕ := 45000000000

/-- Numerator of the reduced rational bound in Theorem 1, viewed as a real. -/
def numerator : ℝ := 21122753271190593330782447

/-- Positive denominator of the reduced rational bound, viewed as a real. -/
def denominator : ℝ := 14081713452060972057719641

/-- Exact lower endpoint obtained from the full-cost round bounds. -/
def ratio := numerator / denominator

/-! ## The lower bound and its model -/

/-- Theorem 1. The infimum is at least the displayed fraction, which strictly exceeds
1.500013. At 45 billion items every smaller nonnegative ratio fails. -/
theorem main_bound :
    21122753271190593330782447 / 14081713452060972057719641 ≤ rhoStar ∧
    (1500013 : ℝ) / 1000000 < 21122753271190593330782447 / 14081713452060972057719641 ∧
    ∀ r : ℝ, 0 ≤ r → r < 21122753271190593330782447 / 14081713452060972057719641 →
      ¬ CompetitiveAt 45000000000 r := by sorry

/-- Theorem 1 at the witness size. Any nonnegative ratio valid there must be at least
the exact fraction, even with a size-dependent additive constant. -/
theorem fixed_size {r : ℝ} (hr : 0 ≤ r) (h : CompetitiveAt population r) : ratio ≤ r := by sorry

/-- The offline full-cost infimum on each finite word is an attained minimum. -/
theorem optimum (p : Order α) (s : List α) :
    IsLeast {c : ℝ | ∃ q u, Run oneW p s q u ∧ c = u + s.length} (OPT p s) := by sorry

/-- Lemma 2. For nonnegative weights the pair formula is the least legal charge.
Paid exchanges and the access alone attain it, with no free movement required. -/
theorem transition {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (x : α) (p q : Order α) :
    IsLeast {c | Serve w x p q c} (cost w x p q) ∧
    ∃ s u v, Paid w p s u ∧ Paid w s q v ∧ cost w x p q = u + rankCost w x s + v := by sorry

/-- A swap that reverses only a and b charges the product of their weights. -/
theorem swap_price (w : α → ℝ) (p q : Order α) (a b : α) (ab : p.lt a b) (ba : q.lt b a)
    (same : ∀ i j, (i ≠ a ∨ j ≠ b) → (i ≠ b ∨ j ≠ a) → (p.lt i j ↔ q.lt i j)) :
    dist w p q = w a * w b := by sorry

/-- With unit weights the partial access cost equals the zero-based rank. -/
theorem rank_one (p : Order α) (x : α) : rankCost oneW x p = pos p x := by sorry

/-- Cheapest transitions along the same orders never cost more than actual service. -/
theorem Online.normal {p : Order α} (A : Online p) (s : List α) :
    full A.order s ≤ A.F s := by sorry

/-- Ratio two is feasible, so the set defining the competitive infimum is nonempty. -/
theorem two_competitive : Competitive 2 := by sorry

end Update
