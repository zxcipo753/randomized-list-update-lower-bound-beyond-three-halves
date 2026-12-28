module
public import Update.Internal

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}
def units (x : Label) : ℕ :=
  if x = 0 then 9 else if x = 1 then 14 else if x = 2 then 8 else if x = 3 then 5 else 9

def touches (x : Label) : ℕ :=
  if x = 0 then 0 else if x = 2 then 749490 else if x = 3 then 1953000 else 1040060
def visitsN (x : Label) : ℕ := if x = 3 then 2269848 else touches x
def L (m : ℕ) := ∑ x : Label, (visitsN x : ℝ) * (m * units x : ℕ)
def J (m : ℕ) := ∑ x : Label, (visitsN x : ℝ) * pairs (m * units x)
def U (m : ℕ) := ∑ x : Label, (touches x : ℝ) * pairs (m * units x)

theorem units_cast (x : Label) : (units x : ℝ) = weight x := by
  fin_cases x <;> norm_num [units,weight]
theorem touch_range (x : Label) :
    0 ≤ (touches x : ℝ) / 1953000 ∧ (touches x : ℝ) / 1953000 ≤ 1 := by
  fin_cases x <;> norm_num [touches]

set_option maxHeartbeats 3000000 in
theorem counts (x : Label) :
    rows.E (fun r => visits r.word x) = (visitsN x : ℝ) / 1953000 ∧
    rows.E (fun r => touched r.word x) = (touches x : ℝ) / 1953000 := by
  fin_cases x <;> norm_num [rows,total_eval,visitsN,touches,touched,ind,visits,List.count_cons,
    row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,Label]

theorem count_sum (s : List Label) (f : Label → ℝ) :
    (s.map f).sum = ∑ x, visits s x * f x := by
  induction s with
  | nil => simp [visits]
  | cons i s ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [visits,List.count_cons,add_mul,sum_add_distrib,add_comm]

variable [Fintype α]
theorem width_card {g : α → Label} {m : ℕ} (w : Width g m) (x : Label) :
    (group g x).card = m * units x := by
  have t : ((group g x).card : ℝ) = ((m * units x : ℕ) : ℝ) := by
    rw [w,Nat.cast_mul,units_cast]
  exact_mod_cast t

theorem means {g : α → Label} {m : ℕ} (w : Width g m) (p : Order α) :
    rows.E (fun r => ((expand p g r.word).length : ℝ)) = L m / 1953000 ∧
    rows.E (fun r => (m : ℝ)^2 * r.optimum + Jrow g r.word) =
      ((m : ℝ)^2 * 936417440 + J m) / 1953000 := by
  have len (s : List Label) : ((expand p g s).length : ℝ) =
      ∑ x, visits s x * (m * units x : ℕ) := by
    rw [← count_sum s (fun x => ((m * units x : ℕ) : ℝ))]
    induction s with
    | nil => simp [expand]
    | cons x s ih =>
      rw [show expand p g (x::s) = sweep p g x ++ expand p g s from rfl]
      simp only [List.length_append,Nat.cast_add,sweep_len,width_card w,ih,List.map_cons,List.sum_cons]
  have o : rows.E Row.optimum = 936417440 / 1953000 := by
    change total Row.optimum / _ = _
    rw [value.2.2.1]
  constructor
  · simp only [len,Law.sumE,Law.mul,fun x => (counts x).1,L,sum_div]
    exact sum_congr rfl fun _ _ => by ring
  · rw [Law.add,Law.scale,o,add_div]
    simp only [Jrow,count_sum,Law.sumE,Law.mul,fun x => (counts x).1,J,width_card w,sum_div,
      mul_div_assoc]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

def correction (p : Order α) (g : α → Label) (q : Order α) :=
  -xd g q p + ∑ x, (1 - (touches x : ℝ) / 1953000) * yd g q p x

theorem mean_gain {g : α → Label} {m : ℕ} (w : Width g m) (p : Order α) (A : Policy α) :
    rows.E (fun r => ∑ x, gain g p A r.word x) =
      (J m + U m / 2) / 1953000 + ∑ x, (1 - (touches x : ℝ) / 1953000) * yd g (A []) p x := by
  simp only [gain,Law.sumE,Law.add,Law.mul,Law.div,Law.sub,Law.const,
    fun x => (counts x).1,fun x => (counts x).2,width_card w,J,U,sum_div,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def expanded (p : Order α) (g : α → Label) (q : Row → Coins → Order α) :=
  rows.bind fun r => randomBits.map fun z => Outcome.mk (expand p g r.word) (q r z)

theorem expansion {m : ℕ} (hm : 0 < m) (g : α → Label) (w : Width g m)
    (p : Order α) (align : Aligned g p) :
    ∃ q : Row → Coins → Order α,
      (∀ r ∈ table, ∀ z, FinalOK p g m r z (q r z)) ∧
      (expanded p g q).E (fun r => (r.word.length : ℝ)) = L m / 1953000 ∧
      rows.E (fun r => (m : ℝ)^2 * r.optimum + Jrow g r.word) =
        ((m : ℝ)^2 * 936417440 + J m) / 1953000 ∧
      ∀ A : Policy α, ((m : ℝ)^2 * 1411755240 + J m + U m / 2) / 1953000 +
        correction p g (A []) ≤
        (expanded p g q).E fun r => bill oneW A r.word + dist oneW (A r.word) r.last := by
  have h (r : Row) (z : Coins) : ∃ q, r ∈ table → FinalOK p g m r z q := by
    by_cases e : r ∈ table
    · obtain ⟨q,t⟩ := offline_expansion hm w p align r e z
      exact ⟨q,fun _ => t⟩
    exact ⟨p,fun g => (e g).elim⟩
  choose q hq using h
  refine ⟨q,fun r hr z => hq r z hr,?_,(means w p).2,?_⟩
  · change rows.E (fun r => randomBits.E (fun _ => ((expand p g r.word).length : ℝ))) = _
    simp only [Law.const,(means w p).1]
  intro A
  have b := rows_sure (fun r => macroPrice p g A r + ∑ x, gain g p A r.word x)
    (fun r => randomBits.E fun z => bill oneW A (expand p g r.word) +
      dist oneW (A (expand p g r.word)) (q r z))
    (fun r hr => row_bound p g A m r (q r) (fun z => hq r z hr))
  rw [Law.add,mean_gain w] at b
  apply le_trans _ b
  unfold correction
  linarith only [projected_lower hm w p align A]
