module
public import Update.Projection

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}
def visits (s : List Label) (x : Label) := (s.count x : ℝ)
def touched (s : List Label) (x : Label) := ind (x ∈ s)
def randomBits := uniform Coins

theorem half (x : Label) (i j : Prop) :
    randomBits.E (fun z => gap i (if z x then ¬j else j)) = 1/2 := by
  have h := sample_one (fun _ : Label => Bool) x (fun z => gap i (if z then ¬j else j))
  apply h.trans
  by_cases a : i <;> by_cases b : j <;> norm_num [uniform,gap,ind,a,b,Fintype.sum_bool]

theorem both_toll (a b : α) (A : Policy α) (s : List α) (u : a ∈ s) (v : b ∈ s) :
    1 ≤ toll a b A s := by
  by_cases e : (A []).lt a b
  · apply le_trans _ (toll_single a b b A s v)
    have ne : b ≠ a := fun t => (A []).irr a (t ▸ e)
    by_cases h : (A s).lt a b <;> norm_num [fee,ind,gap,e,h,ne]
  apply le_trans _ (toll_single a b a A s u)
  by_cases h : (A s).lt a b <;> norm_num [fee,ind,gap,e,h]

variable [Fintype α]
theorem visits_toll (p : Order α) (g : α → Label) (A : Policy α) (s : List Label)
    (x : Label) (a b : α) (u : g a = x) (v : g b = x) :
    visits s x ≤ toll a b A (expand p g s) := by
  induction s generalizing A with
  | nil => simp [visits,toll,expand]
  | cons y s ih =>
    rw [show expand p g (y::s) = sweep p g y ++ expand p g s from rfl,toll_app]
    by_cases e : y = x
    · subst y
      have t := both_toll a b A (sweep p g x) (by simp [u]) (by simp [v])
      simpa [visits,List.count_cons,add_comm] using add_le_add t (ih (shift A (sweep p g x)))
    have z := (gap_nonneg _ _).trans (toll_gap a b A (sweep p g y))
    simpa [visits,List.count_cons,e] using add_le_add z (ih (shift A (sweep p g y)))

theorem internal_pair (p : Order α) (g : α → Label) (A : Policy α) (s : List Label)
    (x : Label) (a b : α) (u : g a = x) (v : g b = x) (ne : a ≠ b)
    (q : Coins → Order α) (hq : ∀ z, Finish g p (q z) s z) :
    visits s x + touched s x / 2 + (1 - touched s x) * gap ((A []).lt a b) (p.lt a b) ≤
    randomBits.E fun z => toll a b A (expand p g s) +
        gap ((A (expand p g s)).lt a b) ((q z).lt a b) := by
  have e (z) := hq z a b (u.trans v.symm)
  simp_rw [e,u,p.flip ne]
  by_cases h : x ∈ s
  · simp only [touched,h,ind,ite_true,true_and,Law.add,Law.const,half,sub_self,zero_mul,
      add_zero]
    exact add_le_add (visits_toll p g A s x a b u v) le_rfl
  simp [touched,h,visits,List.count_eq_zero_of_not_mem h,Law.const]
  rw [show ind False = 0 by simp [ind]]
  simp only [zero_div,sub_zero,one_mul,zero_add]
  exact (gap_tri _ _ _).trans (add_le_add (toll_gap _ _ _ _) le_rfl)

def gain (g : α → Label) (p : Order α) (A : Policy α) (s : List Label) (x : Label) :=
  (visits s x + touched s x / 2) * pairs (group g x).card +
    (1 - touched s x) * yd g (A []) p x

theorem internal_group (p : Order α) (g : α → Label) (A : Policy α) (s : List Label)
    (x : Label) (q : Coins → Order α) (hq : ∀ z, Finish g p (q z) s z) :
    gain g p A s x ≤ randomBits.E fun z => inside g x fun a b =>
      toll a b A (expand p g s) + gap ((A (expand p g s)).lt a b) ((q z).lt a b) := by
  unfold gain yd
  rw [← inside_const]
  unfold inside
  rw [← charge_scale,← charge_add]
  simp only [Law.avgCharge randomBits oneW (fun z a b =>
    if g a = x ∧ g b = x then toll a b A (expand p g s) +
      gap ((A (expand p g s)).lt a b) ((q z).lt a b) else 0)]
  refine charge_mono (fun _ => zero_le_one) fun a b ne => ?_
  by_cases h : g a = x ∧ g b = x
  · simp only [h]
    exact internal_pair p g A s x a b h.1 h.2 ne q hq
  simp [h,Law.const]

def FinalOK (p : Order α) (g : α → Label) (m : ℕ) (r : Row) (z : Coins) (q : Order α) :=
  Run oneW p (expand p g r.word) q ((m : ℝ)^2 * r.optimum + Jrow g r.word) ∧
  Finish g p q r.word z ∧ ∀ a b, g a ≠ g b → (q.lt a b ↔ r.target.lt (g a) (g b))

theorem row_bound (p : Order α) (g : α → Label) (A : Policy α) (m : ℕ) (r : Row)
    (q : Coins → Order α) (hq : ∀ z, FinalOK p g m r z (q z)) :
    macroPrice p g A r + ∑ x, gain g p A r.word x ≤
    randomBits.E fun z => bill oneW A (expand p g r.word) +
      dist oneW (A (expand p g r.word)) (q z) := by
  let s := expand p g r.word
  let f := fun z a b => toll a b A s + gap ((A s).lt a b) ((q z).lt a b)
  have eq (z) : bill oneW A s + dist oneW (A s) (q z) =
      macroPrice p g A r + ∑ x, inside g x (f z) := by
    unfold bill dist
    rw [← charge_add,split_charge g]
    apply congrArg (· + ∑ x, inside g x (f z))
    exact cross_eq g fun a b h => by rw [(hq z).2.2 a b h]
  change _ ≤ randomBits.E fun z => bill oneW A s + dist oneW (A s) (q z)
  simp only [eq,Law.add,Law.const,Law.sumE]
  exact add_le_add le_rfl (sum_le_sum fun x _ =>
    internal_group p g A r.word x q (fun z => (hq z).2.1))
