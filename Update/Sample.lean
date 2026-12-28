module
public import Update.Reset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}
def uniform (α : Type) [Fintype α] [Nonempty α] : Law α where
  E f := (∑ i, f i) / Fintype.card α
  const c := by
    have t : (Fintype.card α : ℝ) ≠ 0 := by positivity
    simp [mul_comm _ c,t]
  add f g := by rw [sum_add_distrib,add_div]
  scale c f := by rw [← mul_sum,mul_div_assoc]
  finite := ⟨univ,fun _ _ h => div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)⟩

theorem uniform_prod [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty γ] (e : α ≃ β × γ) (f : β → ℝ) :
    (uniform α).E (fun a => f (e a).1) = (uniform β).E f := by
  have h := Fintype.sum_equiv e (fun a => f (e a).1) (fun a => f a.1) (fun _ => rfl)
  simp only [uniform,h,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  have t : (Fintype.card γ : ℝ) ≠ 0 := by positivity
  field_simp

theorem sample_one {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Type)
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] (i : ι) (f : B i → ℝ) :
    (uniform (∀ i, B i)).E (fun r => f (r i)) = (uniform (B i)).E f :=
  uniform_prod (Equiv.piSplitAt i B) f

theorem sample_two {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Type)
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] (i j : ι) (h : i ≠ j) (f : B i → B j → ℝ) :
    (uniform (∀ i, B i)).E (fun r => f (r i) (r j)) =
    (uniform (B i)).E fun a => (uniform (B j)).E (f a) := by
  let C := fun k : {k // k ≠ i} => B k
  let k : {k // k ≠ i} := ⟨j,h.symm⟩
  let e := (Equiv.piSplitAt i B).trans
    ((Equiv.prodCongr (Equiv.refl (B i)) (Equiv.piSplitAt k C)).trans
      (Equiv.prodAssoc _ _ _).symm)
  have g := uniform_prod e (fun z => f z.1 z.2)
  refine g.trans ?_
  simp only [uniform,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  dsimp [C,k]; ring

variable [Fintype α]
def group (g : α → Label) (x : Label) := univ.filter fun a => g a = x
@[simp] theorem in_group (g : α → Label) (x : Label) (a : α) :
    a ∈ group g x ↔ g a = x := by simp [group]

def Width (g : α → Label) (m : ℕ) := ∀ x, ((group g x).card : ℝ) = m * weight x
abbrev Member (g : α → Label) (x : Label) := ↥(group g x)
abbrev Reps (g : α → Label) := ∀ x, Member g x

theorem members {g : α → Label} {m : ℕ} (hm : 0 < m) (w : Width g m) (x : Label) :
    Nonempty (Member g x) := by
  have h : 0 < weight x := by fin_cases x <;> norm_num [weight]
  have t : (0 : ℝ) < (group g x).card := by rw [w]; positivity
  exact (card_pos.mp (by exact_mod_cast t)).to_subtype

def rep {g : α → Label} (r : Reps g) (x : Label) : α := r x
theorem group_rep {g : α → Label} (r : Reps g) (x : Label) : g (rep r x) = x :=
  (in_group _ _ _).mp (r x).property

def project {g : α → Label} (r : Reps g) (p : Order α) : State :=
  p.pull (rep r) (Function.LeftInverse.injective (g := g) (group_rep r))

def cross (g : α → Label) (f : α → α → ℝ) :=
  charge oneW fun a b => if g a = g b then 0 else f a b

def inside (g : α → Label) (x : Label) (f : α → α → ℝ) :=
  charge oneW fun a b => if g a = x ∧ g b = x then f a b else 0

theorem by_group (g : α → Label) (f : α → ℝ) :
    (∑ a, f a) = ∑ x, ∑ a ∈ group g x, f a := by
  simp only [group,sum_filter]
  rw [sum_comm]; simp

theorem sample_cross {g : α → Label} {m : ℕ} (w : Width g m)
    [∀ x, Nonempty (Member g x)] (f : α → α → ℝ) :
    cross g f = (m : ℝ)^2 * (uniform (Reps g)).E
      (fun r => charge weight fun i j => f (rep r i) (rep r j)) := by
  rw [Law.avgCharge _ _ (fun r i j => f (rep r i) (rep r j))]
  unfold cross charge
  rw [← mul_div_assoc,by_group g]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs => enter [2,a]; rw [by_group g]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases e : x = y
  · subst y
    rw [ite_eq_left rfl,mul_zero]
    exact sum_eq_zero fun a ha => sum_eq_zero fun b hb => by
      simp [(in_group _ _ _).mp ha,(in_group _ _ _).mp hb]
  rw [ite_eq_right e]
  have t := sample_two (Member g) x y e (fun a b => f a b)
  simp only [rep,Reps]
  rw [t]
  have hx : ((group g x).card : ℝ) ≠ 0 := by
    have u := Fintype.card_pos (α := Member g x)
    simp only [Member,Fintype.card_coe] at u
    positivity
  have hy : ((group g y).card : ℝ) ≠ 0 := by
    have u := Fintype.card_pos (α := Member g y)
    simp only [Member,Fintype.card_coe] at u
    positivity
  have k : (m : ℝ)^2 * (weight x * weight y) =
      ((group g x).card : ℝ) * (group g y).card := by rw [w,w]; ring
  rw [← mul_assoc,k]
  simp only [uniform,Member,Fintype.card_coe,← sum_div]
  field_simp
  trans ∑ a ∈ group g x, ∑ b ∈ group g y, f a b
  · refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have ne : g a ≠ g b := by rw [(in_group _ _ _).mp ha,(in_group _ _ _).mp hb]; exact e
    simp [ne,ne_of_apply_ne g ne]
  rw [sum_subtype (group g x) (fun a => Iff.rfl)]
  exact sum_congr rfl fun a _ => sum_subtype (group g y) (fun b => Iff.rfl) _

theorem charge_sum (w : α → ℝ) (s : Finset β) (f : β → α → α → ℝ) :
    charge w (fun a b => ∑ i ∈ s, f i a b) = ∑ i ∈ s, charge w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [charge]
  | insert i s h ih => simp only [sum_insert h,charge_add,ih]

theorem split_charge (g : α → Label) (f : α → α → ℝ) :
    charge oneW f = cross g f + ∑ x, inside g x f := by
  unfold cross inside
  rw [← charge_sum _ _ (fun x a b => if g a = x ∧ g b = x then f a b else 0),← charge_add]
  refine charge_eq _ fun a b _ => ?_
  rw [sum_eq_single (g a)]
  · by_cases e : g a = g b <;> simp [e,Ne.symm]
  · intro x _ h; simp [Ne.symm h]
  simp

theorem cross_group {g : α → Label} {m : ℕ} (hm : 0 < m) (w : Width g m)
    (f : Label → Label → ℝ) :
    cross g (fun a b => f (g a) (g b)) = (m : ℝ)^2 * charge weight f := by
  let _ := members hm w
  rw [sample_cross w]
  simp only [group_rep,Law.const]

theorem inside_const (g : α → Label) (x : Label) (c : ℝ) :
    inside g x (fun _ _ => c) = c * pairs (group g x).card := by
  rw [← pairs_count,← charge_scale]
  refine charge_eq _ fun a b _ => ?_
  simp [ind]

theorem inside_add (g : α → Label) (x : Label) (f h : α → α → ℝ) :
    inside g x (fun a b => f a b + h a b) = inside g x f + inside g x h := by
  unfold inside
  rw [← charge_add]
  refine charge_eq _ fun a b _ => ?_
  split <;> simp

theorem inside_eq (g : α → Label) (x : Label) {f h : α → α → ℝ}
    (e : ∀ a b, g a = x → g b = x → a ≠ b → f a b = h a b) : inside g x f = inside g x h := by
  refine charge_eq _ fun a b ab => ?_
  split
  · rename_i u; exact e a b u.1 u.2 ab
  rfl

theorem cross_eq (g : α → Label) {f h : α → α → ℝ}
    (e : ∀ a b, g a ≠ g b → f a b = h a b) : cross g f = cross g h := by
  refine charge_eq _ fun a b _ => ?_
  split
  · rfl
  · rename_i u; exact e a b u

theorem cross_add (g : α → Label) (f h : α → α → ℝ) :
    cross g (fun a b => f a b + h a b) = cross g f + cross g h := by
  unfold cross
  rw [← charge_add]
  refine charge_eq _ fun a b _ => ?_
  split <;> simp
