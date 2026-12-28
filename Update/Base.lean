module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
open Finset
namespace Update

structure Order (α : Type) where
  lt : α → α → Prop
  irr : ∀ a, ¬ lt a a
  tr : ∀ {a b c}, lt a b → lt b c → lt a c
  tot : ∀ {a b}, a ≠ b → lt a b ∨ lt b a

variable {α β : Type}
namespace Order
theorem asymm (p : Order α) {a b : α} (h : p.lt a b) : ¬p.lt b a :=
  fun g => p.irr a (p.tr h g)

theorem flip (p : Order α) {a b : α} (h : a ≠ b) : p.lt b a ↔ ¬p.lt a b :=
  ⟨p.asymm, fun g => (p.tot h).resolve_left g⟩

def pull (p : Order β) (f : α → β) (hf : Function.Injective f) : Order α where
  lt a b := p.lt (f a) (f b)
  irr _ := p.irr _
  tr := p.tr
  tot h := p.tot (hf.ne h)

def key (p : Order α) (f : α → ℕ) : Order α where
  lt a b := f a < f b ∨ f a = f b ∧ p.lt a b
  irr a := by simp [p.irr]
  tr := by
    rintro a b c (h|⟨h,u⟩) (g|⟨g,v⟩)
    · left; omega
    · left; omega
    · left; omega
    · exact Or.inr ⟨h.trans g,p.tr u v⟩
  tot := by
    intro a b h
    rcases lt_trichotomy (f a) (f b) with g|g|g
    · exact .inl (.inl g)
    · rcases p.tot h with u|u
      · exact .inl (.inr ⟨g,u⟩)
      · exact .inr (.inr ⟨g.symm,u⟩)
    · exact .inr (.inl g)

def std [LinearOrder α] : Order α :=
  ⟨(· < ·),lt_irrefl,fun h g => lt_trans h g,fun h => lt_or_gt_of_ne h⟩
end Order
open scoped Classical

def ind (P : Prop) : ℝ := if P then 1 else 0

def gap (i j : Prop) := ind (¬ (i ↔ j))

def fee (a b x : α) (i j : Prop) :=
  gap i j + ind ((x = a ∧ ¬i ∧ ¬j) ∨ (x = b ∧ i ∧ j))

def charge [Fintype α] (w : α → ℝ) (f : α → α → ℝ) :=
  (∑ a, ∑ b, if a = b then 0 else w a * w b * f a b) / 2

def dist [Fintype α] (w : α → ℝ) (p q : Order α) :=
  charge w fun a b => gap (p.lt a b) (q.lt a b)

def cost [Fintype α] (w : α → ℝ) (x : α) (p q : Order α) :=
  charge w fun a b => fee a b x (p.lt a b) (q.lt a b)

theorem charge_add [Fintype α] (w : α → ℝ) (f g : α → α → ℝ) :
    charge w (fun a b => f a b + g a b) = charge w f + charge w g := by
  have t (a b : ℝ) (P : Prop) : (if P then 0 else a + b) = (if P then 0 else a) + (if P then 0 else b) := by by_cases h : P <;> simp [h]
  simp only [charge,mul_add,t, sum_add_distrib,add_div]

theorem charge_mono [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) {f g : α → α → ℝ}
    (h : ∀ a b, a ≠ b → f a b ≤ g a b) : charge w f ≤ charge w g := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases e : a = b
  · simp [e]
  · simp only [ite_eq_right e]
    exact mul_le_mul_of_nonneg_left (h a b e) (mul_nonneg (hw a) (hw b))

theorem charge_eq [Fintype α] (w : α → ℝ) {f g : α → α → ℝ}
    (h : ∀ a b, a ≠ b → f a b = g a b) : charge w f = charge w g := by
  unfold charge
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases e : a = b
  · simp [e]
  · rw [ite_eq_right e,ite_eq_right e,h a b e]

theorem gap_tri (i j k : Prop) : gap i k ≤ gap i j + gap j k := by
  by_cases a : i <;> by_cases b : j <;> by_cases c : k <;> norm_num [gap,ind,a,b,c]

theorem dist_tri [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (p q r : Order α) :
    dist w p r ≤ dist w p q + dist w q r := by
  unfold dist
  rw [← charge_add]
  exact charge_mono hw fun _ _ _ => gap_tri _ _ _

@[simp] theorem dist_self [Fintype α] (w : α → ℝ) (p : Order α) : dist w p p = 0 := by
  simp [dist,charge,gap,ind]

def Adj (p q : Order α) : Prop := ∃ a b, p.lt a b ∧ q.lt b a ∧
  ∀ i j, (i ≠ a ∨ j ≠ b) → (i ≠ b ∨ j ≠ a) → (p.lt i j ↔ q.lt i j)

variable [Fintype α]
inductive Paid (w : α → ℝ) : Order α → Order α → ℝ → Prop
  | nil (p) : Paid w p p 0
  | step {p q r c} : Adj p q → Paid w q r c → Paid w p r (dist w p q + c)

theorem Paid.ge {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) {p q : Order α} {c : ℝ}
    (h : Paid w p q c) : dist w p q ≤ c := by
  induction h with
  | nil => simp
  | step _ _ ih => exact (dist_tri hw _ _ _).trans (add_le_add le_rfl ih)

def invs (p q : Order α) := univ.filter fun z : α × α => p.lt z.1 z.2 ∧ q.lt z.2 z.1

theorem find_adj (p q : Order α) (h : (invs p q).Nonempty) :
    ∃ r, Adj p r ∧ invs r q ⊂ invs p q ∧
      ∀ i j, (p.lt i j ↔ q.lt i j) → (p.lt i j ↔ r.lt i j) := by
  let mid := fun z : α × α => univ.filter fun c => p.lt z.1 c ∧ p.lt c z.2
  obtain ⟨⟨a,b⟩,hab,hmin⟩ := exists_min_image _ (fun z => (mid z).card) h
  simp only [invs,mem_filter,mem_univ,true_and] at hab hmin
  obtain ⟨ab,ba⟩ := hab
  have near (c) (u : p.lt a c) (v : p.lt c b) : False := by
    rcases q.tot (show a ≠ c from fun e => p.irr c (e ▸ u)) with g|g
    · apply (not_lt_of_ge (hmin (c,b) ⟨v,q.tr ba g⟩))
      apply card_lt_card
      simp only [ssubset_def,subset_iff,mid,mem_filter,mem_univ,true_and]
      exact ⟨fun _ t => ⟨p.tr u t.1,t.2⟩,fun t => p.irr c (t ⟨u,v⟩).1⟩
    · apply (not_lt_of_ge (hmin (a,c) ⟨u,g⟩))
      apply card_lt_card
      simp only [ssubset_def,subset_iff,mid,mem_filter,mem_univ,true_and]
      exact ⟨fun _ t => ⟨t.1,p.tr t.2 v⟩,fun t => p.irr c (t ⟨u,v⟩).2⟩
  let r := p.pull (Equiv.swap a b) (Equiv.swap a b).injective
  have rb : r.lt b a := by simpa [r,Order.pull] using ab
  have same (i j) (h₁ : i ≠ a ∨ j ≠ b) (h₂ : i ≠ b ∨ j ≠ a) : p.lt i j ↔ r.lt i j := by
    by_cases e : i = j
    · simp [e,p.irr,r.irr]
    have aux (x) (_xa : x ≠ a) (xb : x ≠ b) : p.lt a x ↔ p.lt b x :=
      ⟨fun g => (p.tot xb.symm).resolve_right (near x g), p.tr ab⟩
    have aux' (x) (xa : x ≠ a) (xb : x ≠ b) : p.lt x a ↔ p.lt x b := by
      rw [p.flip xa.symm,p.flip xb.symm,aux x xa xb]
    change _ ↔ p.lt (Equiv.swap a b i) (Equiv.swap a b j)
    by_cases ia : i = a
    · subst i
      have jb := h₁.resolve_left (by simp)
      rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (Ne.symm e) jb,aux _ (Ne.symm e) jb]
    by_cases ib : i = b
    · subst i
      have ja := h₂.resolve_left (by simp)
      rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne ja (Ne.symm e),aux _ ja (Ne.symm e)]
    rw [Equiv.swap_apply_of_ne_of_ne ia ib]
    by_cases ja : j = a
    · subst j; rw [Equiv.swap_apply_left,aux' _ ia ib]
    by_cases jb : j = b
    · subst j; rw [Equiv.swap_apply_right,aux' _ ia ib]
    rw [Equiv.swap_apply_of_ne_of_ne ja jb]
  refine ⟨r,⟨a,b,ab,rb,same⟩,?_,?_⟩
  · simp only [ssubset_def,subset_iff,invs,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,j⟩ ⟨u,v⟩
      exact ⟨(same i j (by by_contra! h'; exact r.asymm rb (h'.1 ▸ h'.2 ▸ u))
        (by by_contra! h'; exact q.asymm ba (h'.1 ▸ h'.2 ▸ v))).mpr u,v⟩
    · exact fun h' => r.asymm rb (@h' (a,b) ⟨ab,ba⟩).1
  · intro i j g
    apply same <;> by_contra! e <;> obtain ⟨rfl,rfl⟩ := e
    · exact q.asymm ba (g.mp ab)
    · exact p.asymm ab (g.mpr ba)

theorem sort_induction (q : Order α) {P : Order α → Prop} (base : P q)
    (step : ∀ p r, Adj p r → (∀ i j, (p.lt i j ↔ q.lt i j) → (p.lt i j ↔ r.lt i j)) →
      P r → P p) (p : Order α) : P p := by
  by_cases h : (invs p q).Nonempty
  · obtain ⟨r,a,s,t⟩ := find_adj p q h
    exact step p r a t (sort_induction q base step r)
  have e : p.lt = q.lt := by
    funext i j
    have t (x y) (u : p.lt x y) : q.lt x y :=
      (q.tot (show x ≠ y from fun g => p.irr y (g ▸ u))).resolve_right fun v =>
        h ⟨(x,y),mem_filter.mpr ⟨mem_univ _,u,v⟩⟩
    exact propext ⟨t i j,fun u => (p.tot (show i ≠ j from fun g => q.irr j (g ▸ u))).resolve_right
      (fun v => q.asymm u (t j i v))⟩
  have : p = q := by cases p; cases q; congr
  exact this.symm ▸ base
termination_by (invs p q).card
decreasing_by exact card_lt_card s

theorem paid_exact (w : α → ℝ) (p q : Order α) : Paid w p q (dist w p q) := by
  induction p using sort_induction q with
  | base => simp only [dist_self]; exact .nil _
  | step p r a h ih =>
    have e : dist w p q = dist w p r + dist w r q := by
      unfold dist
      rw [← charge_add]
      refine charge_eq w fun i j _ => ?_
      specialize h i j
      by_cases x : p.lt i j <;> by_cases y : r.lt i j <;> by_cases z : q.lt i j <;>
        simp [gap,ind,x,y,z] at h ⊢
    rw [e]
    exact .step a ih

def rankCost (w : α → ℝ) (x : α) (p : Order α) :=
  charge w fun a b => ind ((x = a ∧ ¬p.lt a b) ∨ (x = b ∧ p.lt a b))

def Forward (x : α) (s t : Order α) : Prop :=
  ∀ a b, s.lt a b → t.lt a b ∨ b = x

def Serve (w : α → ℝ) (x : α) (p q : Order α) (c : ℝ) : Prop :=
  ∃ s t u v, Paid w p s u ∧ Forward x s t ∧ Paid w t q v ∧ c = u + rankCost w x s + v

def accessOrder (p q : Order α) (x : α) :=
  p.key fun a => if p.lt a x ∧ q.lt a x then 0 else if a = x then 1 else 2

omit [Fintype α] in
theorem access_lt (p q : Order α) (x a : α) :
    (accessOrder p q x).lt a x ↔ p.lt a x ∧ q.lt a x := by
  by_cases e : a = x
  · subst a; simp [Order.irr]
  by_cases h : p.lt a x ∧ q.lt a x <;> simp [accessOrder,Order.key,h,e,p.irr]

omit [Fintype α] in
theorem access_same (p q : Order α) (x a b : α) (u : p.lt a b) (v : q.lt a b) :
    (accessOrder p q x).lt a b := by
  by_cases h : p.lt b x ∧ q.lt b x
  · have g := And.intro (p.tr u h.1) (q.tr v h.2)
    simp [accessOrder,Order.key,h,g,u]
  by_cases e : b = x
  · subst b; exact (access_lt p q x a).mpr ⟨u,v⟩
  simp only [accessOrder,Order.key,h,e,ite_false,u,and_true]
  split_ifs <;> decide

theorem paid_formula (w : α → ℝ) (p q : Order α) (x : α) :
    cost w x p q = dist w p (accessOrder p q x) + rankCost w x (accessOrder p q x) +
      dist w (accessOrder p q x) q := by
  unfold cost dist rankCost
  rw [← charge_add,← charge_add]
  refine charge_eq w fun a b ab => ?_
  by_cases xa : x = a
  · subst x
    rw [(accessOrder p q a).flip ab.symm,access_lt,p.flip ab,q.flip ab]
    by_cases u : p.lt a b <;> by_cases v : q.lt a b <;> norm_num [fee,gap,ind,u,v,ab]
  by_cases xb : x = b
  · subst x
    rw [access_lt]
    by_cases u : p.lt a b <;> by_cases v : q.lt a b <;> norm_num [fee,gap,ind,u,v,xa]
  have f := access_same p q x a b
  have g := access_same p q x b a
  rw [p.flip ab,q.flip ab,(accessOrder p q x).flip ab] at g
  by_cases u : p.lt a b <;> by_cases v : q.lt a b <;> by_cases z : (accessOrder p q x).lt a b <;>
    simp [u,v,z,fee,gap,ind,xa,xb] at f g ⊢

omit [Fintype α] in
theorem fee_pre (a b x : α) (i j k : Prop) :
    fee a b x i k ≤ gap i j + fee a b x j k := by
  by_cases u : x = a <;> by_cases v : x = b <;> by_cases h : i <;> by_cases g : j <;>
    by_cases f : k <;> norm_num [fee,gap,ind,u,v,h,g,f] <;> split <;> norm_num

omit [Fintype α] in
theorem fee_post (a b x : α) (i j k : Prop) :
    fee a b x i k ≤ fee a b x i j + gap j k := by
  by_cases u : x = a <;> by_cases v : x = b <;> by_cases h : i <;> by_cases g : j <;>
    by_cases f : k <;> norm_num [fee,gap,ind,u,v,h,g,f] <;> split <;> norm_num

theorem serve_lower {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) {x : α} {p q : Order α}
    {c : ℝ} (h : Serve w x p q c) : cost w x p q ≤ c := by
  obtain ⟨s,t,u,v,hu,hf,hv,rfl⟩ := h
  apply le_trans _ (add_le_add (add_le_add (hu.ge hw) le_rfl) (hv.ge hw))
  unfold cost dist rankCost
  rw [← charge_add,← charge_add]
  refine charge_mono hw fun a b ab => ?_
  apply (fee_post _ _ _ _ (t.lt a b) _).trans
  apply add_le_add_left
  apply (fee_pre _ _ _ _ (s.lt a b) _).trans
  apply add_le_add_right
  have g := hf a b
  have h := hf b a
  rw [s.flip ab,t.flip ab] at h
  by_cases e : s.lt a b <;> by_cases f : t.lt a b <;>
    simp [fee,gap,ind,e,f,eq_comm (a := x)] at g h ⊢
  all_goals simp_all

theorem transition {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (x : α) (p q : Order α) :
    IsLeast {c | Serve w x p q c} (cost w x p q) ∧
    ∃ s u v, Paid w p s u ∧ Paid w s q v ∧ cost w x p q = u + rankCost w x s + v := by
  let s := accessOrder p q x
  exact ⟨⟨⟨s,s,_,_,paid_exact w p s,fun _ _ h => Or.inl h,paid_exact w s q,
    paid_formula w p q x⟩,fun _ h => serve_lower hw h⟩,
    s,_,_,paid_exact w p s,paid_exact w s q,paid_formula w p q x⟩
