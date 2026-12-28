module
public import Update.Sample

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}

def liftOrder (g : α → Label) (t : State) (p : Order α) : Order α where
  lt a b := t.lt (g a) (g b) ∨ (g a = g b ∧ p.lt a b)
  irr a := by simp [t.irr,p.irr]
  tr := by
    rintro a b c (u|⟨e,u⟩) (v|⟨f,v⟩)
    · exact .inl (t.tr u v)
    · left; rwa [← f]
    · left; rwa [e]
    exact .inr ⟨e.trans f,p.tr u v⟩
  tot := by
    intro a b ne
    by_cases e : g a = g b
    · rcases p.tot ne with h|h
      · exact .inl (.inr ⟨e,h⟩)
      exact .inr (.inr ⟨e.symm,h⟩)
    exact (t.tot e).imp Or.inl Or.inl

theorem lift_same (g : α → Label) (t : State) (p : Order α) {a b : α} (e : g a = g b) :
    (liftOrder g t p).lt a b ↔ p.lt a b := by simp [liftOrder,e,t.irr]

theorem lift_diff (g : α → Label) (t : State) (p : Order α) {a b : α} (e : g a ≠ g b) :
    (liftOrder g t p).lt a b ↔ t.lt (g a) (g b) := by simp [liftOrder,e]

theorem order_ext {p q : Order α} (h : ∀ a b, p.lt a b ↔ q.lt a b) : p = q := by
  have e : p.lt = q.lt := funext fun a => funext fun b => propext (h a b)
  cases p; cases q; congr

def Aligned (g : α → Label) (p : Order α) := ∀ a b, g a < g b → p.lt a b

theorem aligned_eq {g : α → Label} {p : Order α} (h : Aligned g p) :
    liftOrder g start p = p := by
  apply order_ext
  intro a b
  rcases lt_trichotomy (g a) (g b) with u|u|u
  · exact iff_of_true (.inl u) (h a b u)
  · exact lift_same _ _ _ u
  · exact iff_of_false ((liftOrder g start p).asymm (.inl u)) (p.asymm (h b a u))

variable [Fintype α]
def sweep (p : Order α) (g : α → Label) (x : Label) :=
  (ordered p (group g x)).choose
theorem sweep_sort (p : Order α) (g : α → Label) (x : Label) :
    (sweep p g x).Pairwise p.lt := (ordered p (group g x)).choose_spec.1
@[simp] theorem sweep_mem (p : Order α) (g : α → Label) (x : Label) (a : α) :
    a ∈ sweep p g x ↔ g a = x :=
  ((ordered p (group g x)).choose_spec.2 a).trans (in_group _ _ _)
@[simp] theorem sweep_set (p : Order α) (g : α → Label) (x : Label) :
    (sweep p g x).toFinset = group g x := by ext; simp
@[simp] theorem sweep_len (p : Order α) (g : α → Label) (x : Label) :
    (sweep p g x).length = (group g x).card := by
  rw [← List.toFinset_card_of_nodup (nodup (sweep_sort p g x)),sweep_set]

def expand (p : Order α) (g : α → Label) (s : List Label) := s.flatMap (sweep p g)

theorem lift_dist {g : α → Label} {m : ℕ} (hm : 0 < m) (w : Width g m)
    (t u : State) (p : Order α) :
    dist oneW (liftOrder g t p) (liftOrder g u p) = (m : ℝ)^2 * dist weight t u := by
  unfold dist
  rw [← cross_group hm w]
  refine charge_eq _ fun a b _ => ?_
  by_cases e : g a = g b
  · simp [e,lift_same g t p e,lift_same g u p e,gap,ind]
  simp [e,lift_diff g t p e,lift_diff g u p e]

theorem rank_group {g : α → Label} {m : ℕ} (hm : 0 < m) (w : Width g m)
    (t : State) (p q : Order α) (x : Label) :
    rankSum (liftOrder g t q) (sweep p g x) =
      (m : ℝ)^2 * rankCost weight x t + pairs (group g x).card := by
  let R := liftOrder g t q
  unfold rankSum
  rw [← List.sum_toFinset _ (nodup (sweep_sort p g x)),sweep_set]
  simp_rw [← rank_one]
  unfold rankCost
  rw [← charge_sum _ _ (fun i a b => ind ((i = a ∧ ¬R.lt a b) ∨ (i = b ∧ R.lt a b))),
    ← cross_group hm w,← pairs_count]
  unfold cross
  rw [← charge_add]
  refine charge_eq _ fun a b _ => ?_
  by_cases e : g a = g b
  · by_cases u : R.lt a b <;> simp [u,e,ind]
  · have h := lift_diff g t q e
    change R.lt a b ↔ _ at h
    by_cases u : t.lt (g a) (g b)
    · have v := h.mpr u
      by_cases z : g b = x
      · subst x; simp [v,e,ind,u]
      simp [v,e,ind,u,z,Ne.symm z]
    · have v := mt h.mp u
      by_cases z : g a = x
      · subst x; simp [v,e,Ne.symm e,ind,u]
      simp [v,e,ind,u,z,Ne.symm z]

def Moved (q r : Order α) (l : List α) : Prop :=
  ∀ a b, r.lt a b ↔ if a ∈ l then (b ∉ l ∨ q.lt b a) else b ∉ l ∧ q.lt a b

theorem reverse_run (g : α → Label) (t : State) (q : Order α) (l : List α)
    (hs : l.Pairwise q.lt) :
    ∃ r, Run oneW (liftOrder g t q) l (liftOrder g t r) (rankSum (liftOrder g t q) l) ∧
      Moved q r l := by
  induction l generalizing q with
  | nil => exact ⟨q,.nil _,fun a b => by simp⟩
  | cons x l ih =>
    have hx := (List.pairwise_cons.mp hs).1
    have nx : x ∉ l := fun h => q.irr x (hx x h)
    obtain ⟨r,run,h⟩ := ih _ (sorted_tail hs)
    have f : Forward x (liftOrder g t q) (liftOrder g t (front q x)) := by
      intro a b ab
      by_cases e : b = x
      · exact .inr e
      left
      rcases ab with g'|⟨u,v⟩
      · exact .inl g'
      exact .inr ⟨u,(front_lt q x a b (fun w => q.irr b (w ▸ v))).mpr (.inr ⟨(Ne.symm e),v⟩)⟩
    have z : rankSum (liftOrder g t (front q x)) l = rankSum (liftOrder g t q) l := by
      unfold rankSum
      congr 1
      apply List.map_congr_left
      intro a ha
      have e : a ≠ x := fun v => nx (v ▸ ha)
      have eq : pred (liftOrder g t (front q x)) a = pred (liftOrder g t q) a := by
        ext b
        simp only [pred,mem_filter,mem_univ,true_and]
        by_cases v : b = a
        · simp [v,Order.irr]
        simp only [liftOrder,front_lt q x b a v]
        by_cases w : x = b
        · subst b; simp [hx _ ha]
        simp [w,Ne.symm e]
      rw [pos,eq]; rfl
    rw [z] at run
    refine ⟨r,(one_access _ _ _ f).app run,?_⟩
    intro a b
    by_cases e : a = b
    · subst b; by_cases u : a ∈ x::l <;> simp [u,Order.irr]
    rw [h]
    by_cases u : a = x
    · subst a; by_cases v : b ∈ l <;> simp [nx,v,Ne.symm e,front_lt q x x b e]
      exact q.asymm (hx b v)
    by_cases v : b = x
    · subst b; by_cases w : a ∈ l <;> simp [nx,w,e,front_lt q x x a (Ne.symm e),front_lt q x a x e,Ne.symm e,hx]
    simp [u,v,Ne.symm u,Ne.symm v,front_lt q x a b e,front_lt q x b a (Ne.symm e)]
