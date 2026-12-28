module
public import Update.Sweep

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}
variable [Fintype α]

theorem Paid.app {w : α → ℝ} {p q r : Order α} {u v : ℝ}
    (h : Paid w p q u) (k : Paid w q r v) : Paid w p r (u+v) := by
  induction h with
  | nil => simpa
  | step a _ ih => rw [add_assoc]; exact .step a (ih k)

theorem Run.pre {w : α → ℝ} {p q r : Order α} {s : List α} {u v : ℝ}
    (h : Run w q s r v) (ne : s ≠ []) (k : Paid w p q u) : Run w p s r (u+v) := by
  cases h with
  | nil => contradiction
  | cons a b =>
    obtain ⟨_,_,_,_,t,f,g,rfl⟩ := a
    rw [← add_assoc]
    exact .cons ⟨_,_,_,_,k.app t,f,g,by ring⟩ b

theorem Run.post {w : α → ℝ} {p q r : Order α} {s : List α} {u v : ℝ}
    (h : Run w p s q u) (ne : s ≠ []) (k : Paid w q r v) : Run w p s r (u+v) := by
  induction h with
  | nil => contradiction
  | @cons x s p a b c d h t ih =>
    by_cases e : s = []
    · subst s
      cases t
      obtain ⟨_,_,_,_,l,f,g,rfl⟩ := h
      rw [add_zero,← add_zero (_+v)]
      exact .cons ⟨_,_,_,_,l,f,g.app k,by ring⟩ (.nil _)
    rw [add_assoc]
    exact .cons h (ih e k)

theorem still_run (p : Order α) (l : List α) : Run oneW p l p (rankSum p l) := by
  induction l with
  | nil => exact .nil _
  | cons x l ih => exact (one_access p p x (fun _ _ h => .inl h)).app ih

abbrev Coins := Label → Bool

def Finish (g : α → Label) (q r : Order α) (s : List Label) (z : Coins) :=
  ∀ a b, g a = g b → (r.lt a b ↔ if g a ∈ s ∧ z (g a) then q.lt b a else q.lt a b)

def Jrow (g : α → Label) (s : List Label) : ℝ :=
  (s.map fun x => pairs (group g x).card).sum

theorem expand_plan {g : α → Label} {m : ℕ} (hm : 0 < m) (w : Width g m)
    {t u : State} {s : List Label} {c : ℝ} (plan : Plan t s u c) (p q : Order α) (z : Coins)
    (orig : ∀ a b, g a = g b → g a ∈ s → (q.lt a b ↔ p.lt a b)) :
    ∃ r, Run oneW (liftOrder g t q) (expand p g s) (liftOrder g u r)
      ((m : ℝ)^2 * c + Jrow g s) ∧ Finish g q r s z := by
  induction plan generalizing q with
  | nil =>
    simp only [mul_zero,zero_add]
    exact ⟨q,.nil _,fun _ _ _ => by simp⟩
  | @cons x s t v u c _ ih =>
    let d := accessOrder t v x
    let l := sweep p g x
    have ne : l ≠ [] := by
      obtain ⟨a,ha⟩ := (members hm w x).some
      exact List.ne_nil_of_mem (show a ∈ l by simpa [l] using ha)
    have hs : l.Pairwise q.lt := by
      apply (sweep_sort p g x).imp_of_mem
      intro a b ha hb h
      have ea := (sweep_mem _ _ _ _).mp ha
      have eb := (sweep_mem _ _ _ _).mp hb
      exact (orig a b (ea.trans eb.symm) (by simp [ea])).mpr h
    have step : ∃ r, Run oneW (liftOrder g d q) l (liftOrder g d r)
        (rankSum (liftOrder g d q) l) ∧
        ∀ a b, g a = g b → (r.lt a b ↔
          if g a = x ∧ x ∉ s ∧ z x then q.lt b a else q.lt a b) := by
      by_cases e : x ∉ s ∧ z x
      · obtain ⟨r,a,b⟩ := reverse_run g d q l hs
        refine ⟨r,a,fun i j ij => ?_⟩
        rw [b]
        by_cases h : g i = x <;> simp [l,← ij,h,e.1,e.2]
      · exact ⟨q,still_run _ _,fun i j _ => by simp [e]⟩
    obtain ⟨r,a,b⟩ := step
    have h : ∀ i j, g i = g j → g i ∈ s → (r.lt i j ↔ p.lt i j) := by
      intro i j ij u'
      rw [b i j ij,ite_eq_right (by rintro ⟨e,h,_⟩; exact h (e ▸ u'))]
      exact orig i j ij (List.mem_cons_of_mem _ u')
    obtain ⟨r',a',b'⟩ := ih r h
    refine ⟨r',?_,?_⟩
    · have k := ((a.pre ne (paid_exact oneW (liftOrder g t q) _)).post ne
        (paid_exact oneW _ (liftOrder g v r))).app a'
      dsimp only [l] at k
      rw [lift_dist hm w,lift_dist hm w,rank_group hm w] at k
      rw [paid_formula]
      have eq : (m : ℝ)^2 * (dist weight t d + rankCost weight x d + dist weight d v + c) +
          Jrow g (x::s) = (m : ℝ)^2 * dist weight t d + ((m : ℝ)^2 * rankCost weight x d +
          pairs (group g x).card) + (m : ℝ)^2 * dist weight d v + ((m : ℝ)^2 * c + Jrow g s) := by
        simp only [Jrow,List.map_cons,List.sum_cons]; ring
      rw [eq]
      exact k
    · intro i j ij
      rw [b' i j ij,b i j ij,b j i ij.symm]
      by_cases e : g i = x
      · subst x
        by_cases v' : g i ∈ s <;> by_cases w' : z (g i) = true <;> simp [← ij,v',w']
      simp [← ij,e]

theorem offline_expansion {g : α → Label} {m : ℕ} (hm : 0 < m) (w : Width g m)
    (p : Order α) (align : Aligned g p) (r : Row) (hr : r ∈ table) (z : Coins) :
    ∃ q, Run oneW p (expand p g r.word) q ((m : ℝ)^2 * r.optimum + Jrow g r.word) ∧
      Finish g p q r.word z ∧ ∀ a b, g a ≠ g b → (q.lt a b ↔ r.target.lt (g a) (g b)) := by
  obtain ⟨q,h,f⟩ := expand_plan hm w (offline_witness r hr) p p z (fun _ _ _ _ => Iff.rfl)
  rw [aligned_eq align] at h
  refine ⟨_,h,fun a b e => ?_,fun a b e => lift_diff _ _ _ e⟩
  rw [lift_same _ _ _ e,f a b e]
