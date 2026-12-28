module
public import Update.Pair

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}
def Law.Sure (D : Law α) (P : α → Prop) : Prop :=
  ∀ f g : α → ℝ, (∀ i, P i → f i ≤ g i) → D.E f ≤ D.E g
theorem Law.Sure.imp {D : Law α} {P Q : α → Prop} (h : D.Sure P) (e : ∀ i, P i → Q i) :
    D.Sure Q := fun f g t => h f g fun i hi => t i (e i hi)
theorem Law.Sure.eq {D : Law α} {P : α → Prop} (h : D.Sure P) {f g : α → ℝ}
    (e : ∀ i, P i → f i = g i) : D.E f = D.E g :=
  le_antisymm (h f g fun i hi => (e i hi).le) (h g f fun i hi => (e i hi).ge)

variable [Fintype α]
abbrev oneW {α : Type} (_ : α) : ℝ := 1
def pred (p : Order α) (x : α) := univ.filter fun y => p.lt y x
def pos (p : Order α) (x : α) := (pred p x).card

theorem pos_lt (p : Order α) (x y : α) : pos p x < pos p y ↔ p.lt x y := by
  have h (a b) (g : p.lt a b) : pos p a < pos p b := by
    apply card_lt_card
    simp only [ssubset_def,subset_iff,pred,mem_filter,mem_univ,true_and]
    exact ⟨fun _ t => p.tr t g, fun t => p.irr a (t g)⟩
  refine ⟨fun g => ?_,h _ _⟩
  have ne : x ≠ y := fun e => by simp [e] at g
  exact (p.tot ne).resolve_right fun k => (h _ _ k).not_ge g.le

def indexOf (p : Order α) : α ≃ Fin (Fintype.card α) :=
  Equiv.ofBijective (fun x => ⟨pos p x,by
    rw [← card_univ]
    apply card_lt_card
    exact ⟨subset_univ _,fun t => p.irr x (mem_filter.mp (t (mem_univ x))).2⟩⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y h
      have e : pos p x = pos p y := congrArg Fin.val h
      by_contra ne
      rcases p.tot ne with a|a
      · exact (pos_lt _ _ _ |>.mpr a).ne e
      · exact (pos_lt _ _ _ |>.mpr a).ne e.symm, by simp⟩)

theorem pos_bound (p : Order α) (x : α) : pos p x < Fintype.card α :=
  (indexOf p x).isLt

def initialSet (p : Order α) (k : ℕ) := univ.filter fun a => pos p a < k
theorem initial_card (p : Order α) {k : ℕ} (h : k ≤ Fintype.card α) :
    (initialSet p k).card = k := by
  conv_rhs => rw [← Fintype.card_fin k,← card_univ]
  refine card_bij (fun x hx => (⟨pos p x,(mem_filter.mp hx).2⟩ : Fin k)) ?_ ?_ ?_
  · intro x _; exact mem_univ _
  · intro x _ y _ e; exact (indexOf p).injective (Fin.ext (show pos p x = pos p y from congrArg Fin.val e))
  · intro y _
    let x := (indexOf p).symm ⟨y.val,y.isLt.trans_le h⟩
    have e : pos p x = y.val := congrArg Fin.val ((indexOf p).apply_symm_apply _)
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,e ▸ y.isLt⟩,Fin.ext e⟩

theorem ordered (p : Order α) (s : Finset α) :
    ∃ l : List α, l.Pairwise p.lt ∧ ∀ a, a ∈ l ↔ a ∈ s := by
  let r := fun a b => pos p a ≤ pos p b
  let : IsTrans α r := ⟨fun _ _ _ => le_trans⟩
  let : Std.Total r := ⟨fun a b => le_total (pos p a) (pos p b)⟩
  let : Std.Antisymm r := ⟨fun a b u v => (indexOf p).injective (Fin.ext (le_antisymm u v))⟩
  refine ⟨s.sort r,?_,fun _ => mem_sort _⟩
  have t := (pairwise_sort s r).and (sort_nodup _ _)
  exact t.imp fun {a b} g => (pos_lt p a b).mp (lt_of_le_of_ne g.1
    fun e => g.2 ((indexOf p).injective (Fin.ext e)))

def visit (p : Order α) (k : ℕ) := (ordered p (initialSet p k)).choose
theorem visit_sort (p : Order α) (k : ℕ) : (visit p k).Pairwise p.lt :=
  (ordered p (initialSet p k)).choose_spec.1
@[simp] theorem visit_mem (p : Order α) (k : ℕ) (x : α) : x ∈ visit p k ↔ pos p x < k := by
  rw [visit,(ordered p (initialSet p k)).choose_spec.2]; simp [initialSet]

omit [Fintype α] in
theorem nodup {p : Order α} {l : List α} (h : l.Pairwise p.lt) : l.Nodup :=
  h.imp fun {a b} (e : p.lt a b) (g : a = b) => p.irr b (g ▸ e)

theorem rank_one (p : Order α) (x : α) : rankCost oneW x p = pos p x := by
  let f (a b : α) := if b = x then ind (p.lt a b) else 0
  have e : rankCost oneW x p = charge oneW fun a b => f a b + f b a := by
    refine charge_eq _ fun a b h => ?_
    by_cases u : b = x
    · subst x; simp [f,h,Ne.symm h]
    by_cases v : a = x
    · subst x; simp [f,h,Ne.symm h,p.flip h]
    simp [f,u,v,Ne.symm u,Ne.symm v,ind]
  rw [e,charge_add]
  have t (a b) : (if a = b then 0 else oneW a * oneW b * f a b) = f a b := by
    by_cases h : a = b <;> simp [f,oneW,h,p.irr,ind]
  unfold charge
  rw [sum_comm (s := univ) (t := univ) (f := fun a b => if a = b then 0 else oneW a * oneW b * f b a)]
  have u (a b) : (if b = a then 0 else oneW b * oneW a * f a b) = f a b := by
    simpa only [eq_comm (a := b),oneW] using t a b
  simp only [t,u]
  have z : (∑ a, ∑ b, f a b) = pos p x := by
    simp [f,pos,pred,ind]
  rw [z]; ring


def rankSum (p : Order α) (l : List α) := (l.map fun a => (pos p a : ℝ)).sum

theorem one_access (p q : Order α) (x : α) (h : Forward x p q) :
    Run oneW p [x] q (pos p x) := by
  have z := Run.cons (w := oneW) (x := x) (u := pos p x) (p := p)
    (show Serve oneW x p q (pos p x) from ⟨p,q,0,0,.nil _,h,.nil _,by simp [rank_one]⟩)
    (Run.nil q)
  simpa using z

theorem block_sure (p : Order α) (l : List α) (h : l.Pairwise p.lt) :
    (block p l).Sure fun r => Run oneW p r.word r.last (rankSum p l) ∧
       ∀ a b, p.lt a b → b ∉ l → r.last.lt a b := by
  induction l generalizing p with
  | nil =>
    intro f g u
    rw [block]
    exact u ⟨[],p⟩ ⟨.nil _,fun _ _ e _ => e⟩
  | cons x l ih =>
    have a := (List.pairwise_cons.mp h).1
    have forward : Forward x p (front p x) := by
      intro i j t
      by_cases e : x = j
      · exact .inr e.symm
      exact .inl ((front_lt p x i j (fun g => p.irr j (g ▸ t))).mpr (.inr ⟨e,t⟩))
    have eq : rankSum (front p x) l = rankSum p l := by
      unfold rankSum
      congr 1
      apply List.map_congr_left
      intro j hj
      have same : pred (front p x) j = pred p j := by
        ext i
        by_cases e : i = j
        · simp [e,pred,Order.irr]
        have t := a j hj
        have ne : x ≠ j := fun g => p.irr j (g ▸ t)
        simp only [pred,mem_filter,mem_univ,true_and]
        rw [front_lt p x i j e]
        exact ⟨fun u => u.elim (fun g => g ▸ t) And.right,fun u => Or.inr ⟨ne,u⟩⟩
      rw [pos,same]; rfl
    have zero : pos (front p x) x = 0 := by
      simp only [pos,card_eq_zero]
      ext y
      by_cases e : y = x
      · simp [e,pred,Order.irr]
      simp [pred,front_lt p x y x e,Ne.symm e]
    have z := one_access (front p x) (front p x) x (fun _ _ t => .inl t)
    rw [zero,Nat.cast_zero] at z
    intro f g u
    rw [block_E,block_E]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine add_le_add (ih p (List.pairwise_cons.mp h).2 _ _ ?_)
      (ih (front p x) (sorted_tail h) _ _ ?_)
    · rintro r ⟨v,t⟩
      apply u
      exact ⟨(one_access p p x (fun _ _ e => .inl e)).app v,
        fun i j e n => t i j e (fun g => n (List.mem_cons_of_mem _ g))⟩
    · rintro r ⟨v,t⟩
      rw [eq] at v
      apply u
      constructor
      · simpa [prepend,rankSum] using (one_access p _ x forward).app (z.app (z.app v))
      · intro i j e n
        simp only [List.mem_cons,not_or] at n
        exact t i j ((forward i j e).resolve_right n.1) n.2

omit [Fintype α] in
theorem block_len (p : Order α) (l : List α) :
    (block p l).E (fun r => (r.word.length : ℝ)) = 2 * l.length := by
  induction l generalizing p with
  | nil => simp [block,Law.pure]
  | cons x l ih =>
    rw [block_E]
    simp only [prepend,List.length_append,Nat.cast_add,Law.add,Law.const,ih,List.length_cons,
      List.length_nil,Nat.cast_zero,Nat.cast_one]
    ring

def pairs (n : ℕ) : ℝ := (n : ℝ) * (n - 1 : ℝ) / 2

theorem pairs_count (s : Finset α) :
    (charge oneW fun a b => ind (a ∈ s ∧ b ∈ s)) = pairs s.card := by
  have t (a b : α) : (if a = b then 0 else oneW a * oneW b * ind (a ∈ s ∧ b ∈ s)) =
      ind (a ∈ s) * (ind (b ∈ s) - ind (a = b)) := by
    by_cases e : a = b
    · by_cases u : b ∈ s <;> simp [e,u,ind]
    by_cases u : a ∈ s <;> by_cases v : b ∈ s <;> simp [u,v,e,ind,oneW]
  have e : (∑ b, ind (b ∈ s)) = s.card := by
    have q (b) : ind (b ∈ s) = if b ∈ s then 1 else 0 := by by_cases u : b ∈ s <;> simp [u,ind]
    simp_rw [q,← sum_filter]
    simp
  have f (a : α) : (∑ b, ind (a = b)) = 1 := by simp [ind]
  simp only [charge,t,← mul_sum,sum_sub_distrib,e,f,← sum_mul,pairs]

theorem ranks_visit (p : Order α) {k : ℕ} (hk : k ≤ Fintype.card α) :
    rankSum p (visit p k) = pairs k ∧ (visit p k).length = k := by
  have nd := nodup (visit_sort p k)
  have e : (visit p k).toFinset = initialSet p k := by ext; simp [initialSet]
  have len : (visit p k).length = k := by rw [← List.toFinset_card_of_nodup nd,e,initial_card p hk]
  refine ⟨?_,len⟩
  unfold rankSum
  rw [← List.sum_toFinset _ nd,e]
  have f : (∑ a ∈ initialSet p k, (pos p a : ℝ)) = ∑ i ∈ range k, (i : ℝ) := by
    apply sum_bij (fun a _ => pos p a)
    · intro a h; exact mem_range.mpr (mem_filter.mp h).2
    · intro a _ b _ g; exact (indexOf p).injective (Fin.ext g)
    · intro i h
      have u := mem_range.mp h
      let a := (indexOf p).symm ⟨i,u.trans_le hk⟩
      have g : pos p a = i := congrArg Fin.val ((indexOf p).apply_symm_apply _)
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,g ▸ u⟩,g⟩
    · intros; rfl
  rw [f]
  clear f len hk e nd
  induction k with
  | zero => simp [pairs]
  | succ k ih => rw [sum_range_succ,ih]; unfold pairs; push_cast; ring

