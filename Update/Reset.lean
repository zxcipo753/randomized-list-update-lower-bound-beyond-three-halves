module
public import Update.Rank
public import Update.Game

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}

def together (c : List ℕ) (i j : ℕ) := ∀ k ∈ c, (i < k ↔ j < k)
def sign (c : List ℕ) (i j : ℕ) : ℝ := if together c i j then 1 else -1

theorem sign_sym (c : List ℕ) (i j : ℕ) : sign c i j = sign c j i := by
  unfold sign
  rw [show together c i j = together c j i from propext
    ⟨fun h k u => (h k u).symm,fun h k u => (h k u).symm⟩]

theorem sign_cons (c : List ℕ) (i j k : ℕ) :
    sign (k::c) i j = if i < k ↔ j < k then sign c i j else -1 := by
  by_cases e : i < k ↔ j < k <;> simp [sign,together,e]
  congr 1

theorem toll_sym (a b : α) (h : a ≠ b) (A : Policy α) (s : List α) :
    toll a b A s = toll b a A s := by
  induction s generalizing A with
  | nil => rfl
  | cons x s ih => rw [toll,toll,ih,fee_sym _ _ _ _ _ h]
theorem gap_sym (a b : α) (h : a ≠ b) (p q : Order α) :
    gap (p.lt a b) (q.lt a b) = gap (p.lt b a) (q.lt b a) := by
  rw [p.flip h,q.flip h]
  simp [gap,not_iff_not]
theorem pairE_sym (a b : α) (h : a ≠ b) (p : Order α) (l : List α)
    (z : ℝ) (A : Policy α) : pairE a b p l z A = pairE b a p l z A := by
  simp only [pairE,toll_sym a b h,gap_sym a b h]

variable [Fintype α]

def signed (c : List ℕ) (p q : Order α) :=
  charge oneW fun a b => sign c (pos p a) (pos p b) * gap (q.lt a b) (p.lt a b)

def Frozen (p q : Order α) (k : ℕ) :=
  ∀ a b, p.lt a b → ¬pos p b < k → q.lt a b

theorem frozen_pos {p q : Order α} {k : ℕ} (f : Frozen p q k) {a : α}
    (h : ¬pos p a < k) : pos q a = pos p a := by
  unfold pos
  congr 1
  ext b
  simp only [pred,mem_filter,mem_univ,true_and]
  refine ⟨fun t => ?_,fun t => f b a t h⟩
  have ne : b ≠ a := fun e => q.irr a (e ▸ t)
  exact (p.tot ne).resolve_right fun u => q.asymm t (f a b u
    (fun e => h (lt_trans ((pos_lt _ _ _).mpr u) e)))

theorem frozen_cut {p q : Order α} {k : ℕ} (f : Frozen p q k) (a : α)
    {j : ℕ} (h : k ≤ j) : pos q a < j ↔ pos p a < j := by
  by_cases u : pos p a < k
  · by_cases v : j ≤ pos q a
    · let b := (indexOf p).symm ⟨pos q a,pos_bound q a⟩
      have e : pos p b = pos q a := congrArg Fin.val ((indexOf p).apply_symm_apply _)
      have g := frozen_pos f (a := b) (by omega)
      have t : a = b := (indexOf q).injective (Fin.ext (show pos q a = pos q b by omega))
      have w := congrArg (pos p) t
      omega
    omega
  rw [frozen_pos f u]

theorem pair_block (c : List ℕ) (k : ℕ) (h : ∀ j ∈ c, k ≤ j) (p : Order α) (A : Policy α)
    (a b : α) (ab : p.lt a b) :
    3/2 * ind (a ∈ initialSet p k ∧ b ∈ initialSet p k) +
    sign c (pos p a) (pos p b) * gap ((A []).lt a b) (p.lt a b) ≤
    pairE a b p (visit p k) (sign (k::c) (pos p a) (pos p b)) A := by
  have ne : a ≠ b := fun e => p.irr b (e ▸ ab)
  have z : sign c (pos p a) (pos p b) = 1 ∨ sign c (pos p a) (pos p b) = -1 := by
    unfold sign; split <;> simp
  have e := (pos_lt p a b).mpr ab
  simp only [initialSet,mem_filter,mem_univ,true_and,sign_cons]
  by_cases u : pos p b < k
  · have v := e.trans u
    have s : sign c (pos p a) (pos p b) = 1 := by
      have g : together c (pos p a) (pos p b) :=
        fun j t => iff_of_true (v.trans_le (h j t)) (u.trans_le (h j t))
      simp [sign,g]
    simpa [u,v,s,ind] using (pair a b p (visit p k) (visit_sort p k) ab A).1
      ((visit_mem _ _ _).mpr v) ((visit_mem _ _ _).mpr u)
  by_cases v : pos p a < k
  · have g := (pair a b p (visit p k) (visit_sort p k) ab A).2.1
      ((visit_mem _ _ _).mpr v) (by simpa using u)
    have d := gap_nonneg ((A []).lt a b) (p.lt a b)
    rcases z with z|z <;> simp [v,u,ind,z] <;> linarith
  · have g := pair_ind a b ne p (visit p k) (visit_sort _ _) (fun _ => ab) _ z
      (by simp [v]) (by simp [u]) A
    simpa [price,v,u,ind] using g

theorem charge_scale (w : α → ℝ) (t : ℝ) (f : α → α → ℝ) :
    charge w (fun a b => t * f a b) = t * charge w f := by
  have e (a b) : (if a = b then 0 else w a * w b * (t * f a b)) =
      t * (if a = b then 0 else w a * w b * f a b) := by split <;> ring
  simp only [charge,e,← mul_sum,mul_div_assoc]

theorem block_bound (c : List ℕ) (k : ℕ) (h : ∀ j ∈ c, k ≤ j) (hk : k ≤ Fintype.card α)
    (p : Order α) (A : Policy α) :
    3/2 * pairs k + signed c p (A []) ≤
    (block p (visit p k)).E fun r => bill oneW A r.word + signed (k::c) r.last (A r.word) := by
  let l := visit p k
  have g : (block p l).Sure (fun r => Frozen p r.last k) := by
    apply (block_sure p l (visit_sort p k)).imp
    intro r hr i j t u
    exact hr.2 i j t (by simpa [l] using u)
  have eq (r : Outcome α) (f : Frozen p r.last k) (a b : α) :
      sign (k::c) (pos r.last a) (pos r.last b) = sign (k::c) (pos p a) (pos p b) := by
    have v (j) (t : j ∈ k::c) : k ≤ j := by
      rcases List.mem_cons.mp t with rfl|u
      · exact le_rfl
      exact h j u
    have e : together (k::c) (pos r.last a) (pos r.last b) ↔ together (k::c) (pos p a) (pos p b) := by
      unfold together
      exact forall_congr' fun j => forall_congr' fun t => by
        rw [frozen_cut f a (v j t),frozen_cut f b (v j t)]
    simp only [sign,e]
  have z : charge oneW (fun a b => ind (a ∈ initialSet p k ∧ b ∈ initialSet p k)) = pairs k := by
    rw [pairs_count,initial_card p hk]
  rw [← z,← charge_scale,signed,← charge_add]
  apply le_trans (b := charge oneW (fun a b =>
    pairE a b p l (sign (k::c) (pos p a) (pos p b)) A))
  · apply charge_mono (fun _ => zero_le_one)
    intro a b ne
    rcases p.tot ne with ab|ba
    · exact pair_block c k h p A a b ab
    rw [pairE_sym _ _ ne,sign_sym c,sign_sym (k::c),gap_sym _ _ ne,and_comm]
    exact pair_block c k h p A b a ba
  unfold pairE
  rw [← Law.avgCharge (block p l) oneW
    (fun r a b => toll a b A r.word + sign (k::c) (pos p a) (pos p b) *
      gap ((A r.word).lt a b) (r.last.lt a b))]
  apply g
  intro r f
  simp only [charge_add,bill,signed,eq r f,le_refl]

def reset (p : Order α) : List ℕ → Law (Outcome α)
  | [] => Law.pure ⟨[],p⟩
  | k::ks => (block p (visit p k)).bind fun r =>
    (reset r.last ks).map (prepend r.word)

def Vreset (ks : List ℕ) := (ks.map pairs).sum
def Hreset (ks : List ℕ) := (ks.map fun (k : ℕ) => 2 * (k : ℝ)).sum

theorem reset_E (p : Order α) (k : ℕ) (ks : List ℕ) (f : Outcome α → ℝ) :
    (reset p (k::ks)).E f = (block p (visit p k)).E fun r =>
      (reset r.last ks).E fun s => f (prepend r.word s) := by rw [reset]; rfl

theorem reset_sure (p : Order α) (ks : List ℕ) (hk : ∀ i ∈ ks, i ≤ Fintype.card α) :
    (reset p ks).Sure (fun r => Run oneW p r.word r.last (Vreset ks)) ∧
    (reset p ks).E (fun r => (r.word.length : ℝ)) = Hreset ks := by
  induction ks generalizing p with
  | nil =>
    constructor
    · intro f g h
      rw [reset]; exact h ⟨[],p⟩ (.nil _)
    simp [reset,Law.pure,Hreset]
  | cons k ks ih =>
    have h := ranks_visit p (hk k (by simp))
    have e := fun q => ih q (fun i hi => hk i (List.mem_cons_of_mem _ hi))
    constructor
    · intro f g t
      rw [reset_E,reset_E]
      apply block_sure p _ (visit_sort p k)
      intro r u
      apply (e r.last).1
      intro s v
      apply t
      have hu := u.1
      rw [h.1] at hu
      exact hu.app v
    · rw [reset_E]
      simp only [prepend,List.length_append,Nat.cast_add,Law.add,Law.const,
        fun q => (e q).2,block_len,h.2,Hreset,List.map_cons,List.sum_cons]

theorem reset_bound (p : Order α) (A : Policy α) (ks c : List ℕ)
    (hk : ∀ i ∈ ks, i ≤ Fintype.card α) (hs : ks.Pairwise (· ≥ ·))
    (hp : ∀ i ∈ ks, ∀ j ∈ c, i ≤ j) :
    3/2 * Vreset ks + signed c p (A []) ≤
      (reset p ks).E fun r => bill oneW A r.word + signed (ks.reverse ++ c) r.last (A r.word) := by
  induction ks generalizing p c A with
  | nil => simp [Vreset,reset,Law.pure]
  | cons k ks ih =>
    have h := block_bound c k (hp _ (by simp)) (hk _ (by simp)) p A
    have g (r : Outcome α) := ih r.last (shift A r.word) (k::c)
      (fun i hi => hk i (List.mem_cons_of_mem _ hi)) (List.pairwise_cons.mp hs).2
      (by
        intro i hi j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact (List.pairwise_cons.mp hs).1 i hi
        exact hp i (List.mem_cons_of_mem _ hi) j hj)
    rw [reset_E]
    have t := (block p (visit p k)).mono (fun r => add_le_add (le_refl (bill oneW A r.word)) (g r))
    simp only [Law.add,Law.const,shift,List.append_nil] at h t
    simp only [prepend,List.reverse_cons,List.append_assoc,List.singleton_append,bill_app,Law.add,
      Law.const,Vreset,List.map_cons,List.sum_cons] at t ⊢
    linarith

theorem reset_lemma (p : Order α) (A : Policy α) (ks : List ℕ)
    (hk : ∀ i ∈ ks, i ≤ Fintype.card α) (hs : ks.Pairwise (· ≥ ·)) :
    3/2 * Vreset ks + dist oneW (A []) p ≤
      (reset p ks).E fun r => bill oneW A r.word + signed ks.reverse r.last (A r.word) := by
  simpa [signed,sign,together,dist] using reset_bound p A ks [] hk hs (by simp)
