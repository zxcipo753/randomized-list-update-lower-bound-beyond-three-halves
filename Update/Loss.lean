module
public import Update.Cuts

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}

def D (m : ℕ) (cs : List Chunk) : ℝ := ((cs.map (loss2 m)).sum : ℕ) / (2 : ℝ)

variable [Fintype α]
def correctionPair (g : α → Label) (p q : Order α) (a b : α) :=
  (if g a = g b then 1 - (touches (g a) : ℝ) / 1953000 else -1) * gap (q.lt a b) (p.lt a b)

theorem correction_charge (p q : Order α) (g : α → Label) :
    correction p g q = charge oneW (correctionPair g p q) := by
  unfold correction xd yd cross inside
  rw [← neg_one_mul,← charge_scale]
  simp_rw [← charge_scale]
  rw [← charge_sum oneW univ (fun x a b => (1 - (touches x : ℝ) / 1953000) *
    (if g a = x ∧ g b = x then gap (q.lt a b) (p.lt a b) else 0)),← charge_add]
  refine charge_eq _ fun a b _ => ?_
  rw [sum_eq_single (g a)]
  · by_cases e : g a = g b
    · simp [correctionPair,e]
    simp [correctionPair,e,Ne.symm e]
  · intro x _ h; simp [Ne.symm h]
  simp

def penalty (p : Order α) (m : ℕ) (c : Chunk) (a b : α) :=
  (touches (groupAt m c.1) : ℝ) / 1953000 * ind (a ∈ interval p c ∧ b ∈ interval p c)

theorem penalty_sum (p : Order α) {m u : ℕ} {cs : List Chunk}
    (h : linked m (Fintype.card α) u cs = true) :
    charge oneW (fun a b => (cs.map fun c => penalty p m c a b).sum) = D m cs / 1953000 := by
  induction cs generalizing u with
  | nil => simp [charge,D]
  | cons c cs ih =>
    obtain ⟨ab,bn,_⟩ := chunk_info h c (by simp)
    obtain ⟨a,b⟩ := c
    have t : linked m (Fintype.card α) b cs = true := (Bool.and_eq_true _ _ |>.mp h).2
    simp only [List.map_cons,List.sum_cons]
    rw [charge_add,ih t]
    unfold penalty
    rw [charge_scale,pairs_count,interval_size p (a,b) ab.le bn]
    change a < b at ab
    simp only [pairs,D,List.map_cons,List.sum_cons,loss2,Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ b-a by omega),Nat.cast_one]
    ring

theorem gap_le (i j : Prop) : gap i j ≤ 1 := by unfold gap ind; split <;> norm_num

theorem correction_bound (p q : Order α) {m : ℕ} {cs : List Chunk}
    (h : linked m (Fintype.card α) 0 cs = true) :
    signed (cuts cs).reverse p q ≤ correction p (grouping m p) q + D m cs / 1953000 := by
  rw [correction_charge,← penalty_sum p h,← charge_add]
  refine charge_mono (fun _ => zero_le_one) fun a b _ => ?_
  have nonneg (c : Chunk) (_ : c ∈ cs) : 0 ≤ penalty p m c a b := by
    unfold penalty ind; split <;> positivity
  let g := grouping m p
  have d := gap_nonneg (q.lt a b) (p.lt a b)
  have t := (touch_range (g a)).2
  by_cases e : together (cuts cs).reverse (pos p a) (pos p b)
  · obtain ⟨c,hc,al,au,bl,bu⟩ := common_chunk h (Nat.zero_le _) (pos_bound p a)
      (pos_bound p b) (Nat.zero_le _) e
    have f := (chunk_info h c hc).2.2
    have ga : g a = groupAt m c.1 := f _ al au
    have gb : g b = groupAt m c.1 := f _ bl bu
    have k : penalty p m c a b ≤ (cs.map fun v => penalty p m v a b).sum := by
      obtain ⟨l,r,eq⟩ := List.append_of_mem hc
      have z (s : List Chunk) (sub : s ⊆ cs) : 0 ≤ (s.map fun v => penalty p m v a b).sum :=
        List.sum_nonneg fun _ hv => by
          obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hv
          exact nonneg v (sub hv')
      have zl := z l (by rw [eq]; simp)
      have zr := z r (by rw [eq]; simp)
      rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      linarith
    have pk : penalty p m c a b = (touches (g a) : ℝ) / 1953000 := by
      simp [penalty,interval_mem,al,au,bl,bu,ind,ga]
    rw [pk] at k
    unfold correctionPair
    rw [ite_eq_left (ga.trans gb.symm),sign,ite_eq_left e]
    have v := mul_le_mul_of_nonneg_left (gap_le (q.lt a b) (p.lt a b)) (touch_range (g a)).1
    change 1 * _ ≤ (1 - (touches (g a) : ℝ) / 1953000) * _ + _
    linarith
  have u : 0 ≤ (cs.map fun v => penalty p m v a b).sum :=
    List.sum_nonneg fun _ hv => by
      obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hv
      exact nonneg v hv'
  rw [sign,ite_eq_right e,correctionPair]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ d) u
  split
  · change (-1 : ℝ) ≤ 1 - (touches (g a) : ℝ) / 1953000
    linarith
  exact le_rfl
