module
public import Update.Offline

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}

def rows : Law Row where
  E f := total f / 1953000
  const c := by rw [total_eval]; ring
  add f g := by simp only [total_eval]; ring
  scale c f := by simp only [total_eval]; ring
  finite := by
    refine ⟨table.toFinset,fun f g h => ?_⟩
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have aux (l : List Row) (hl : ∀ r ∈ l, r ∈ table) :
        (l.map fun r => r.mass * f r).sum ≤ (l.map fun r => r.mass * g r).sum := by
      induction l with
      | nil => simp
      | cons r l ih =>
        simp only [List.map_cons,List.sum_cons]
        have e := hl r (by simp)
        exact add_le_add (mul_le_mul_of_nonneg_left (h r (by simpa)) (table_pos r e))
          (ih (fun a t => hl a (List.mem_cons_of_mem _ t)))
    exact aux table (fun _ h => h)

theorem rows_sure : rows.Sure (fun r => r ∈ table) := by
  intro f g h
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have a (l : List Row) (hl : ∀ r ∈ l, r ∈ table) :
      (l.map fun r => r.mass * f r).sum ≤ (l.map fun r => r.mass * g r).sum := by
    induction l with
    | nil => simp
    | cons r l ih =>
      simp only [List.map_cons,List.sum_cons]
      have e := hl r (by simp)
      exact add_le_add (mul_le_mul_of_nonneg_left (h r e) (table_pos r e))
        (ih (fun a t => hl a (List.mem_cons_of_mem _ t)))
  exact a table (fun _ h => h)

variable [Fintype α]
def simulate {g : α → Label} (p : Order α) (A : Policy α) (r : Reps g) : Policy Label :=
  fun s => project r (A (expand p g s))

theorem sim_toll {g : α → Label} (p : Order α) (A : Policy α) (r : Reps g)
    (s : List Label) (i j : Label) :
    toll i j (simulate p A r) s ≤ toll (rep r i) (rep r j) A (expand p g s) := by
  induction s generalizing A with
  | nil => simp [toll,expand]
  | cons x s ih =>
    have e : shift (simulate p A r) [x] = simulate p (shift A (sweep p g x)) r := by
      funext u; simp [shift,simulate,expand]
    rw [toll,e,show expand p g (x::s) = sweep p g x ++ expand p g s from rfl,toll_app]
    refine add_le_add ?_ (ih _)
    by_cases xi : x = i
    · subst x
      have t := toll_single (rep r i) (rep r j) (rep r i) A (sweep p g i) (by simp [group_rep])
      have eq : rep r i = rep r j ↔ i = j := by
        exact ⟨fun h => by simpa only [group_rep] using congrArg g h,congrArg _⟩
      simpa [fee,simulate,project,Order.pull,expand,eq] using t
    by_cases xj : x = j
    · subst x
      have t := toll_single (rep r i) (rep r j) (rep r j) A (sweep p g j) (by simp [group_rep])
      have ne : rep r j ≠ rep r i := fun h => xi (by simpa only [group_rep] using congrArg g h)
      simpa [fee,simulate,project,Order.pull,expand,ne,xi] using t
    simpa [fee,simulate,project,Order.pull,expand,xi,xj,ind] using
      toll_gap (rep r i) (rep r j) A (sweep p g x)

def xd (g : α → Label) (p q : Order α) :=
  cross g fun a b => gap (p.lt a b) (q.lt a b)
def yd (g : α → Label) (p q : Order α) (x : Label) :=
  inside g x fun a b => gap (p.lt a b) (q.lt a b)

def macroPrice (p : Order α) (g : α → Label) (A : Policy α) (r : Row) :=
  let s := expand p g r.word
  cross g fun a b => toll a b A s + gap ((A s).lt a b) (r.target.lt (g a) (g b))

theorem projected_lower {g : α → Label} {m : ℕ} (hm : 0 < m) (w : Width g m)
    (p : Order α) (align : Aligned g p) (A : Policy α) :
    (m : ℝ)^2 * (1411755240 / 1953000) - xd g (A []) p ≤ rows.E (macroPrice p g A) := by
  let _ := members hm w
  let D := uniform (Reps g)
  have e (r : Reps g) : project r p = start := by
    rw [← aligned_eq align]
    apply order_ext
    intro i j
    by_cases h : i = j
    · subst j; simp [Order.irr]
    change (liftOrder _ _ _).lt (rep r i) (rep r j) ↔ _
    rw [lift_diff _ _ _ (by simpa only [group_rep] using h),group_rep r i,group_rep r j]
  have h (r : Reps g) := value.2.2.2.2.2 (simulate p A r)
  have a := D.mono h
  change D.E _ ≤ D.E (fun r => rows.E (fun t => bill weight (simulate p A r) t.word +
      dist weight (simulate p A r t.word) t.target)) at a
  rw [D.sub,D.const,D.commute rows] at a
  have b := mul_le_mul_of_nonneg_left a (sq_nonneg (m : ℝ))
  rw [mul_sub] at b
  have z : xd g (A []) p = (m : ℝ)^2 * D.E (fun r => dist weight start (simulate p A r [])) := by
    unfold xd
    rw [sample_cross w]
    congr 1
    apply congrArg D.E
    funext r
    rw [← e r]
    refine charge_eq _ fun i j _ => ?_
    change gap _ _ = gap (p.lt (rep r i) (rep r j)) ((A []).lt (rep r i) (rep r j))
    simp [gap,iff_comm]
  rw [z]
  apply b.trans
  rw [← rows.scale]
  apply rows.mono
  intro t
  unfold macroPrice
  dsimp only
  rw [sample_cross w]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply D.mono
  intro r
  unfold bill dist
  rw [← charge_add]
  refine charge_mono weight_pos fun i j _ => ?_
  simp only [group_rep]
  exact add_le_add (sim_toll p A r t.word i j) le_rfl
