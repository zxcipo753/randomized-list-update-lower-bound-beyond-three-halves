module
public import Update.Base

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update

variable {α : Type}

abbrev Policy (α : Type) := List α → Order α
def shift (A : Policy α) (s : List α) : Policy α := fun t => A (s ++ t)

@[simp] theorem shift_nil (A : Policy α) : shift A [] = A := rfl
@[simp] theorem shift_app (A : Policy α) (s t : List α) :
    shift (shift A s) t = shift A (s ++ t) := by funext u; simp [shift]

def toll (a b : α) (A : Policy α) : List α → ℝ
  | [] => 0
  | x :: s => fee a b x ((A []).lt a b) ((A [x]).lt a b) + toll a b (shift A [x]) s

theorem toll_app (a b : α) (A : Policy α) (s t : List α) :
    toll a b A (s ++ t) = toll a b A s + toll a b (shift A s) t := by
  induction s generalizing A with
  | nil => simp [toll]
  | cons x s ih => simp only [List.cons_append,toll,ih,shift_app,List.nil_append,add_assoc]

theorem toll_gap (a b : α) (A : Policy α) (s : List α) :
    gap ((A []).lt a b) ((A s).lt a b) ≤ toll a b A s := by
  induction s generalizing A with
  | nil => simp [toll,gap,ind]
  | cons x s ih =>
    apply (gap_tri _ ((A [x]).lt a b) _).trans
    exact add_le_add (le_add_of_nonneg_right (by unfold ind; split <;> norm_num))
      (ih (shift A [x]))

theorem toll_single (a b x : α) (A : Policy α) (s : List α) (h : x ∈ s) :
    fee a b x ((A []).lt a b) ((A s).lt a b) ≤ toll a b A s := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem h
  rw [toll_app,toll]
  apply (fee_pre _ _ _ _ ((A u).lt a b) _).trans
  refine add_le_add (toll_gap _ _ _ _) ?_
  apply (fee_post _ _ _ _ ((shift A u [x]).lt a b) _).trans
  have e : shift A u [] = A u := by simp [shift]
  rw [e]
  apply add_le_add_right
  simpa [shift] using toll_gap a b (shift (shift A u) [x]) v

variable [Fintype α]
def bill (w : α → ℝ) (A : Policy α) (s : List α) :=
  charge w fun a b => toll a b A s

@[simp] theorem bill_nil (w : α → ℝ) (A : Policy α) : bill w A [] = 0 := by
  simp [bill,toll,charge]
theorem bill_cons (w : α → ℝ) (A : Policy α) (x : α) (s : List α) :
    bill w A (x :: s) = cost w x (A []) (A [x]) + bill w (shift A [x]) s := by
  simp only [bill,toll,charge_add,cost]
theorem bill_app (w : α → ℝ) (A : Policy α) (s t : List α) :
    bill w A (s ++ t) = bill w A s + bill w (shift A s) t := by
  simp only [bill,toll_app,charge_add]

def full (A : Policy α) (s : List α) := bill (fun _ => 1) A s + s.length

inductive Run (w : α → ℝ) : Order α → List α → Order α → ℝ → Prop
  | nil (p) : Run w p [] p 0
  | cons {x s p q r u v} : Serve w x p q u → Run w q s r v → Run w p (x::s) r (u+v)

theorem Run.app {w : α → ℝ} {p q r : Order α} {s t : List α} {u v : ℝ}
    (a : Run w p s q u) (b : Run w q t r v) : Run w p (s++t) r (u+v) := by
  induction a with
  | nil => simpa
  | cons h _ ih => rw [List.cons_append,add_assoc]; exact .cons h (ih b)

theorem run_bill {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Policy α) (s : List α) :
    Run w (A []) s (A s) (bill w A s) := by
  induction s generalizing A with
  | nil => rw [bill_nil]; exact .nil _
  | cons x s ih => rw [bill_cons]; exact .cons (transition hw _ _ _).1.1 (ih (shift A [x]))

def OPT (p : Order α) (s : List α) := sInf {c : ℝ | ∃ q u, Run (fun _ => 1) p s q u ∧ c = u + s.length}

theorem gap_nonneg (i j : Prop) : 0 ≤ gap i j := by unfold gap ind; split <;> norm_num
theorem cost_nonneg {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (x : α) (p q : Order α) :
    0 ≤ cost w x p q := by
  have g := charge_mono hw (f := fun _ _ => 0) (g := fun a b => fee a b x (p.lt a b) (q.lt a b))
    fun a b _ => add_nonneg (gap_nonneg _ _) (by unfold ind; split <;> norm_num)
  simpa [cost,charge] using g

theorem opt_le {p q : Order α} {s : List α} {u : ℝ} (h : Run (fun _ => 1) p s q u) :
    OPT p s ≤ u + s.length := by
  refine csInf_le ⟨0,?_⟩ ⟨q,u,h,rfl⟩
  rintro _ ⟨r,v,a,rfl⟩
  apply add_nonneg _ (by positivity)
  clear h
  induction a with
  | nil => exact le_rfl
  | cons b _ ih => exact add_nonneg ((cost_nonneg (fun _ => zero_le_one) _ _ _).trans
      (serve_lower (fun _ => zero_le_one) b)) ih
