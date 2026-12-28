module
public import Update.Round

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}

variable [Fintype α]
structure Online (p : Order α) where
  order : Policy α
  spent : List α → ℝ
  initial : order [] = p
  zero : spent [] = 0
  legal : ∀ s x, Serve oneW x (order s) (order (s ++ [x])) (spent (s ++ [x]) - spent s)

def Online.F {p : Order α} (A : Online p) (s : List α) := A.spent s + s.length

theorem bill_snoc (A : Policy α) (s : List α) (x : α) :
    bill oneW A (s ++ [x]) = bill oneW A s + cost oneW x (A s) (A (s++[x])) := by
  rw [bill_app,bill_cons,bill_nil]; simp [shift]

theorem Online.normal {p : Order α} (A : Online p) (s : List α) :
    full A.order s ≤ A.F s := by
  apply add_le_add_left
  change bill oneW A.order s ≤ A.spent s
  induction s using List.reverseRecOn with
  | nil => simp [A.zero]
  | append_singleton s x ih =>
    rw [bill_snoc]
    have h := serve_lower (w := oneW) (fun _ => zero_le_one) (A.legal s x)
    linarith

def cheapest (p : Order α) (A : Policy α) (e : A [] = p) : Online p where
  order := A
  spent := bill oneW A
  initial := e
  zero := bill_nil _ _
  legal s x := by
    rw [bill_snoc,add_sub_cancel_left]
    exact (transition (w := oneW) (fun _ => zero_le_one) x _ _).1.1

def mtf (p : Order α) : Policy α := fun s => s.foldl front p

omit [Fintype α] in
theorem mtf_pair (p q r : Order α) (x a b : α) (ne : a ≠ b) :
    fee a b x (p.lt a b) ((front p x).lt a b) + gap ((front p x).lt a b) (r.lt a b) ≤
      2 * fee a b x (q.lt a b) (r.lt a b) + gap (p.lt a b) (q.lt a b) := by
  rw [front_lt p x a b ne]
  by_cases h : x = a
  · subst x
    by_cases i : p.lt a b <;> by_cases j : q.lt a b <;> by_cases k : r.lt a b <;>
      norm_num [fee,gap,ind,i,j,k,ne]
  by_cases g : x = b
  · subst x
    by_cases i : p.lt a b <;> by_cases j : q.lt a b <;> by_cases k : r.lt a b <;>
      norm_num [fee,gap,ind,i,j,k,h]
  by_cases i : p.lt a b <;> by_cases j : q.lt a b <;> by_cases k : r.lt a b <;>
    norm_num [fee,gap,ind,i,j,k,h,g]

theorem mtf_bound (p : Order α) {q r : Order α} {s : List α} {c : ℝ} (h : Run oneW q s r c) :
    bill oneW (mtf p) s ≤ 2*c + dist oneW p q := by
  induction h generalizing p with
  | nil =>
    simp only [bill_nil,mul_zero,zero_add]
    unfold dist charge
    apply div_nonneg _ (by norm_num)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      split
      · exact le_rfl
      exact mul_nonneg (by simp [oneW]) (gap_nonneg _ _)
  | @cons x s u v r c d a _ ih =>
    have z : cost oneW x p (front p x) + dist oneW (front p x) v ≤
        2 * cost oneW x u v + dist oneW p u := by
      unfold cost dist
      rw [← charge_add,← charge_scale,← charge_add]
      exact charge_mono (fun _ => zero_le_one) (mtf_pair p u v x)
    rw [bill_cons]
    change cost oneW x p (front p x) + bill oneW (mtf (front p x)) s ≤ _
    linarith only [z,ih (front p x),serve_lower (w := oneW) (fun _ => zero_le_one) a]

theorem mtf_full (p : Order α) (s : List α) : full (mtf p) s ≤ 2 * OPT p s := by
  have h : ∃ q u, Run oneW p s q u := ⟨_,_,run_bill (w := oneW) (fun _ => zero_le_one) (mtf p) s⟩
  obtain ⟨q,u,h⟩ := h
  rw [mul_comm,← div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  unfold OPT
  refine le_csInf ?_ ?_
  · exact ⟨_,q,u,h,rfl⟩
  rintro _ ⟨r,v,g,rfl⟩
  have t := mtf_bound p g
  rw [dist_self] at t
  unfold full
  linarith only [t,Nat.cast_nonneg (α := ℝ) s.length]

theorem min_run (p : Order α) (s : List α) :
    ∃ q u, Run oneW p s q u ∧ ∀ r v, Run oneW p s r v → u ≤ v := by
  induction s generalizing p with
  | nil =>
    refine ⟨p,0,.nil _,?_⟩
    intro r v g; cases g; exact le_rfl
  | cons x s ih =>
    let _ : Fintype (Order α) := Fintype.ofInjective
      (fun t : Order α => fun a b => decide (t.lt a b)) (by
        intro u v h
        apply order_ext
        intro a b
        have g := congrFun (congrFun h a) b
        simpa using g)
    choose q v h using ih
    obtain ⟨t,_,e⟩ := exists_min_image univ (fun t => cost oneW x p t + v t)
      ⟨p,mem_univ _⟩
    refine ⟨q t,_,.cons (transition (w := oneW) (fun _ => zero_le_one) x p t).1.1 (h t).1,?_⟩
    intro r c g
    cases g with
    | @cons _ _ _ a _ _ _ u l =>
      exact (e a (mem_univ _)).trans (add_le_add (serve_lower (fun _ => zero_le_one) u)
        ((h a).2 _ _ l))

theorem optimum (p : Order α) (s : List α) :
    IsLeast {c : ℝ | ∃ q u, Run oneW p s q u ∧ c = u + s.length} (OPT p s) := by
  obtain ⟨q,u,h,t⟩ := min_run p s
  have g : IsLeast {c : ℝ | ∃ q v, Run oneW p s q v ∧ c = v + s.length} (u + s.length) :=
    ⟨⟨q,u,h,rfl⟩,by rintro _ ⟨r,v,a,rfl⟩; exact add_le_add (t r v a) le_rfl⟩
  change IsLeast _ (sInf {c : ℝ | ∃ q v, Run oneW p s q v ∧ c = v + s.length})
  rw [g.csInf_eq]
  exact g
