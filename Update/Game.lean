module
public import Update.Bellman
public import Update.Policy

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update

open Bits
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
structure Row where
  word : List Label
  target : State
  mass : ℝ
  optimum : ℝ

def row0 : Row := ⟨[3], t41235, 799400, 155⟩
def row1 : Row := ⟨[3,2], t12345, 56770, 339⟩
def row2 : Row := ⟨[3,2], t34125, 56770, 339⟩
def row3 : Row := ⟨[3,1,4], t51234, 227010, 605⟩
def row4 : Row := ⟨[3,1,4,2], t13524, 293020, 789⟩
def row5 : Row := ⟨[3,1,4,2], t21345, 54096, 789⟩
def row6 : Row := ⟨[3,1,4,2], t23451, 149086, 789⟩
def row7 : Row := ⟨[3,1,4,2,3], t23451, 69874, 899⟩
def row8 : Row := ⟨[3,1,4,2,3], t24135, 44919, 899⟩
def row9 : Row := ⟨[3,1,4,2,3], t41352, 24955, 899⟩
def row10 : Row := ⟨[3,1,4,3], t24513, 145475, 675⟩
def row11 : Row := ⟨[3,1,4,3], t45123, 31625, 675⟩
def table : List Row := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]

def total (f : Row → ℝ) : ℝ := (table.map fun r => r.mass * f r).sum
def game (A : Policy Label) : ℝ :=
  total fun r => bill weight A r.word + dist weight (A r.word) r.target

theorem table_pos : ∀ r ∈ table, 0 ≤ r.mass := by
  norm_num [table,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
theorem total_eval (f : Row → ℝ) : total f =
    799400 * f row0 + 56770 * f row1 + 56770 * f row2 + 227010 * f row3 + 293020 * f row4 + 54096 * f row5 + 149086 * f row6 + 69874 * f row7 + 44919 * f row8 + 24955 * f row9 + 145475 * f row10 + 31625 * f row11 := by
  simp [total,table,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,add_assoc]

theorem initial : (on4 (bits start) : ℝ) = 1411755240 := by
  rw [show bits start = b12345 from code12345, show on4 b12345 = 1411755240 by decide +kernel]
  norm_num

theorem online_lower (A : Policy Label) :
    1411755240 ≤ game A + 1953000 * dist weight start (A []) := by
  have d := (paid_ineq (paid_exact weight start (A []))).1
  rw [initial] at d
  unfold game
  rw [total_eval]
  simp only [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,bill_cons,bill_nil,shift,List.cons_append,List.nil_append]
  linarith only [d,
    (step4 (A []) (A [3])).1,
    (step43 (A [3]) (A [3,2])).1,
    (step42 (A [3]) (A [3,1])).1,
    (step425 (A [3,1]) (A [3,1,4])).1,
    (step4253 (A [3,1,4]) (A [3,1,4,2])).1,
    (step4254 (A [3,1,4]) (A [3,1,4,3])).1,
    (step42534 (A [3,1,4,2]) (A [3,1,4,2,3])).1]

theorem fee_sym {α : Type} (p q : Order α) (x i j : α) (h : i ≠ j) :
    fee i j x (p.lt i j) (q.lt i j) = fee j i x (p.lt j i) (q.lt j i) := by
  rw [p.flip h,q.flip h]
  simp [fee,gap,not_iff_not,or_comm]

theorem cost_five (x : Label) (p q : State) : cost weight x p q =
    126 * fee 1 0 x (p.lt 1 0) (q.lt 1 0) + 72 * fee 2 0 x (p.lt 2 0) (q.lt 2 0) + 45 * fee 3 0 x (p.lt 3 0) (q.lt 3 0) + 81 * fee 4 0 x (p.lt 4 0) (q.lt 4 0) + 112 * fee 2 1 x (p.lt 2 1) (q.lt 2 1) + 70 * fee 3 1 x (p.lt 3 1) (q.lt 3 1) + 126 * fee 4 1 x (p.lt 4 1) (q.lt 4 1) + 40 * fee 3 2 x (p.lt 3 2) (q.lt 3 2) + 72 * fee 4 2 x (p.lt 4 2) (q.lt 4 2) + 45 * fee 4 3 x (p.lt 4 3) (q.lt 4 3) :=
  five _ (fee_sym p q x)

theorem c2_12345_12345 : cost weight 1 t12345 t12345 = 126 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,t12345,start]

theorem c2_12345_21345 : cost weight 1 t12345 t21345 = 126 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,t12345,start,Order.pull,t21345,index21345]

theorem c2_23415_23415 : cost weight 1 t23415 t23415 = 0 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t23415,index23415]

theorem c2_24135_24135 : cost weight 1 t24135 t24135 = 0 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t24135,index24135]

theorem c2_41235_41235 : cost weight 1 t41235 t41235 = 196 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t41235,index41235]

theorem c3_12345_12345 : cost weight 2 t12345 t12345 = 184 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,t12345,start]

theorem c3_13524_13524 : cost weight 2 t13524 t13524 = 72 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t13524,index13524]

theorem c3_21345_21345 : cost weight 2 t21345 t21345 = 184 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t21345,index21345]

theorem c3_23451_23451 : cost weight 2 t23451 t23451 = 112 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t23451,index23451]

theorem c3_24135_24135 : cost weight 2 t24135 t24135 = 224 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t24135,index24135]

theorem c3_34125_34125 : cost weight 2 t34125 t34125 = 0 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t34125,index34125]

theorem c3_41352_41352 : cost weight 2 t41352 t41352 = 112 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t41352,index41352]

theorem c4_12345_12345 : cost weight 3 t12345 t12345 = 155 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,t12345,start]

theorem c4_12345_12435 : cost weight 3 t12345 t12435 = 155 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,t12345,start,Order.pull,t12435,index12435]

theorem c4_12345_23415 : cost weight 3 t12345 t23415 = 353 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,t12345,start,Order.pull,t23415,index23415]

theorem c4_12345_24135 : cost weight 3 t12345 t24135 = 281 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,t12345,start,Order.pull,t24135,index24135]

theorem c4_12345_34125 : cost weight 3 t12345 t34125 = 339 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,t12345,start,Order.pull,t34125,index34125]

theorem c4_12345_41235 : cost weight 3 t12345 t41235 = 155 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,t12345,start,Order.pull,t41235,index41235]

theorem c4_23451_23451 : cost weight 3 t23451 t23451 = 110 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t23451,index23451]

theorem c4_24135_24135 : cost weight 3 t24135 t24135 = 70 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t24135,index24135]

theorem c4_24513_24513 : cost weight 3 t24513 t24513 = 70 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t24513,index24513]

theorem c4_41352_41352 : cost weight 3 t41352 t41352 = 0 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t41352,index41352]

theorem c4_45123_45123 : cost weight 3 t45123 t45123 = 0 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t45123,index45123]

theorem c5_12345_12345 : cost weight 4 t12345 t12345 = 324 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,t12345,start]

theorem c5_12345_13524 : cost weight 4 t12345 t13524 = 436 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,t12345,start,Order.pull,t13524,index13524]

theorem c5_12345_51234 : cost weight 4 t12345 t51234 = 324 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,t12345,start,Order.pull,t51234,index51234]

theorem c5_21345_21345 : cost weight 4 t21345 t21345 = 324 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t21345,index21345]

theorem c5_23415_23451 : cost weight 4 t23415 t23451 = 324 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t23415,index23415,t23451,index23451]

theorem c5_24135_24135 : cost weight 4 t24135 t24135 = 324 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t24135,index24135]

theorem c5_24135_24513 : cost weight 4 t24135 t24513 = 324 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t24135,index24135,t24513,index24513]

theorem c5_41235_41352 : cost weight 4 t41235 t41352 = 436 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t41235,index41235,t41352,index41352]

theorem c5_41235_45123 : cost weight 4 t41235 t45123 = 324 := by
  rw [cost_five]
  norm_num [fee,gap,ind,Order.std,Label,Order.pull,t41235,index41235,t45123,index45123]

theorem t12345_eq : t12345 = start := rfl
def witness : Policy Label := fun l => if l = [3,1,4,3] then t12435 else start
theorem online_exact : game witness = 1411755240 := by
  unfold game
  rw [total_eval]
  simp only [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,bill_cons,bill_nil,shift,List.cons_append,List.nil_append]
  norm_num [witness,Label]
  simp only [← realDist, ← t12345_eq,c4_12345_12345,c3_12345_12345,c2_12345_12345,
    c5_12345_12345,c4_12345_12435]
  norm_num [distance,bits,Order.std,Order.pull,t12345,start,Label,t12435,index12435,t13524,index13524,t21345,index21345,t23451,index23451,t24135,index24135,t24513,index24513,t34125,index34125,t41235,index41235,t41352,index41352,t45123,index45123,t51234,index51234]

inductive Plan : State → List Label → State → ℝ → Prop
  | nil (p) : Plan p [] p 0
  | cons {x s p q r c} : Plan q s r c → Plan p (x::s) r (cost weight x p q + c)

theorem Plan.run {p q : State} {s : List Label} {c : ℝ} (h : Plan p s q c) :
    Run weight p s q c := by
  induction h with
  | nil => exact .nil _
  | cons _ ih => exact .cons (transition weight_pos _ _ _).1.1 ih

theorem offline_witness (r : Row) (h : r ∈ table) : Plan start r.word r.target r.optimum := by
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Plan t12345 [3] t41235 155
    have e : (cost weight 3 t12345 t41235 + 0 : ℝ) = 155 := by
      norm_num [c4_12345_41235]
    rw [← e]
    exact Plan.cons (q := t41235) (Plan.nil _)
  · change Plan t12345 [3,2] t12345 339
    have e : (cost weight 3 t12345 t12345 + cost weight 2 t12345 t12345 + 0 : ℝ) = 339 := by
      norm_num [c3_12345_12345,c4_12345_12345]
    rw [← e]
    simp only [add_assoc]
    exact Plan.cons (q := t12345) (Plan.cons (q := t12345) (Plan.nil _))
  · change Plan t12345 [3,2] t34125 339
    have e : (cost weight 3 t12345 t34125 + cost weight 2 t34125 t34125 + 0 : ℝ) = 339 := by
      norm_num [c3_34125_34125,c4_12345_34125]
    rw [← e]
    simp only [add_assoc]
    exact Plan.cons (q := t34125) (Plan.cons (q := t34125) (Plan.nil _))
  · change Plan t12345 [3,1,4] t51234 605
    have e : (cost weight 3 t12345 t12345 + cost weight 1 t12345 t12345 + cost weight 4 t12345 t51234 + 0 : ℝ) = 605 := by
      norm_num [c2_12345_12345,c4_12345_12345,c5_12345_51234]
    rw [← e]
    simp only [add_assoc]
    exact Plan.cons (q := t12345) (Plan.cons (q := t12345) (Plan.cons (q := t51234) (Plan.nil _)))
  · change Plan t12345 [3,1,4,2] t13524 789
    have e : (cost weight 3 t12345 t12345 + cost weight 1 t12345 t12345 + cost weight 4 t12345 t13524 + cost weight 2 t13524 t13524 + 0 : ℝ) = 789 := by
      norm_num [c2_12345_12345,c3_13524_13524,c4_12345_12345,c5_12345_13524]
    rw [← e]
    simp only [add_assoc]
    exact Plan.cons (q := t12345) (Plan.cons (q := t12345) (Plan.cons (q := t13524) (Plan.cons (q := t13524) (Plan.nil _))))
  · change Plan t12345 [3,1,4,2] t21345 789
    have e : (cost weight 3 t12345 t12345 + cost weight 1 t12345 t21345 + cost weight 4 t21345 t21345 + cost weight 2 t21345 t21345 + 0 : ℝ) = 789 := by
      norm_num [c2_12345_21345,c3_21345_21345,c4_12345_12345,c5_21345_21345]
    rw [← e]
    simp only [add_assoc]
    exact Plan.cons (q := t12345) (Plan.cons (q := t21345) (Plan.cons (q := t21345) (Plan.cons (q := t21345) (Plan.nil _))))
  · change Plan t12345 [3,1,4,2] t23451 789
    have e : (cost weight 3 t12345 t23415 + cost weight 1 t23415 t23415 + cost weight 4 t23415 t23451 + cost weight 2 t23451 t23451 + 0 : ℝ) = 789 := by
      norm_num [c2_23415_23415,c3_23451_23451,c4_12345_23415,c5_23415_23451]
    rw [← e]
    simp only [add_assoc]
    exact Plan.cons (q := t23415) (Plan.cons (q := t23415) (Plan.cons (q := t23451) (Plan.cons (q := t23451) (Plan.nil _))))
  · change Plan t12345 [3,1,4,2,3] t23451 899
    have e : (cost weight 3 t12345 t23415 + cost weight 1 t23415 t23415 + cost weight 4 t23415 t23451 + cost weight 2 t23451 t23451 + cost weight 3 t23451 t23451 + 0 : ℝ) = 899 := by
      norm_num [c2_23415_23415,c3_23451_23451,c4_12345_23415,c4_23451_23451,c5_23415_23451]
    rw [← e]
    simp only [add_assoc]
    exact Plan.cons (q := t23415) (Plan.cons (q := t23415) (Plan.cons (q := t23451) (Plan.cons (q := t23451) (Plan.cons (q := t23451) (Plan.nil _)))))
  · change Plan t12345 [3,1,4,2,3] t24135 899
    have e : (cost weight 3 t12345 t24135 + cost weight 1 t24135 t24135 + cost weight 4 t24135 t24135 + cost weight 2 t24135 t24135 + cost weight 3 t24135 t24135 + 0 : ℝ) = 899 := by
      norm_num [c2_24135_24135,c3_24135_24135,c4_12345_24135,c4_24135_24135,c5_24135_24135]
    rw [← e]
    simp only [add_assoc]
    exact Plan.cons (q := t24135) (Plan.cons (q := t24135) (Plan.cons (q := t24135) (Plan.cons (q := t24135) (Plan.cons (q := t24135) (Plan.nil _)))))
  · change Plan t12345 [3,1,4,2,3] t41352 899
    have e : (cost weight 3 t12345 t41235 + cost weight 1 t41235 t41235 + cost weight 4 t41235 t41352 + cost weight 2 t41352 t41352 + cost weight 3 t41352 t41352 + 0 : ℝ) = 899 := by
      norm_num [c2_41235_41235,c3_41352_41352,c4_12345_41235,c4_41352_41352,c5_41235_41352]
    rw [← e]
    simp only [add_assoc]
    exact Plan.cons (q := t41235) (Plan.cons (q := t41235) (Plan.cons (q := t41352) (Plan.cons (q := t41352) (Plan.cons (q := t41352) (Plan.nil _)))))
  · change Plan t12345 [3,1,4,3] t24513 675
    have e : (cost weight 3 t12345 t24135 + cost weight 1 t24135 t24135 + cost weight 4 t24135 t24513 + cost weight 3 t24513 t24513 + 0 : ℝ) = 675 := by
      norm_num [c2_24135_24135,c4_12345_24135,c4_24513_24513,c5_24135_24513]
    rw [← e]
    simp only [add_assoc]
    exact Plan.cons (q := t24135) (Plan.cons (q := t24135) (Plan.cons (q := t24513) (Plan.cons (q := t24513) (Plan.nil _))))
  · change Plan t12345 [3,1,4,3] t45123 675
    have e : (cost weight 3 t12345 t41235 + cost weight 1 t41235 t41235 + cost weight 4 t41235 t45123 + cost weight 3 t45123 t45123 + 0 : ℝ) = 675 := by
      norm_num [c2_41235_41235,c4_12345_41235,c4_45123_45123,c5_41235_45123]
    rw [← e]
    simp only [add_assoc]
    exact Plan.cons (q := t41235) (Plan.cons (q := t41235) (Plan.cons (q := t45123) (Plan.cons (q := t45123) (Plan.nil _))))

theorem offline_lower (A : Policy Label) (h : A [] = start) (r : Row) (hr : r ∈ table) :
    r.optimum ≤ bill weight A r.word + dist weight (A r.word) r.target := by
  have d : dist weight start (A []) = 0 := by rw [h,dist_self]
  have e4 := (step4 (A []) (A [3])).2
  have e43 := (step43 (A [3]) (A [3,2])).2
  have e42 := (step42 (A [3]) (A [3,1])).2
  have e425 := (step425 (A [3,1]) (A [3,1,4])).2
  have e4253 := (step4253 (A [3,1,4]) (A [3,1,4,2])).2
  have e4254 := (step4254 (A [3,1,4]) (A [3,1,4,3])).2
  have e42534 := (step42534 (A [3,1,4,2]) (A [3,1,4,2,3])).2
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have z := (paid_ineq (paid_exact weight (A [3]) t41235)).2.1
    have n : (off4 (bits t41235) : ℝ) = 155 := by
      rw [code41235,show off4 b41235 = 155 by decide +kernel]
      norm_num
    simp only [row0,bill_cons,bill_nil]
    linarith only [d,z,n,e4]
  · have z := (paid_ineq (paid_exact weight (A [3,2]) t12345)).2.2.2.1
    have n : (off43 (bits t12345) : ℝ) = 339 := by
      rw [code12345,show off43 b12345 = 339 by decide +kernel]
      norm_num
    simp only [row1,bill_cons,bill_nil,shift,List.cons_append,List.nil_append]
    linarith only [d,z,n,e4,e43]
  · have z := (paid_ineq (paid_exact weight (A [3,2]) t34125)).2.2.2.1
    have n : (off43 (bits t34125) : ℝ) = 339 := by
      rw [code34125,show off43 b34125 = 339 by decide +kernel]
      norm_num
    simp only [row2,bill_cons,bill_nil,shift,List.cons_append,List.nil_append]
    linarith only [d,z,n,e4,e43]
  · have z := (paid_ineq (paid_exact weight (A [3,1,4]) t51234)).2.2.2.2.2.2.2.1
    have n : (off425 (bits t51234) : ℝ) = 605 := by
      rw [code51234,show off425 b51234 = 605 by decide +kernel]
      norm_num
    simp only [row3,bill_cons,bill_nil,shift,List.cons_append,List.nil_append]
    linarith only [d,z,n,e4,e42,e425]
  · have z := (paid_ineq (paid_exact weight (A [3,1,4,2]) t13524)).2.2.2.2.2.2.2.2.2.1
    have n : (off4253 (bits t13524) : ℝ) = 789 := by
      rw [code13524,show off4253 b13524 = 789 by decide +kernel]
      norm_num
    simp only [row4,bill_cons,bill_nil,shift,List.cons_append,List.nil_append]
    linarith only [d,z,n,e4,e42,e425,e4253]
  · have z := (paid_ineq (paid_exact weight (A [3,1,4,2]) t21345)).2.2.2.2.2.2.2.2.2.1
    have n : (off4253 (bits t21345) : ℝ) = 789 := by
      rw [code21345,show off4253 b21345 = 789 by decide +kernel]
      norm_num
    simp only [row5,bill_cons,bill_nil,shift,List.cons_append,List.nil_append]
    linarith only [d,z,n,e4,e42,e425,e4253]
  · have z := (paid_ineq (paid_exact weight (A [3,1,4,2]) t23451)).2.2.2.2.2.2.2.2.2.1
    have n : (off4253 (bits t23451) : ℝ) = 789 := by
      rw [code23451,show off4253 b23451 = 789 by decide +kernel]
      norm_num
    simp only [row6,bill_cons,bill_nil,shift,List.cons_append,List.nil_append]
    linarith only [d,z,n,e4,e42,e425,e4253]
  · have z := (paid_ineq (paid_exact weight (A [3,1,4,2,3]) t23451)).2.2.2.2.2.2.2.2.2.2.2.2.2
    have n : (off42534 (bits t23451) : ℝ) = 899 := by
      rw [code23451,show off42534 b23451 = 899 by decide +kernel]
      norm_num
    simp only [row7,bill_cons,bill_nil,shift,List.cons_append,List.nil_append]
    linarith only [d,z,n,e4,e42,e425,e4253,e42534]
  · have z := (paid_ineq (paid_exact weight (A [3,1,4,2,3]) t24135)).2.2.2.2.2.2.2.2.2.2.2.2.2
    have n : (off42534 (bits t24135) : ℝ) = 899 := by
      rw [code24135,show off42534 b24135 = 899 by decide +kernel]
      norm_num
    simp only [row8,bill_cons,bill_nil,shift,List.cons_append,List.nil_append]
    linarith only [d,z,n,e4,e42,e425,e4253,e42534]
  · have z := (paid_ineq (paid_exact weight (A [3,1,4,2,3]) t41352)).2.2.2.2.2.2.2.2.2.2.2.2.2
    have n : (off42534 (bits t41352) : ℝ) = 899 := by
      rw [code41352,show off42534 b41352 = 899 by decide +kernel]
      norm_num
    simp only [row9,bill_cons,bill_nil,shift,List.cons_append,List.nil_append]
    linarith only [d,z,n,e4,e42,e425,e4253,e42534]
  · have z := (paid_ineq (paid_exact weight (A [3,1,4,3]) t24513)).2.2.2.2.2.2.2.2.2.2.2.1
    have n : (off4254 (bits t24513) : ℝ) = 675 := by
      rw [code24513,show off4254 b24513 = 675 by decide +kernel]
      norm_num
    simp only [row10,bill_cons,bill_nil,shift,List.cons_append,List.nil_append]
    linarith only [d,z,n,e4,e42,e425,e4254]
  · have z := (paid_ineq (paid_exact weight (A [3,1,4,3]) t45123)).2.2.2.2.2.2.2.2.2.2.2.1
    have n : (off4254 (bits t45123) : ℝ) = 675 := by
      rw [code45123,show off4254 b45123 = 675 by decide +kernel]
      norm_num
    simp only [row11,bill_cons,bill_nil,shift,List.cons_append,List.nil_append]
    linarith only [d,z,n,e4,e42,e425,e4254]

theorem value :
    IsLeast {c | ∃ A : Policy Label, A [] = start ∧ c = game A} 1411755240 ∧
    (∀ r ∈ table, Plan start r.word r.target r.optimum ∧
      ∀ A : Policy Label, A [] = start → r.optimum ≤
        bill weight A r.word + dist weight (A r.word) r.target) ∧
    total Row.optimum = 936417440 ∧ total (fun _ => 1) = 1953000 ∧
    2 * (1411755240 : ℝ) - 3 * 936417440 = 14258160 ∧
    ∀ A : Policy Label, 1411755240 / 1953000 - dist weight start (A []) ≤ game A / 1953000 := by
  refine ⟨⟨⟨witness,by simp [witness],online_exact.symm⟩,?_⟩,
    fun r h => ⟨offline_witness r h,fun A g => offline_lower A g r h⟩,?_,?_,?_,?_⟩
  · rintro _ ⟨A,h,rfl⟩
    simpa [h] using online_lower A
  · norm_num [total_eval,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  · norm_num [total_eval]
  · norm_num
  · intro A
    linarith only [online_lower A]
