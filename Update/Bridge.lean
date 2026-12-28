module
public import Update.Table
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update

open Bits
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
theorem five (f : Label → Label → ℝ) (sym : ∀ i j, i ≠ j → f i j = f j i) :
    charge weight f = 126 * f 1 0 + 72 * f 2 0 + 45 * f 3 0 + 81 * f 4 0 + 112 * f 2 1 + 70 * f 3 1 + 126 * f 4 1 + 40 * f 3 2 + 72 * f 4 2 + 45 * f 4 3 := by
  dsimp [charge]
  simp [Fin.sum_univ_succ,weight,Label]
  rw [sym 0 1 (by decide)]
  rw [sym 0 2 (by decide)]
  rw [sym 0 3 (by decide)]
  rw [sym 0 4 (by decide)]
  rw [sym 1 2 (by decide)]
  rw [sym 1 3 (by decide)]
  rw [sym 1 4 (by decide)]
  rw [sym 2 3 (by decide)]
  rw [sym 2 4 (by decide)]
  rw [sym 3 4 (by decide)]
  ring

theorem realGap (a b : Prop) (d : ℕ) :
    ((if decide a == decide b then 0 else d : ℕ) : ℝ) = d * gap a b := by
  by_cases x : a <;> by_cases y : b <;> simp [gap,ind,x,y]

theorem realDist (p q : State) :
    (distance (bits p) (bits q) : ℝ) = dist weight p q := by
  unfold dist
  rw [five]
  · norm_num [bits,distance,gap,ind,ite_not]
  · intro i j h
    rw [p.flip h,q.flip h]
    simp [gap, not_iff_not]

theorem realRank2 (p : State) :
    (rank2 (bits p) : ℝ) = rankCost weight 1 p := by
  unfold rankCost
  rw [five]
  · simp [bits,rank2,ind,Label]
  · intro i j h
    rw [p.flip h]
    simp [or_comm]
theorem realRank3 (p : State) :
    (rank3 (bits p) : ℝ) = rankCost weight 2 p := by
  unfold rankCost
  rw [five]
  · simp [bits,rank3,ind,Label]
  · intro i j h
    rw [p.flip h]
    simp [or_comm]
theorem realRank4 (p : State) :
    (rank4 (bits p) : ℝ) = rankCost weight 3 p := by
  unfold rankCost
  rw [five]
  · simp [bits,rank4,ind,Label]
  · intro i j h
    rw [p.flip h]
    simp [or_comm]
theorem realRank5 (p : State) :
    (rank5 (bits p) : ℝ) = rankCost weight 4 p := by
  unfold rankCost
  rw [five]
  · simp [bits,rank5,ind,Label]
  · intro i j h
    rw [p.flip h]
    simp [or_comm]

def Edge (p q : State) : Prop :=
  (bits q = swap0 (bits p) → edgeTest (bits p) (bits q) 126 = true) ∧
  (bits q = swap1 (bits p) → edgeTest (bits p) (bits q) 72 = true) ∧
  (bits q = swap2 (bits p) → edgeTest (bits p) (bits q) 45 = true) ∧
  (bits q = swap3 (bits p) → edgeTest (bits p) (bits q) 81 = true) ∧
  (bits q = swap4 (bits p) → edgeTest (bits p) (bits q) 112 = true) ∧
  (bits q = swap5 (bits p) → edgeTest (bits p) (bits q) 70 = true) ∧
  (bits q = swap6 (bits p) → edgeTest (bits p) (bits q) 126 = true) ∧
  (bits q = swap7 (bits p) → edgeTest (bits p) (bits q) 40 = true) ∧
  (bits q = swap8 (bits p) → edgeTest (bits p) (bits q) 72 = true) ∧
  (bits q = swap9 (bits p) → edgeTest (bits p) (bits q) 45 = true)
theorem tests (p q : State) : localTest (bits p) = true ∧ Edge p q := by
  have h := test_ok (bits p)
  simp only [test,valid_bits,Bool.not_true,Bool.false_or,Bool.and_eq_true,and_assoc] at h
  unfold Edge
  obtain ⟨u,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  refine ⟨u,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · intro e
    rw [← e] at h0
    simpa only [valid_bits,Bool.not_true,Bool.false_or] using h0
  · intro e
    rw [← e] at h1
    simpa only [valid_bits,Bool.not_true,Bool.false_or] using h1
  · intro e
    rw [← e] at h2
    simpa only [valid_bits,Bool.not_true,Bool.false_or] using h2
  · intro e
    rw [← e] at h3
    simpa only [valid_bits,Bool.not_true,Bool.false_or] using h3
  · intro e
    rw [← e] at h4
    simpa only [valid_bits,Bool.not_true,Bool.false_or] using h4
  · intro e
    rw [← e] at h5
    simpa only [valid_bits,Bool.not_true,Bool.false_or] using h5
  · intro e
    rw [← e] at h6
    simpa only [valid_bits,Bool.not_true,Bool.false_or] using h6
  · intro e
    rw [← e] at h7
    simpa only [valid_bits,Bool.not_true,Bool.false_or] using h7
  · intro e
    rw [← e] at h8
    simpa only [valid_bits,Bool.not_true,Bool.false_or] using h8
  · intro e
    rw [← e] at h9
    simpa only [valid_bits,Bool.not_true,Bool.false_or] using h9

theorem adjacentBits (p q : State) (h : Adj p q) :
    edgeTest (bits p) (bits q) (distance (bits p) (bits q)) = true := by
  obtain ⟨a,b,u,v,r⟩ := h
  have ab : a ≠ b := fun e => p.irr b (e ▸ u)
  have e (i j : Label) :
      decide (q.lt i j) = if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then !decide (p.lt i j)
        else decide (p.lt i j) := by
    split
    · rename_i z
      rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [u,q.asymm v]
      · simp [v,p.asymm u]
    · rename_i z
      rw [r i j (by tauto) (by tauto)]
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := (tests p q).2
  have step0 (g : bits q = swap0 (bits p)) : distance (bits p) (bits q) = 126 := by
    rw [g]
    simp [distance,swap0]
  have step1 (g : bits q = swap1 (bits p)) : distance (bits p) (bits q) = 72 := by
    rw [g]
    simp [distance,swap1]
  have step2 (g : bits q = swap2 (bits p)) : distance (bits p) (bits q) = 45 := by
    rw [g]
    simp [distance,swap2]
  have step3 (g : bits q = swap3 (bits p)) : distance (bits p) (bits q) = 81 := by
    rw [g]
    simp [distance,swap3]
  have step4 (g : bits q = swap4 (bits p)) : distance (bits p) (bits q) = 112 := by
    rw [g]
    simp [distance,swap4]
  have step5 (g : bits q = swap5 (bits p)) : distance (bits p) (bits q) = 70 := by
    rw [g]
    simp [distance,swap5]
  have step6 (g : bits q = swap6 (bits p)) : distance (bits p) (bits q) = 126 := by
    rw [g]
    simp [distance,swap6]
  have step7 (g : bits q = swap7 (bits p)) : distance (bits p) (bits q) = 40 := by
    rw [g]
    simp [distance,swap7]
  have step8 (g : bits q = swap8 (bits p)) : distance (bits p) (bits q) = 72 := by
    rw [g]
    simp [distance,swap8]
  have step9 (g : bits q = swap9 (bits p)) : distance (bits p) (bits q) = 45 := by
    rw [g]
    simp [distance,swap9]
  fin_cases a <;> fin_cases b <;> try exact (ab rfl).elim
  · have g : bits q = swap0 (bits p) := by
      simp [bits,swap0,e,Label]
    rw [step0 g]
    exact h0 g
  · have g : bits q = swap1 (bits p) := by
      simp [bits,swap1,e,Label]
    rw [step1 g]
    exact h1 g
  · have g : bits q = swap2 (bits p) := by
      simp [bits,swap2,e,Label]
    rw [step2 g]
    exact h2 g
  · have g : bits q = swap3 (bits p) := by
      simp [bits,swap3,e,Label]
    rw [step3 g]
    exact h3 g
  · have g : bits q = swap0 (bits p) := by
      simp [bits,swap0,e,Label]
    rw [step0 g]
    exact h0 g
  · have g : bits q = swap4 (bits p) := by
      simp [bits,swap4,e,Label]
    rw [step4 g]
    exact h4 g
  · have g : bits q = swap5 (bits p) := by
      simp [bits,swap5,e,Label]
    rw [step5 g]
    exact h5 g
  · have g : bits q = swap6 (bits p) := by
      simp [bits,swap6,e,Label]
    rw [step6 g]
    exact h6 g
  · have g : bits q = swap1 (bits p) := by
      simp [bits,swap1,e,Label]
    rw [step1 g]
    exact h1 g
  · have g : bits q = swap4 (bits p) := by
      simp [bits,swap4,e,Label]
    rw [step4 g]
    exact h4 g
  · have g : bits q = swap7 (bits p) := by
      simp [bits,swap7,e,Label]
    rw [step7 g]
    exact h7 g
  · have g : bits q = swap8 (bits p) := by
      simp [bits,swap8,e,Label]
    rw [step8 g]
    exact h8 g
  · have g : bits q = swap2 (bits p) := by
      simp [bits,swap2,e,Label]
    rw [step2 g]
    exact h2 g
  · have g : bits q = swap5 (bits p) := by
      simp [bits,swap5,e,Label]
    rw [step5 g]
    exact h5 g
  · have g : bits q = swap7 (bits p) := by
      simp [bits,swap7,e,Label]
    rw [step7 g]
    exact h7 g
  · have g : bits q = swap9 (bits p) := by
      simp [bits,swap9,e,Label]
    rw [step9 g]
    exact h9 g
  · have g : bits q = swap3 (bits p) := by
      simp [bits,swap3,e,Label]
    rw [step3 g]
    exact h3 g
  · have g : bits q = swap6 (bits p) := by
      simp [bits,swap6,e,Label]
    rw [step6 g]
    exact h6 g
  · have g : bits q = swap8 (bits p) := by
      simp [bits,swap8,e,Label]
    rw [step8 g]
    exact h8 g
  · have g : bits q = swap9 (bits p) := by
      simp [bits,swap9,e,Label]
    rw [step9 g]
    exact h9 g
