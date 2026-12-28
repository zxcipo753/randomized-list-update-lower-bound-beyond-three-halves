module
public import Update.Bridge

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update

open Bits
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
abbrev t12345 := start
theorem code12345 : bits t12345 = b12345 := by
  simp [bits,t12345,start,Order.std,b12345,Label]
def index12435 (x : Label) : ℕ := if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 3 else if x = 3 then 2 else 4
def t12435 : State := Order.std.pull index12435 (by
  have h : ∀ x y : Fin 5, index12435 x = index12435 y → x = y := by decide +kernel
  exact fun _ _ => h _ _)
theorem code12435 : bits t12435 = b12435 := by
  simp [bits,t12435,Order.pull,index12435,Order.std,b12435,Label]
def index13524 (x : Label) : ℕ := if x = 0 then 0 else if x = 1 then 3 else if x = 2 then 1 else if x = 3 then 4 else 2
def t13524 : State := Order.std.pull index13524 (by
  have h : ∀ x y : Fin 5, index13524 x = index13524 y → x = y := by decide +kernel
  exact fun _ _ => h _ _)
theorem code13524 : bits t13524 = b13524 := by
  simp [bits,t13524,Order.pull,index13524,Order.std,b13524,Label]
def index21345 (x : Label) : ℕ := if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 2 else if x = 3 then 3 else 4
def t21345 : State := Order.std.pull index21345 (by
  have h : ∀ x y : Fin 5, index21345 x = index21345 y → x = y := by decide +kernel
  exact fun _ _ => h _ _)
theorem code21345 : bits t21345 = b21345 := by
  simp [bits,t21345,Order.pull,index21345,Order.std,b21345,Label]
def index23415 (x : Label) : ℕ := if x = 0 then 3 else if x = 1 then 0 else if x = 2 then 1 else if x = 3 then 2 else 4
def t23415 : State := Order.std.pull index23415 (by
  have h : ∀ x y : Fin 5, index23415 x = index23415 y → x = y := by decide +kernel
  exact fun _ _ => h _ _)
theorem code23415 : bits t23415 = b23415 := by
  simp [bits,t23415,Order.pull,index23415,Order.std,b23415,Label]
def index23451 (x : Label) : ℕ := if x = 0 then 4 else if x = 1 then 0 else if x = 2 then 1 else if x = 3 then 2 else 3
def t23451 : State := Order.std.pull index23451 (by
  have h : ∀ x y : Fin 5, index23451 x = index23451 y → x = y := by decide +kernel
  exact fun _ _ => h _ _)
theorem code23451 : bits t23451 = b23451 := by
  simp [bits,t23451,Order.pull,index23451,Order.std,b23451,Label]
def index24135 (x : Label) : ℕ := if x = 0 then 2 else if x = 1 then 0 else if x = 2 then 3 else if x = 3 then 1 else 4
def t24135 : State := Order.std.pull index24135 (by
  have h : ∀ x y : Fin 5, index24135 x = index24135 y → x = y := by decide +kernel
  exact fun _ _ => h _ _)
theorem code24135 : bits t24135 = b24135 := by
  simp [bits,t24135,Order.pull,index24135,Order.std,b24135,Label]
def index24513 (x : Label) : ℕ := if x = 0 then 3 else if x = 1 then 0 else if x = 2 then 4 else if x = 3 then 1 else 2
def t24513 : State := Order.std.pull index24513 (by
  have h : ∀ x y : Fin 5, index24513 x = index24513 y → x = y := by decide +kernel
  exact fun _ _ => h _ _)
theorem code24513 : bits t24513 = b24513 := by
  simp [bits,t24513,Order.pull,index24513,Order.std,b24513,Label]
def index34125 (x : Label) : ℕ := if x = 0 then 2 else if x = 1 then 3 else if x = 2 then 0 else if x = 3 then 1 else 4
def t34125 : State := Order.std.pull index34125 (by
  have h : ∀ x y : Fin 5, index34125 x = index34125 y → x = y := by decide +kernel
  exact fun _ _ => h _ _)
theorem code34125 : bits t34125 = b34125 := by
  simp [bits,t34125,Order.pull,index34125,Order.std,b34125,Label]
def index41235 (x : Label) : ℕ := if x = 0 then 1 else if x = 1 then 2 else if x = 2 then 3 else if x = 3 then 0 else 4
def t41235 : State := Order.std.pull index41235 (by
  have h : ∀ x y : Fin 5, index41235 x = index41235 y → x = y := by decide +kernel
  exact fun _ _ => h _ _)
theorem code41235 : bits t41235 = b41235 := by
  simp [bits,t41235,Order.pull,index41235,Order.std,b41235,Label]
def index41352 (x : Label) : ℕ := if x = 0 then 1 else if x = 1 then 4 else if x = 2 then 2 else if x = 3 then 0 else 3
def t41352 : State := Order.std.pull index41352 (by
  have h : ∀ x y : Fin 5, index41352 x = index41352 y → x = y := by decide +kernel
  exact fun _ _ => h _ _)
theorem code41352 : bits t41352 = b41352 := by
  simp [bits,t41352,Order.pull,index41352,Order.std,b41352,Label]
def index45123 (x : Label) : ℕ := if x = 0 then 2 else if x = 1 then 3 else if x = 2 then 4 else if x = 3 then 0 else 1
def t45123 : State := Order.std.pull index45123 (by
  have h : ∀ x y : Fin 5, index45123 x = index45123 y → x = y := by decide +kernel
  exact fun _ _ => h _ _)
theorem code45123 : bits t45123 = b45123 := by
  simp [bits,t45123,Order.pull,index45123,Order.std,b45123,Label]
def index51234 (x : Label) : ℕ := if x = 0 then 1 else if x = 1 then 2 else if x = 2 then 3 else if x = 3 then 4 else 0
def t51234 : State := Order.std.pull index51234 (by
  have h : ∀ x y : Fin 5, index51234 x = index51234 y → x = y := by decide +kernel
  exact fun _ _ => h _ _)
theorem code51234 : bits t51234 = b51234 := by
  simp [bits,t51234,Order.pull,index51234,Order.std,b51234,Label]

theorem adjacent_ineq (p q : State) (a : Adj p q) :
    (on4 (bits p) : ℝ) ≤ 1953000 * (dist weight p q) + on4 (bits q) ∧
    (off4 (bits q) : ℝ) ≤ off4 (bits p) + (dist weight p q) ∧
    (on43 (bits p) : ℝ) ≤ 113540 * (dist weight p q) + on43 (bits q) ∧
    (off43 (bits q) : ℝ) ≤ off43 (bits p) + (dist weight p q) ∧
    (on42 (bits p) : ℝ) ≤ 1040060 * (dist weight p q) + on42 (bits q) ∧
    (off42 (bits q) : ℝ) ≤ off42 (bits p) + (dist weight p q) ∧
    (on425 (bits p) : ℝ) ≤ 1040060 * (dist weight p q) + on425 (bits q) ∧
    (off425 (bits q) : ℝ) ≤ off425 (bits p) + (dist weight p q) ∧
    (on4253 (bits p) : ℝ) ≤ 635950 * (dist weight p q) + on4253 (bits q) ∧
    (off4253 (bits q) : ℝ) ≤ off4253 (bits p) + (dist weight p q) ∧
    (on4254 (bits p) : ℝ) ≤ 177100 * (dist weight p q) + on4254 (bits q) ∧
    (off4254 (bits q) : ℝ) ≤ off4254 (bits p) + (dist weight p q) ∧
    (on42534 (bits p) : ℝ) ≤ 139748 * (dist weight p q) + on42534 (bits q) ∧
    (off42534 (bits q) : ℝ) ≤ off42534 (bits p) + (dist weight p q) := by
  have h := adjacentBits p q a
  simp only [edgeTest,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have h := (Nat.cast_le (α := ℝ)).mpr h0
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h1
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h2
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h3
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h4
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h5
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h6
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h7
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h8
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h9
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h10
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h11
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h12
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h13
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realDist,add_assoc] using h

theorem paid_ineq {p q : State} {c : ℝ} (a : Paid weight p q c) :
    (on4 (bits p) : ℝ) ≤ 1953000 * c + on4 (bits q) ∧
    (off4 (bits q) : ℝ) ≤ off4 (bits p) + c ∧
    (on43 (bits p) : ℝ) ≤ 113540 * c + on43 (bits q) ∧
    (off43 (bits q) : ℝ) ≤ off43 (bits p) + c ∧
    (on42 (bits p) : ℝ) ≤ 1040060 * c + on42 (bits q) ∧
    (off42 (bits q) : ℝ) ≤ off42 (bits p) + c ∧
    (on425 (bits p) : ℝ) ≤ 1040060 * c + on425 (bits q) ∧
    (off425 (bits q) : ℝ) ≤ off425 (bits p) + c ∧
    (on4253 (bits p) : ℝ) ≤ 635950 * c + on4253 (bits q) ∧
    (off4253 (bits q) : ℝ) ≤ off4253 (bits p) + c ∧
    (on4254 (bits p) : ℝ) ≤ 177100 * c + on4254 (bits q) ∧
    (off4254 (bits q) : ℝ) ≤ off4254 (bits p) + c ∧
    (on42534 (bits p) : ℝ) ≤ 139748 * c + on42534 (bits q) ∧
    (off42534 (bits q) : ℝ) ≤ off42534 (bits p) + c := by
  induction a with
  | nil => simp
  | step h _ ih =>
    have b := adjacent_ineq _ _ h
    rcases b with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13⟩
    rcases ih with ⟨ih0,ih1,ih2,ih3,ih4,ih5,ih6,ih7,ih8,ih9,ih10,ih11,ih12,ih13⟩
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · linarith only [b0,ih0]
    · linarith only [b1,ih1]
    · linarith only [b2,ih2]
    · linarith only [b3,ih3]
    · linarith only [b4,ih4]
    · linarith only [b5,ih5]
    · linarith only [b6,ih6]
    · linarith only [b7,ih7]
    · linarith only [b8,ih8]
    · linarith only [b9,ih9]
    · linarith only [b10,ih10]
    · linarith only [b11,ih11]
    · linarith only [b12,ih12]
    · linarith only [b13,ih13]

theorem local_ineq (p : State) :
    (on4 (bits p) : ℝ) ≤ 1953000 * rankCost weight 3 p + (799400 * dist weight p t41235 + (on43 (bits p) : ℝ) + (on42 (bits p) : ℝ)) ∧
    (off4 (bits p) : ℝ) ≤ dist weight start p + rankCost weight 3 p ∧
    (on43 (bits p) : ℝ) ≤ 113540 * rankCost weight 2 p + (56770 * dist weight p t12345 + 56770 * dist weight p t34125) ∧
    (off43 (bits p) : ℝ) ≤ (off4 (bits p) : ℝ) + rankCost weight 2 p ∧
    (on42 (bits p) : ℝ) ≤ 1040060 * rankCost weight 1 p + ((on425 (bits p) : ℝ)) ∧
    (off42 (bits p) : ℝ) ≤ (off4 (bits p) : ℝ) + rankCost weight 1 p ∧
    (on425 (bits p) : ℝ) ≤ 1040060 * rankCost weight 4 p + (227010 * dist weight p t51234 + (on4253 (bits p) : ℝ) + (on4254 (bits p) : ℝ)) ∧
    (off425 (bits p) : ℝ) ≤ (off42 (bits p) : ℝ) + rankCost weight 4 p ∧
    (on4253 (bits p) : ℝ) ≤ 635950 * rankCost weight 2 p + (293020 * dist weight p t13524 + 54096 * dist weight p t21345 + 149086 * dist weight p t23451 + (on42534 (bits p) : ℝ)) ∧
    (off4253 (bits p) : ℝ) ≤ (off425 (bits p) : ℝ) + rankCost weight 2 p ∧
    (on4254 (bits p) : ℝ) ≤ 177100 * rankCost weight 3 p + (145475 * dist weight p t24513 + 31625 * dist weight p t45123) ∧
    (off4254 (bits p) : ℝ) ≤ (off425 (bits p) : ℝ) + rankCost weight 3 p ∧
    (on42534 (bits p) : ℝ) ≤ 139748 * rankCost weight 3 p + (69874 * dist weight p t23451 + 44919 * dist weight p t24135 + 24955 * dist weight p t41352) ∧
    (off42534 (bits p) : ℝ) ≤ (off4253 (bits p) : ℝ) + rankCost weight 3 p := by
  have h := (tests p p).1
  simp only [localTest,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have h := (Nat.cast_le (α := ℝ)).mpr h0
    rw [← code41235] at h
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank4,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h1
    rw [← code12345] at h
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank4,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h2
    rw [← code12345,← code34125] at h
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank3,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h3
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank3,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h4
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank2,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h5
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank2,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h6
    rw [← code51234] at h
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank5,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h7
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank5,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h8
    rw [← code13524,← code21345,← code23451] at h
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank3,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h9
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank3,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h10
    rw [← code24513,← code45123] at h
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank4,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h11
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank4,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h12
    rw [← code23451,← code24135,← code41352] at h
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank4,realDist,add_assoc] using h
  · have h := (Nat.cast_le (α := ℝ)).mpr h13
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,realRank4,realDist,add_assoc] using h

theorem step4 (p q : State) :
    (on4 (bits p) : ℝ) ≤ 1953000 * cost weight 3 p q + (799400 * dist weight q t41235 + (on43 (bits q) : ℝ) + (on42 (bits q) : ℝ)) ∧
    (off4 (bits q) : ℝ) ≤ dist weight start p + cost weight 3 p q := by
  obtain ⟨r,u,v,a,b,e⟩ := (transition weight_pos 3 p q).2
  rw [e]
  have g := paid_ineq a
  have h := paid_ineq b
  have k := local_ineq r
  constructor
  · linarith only [g.1, k.1, b.ge weight_pos, dist_tri weight_pos r q t41235, h.2.2.1, h.2.2.2.2.1]
  · have d := (dist_tri weight_pos start p r).trans (add_le_add le_rfl (a.ge weight_pos))
    linarith only [d, k.2.1, h.2.1]

theorem step43 (p q : State) :
    (on43 (bits p) : ℝ) ≤ 113540 * cost weight 2 p q + (56770 * dist weight q t12345 + 56770 * dist weight q t34125) ∧
    (off43 (bits q) : ℝ) ≤ (off4 (bits p) : ℝ) + cost weight 2 p q := by
  obtain ⟨r,u,v,a,b,e⟩ := (transition weight_pos 2 p q).2
  rw [e]
  have g := paid_ineq a
  have h := paid_ineq b
  have k := local_ineq r
  constructor
  · linarith only [g.2.2.1, k.2.2.1, b.ge weight_pos, dist_tri weight_pos r q t12345, dist_tri weight_pos r q t34125]
  · linarith only [g.2.1, k.2.2.2.1, h.2.2.2.1]

theorem step42 (p q : State) :
    (on42 (bits p) : ℝ) ≤ 1040060 * cost weight 1 p q + ((on425 (bits q) : ℝ)) ∧
    (off42 (bits q) : ℝ) ≤ (off4 (bits p) : ℝ) + cost weight 1 p q := by
  obtain ⟨r,u,v,a,b,e⟩ := (transition weight_pos 1 p q).2
  rw [e]
  have g := paid_ineq a
  have h := paid_ineq b
  have k := local_ineq r
  constructor
  · linarith only [g.2.2.2.2.1, k.2.2.2.2.1, h.2.2.2.2.2.2.1]
  · linarith only [g.2.1, k.2.2.2.2.2.1, h.2.2.2.2.2.1]

theorem step425 (p q : State) :
    (on425 (bits p) : ℝ) ≤ 1040060 * cost weight 4 p q + (227010 * dist weight q t51234 + (on4253 (bits q) : ℝ) + (on4254 (bits q) : ℝ)) ∧
    (off425 (bits q) : ℝ) ≤ (off42 (bits p) : ℝ) + cost weight 4 p q := by
  obtain ⟨r,u,v,a,b,e⟩ := (transition weight_pos 4 p q).2
  rw [e]
  have g := paid_ineq a
  have h := paid_ineq b
  have k := local_ineq r
  constructor
  · linarith only [g.2.2.2.2.2.2.1, k.2.2.2.2.2.2.1, b.ge weight_pos, dist_tri weight_pos r q t51234, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1]
  · linarith only [g.2.2.2.2.2.1, k.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1]

theorem step4253 (p q : State) :
    (on4253 (bits p) : ℝ) ≤ 635950 * cost weight 2 p q + (293020 * dist weight q t13524 + 54096 * dist weight q t21345 + 149086 * dist weight q t23451 + (on42534 (bits q) : ℝ)) ∧
    (off4253 (bits q) : ℝ) ≤ (off425 (bits p) : ℝ) + cost weight 2 p q := by
  obtain ⟨r,u,v,a,b,e⟩ := (transition weight_pos 2 p q).2
  rw [e]
  have g := paid_ineq a
  have h := paid_ineq b
  have k := local_ineq r
  constructor
  · linarith only [g.2.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.1, b.ge weight_pos, dist_tri weight_pos r q t13524, dist_tri weight_pos r q t21345, b.ge weight_pos, dist_tri weight_pos r q t23451, h.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · linarith only [g.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1]

theorem step4254 (p q : State) :
    (on4254 (bits p) : ℝ) ≤ 177100 * cost weight 3 p q + (145475 * dist weight q t24513 + 31625 * dist weight q t45123) ∧
    (off4254 (bits q) : ℝ) ≤ (off425 (bits p) : ℝ) + cost weight 3 p q := by
  obtain ⟨r,u,v,a,b,e⟩ := (transition weight_pos 3 p q).2
  rw [e]
  have g := paid_ineq a
  have h := paid_ineq b
  have k := local_ineq r
  constructor
  · linarith only [g.2.2.2.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.2.2.1, b.ge weight_pos, dist_tri weight_pos r q t24513, dist_tri weight_pos r q t45123]
  · linarith only [g.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1]

theorem step42534 (p q : State) :
    (on42534 (bits p) : ℝ) ≤ 139748 * cost weight 3 p q + (69874 * dist weight q t23451 + 44919 * dist weight q t24135 + 24955 * dist weight q t41352) ∧
    (off42534 (bits q) : ℝ) ≤ (off4253 (bits p) : ℝ) + cost weight 3 p q := by
  obtain ⟨r,u,v,a,b,e⟩ := (transition weight_pos 3 p q).2
  rw [e]
  have g := paid_ineq a
  have h := paid_ineq b
  have k := local_ineq r
  constructor
  · linarith only [g.2.2.2.2.2.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.2.2.2.2.1, b.ge weight_pos, dist_tri weight_pos r q t23451, dist_tri weight_pos r q t24135, dist_tri weight_pos r q t41352]
  · linarith only [g.2.2.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2.2.2.2.2.2]
