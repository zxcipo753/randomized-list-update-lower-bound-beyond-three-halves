module
public import Update.Loss

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}
variable [Fintype α]

theorem swap_price (w : α → ℝ) (p q : Order α) (a b : α) (ab : p.lt a b) (ba : q.lt b a)
    (same : ∀ i j, (i ≠ a ∨ j ≠ b) → (i ≠ b ∨ j ≠ a) → (p.lt i j ↔ q.lt i j)) :
    dist w p q = w a * w b := by
  have ne : a ≠ b := fun e => p.irr b (e ▸ ab)
  have t (i j) : (if i = j then 0 else w i * w j * gap (p.lt i j) (q.lt i j)) =
      (if i = a then if j = b then w a * w b else 0 else 0) +
      (if i = b then if j = a then w a * w b else 0 else 0) := by
    by_cases e : i = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := e
      simp [gap,ind,ab,q.asymm ba,ne]
    by_cases g : i = b ∧ j = a
    · obtain ⟨rfl,rfl⟩ := g
      simp [gap,ind,ba,p.asymm ab,Ne.symm ne,mul_comm]
    have h := same i j (by tauto) (by tauto)
    rw [h]
    simp only [gap,ind,iff_self,not_true_eq_false,ite_false,mul_zero,ite_self]
    split_ifs <;> first | tauto | ring
  simp only [dist,charge,t,sum_add_distrib]
  simp

theorem pair_unvisited (p : Order α) (l : List α) (h : l.Pairwise p.lt)
    (a b : α) (ab : p.lt a b) (u : a ∉ l) (v : b ∉ l) (A : Policy α) :
    (block p l).Sure fun r =>
      |gap ((A r.word).lt a b) (r.last.lt a b) - gap ((A []).lt a b) (p.lt a b)| ≤
        toll a b A r.word := by
  apply (block_sure p l h).imp
  intro r e
  rw [show r.last.lt a b = p.lt a b from propext (iff_of_true (e.2 a b ab v) ab)]
  exact (pair a b p l h ab A).2.2 u v r.word

def zd (c : List ℕ) (g : α → Label) (q p : Order α) (x : Label) :=
  inside g x fun a b => if together c (pos p a) (pos p b) then gap (q.lt a b) (p.lt a b) else 0

theorem signed_identity (c : List ℕ) (g : α → Label) (p q : Order α)
    (refines : ∀ a b, together c (pos p a) (pos p b) → g a = g b) :
    signed c p q = 2 * (∑ x, zd c g q p x) - xd g q p - ∑ x, yd g q p x := by
  let f := fun a b => if together c (pos p a) (pos p b) then gap (q.lt a b) (p.lt a b) else 0
  have z : cross g f = 0 := by
    have e := cross_eq g (f := f) (h := fun _ _ => 0)
      (fun a b h => ite_eq_right (mt (refines a b) h))
    rw [e]; simp [cross,charge]
  have t := split_charge g f
  rw [z,zero_add] at t
  unfold zd xd yd
  rw [← t,sub_sub,← split_charge g,sub_eq_add_neg,← neg_one_mul,← charge_scale,← charge_scale,
    ← charge_add]
  refine charge_eq _ fun a b _ => ?_
  unfold sign f
  split <;> ring

theorem reset_statement (p : Order α) (A : Policy α) (ks : List ℕ)
    (hk : ∀ i ∈ ks, i ≤ Fintype.card α) (hs : ks.Pairwise (· ≥ ·))
    (groups : Order α → α → Label)
    (refines : ∀ q a b, together ks.reverse (pos q a) (pos q b) → groups q a = groups q b) :
    3/2 * Vreset ks + dist oneW (A []) p ≤
      (reset p ks).E fun r => bill oneW A r.word +
        2 * (∑ x, zd ks.reverse (groups r.last) (A r.word) r.last x) -
        xd (groups r.last) (A r.word) r.last - ∑ x, yd (groups r.last) (A r.word) r.last x := by
  apply (reset_lemma p A ks hk hs).trans
  apply Law.mono
  intro r
  rw [signed_identity _ _ _ _ (refines r.last)]
  exact le_of_eq (by ring)
