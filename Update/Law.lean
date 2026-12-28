module
public import Update.Policy

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}

structure Law (α : Type) where
  E : (α → ℝ) → ℝ
  const : ∀ c, E (fun _ => c) = c
  add : ∀ f g, E (fun i => f i + g i) = E f + E g
  scale : ∀ c f, E (fun i => c * f i) = c * E f
  finite : ∃ s : Finset α, ∀ f g : α → ℝ, (∀ i ∈ s, f i ≤ g i) → E f ≤ E g

namespace Law
variable (D : Law α)
theorem mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : D.E f ≤ D.E g := by
  obtain ⟨_,a⟩ := D.finite
  exact a f g fun i _ => h i

theorem lower {f : α → ℝ} {c : ℝ} (h : ∀ i, c ≤ f i) : c ≤ D.E f :=
  (D.const c) ▸ D.mono (f := fun _ => c) h

theorem sub (f g : α → ℝ) : D.E (fun i => f i - g i) = D.E f - D.E g := by
  simpa [sub_eq_add_neg] using (D.add f (fun i => -1 * g i)).trans
    (congrArg (D.E f + ·) (D.scale (-1) g))

theorem div (c : ℝ) (f : α → ℝ) : D.E (fun i => f i / c) = D.E f / c := by
  simpa [div_eq_inv_mul] using D.scale c⁻¹ f

theorem mul (f : α → ℝ) (c : ℝ) : D.E (fun i => f i * c) = D.E f * c := by
  simpa only [mul_comm c] using D.scale c f

theorem sumE (s : Finset β) (f : α → β → ℝ) :
    D.E (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, D.E (fun i => f i j) := by
  induction s using Finset.induction_on with
  | empty => simp [D.const]
  | @insert i s h ih => simp only [sum_insert h,D.add,ih]

theorem avgCharge [Fintype β] (w : β → ℝ) (f : α → β → β → ℝ) :
    D.E (fun i => charge w (f i)) = charge w fun a b => D.E (fun i => f i a b) := by
  simp only [charge,D.div,D.sumE]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases e : a = b <;> simp [e,D.scale,D.const]

def pure (x : α) : Law α where
  E f := f x
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  finite := ⟨{x},fun _ _ h => h x (by simp)⟩

def bind (g : α → Law β) : Law β where
  E f := D.E fun i => (g i).E f
  const c := by simp only [Law.const]
  add f h := by simp only [Law.add]
  scale c f := by simp only [Law.scale]
  finite := by
    obtain ⟨s,a⟩ := D.finite
    choose t ht using fun i => (g i).finite
    exact ⟨s.biUnion t,fun f h k => a _ _ fun i hi => ht i f h fun j hj =>
      k j (mem_biUnion.mpr ⟨i,hi,hj⟩)⟩

def map (g : α → β) : Law β := D.bind (fun i => pure (g i))

def fair (x y : α) : Law α where
  E f := (f x + f y) / 2
  const c := by ring
  add _ _ := by ring
  scale _ _ := by ring
  finite := ⟨{x,y},fun _ _ h => by linarith only [h x (by simp),h y (by simp)]⟩

theorem commute (B : Law β) (f : α → β → ℝ) :
    D.E (fun i => B.E (f i)) = B.E fun j => D.E fun i => f i j := by
  obtain ⟨s,h⟩ := D.finite
  have rep (g : α → ℝ) : D.E g = ∑ i ∈ s, g i * D.E (fun j => ind (j = i)) := by
    simp_rw [← D.scale]
    rw [← D.sumE]
    have e (j) (hj : j ∈ s) : (∑ i ∈ s, g i * ind (j = i)) = g j := by
      simp [ind,hj]
    exact le_antisymm (h _ _ fun j hj => (e j hj).symm.le) (h _ _ fun j hj => (e j hj).le)
  rw [rep]
  conv_rhs => enter [2,j]; rw [rep]
  simp only [B.sumE,B.mul]

end Law

structure Outcome (α : Type) where
  word : List α
  last : Order α

def front (p : Order α) (x : α) := p.key fun a => if a = x then 0 else 1

def prepend (s : List α) (r : Outcome α) : Outcome α := ⟨s ++ r.word,r.last⟩

def block (p : Order α) : List α → Law (Outcome α)
  | [] => Law.pure ⟨[],p⟩
  | x::l => (Law.fair false true).bind fun b =>
      if b then (block (front p x) l).map (prepend [x,x,x])
      else (block p l).map (prepend [x])

theorem block_E (p : Order α) (x : α) (l : List α) (f : Outcome α → ℝ) :
    (block p (x::l)).E f =
    ((block p l).E (fun r => f (prepend [x] r)) +
    (block (front p x) l).E (fun r => f (prepend [x,x,x] r))) / 2 := by
  rw [block]; rfl

theorem front_lt (p : Order α) (x a b : α) (ab : a ≠ b) :
    (front p x).lt a b ↔ x = a ∨ (x ≠ b ∧ p.lt a b) := by
  by_cases e : x = a
  · subst x; simp [front,Order.key,Ne.symm ab]
  by_cases g : x = b
  · subst x; simp [front,Order.key,ab,Ne.symm ab]
  simp [front,Order.key,e,g,Ne.symm e,Ne.symm g]
