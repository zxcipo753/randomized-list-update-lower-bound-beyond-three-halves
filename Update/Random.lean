module
public import Update.Model
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}
open MeasureTheory

theorem Law.integrate (D : Law α) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → α → ℝ) (hf : ∀ a, Integrable (fun w => f w a) μ)
    (c : ℝ) (hc : ∀ w, c ≤ D.E (f w)) :
    c ≤ D.E fun a => ∫ w, f w a ∂μ := by
  obtain ⟨s,h⟩ := D.finite
  let d (i : α) := D.E fun j => ind (j = i)
  have rep (g : α → ℝ) : D.E g = ∑ i ∈ s, g i * d i := by
    unfold d
    simp_rw [← D.scale]
    rw [← D.sumE]
    have e (j) (hj : j ∈ s) : (∑ i ∈ s, g i * ind (j = i)) = g j := by simp [ind,hj]
    exact le_antisymm (h _ _ fun j hj => (e j hj).symm.le) (h _ _ fun j hj => (e j hj).le)
  have ti (i) (_ : i ∈ s) : Integrable (fun w => f w i * d i) μ := (hf i).mul_const _
  have g : (∫ _ : Ω, c ∂μ) ≤ ∫ w, ∑ i ∈ s, f w i * d i ∂μ := by
    refine integral_mono (integrable_const _) (integrable_finsetSum _ ti) ?_
    intro w
    exact (hc w).trans_eq (rep (f w))
  rw [integral_finsetSum s ti] at g
  rw [rep]
  simpa only [integral_const,probReal_univ,one_smul,integral_mul_const] using g

variable [Fintype α]

structure Randomized (p : Order α) where
  Seed : Type
  space : MeasurableSpace Seed
  law : @Measure Seed space
  prob : @IsProbabilityMeasure Seed space law
  policy : Seed → Online p
  finiteMean : ∀ s, @Integrable ℝ _ _ Seed space (fun w => (policy w).F s) law

def expected {p : Order α} (R : Randomized p) (s : List α) : ℝ :=
  let _ := R.space
  ∫ w, (R.policy w).F s ∂R.law

def CompetitiveAt (n : ℕ) (r : ℝ) :=
  ∃ b : ℝ, ∀ p : Order (Fin n), ∃ R : Randomized p, ∀ s, expected R s ≤ r * OPT p s + b

def Competitive (r : ℝ) := 0 ≤ r ∧ ∀ n, CompetitiveAt n r
def rhoStar := sInf {r | Competitive r}

def deterministic {p : Order α} (A : Online p) : Randomized p where
  Seed := Unit
  space := inferInstance
  law := Measure.dirac ()
  prob := by infer_instance
  policy _ := A
  finiteMean _ := by exact integrable_const _

theorem two_competitive : Competitive 2 := by
  refine ⟨by norm_num,fun n => ⟨0,fun p => ⟨deterministic (cheapest p (mtf p) rfl),fun s => ?_⟩⟩⟩
  rw [add_zero]
  have h := mtf_full p s
  change (∫ _ : Unit, full (mtf p) s ∂Measure.dirac ()) ≤ _
  rw [integral_const,probReal_univ,one_smul]
  exact h


theorem averaged {p : Order α} {a b : ℝ} {D : Law (Sample α)} (bd : Bound p a b D)
    (R : Randomized p) :
    a - pairs (Fintype.card α) ≤ D.E (fun s => expected R s.word) ∧
    D.E (fun s => OPT p s.word) ≤ b := by
  let _ := R.space
  let _ := R.prob
  refine ⟨?_,?_⟩
  · apply D.integrate R.law (fun w s => (R.policy w).F s.word) (fun s => R.finiteMean s.word)
    intro w
    let A := R.policy w
    have t := bd.2.2 A.order
    rw [A.initial,dist_self,add_zero] at t
    have h := D.mono (f := fun s => s.on A.order)
      (g := fun s => A.F s.word + pairs (Fintype.card α))
      (fun s => add_le_add (A.normal s.word) (max_dist _ _))
    rw [Law.add,Law.const] at h
    exact sub_le_iff_le_add.mpr (t.trans h)
  rw [← bd.2.1]
  exact bd.1 _ _ fun s t => opt_le t

theorem amortize {a b r : ℝ} (hr : 0 ≤ r) (p : Order α) (R : Randomized p) (c : ℝ)
    (h : ∀ s, expected R s ≤ r * OPT p s + c)
    (rounds : ∀ q : Order α, ∃ D, Bound q a b D) : a ≤ r*b := by
  by_contra! e
  obtain ⟨k,hk⟩ := exists_nat_gt ((c + pairs (Fintype.card α)) / (a-r*b))
  have z := (div_lt_iff₀ (sub_pos.mpr e)).mp hk
  obtain ⟨D,t⟩ := repetition rounds p k
  have u := D.mono fun s => h s.word
  rw [Law.add,Law.const,Law.scale] at u
  obtain ⟨v,w⟩ := averaged t R
  linarith only [z,v,u,mul_le_mul_of_nonneg_left w hr]

theorem fixed_size {r : ℝ} (hr : 0 ≤ r) (h : CompetitiveAt population r) : ratio ≤ r := by
  obtain ⟨b,h⟩ := h
  let p : Order (Fin population) := Order.std
  obtain ⟨R,t⟩ := h p
  have n : Fintype.card (Fin population) = 45 * size := by rw [Fintype.card_fin]; rfl
  have hc : linked size (Fintype.card (Fin population)) 0 selected = true := by
    rw [Fintype.card_fin]; exact layout.1
  have u := amortize hr p R b t (one_round (by decide : 0 < size) n hc)
  rw [← numbers.2.1,div_le_iff₀ numbers.1]
  linarith only [u]

theorem main_bound :
    21122753271190593330782447 / 14081713452060972057719641 ≤ rhoStar ∧
    (1500013 : ℝ) / 1000000 < 21122753271190593330782447 / 14081713452060972057719641 ∧
    ∀ r : ℝ, 0 ≤ r → r < 21122753271190593330782447 / 14081713452060972057719641 →
      ¬ CompetitiveAt 45000000000 r := by
  refine ⟨?_,numbers.2.2,fun r hr lt h => lt.not_ge (fixed_size hr h)⟩
  unfold rhoStar
  exact le_csInf ⟨2,two_competitive⟩ (fun r h => fixed_size h.1 (h.2 population))
