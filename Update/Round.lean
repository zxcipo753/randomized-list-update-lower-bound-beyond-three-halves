module
public import Update.Numbers

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}

structure Sample (α : Type) extends Outcome α where
  paidCost : ℝ

def Sample.off (r : Sample α) := r.paidCost + r.word.length

variable [Fintype α]
def Sample.on (r : Sample α) (A : Policy α) :=
  full A r.word + dist oneW (A r.word) r.last

def Bound (p : Order α) (a b : ℝ) (D : Law (Sample α)) :=
  D.Sure (fun r => Run oneW p r.word r.last r.paidCost) ∧
  D.E Sample.off = b ∧
  ∀ A, a + dist oneW (A []) p ≤ D.E fun r => r.on A

theorem one_round {m : ℕ} {cs : List Chunk} (hm : 0 < m) (n : Fintype.card α = 45*m)
    (hc : linked m (Fintype.card α) 0 cs = true) (p : Order α) :
    ∃ D : Law (Sample α), Bound p (massA m cs / 1953000) (massB m cs / 1953000) D := by
  let ks := cuts cs
  have hk : ∀ i ∈ ks, i ≤ Fintype.card α := fun i t => ((linked_cuts _ _ _ _ hc).2 i t).2
  have hr := reset_sure p ks hk
  choose q hq using fun u : Order α =>
    expansion hm (grouping m u) (grouping_ok n u).1 u (grouping_ok n u).2
  let gameAt (u : Order α) := expanded u (grouping m u) (q u)
  let play (v : Outcome α) (r : Row) (z : Coins) : Sample α :=
    ⟨⟨v.word ++ expand v.last (grouping m v.last) r.word,q v.last r z⟩,
      Vreset ks + ((m : ℝ)^2 * r.optimum + Jrow (grouping m v.last) r.word)⟩
  let stage (v : Outcome α) := rows.bind fun r => randomBits.map (play v r)
  refine ⟨(reset p ks).bind stage,?_,?_,?_⟩
  · intro f g t
    apply hr.1
    intro v e
    apply rows_sure
    intro r a
    apply randomBits.mono
    intro z
    exact t (play v r z) (e.app ((hq v.last).1 r a z).1)
  · have off (v : Outcome α) :
        (stage v).E Sample.off = Vreset ks + ((m : ℝ)^2 * 936417440 + J m) / 1953000 +
        (v.word.length + L m / 1953000) := by
      change rows.E (fun r => randomBits.E fun z => (play v r z).off) = _
      simp only [play,Sample.off,List.length_append,Nat.cast_add,Law.const]
      have len := (means (grouping_ok n v.last).1 v.last).1
      rw [Law.add,Law.add,Law.const,(hq v.last).2.2.1,Law.add,Law.const,len]
    change (reset p ks).E (fun v => (stage v).E Sample.off) = _
    simp only [off,Law.add,Law.const,hr.2,massB,ks]
    ring
  intro A
  have h (v : Outcome α) :
      bill oneW A v.word + signed ks.reverse v.last (A v.word) + (v.word.length : ℝ) +
        (((m : ℝ)^2 * 1411755240 + J m + U m / 2 + L m - D m cs) / 1953000) ≤
        (stage v).E fun s => s.on A := by
    have eq : (stage v).E (fun s => s.on A) =
        bill oneW A v.word + v.word.length +
          (gameAt v.last).E (fun s => (s.word.length : ℝ)) +
          (gameAt v.last).E (fun s => bill oneW (shift A v.word) s.word +
            dist oneW (shift A v.word s.word) s.last) := by
      have e (r : Row) (z : Coins) : (play v r z).on A =
          bill oneW A v.word + v.word.length +
          ((expand v.last (grouping m v.last) r.word).length : ℝ) +
          (bill oneW (shift A v.word) (expand v.last (grouping m v.last) r.word) +
            dist oneW (shift A v.word (expand v.last (grouping m v.last) r.word)) (q v.last r z)) := by
        simp only [play,Sample.on,full,List.length_append,Nat.cast_add,bill_app,shift]
        ring
      change rows.E (fun r => randomBits.E (fun z => (play v r z).on A)) = _
      have rE (f : Outcome α → ℝ) : (gameAt v.last).E f =
          rows.E (fun r => randomBits.E fun z =>
            f ⟨expand v.last (grouping m v.last) r.word,q v.last r z⟩) := rfl
      simp only [e,rE,Law.add,Law.const]
    rw [eq]
    have len : (gameAt v.last).E (fun s => (s.word.length : ℝ)) = L m / 1953000 :=
      (hq v.last).2.1
    rw [len]
    have b := (hq v.last).2.2.2 (shift A v.word)
    rw [show shift A v.word [] = A v.word by simp [shift]] at b
    have c := correction_bound v.last (A v.word) hc
    unfold gameAt ks
    linarith only [b,c]
  have r := reset_bound p A ks [] hk (linked_cuts _ _ _ _ hc).1 (by simp)
  have t := (reset p ks).mono h
  apply le_trans _ t
  rw [Law.add,Law.const,Law.add,hr.2]
  have e : signed [] p (A []) = dist oneW (A []) p := by simp [signed,dist,sign,together]
  rw [e,List.append_nil] at r
  unfold massA
  unfold ks at *
  linarith only [r]

def joinSample (s t : Sample α) : Sample α :=
  ⟨⟨s.word ++ t.word,t.last⟩,s.paidCost + t.paidCost⟩

theorem repetition {a b : ℝ} (h : ∀ p : Order α, ∃ D, Bound p a b D)
    (p : Order α) (k : ℕ) : ∃ D, Bound p (k*a) (k*b) D := by
  induction k generalizing p with
  | zero =>
    refine ⟨Law.pure ⟨⟨[],p⟩,0⟩,fun f g t => t _ (.nil _),?_,?_⟩
    · simp [Law.pure,Sample.off]
    · intro A; simp [Law.pure,Sample.on,full]
  | succ k ih =>
    obtain ⟨D,d,e,f⟩ := h p
    choose T t using ih
    refine ⟨D.bind (fun s => (T s.last).map (joinSample s)),?_,?_,?_⟩
    · intro u v g
      apply d
      intro s hs
      apply (t s.last).1
      intro r hr
      exact g (joinSample s r) (hs.app hr)
    · have add (s r : Sample α) : (joinSample s r).off = s.off + r.off := by
        simp only [joinSample,Sample.off,List.length_append,Nat.cast_add]; ring
      change D.E (fun s => (T s.last).E fun r => (joinSample s r).off) = _
      simp only [add,Law.add,Law.const,fun u => (t u).2.1,e,Nat.cast_succ]
      ring
    intro A
    have add (s r : Sample α) : (joinSample s r).on A = full A s.word + r.on (shift A s.word) := by
      simp only [joinSample,Sample.on,full,List.length_append,Nat.cast_add,bill_app,shift]; ring
    have u (s : Sample α) : (k : ℝ)*a + s.on A ≤ (T s.last).E fun r => (joinSample s r).on A := by
      simp only [add,Law.add,Law.const]
      have z := (t s.last).2.2 (shift A s.word)
      rw [show shift A s.word [] = A s.word by simp [shift]] at z
      conv_lhs => unfold Sample.on
      linarith only [z]
    apply le_trans _ (D.mono u)
    rw [Law.add,Law.const,Nat.cast_succ]
    linarith only [f A]

theorem max_dist (p q : Order α) : dist oneW p q ≤ pairs (Fintype.card α) := by
  rw [← card_univ,← pairs_count]
  refine charge_mono (fun _ => zero_le_one) fun a b _ => ?_
  simpa [ind] using gap_le (p.lt a b) (q.lt a b)
