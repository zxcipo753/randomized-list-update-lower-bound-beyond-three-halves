module
public import Update.Law

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}

def price (u v i j : Prop) (z : ℝ) :=
  if u then (if v then 3/2 else 0) + ind (¬ i)
  else if v then 1/2 + ind i else z * gap i j

def pairE (a b : α) (p : Order α) (l : List α) (z : ℝ) (A : Policy α) :=
  (block p l).E fun r => toll a b A r.word + z * gap ((A r.word).lt a b) (r.last.lt a b)

theorem pairE_step (a b x : α) (p : Order α) (l : List α) (z : ℝ) (A : Policy α) :
    pairE a b p (x::l) z A =
    (toll a b A [x] + pairE a b p l z (shift A [x]) +
    (toll a b A [x,x,x] + pairE a b (front p x) l z (shift A [x,x,x]))) / 2 := by
  unfold pairE
  rw [block_E]
  simp only [prepend,toll_app,add_assoc,Law.add,Law.const,shift]

theorem price_lip (u v i k j : Prop) (z : ℝ) (hz : z = 1 ∨ z = -1) :
    price u v i j z ≤ gap i k + price u v k j z := by
  rcases hz with rfl|rfl <;> by_cases a : u <;> by_cases b : v <;>
    by_cases c : i <;> by_cases d : k <;> by_cases e : j <;>
    norm_num [price,gap,ind,a,b,c,d,e]

set_option maxHeartbeats 1000000
theorem first_a (a b : α) (ab : a ≠ b) (A : Policy α) (v : Prop) (z : ℝ)
    (hz : z = if v then 1 else -1) :
    price True v ((A []).lt a b) True z ≤
    (toll a b A [a] + price False v ((A [a]).lt a b) True z +
    (toll a b A [a,a,a] + price False v ((A [a,a,a]).lt a b) True z)) / 2 := by
  subst z
  simp only [toll,shift,List.cons_append,List.nil_append,add_zero]
  generalize (A []).lt a b = i
  generalize (A [a]).lt a b = j
  generalize (A [a,a]).lt a b = k
  generalize (A [a,a,a]).lt a b = l
  by_cases e : v <;> by_cases f : i <;> by_cases g : j <;> by_cases h : k <;> by_cases t : l <;>
    norm_num [fee,price,gap,ind,ab,e,f,g,h,t]

theorem first_b (a b : α) (ab : a ≠ b) (A : Policy α) :
    price False True ((A []).lt a b) True 1 ≤
    (toll a b A [b] + price False False ((A [b]).lt a b) True 1 +
    (toll a b A [b,b,b] + price False False ((A [b,b,b]).lt a b) False 1)) / 2 := by
  simp only [toll,shift,List.cons_append,List.nil_append,add_zero]
  generalize (A []).lt a b = i
  generalize (A [b]).lt a b = j
  generalize (A [b,b]).lt a b = k
  generalize (A [b,b,b]).lt a b = l
  by_cases f : i <;> by_cases g : j <;> by_cases h : k <;> by_cases t : l <;>
    norm_num [fee,price,gap,ind,Ne.symm ab,f,g,h,t]

theorem sorted_tail {p : Order α} {x : α} {l : List α} (h : (x::l).Pairwise p.lt) :
    l.Pairwise (front p x).lt := by
  obtain ⟨a,b⟩ := List.pairwise_cons.mp h
  refine b.imp_of_mem ?_
  intro i j _ hj g
  have ne : i ≠ j := fun e => p.irr j (e ▸ g)
  exact (front_lt p x i j ne).mpr (.inr ⟨fun e => p.irr j (e ▸ a j hj),g⟩)

theorem pair_ind (a b : α) (ab : a ≠ b) (p : Order α) (l : List α)
    (sort : l.Pairwise p.lt) (pos : a ∈ l ∨ b ∈ l → p.lt a b)
    (z : ℝ) (hz : z = 1 ∨ z = -1) (ha : a ∈ l → z = if b ∈ l then 1 else -1)
    (hb : b ∈ l → z = 1) (A : Policy α) :
    price (a ∈ l) (b ∈ l) ((A []).lt a b) (p.lt a b) z ≤ pairE a b p l z A := by
  induction l generalizing p A with
  | nil => simp [price,pairE,block,Law.pure,toll]
  | cons x l ih =>
    rw [pairE_step]
    have hx := (List.pairwise_cons.mp sort).1
    have nh : x ∉ l := fun h => p.irr x (hx x h)
    have hs := (List.pairwise_cons.mp sort).2
    have ht := sorted_tail sort
    by_cases xa : x = a
    · subst x
      have u := pos (by simp)
      have v := (front_lt p a a b ab).mpr (.inl rfl)
      have g := ih p hs (fun _ => u) (by simp [nh]) (fun h => hb (by simp [h])) (shift A [a])
      have f := ih (front p a) ht (fun _ => v) (by simp [nh]) (fun h => hb (by simp [h])) (shift A [a,a,a])
      have e := ha (by simp)
      simp only [List.mem_cons,Ne.symm ab,false_or] at e
      simp only [List.mem_cons,true_or,Ne.symm ab,false_or,nh,u,v,shift,List.append_nil] at g f ⊢
      exact (first_a a b ab A (b ∈ l) z (by split_ifs at * <;> assumption)).trans (div_le_div_of_nonneg_right
        (add_le_add (add_le_add le_rfl g) (add_le_add le_rfl f)) (by norm_num))
    by_cases xb : x = b
    · subst x
      have u := pos (by simp)
      have v : ¬(front p b).lt a b := by simp [front_lt p b a b ab,xa]
      have na : a ∉ l := fun h => p.asymm u (hx a h)
      have e := hb (by simp)
      subst z
      have g := ih p hs (fun _ => u) (by simp [na]) (by simp) (shift A [b])
      have f := ih (front p b) ht (by simp [nh,na]) (by simp [na]) (by simp) (shift A [b,b,b])
      simp only [List.mem_cons,ab,false_or,true_or,na,nh,u,v,shift,List.append_nil] at g f ⊢
      exact (first_b a b ab A).trans (div_le_div_of_nonneg_right
        (add_le_add (add_le_add le_rfl g) (add_le_add le_rfl f)) (by norm_num))
    simp only [List.mem_cons,Ne.symm xa,Ne.symm xb,false_or] at pos ha hb ⊢
    have e : (front p x).lt a b = p.lt a b := by simp [front_lt p x a b ab,xa,xb]
    have g := ih p hs pos ha hb (shift A [x])
    have f := ih (front p x) ht (by rw [e]; exact pos) ha hb (shift A [x,x,x])
    rw [e] at f
    have t (s : List α) := (price_lip (a ∈ l) (b ∈ l) ((A []).lt a b)
      ((A s).lt a b) (p.lt a b) z hz).trans (add_le_add (toll_gap a b A s) le_rfl)
    change price _ _ ((A [x]).lt a b) _ _ ≤ _ at g
    change price _ _ ((A [x,x,x]).lt a b) _ _ ≤ _ at f
    linarith only [g,f,t [x],t [x,x,x]]

theorem pair (a b : α) (p : Order α) (l : List α) (sort : l.Pairwise p.lt)
    (ab : p.lt a b) (A : Policy α) :
    (a ∈ l → b ∈ l → 3 / 2 + gap ((A []).lt a b) (p.lt a b) ≤ pairE a b p l 1 A) ∧
    (a ∈ l → b ∉ l → gap ((A []).lt a b) (p.lt a b) ≤ pairE a b p l (-1) A) ∧
    (a ∉ l → b ∉ l → ∀ s : List α,
      |gap ((A s).lt a b) (p.lt a b) - gap ((A []).lt a b) (p.lt a b)| ≤ toll a b A s) := by
  have ne : a ≠ b := fun e => p.irr b (e ▸ ab)
  refine ⟨fun u v => ?_,fun u v => ?_,fun _ _ s => ?_⟩
  · simpa [price,u,v,gap,ab] using pair_ind a b ne p l sort (fun _ => ab) 1
      (.inl rfl) (by simp [v]) (by simp) A
  · simpa [price,u,v,gap,ab] using pair_ind a b ne p l sort (fun _ => ab) (-1)
      (.inr rfl) (by simp [v]) (by simp [v]) A
  · apply le_trans _ (toll_gap _ _ _ _)
    by_cases i : (A s).lt a b <;> by_cases j : (A []).lt a b <;> norm_num [gap,ab,ind,i,j]
