module
public import Update.Expansion

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Update
variable {α β γ : Type}

def groupAt (m i : ℕ) : Label :=
  if i < 9*m then 0 else if i < 23*m then 1 else if i < 31*m then 2 else if i < 36*m then 3 else 4

def lo (m : ℕ) (x : Label) :=
  if x = 0 then 0 else if x = 1 then 9*m else if x = 2 then 23*m else if x = 3 then 31*m else 36*m
def hi (m : ℕ) (x : Label) := lo m x + m * units x

theorem group_iff (m i : ℕ) (x : Label) (h : i < 45*m) :
    groupAt m i = x ↔ lo m x ≤ i ∧ i < hi m x := by
  fin_cases x <;> norm_num [hi,lo,units,groupAt] <;> split_ifs <;> norm_num <;> omega
theorem group_mono (m i j : ℕ) (h : i ≤ j) : groupAt m i ≤ groupAt m j := by
  unfold groupAt; split_ifs <;> first | decide | omega

abbrev Chunk := ℕ × ℕ
def linked (m n : ℕ) : ℕ → List Chunk → Bool
  | a, [] => a == n
  | a, (u,v)::cs => a == u && decide (u < v) && decide (v ≤ n) &&
      (groupAt m u == groupAt m (v-1)) && linked m n v cs

def cuts (cs : List Chunk) := ((cs.map Prod.fst).filter fun i => decide (0 < i)).reverse
def loss2 (m : ℕ) (c : Chunk) :=
  touches (groupAt m c.1) * (c.2 - c.1) * (c.2 - c.1 - 1)

theorem linked_cuts (m n u : ℕ) (cs : List Chunk) (h : linked m n u cs = true) :
    (cuts cs).Pairwise (· ≥ ·) ∧ ∀ i ∈ cuts cs, u ≤ i ∧ i ≤ n := by
  unfold cuts
  rw [List.pairwise_reverse]
  simp only [List.mem_reverse]
  induction cs generalizing u with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨a,b⟩ := c
    simp only [linked,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl,ab⟩,bn⟩,_⟩,t⟩ := h
    obtain ⟨s,r⟩ := ih b t
    rw [List.map_cons,List.filter_cons]
    split
    · refine ⟨List.pairwise_cons.mpr ⟨fun j hj => ab.le.trans (r j hj).1,s⟩,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact ⟨le_rfl,ab.le.trans bn⟩
      exact ⟨ab.le.trans (r i hi).1,(r i hi).2⟩
    exact ⟨s,fun i hi => ⟨ab.le.trans (r i hi).1,(r i hi).2⟩⟩

theorem common_chunk {m n u i j : ℕ} {cs : List Chunk}
    (h : linked m n u cs = true) (iu : u ≤ i) (inn : i < n) (jn : j < n) (ju : u ≤ j)
    (e : together (cuts cs).reverse i j) :
    ∃ c ∈ cs, c.1 ≤ i ∧ i < c.2 ∧ c.1 ≤ j ∧ j < c.2 := by
  simp only [cuts,List.reverse_reverse,together,List.mem_filter,List.mem_map,decide_eq_true_eq] at e
  induction cs generalizing u with
  | nil => simp [linked] at h; omega
  | cons c cs ih =>
    obtain ⟨a,b⟩ := c
    simp only [linked,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl,ab⟩,_⟩,_⟩,t⟩ := h
    have ej : i < b ↔ j < b := by
      cases cs with
      | nil => simp [linked] at t; omega
      | cons c cs =>
        obtain ⟨d,k⟩ := c
        simp only [linked,Bool.and_eq_true,beq_iff_eq] at t
        exact e b ⟨⟨(d,k),by simp,t.1.1.1.1.symm⟩,by omega⟩
    by_cases g : i < b
    · exact ⟨_,List.mem_cons_self,iu,g,ju,ej.mp g⟩
    obtain ⟨c,hc,v⟩ := ih t (by omega) (by omega)
      (fun k hk => e k ⟨by obtain ⟨c,hc,rfl⟩ := hk.1; exact ⟨c,List.mem_cons_of_mem _ hc,rfl⟩,hk.2⟩)
    exact ⟨c,List.mem_cons_of_mem _ hc,v⟩

theorem chunk_info {m n u : ℕ} {cs : List Chunk} (h : linked m n u cs = true)
    (c : Chunk) (hc : c ∈ cs) :
    c.1 < c.2 ∧ c.2 ≤ n ∧ ∀ i, c.1 ≤ i → i < c.2 → groupAt m i = groupAt m c.1 := by
  induction cs generalizing u with
  | nil => contradiction
  | cons v cs ih =>
    obtain ⟨a,b⟩ := v
    simp only [linked,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases List.mem_cons.mp hc with rfl|t
    · refine ⟨h.1.1.1.2,h.1.1.2,fun i g f => le_antisymm ?_ (group_mono _ _ _ g)⟩
      rw [h.1.2]
      exact group_mono _ _ _ (by simpa using Nat.le_sub_one_of_lt f)
    exact ih h.2 t

variable [Fintype α]
def grouping (m : ℕ) (p : Order α) (a : α) := groupAt m (pos p a)
def interval (p : Order α) (c : Chunk) := initialSet p c.2 \ initialSet p c.1

theorem interval_size (p : Order α) (c : Chunk) (h : c.1 ≤ c.2) (t : c.2 ≤ Fintype.card α) :
    (interval p c).card = c.2 - c.1 := by
  have sub : initialSet p c.1 ⊆ initialSet p c.2 := by
    simp only [subset_iff,initialSet,mem_filter,mem_univ,true_and]
    exact fun _ u => u.trans_le h
  rw [interval,card_sdiff_of_subset sub,initial_card p t,initial_card p (h.trans t)]

theorem interval_mem (p : Order α) (c : Chunk) (a : α) :
    a ∈ interval p c ↔ c.1 ≤ pos p a ∧ pos p a < c.2 := by
  simp [interval,initialSet,and_comm]

theorem grouping_ok {m : ℕ} (n : Fintype.card α = 45*m) (p : Order α) :
    Width (grouping m p) m ∧ Aligned (grouping m p) p := by
  constructor
  · intro x
    have eq : group (grouping m p) x = interval p (lo m x,hi m x) := by
      ext a
      rw [in_group,interval_mem]
      exact group_iff _ _ _ (n ▸ pos_bound p a)
    have t : hi m x ≤ Fintype.card α := by
      rw [n]
      fin_cases x <;> norm_num [hi,lo,units] <;> omega
    rw [eq,interval_size _ _ (Nat.le_add_right _ _) t,← units_cast]
    simp [hi]
  intro a b h
  apply (pos_lt _ _ _).mp
  exact lt_of_not_ge fun u => h.not_ge (group_mono _ _ _ u)
