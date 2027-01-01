import GeneralDeltaIP.Paper3.StrandsSuffix

/-!
# Ordered circuits through a one-label interface
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


variable {E : Type}

def band (C : ℕ → Set E) (a b : ℕ) : Set E := {x | ∃ i, a ≤ i ∧ i < b ∧ x ∈ C i}

structure Ordered (U : Rank E) (C : ℕ → Set E) (e : E) (d : ℕ) : Prop where
  circuit : ∀ i < d, Circuit U (C i)
  apart : ∀ i < d, ∀ j < d, i ≠ j → Disjoint (C i) (C j)
  avoid : ∀ i < d, e ∉ C i
  split : ∀ j ≤ d, overlap U (band C 0 j) (insert e (band C j d)) ≤ 1

section

variable {E : Type} {C : ℕ → Set E} {i j a b c d : ℕ}

theorem band_subset (ha : a ≤ c) (hb : d ≤ b) : band C c d ⊆ band C a b := by
  rintro x ⟨k,hk,hk',hx⟩
  exact ⟨k,ha.trans hk,hk'.trans_le hb,hx⟩

theorem in_band (ha : a ≤ i) (hb : i < b) : C i ⊆ band C a b :=
  fun _ hx ↦ ⟨i,ha,hb,hx⟩

theorem band_nil (C : ℕ → Set E) (h : b ≤ a) : band C a b = ∅ := by
  ext x
  simp only [band,Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
  rintro ⟨k,_,_,_⟩
  omega

theorem band_join (C : ℕ → Set E) (ab : a ≤ b) (bc : b ≤ c) :
    band C a b ∪ band C b c = band C a c := by
  refine Set.Subset.antisymm (Set.union_subset (band_subset le_rfl bc)
    (band_subset ab le_rfl)) ?_
  rintro x ⟨k,hk,hk',hx⟩
  rcases lt_or_ge k b with h|h
  · exact Or.inl ⟨k,hk,h,hx⟩
  · exact Or.inr ⟨k,h,hk',hx⟩

variable {U : Rank E} {S T X Y : Set E}

theorem overlap_comm (U : Rank E) (S T : Set E) : overlap U S T = overlap U T S := by
  rw [overlap,overlap,add_comm,Set.union_comm]

variable [Fintype E]

theorem overlap_right (U : Rank E) (S T : Set E) : overlap U S T ≤ rk U T := by
  have := Rank.mono U (show S ⊆ S ∪ T from Set.subset_union_left)
  unfold overlap
  omega

theorem mono_left (U : Rank E) (T : Set E) (s : S ⊆ X) :
    overlap U S T ≤ overlap U X T := by
  have := U.gain T s
  unfold overlap
  omega

theorem overlap_mono (U : Rank E) (s : S ⊆ X) (t : T ⊆ Y) :
    overlap U S T ≤ overlap U X Y := by
  apply (mono_left U _ s).trans
  rw [overlap_comm,overlap_comm U X Y]
  exact mono_left U _ t

theorem overlap_pin (U : Rank E) (X Y S : Set E) :
    overlap (center U S) X Y + overlap U S Y = overlap U (S ∪ X) Y := by
  have p := pin_rank U S X
  have q := pin_rank U S Y
  have r := pin_rank U S (X ∪ Y)
  rw [Set.union_comm] at p q
  rw [Set.union_comm _ S,← Set.union_assoc] at r
  have := Rank.add (center U S) X Y
  have := Rank.add U S Y
  have := Rank.add U (S ∪ X) Y
  unfold overlap
  omega

theorem overlap_zero_iff (U : Rank E) (S T : Set E) :
    overlap U S T = 0 ↔ rk U (S ∪ T) = rk U S + rk U T := by
  have := Rank.add U S T
  unfold overlap
  omega

theorem nullity_mono (U : Rank E) : Monotone (nullity U) := by
  intro S T h
  have size := Set.ncard_inter_add_ncard_sdiff_eq_ncard T S
  rw [Set.inter_eq_right.mpr h] at size
  have gain := Rank.add U S (T \ S)
  rw [Set.union_sdiff_cancel h] at gain
  have := Rank.card U (T \ S)
  unfold nullity
  omega

end

section

variable {E : Type} {U V : Rank E} {A B X D : Set E} {e f : E} {C : ℕ → Set E} {d j : ℕ}

theorem Compresses.lift (h : Compresses U V A B f) (c : Circuit V X) (sub : X ⊆ B) :
    Circuit U X := by
  refine ⟨by rw [← h.keep X sub]; exact c.dep,fun Y hy ↦ ?_⟩
  rw [← h.keep Y (hy.1.trans sub)]
  exact c.minimal Y hy

def appendAt (C : ℕ → Set E) (d : ℕ) (D : Set E) : ℕ → Set E :=
  fun i ↦ if i < d then C i else D

theorem early_band (C : ℕ → Set E) (D : Set E) (h : j ≤ d) :
    band (appendAt C d D) 0 j = band C 0 j := by
  ext x
  constructor
  · rintro ⟨i,lo,hi,hx⟩
    exact ⟨i,lo,hi,by simpa [appendAt,hi.trans_le h] using hx⟩
  · rintro ⟨i,lo,hi,hx⟩
    exact ⟨i,lo,hi,by simpa [appendAt,hi.trans_le h] using hx⟩

theorem late_band (C : ℕ → Set E) (D : Set E) (h : j ≤ d) :
    band (appendAt C d D) j (d+1) = D ∪ band C j d := by
  ext x
  constructor
  · rintro ⟨i,lo,hi,hx⟩
    by_cases lt : i < d
    · exact Or.inr ⟨i,lo,lt,by simpa [appendAt,lt] using hx⟩
    · exact Or.inl (by simpa [appendAt,lt] using hx)
  · rintro (hx|⟨i,lo,hi,hx⟩)
    · exact ⟨d,h,Nat.lt_succ_self d,by simpa [appendAt] using hx⟩
    · exact ⟨i,lo,Nat.lt_succ_of_lt hi,by simpa [appendAt,hi] using hx⟩

theorem appendMarked [Fintype E] (old : Ordered V C f d) (circ : Circuit U D)
    (avoid : e ∉ D) (dis : Disjoint (insert e D) B) (h : Compresses U V (insert e D) B f)
    (sub : ∀ i < d, C i ⊆ B) : Ordered U (appendAt C d D) e (d+1) := by
  have sep (i) (hi : i < d) : Disjoint D (C i) :=
    dis.mono (Set.subset_insert _ _) (sub i hi)
  have inside {a b : ℕ} (hb : b ≤ d) : band C a b ⊆ B := by
    rintro x ⟨i,_,hi,hx⟩
    exact sub i (hi.trans_le hb) hx
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    unfold appendAt
    split
    · exact h.lift (old.circuit i ‹_›) (sub i ‹_›)
    · exact circ
  · intro i hi j hj neq
    unfold appendAt
    split <;> split
    · exact old.apart i ‹_› j ‹_› neq
    · exact (sep i ‹_›).symm
    · exact sep j ‹_›
    · omega
  · intro i _
    unfold appendAt
    split
    · exact fun he ↦ Set.disjoint_left.mp dis (Set.mem_insert _ _) (sub i ‹_› he)
    · exact avoid
  · intro j hj
    rcases lt_or_eq_of_le hj with lt|rfl
    · have le : j ≤ d := Nat.le_of_lt_succ lt
      rw [early_band C D le,late_band C D le,← Set.insert_union,
        ← h.read _ (inside le) _ (inside le_rfl)]
      exact old.split j le
    · rw [band_nil _ le_rfl,show insert e (∅ : Set E) = {e} by ext; simp]
      exact (overlap_right _ _ _).trans ((Rank.card _ _).trans_eq (Set.ncard_singleton _))

end

def OrderedCircuits (n q d : ℕ) :=
  ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (U : Rank E) (G : Set E) (e : E),
      ClassOn n q U G → e ∈ G → r ≤ nullity U G →
      ∃ C : ℕ → Set E, Ordered U C e d ∧ ∀ i < d, C i ⊆ G

theorem orderedCircuits {n q : ℕ} (d : ℕ) (hn : 1 ≤ n) : OrderedCircuits n q d := by
  induction d with
  | zero =>
    refine ⟨0,fun U G e _ _ _ ↦ ⟨fun _ ↦ ∅,?_,by simp⟩⟩
    refine ⟨by simp,by simp,by simp,?_⟩
    intro j hj
    rw [band_nil _ (Nat.zero_le _)]
    exact (overlap_right _ _ _).trans ((Rank.card _ _).trans (by simp))
  | succ d ih =>
    obtain ⟨a,prev⟩ := ih
    obtain ⟨k,hk,sparse⟩ := sparseSuffix (q := q) a hn
    obtain ⟨r,select⟩ := selectCircuit (q := q) hn hk
    refine ⟨max r (4*(a+1)),?_⟩
    intro E _ U G e exc mem big
    obtain ⟨C,cg,circ,avoid,low,small⟩ := select U G e exc mem (le_of_max_le_left big)
    have ag := Set.insert_subset mem cg
    obtain ⟨B,bg,dis,large,thin⟩ :=
      sparse U G (insert e C) exc.1 ag (le_of_max_le_right big) low small
    obtain ⟨V,f,omits,h,wide⟩ :=
      compress_mark exc ag bg (Set.insert_nonempty _ _) dis thin
    obtain ⟨L,list,sub⟩ := prev V _ f omits (Set.mem_insert _ _) (large.trans wide)
    have inside (i) (hi : i < d) : L i ⊆ B := by
      intro x hx
      exact (Set.mem_insert_iff.mp (sub i hi hx)).resolve_left
        (fun eq ↦ list.avoid i hi (eq ▸ hx))
    refine ⟨_,appendMarked list circ avoid dis h inside,?_⟩
    intro i _
    unfold appendAt
    split
    · exact (inside i ‹_›).trans bg
    exact cg

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
