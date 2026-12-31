import GeneralDeltaIP.SignalParity.Sum

/-! # Every signal list is active and has one copy

First test a putative repeated list at a zero bit. Both light words
would agree at this bit, so neither can use it without losing too much
support. With full support, even length forces each light piece to
have weight two. The total parity test then rules out every repeat.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function Finset
open scoped Classical

namespace SignalParity

variable {J : Type} [Fintype J] {z t : Bits J}

omit [Fintype J] in
theorem covered (z t : Bits J) :
    support z ⊆ support t ∪ support (z+t) := by
  intro i hi
  by_cases h : t i = 0
  · exact .inr (by simpa [mem_support,h] using hi)
  exact .inl h

theorem outside (heavy : 3 ≤ wt z) {j : J} (off : z j = 0)
    (small : wt t ≤ 2) (rest : wt (z+t) ≤ 2) : t j = 0 := by
  by_contra nz
  have both : j ∈ support t ∩ support (z+t) :=
    ⟨nz,by simp [mem_support,off,nz]⟩
  have high := Set.ncard_le_ncard (Set.insert_subset (Or.inl both.1) (covered z t))
  rw [Set.ncard_insert_of_notMem (show j ∉ support z from fun n ↦ n off)] at high
  have pos := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr both)
  rw [Set.ncard_singleton] at pos
  have sum := Set.ncard_union_add_ncard_inter (support t) (support (z+t))
  unfold wt at *
  omega

theorem parity_even (even : Even (wt t)) : parity Set.univ t = 0 := by
  have eq : parity Set.univ t = ∑ i, t i := by simp [parity]
  rw [eq,Pair.sum_eq_support_card,Nat.card_coe_set_eq]
  obtain ⟨r,hr⟩ := even
  unfold wt at hr
  rw [hr,Nat.cast_add,double_zero]

end SignalParity

open SignalParity in
theorem singleCopies_of_split (split : SplitCopy) : SingleCopies := by
  intro K X D J _ _ _ _ B q h p v z test iso even
  have full (j : J) : z j ≠ 0 := by
    obtain ⟨d,rfl⟩ := test.onto j
    by_cases alone : ∀ e, p e = p d → e = d
    · exact singleton test iso alone
    push Not at alone
    obtain ⟨e,he,ne⟩ := alone
    intro off
    have bad := force split test iso ne.symm he.symm (LinearMap.proj (p d)) off
      (fun _ ↦ outside iso.heavy off)
    change (Pi.single (p d) 1 : Bits J) (p d) = 0 at bad
    simp at bad
  have size : wt z = Fintype.card J := by
    have eq : support z = Set.univ := Set.eq_univ_of_forall full
    rw [wt,eq,Set.ncard_univ,Nat.card_eq_fintype_card]
  have ez : Even (wt z) := size.symm ▸ even
  have large : 4 ≤ wt z := by
    obtain ⟨r,hr⟩ := ez
    have := iso.heavy
    omega
  have small (t : Bits J) (ht : wt t ≤ 2) (rest : wt (z+t) ≤ 2) :
      parity Set.univ t = 0 := by
    have le : wt z ≤ wt t + wt (z+t) :=
      (Set.ncard_le_ncard (covered z t)).trans (Set.ncard_union_le _ _)
    exact parity_even ⟨1,by omega⟩
  refine ⟨?_,full⟩
  intro d e same
  by_contra ne
  have bad := force split test iso ne same (parity Set.univ) (parity_even ez) small
  simp [parity_single] at bad

end GroupOptimization.GeneralDeltaIP.Relations
