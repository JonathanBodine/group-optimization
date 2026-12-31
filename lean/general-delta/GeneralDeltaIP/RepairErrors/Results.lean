import GeneralDeltaChallenges.RepairCopies
import GeneralDeltaIP.RepairTransport.Results

/-! # Errors of the first prediction on a clean section -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

variable {f : I → Bits I} [Fintype I]

theorem error_union (idn : IdentityRows U D f) (large : Large U O 3) (sub : S ⊆ D)
    (same : manyEqual f S A) {i j} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    (y : Bits I) :
    2 ≤ ((support (f i - y) ∩ ((O \ D) \ A)) ∪
        (support (f j - y) ∩ ((O \ D) \ A))).ncard := by
  let F (k) := support (f k - y) ∩ ((O \ D) \ A)
  have a := idn.2 i (sub hi)
  have b := idn.2 j (sub hj)
  have nz : f i - f j ≠ 0 := by
    intro eq
    have clash := congrFun (sub_eq_zero.mp eq) i
    simp [a.2 i (sub hi),b.2 i (sub hi),ne] at clash
  have l := large _ (U.sub_mem a.1 b.1) nz
  have incl : support (f i - f j) ∩ O ⊆ ({i,j} : Set I) ∪ (F i ∪ F j) := by
    rintro e ⟨hit,ho⟩
    by_cases d : e ∈ D
    · left
      by_contra h
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at h
      apply hit
      simp [a.2 e d,b.2 e d,h.1,h.2]
    right
    have off : e ∉ A := fun m ↦ hit (sub_eq_zero.mpr (same i hi j hj e m))
    by_cases c : f i e = y e
    · exact .inr ⟨sub_ne_zero.mpr (fun eq ↦ hit (sub_eq_zero.mpr (c.trans eq.symm))),⟨ho,d⟩,off⟩
    exact .inl ⟨sub_ne_zero.mpr c,⟨ho,d⟩,off⟩
  have h := (size_le incl).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_pair ne] at h
  change 2 ≤ (F i ∪ F j).ncard
  omega

theorem error_distinct (idn : IdentityRows U D f) (large : Large U O 3)
    (sub : S ⊆ D) (same : manyEqual f S A) (many : 1 < S.ncard)
    (small : ∀ i ∈ S, size ((O \ D) \ A) (f i - y) ≤ 1) :
    ∃ g : I → I, Set.InjOn g S ∧ ∀ i ∈ S, support (f i - y) ∩ ((O \ D) \ A) = {g i} := by
  obtain ⟨i0,_⟩ := Set.nonempty_of_ncard_ne_zero (show S.ncard ≠ 0 by omega)
  let _ : Nonempty I := ⟨i0⟩
  let F (k) := support (f k - y) ∩ ((O \ D) \ A)
  have eq (i) (hi : i ∈ S) : ∃ e, F i = {e} := by
    obtain ⟨j,hj,ne⟩ : ∃ j ∈ S, i ≠ j := by
      by_contra! h
      have inc : S ⊆ {i} := fun j hj ↦ (h j hj).symm
      have := Set.ncard_le_ncard inc
      rw [Set.ncard_singleton] at this
      omega
    apply Set.ncard_eq_one.mp
    have count := (error_union idn large sub same hi hj ne y).trans (Set.ncard_union_le _ _)
    exact le_antisymm (small i hi) (by
      change 2 ≤ (F i).ncard + (F j).ncard at count
      have : (F j).ncard ≤ 1 := small j hj
      omega)
  choose! g v using eq
  refine ⟨g,?_,v⟩
  intro i hi j hj sameg
  by_contra ne
  have count : 2 ≤ (F i ∪ F j).ncard := error_union idn large sub same hi hj ne y
  rw [v i hi,v j hj,sameg,Set.union_self,Set.ncard_singleton] at count
  omega

theorem common_hit (idn : IdentityRows U D f) (large : Large U O 3)
    (sub : S ⊆ D) (same : manyEqual f S A) (many : 1 < S.ncard)
    (small : ∀ i ∈ S, size ((O \ D) \ A) (f i - y) ≤ 1)
    (zero : ∀ i ∈ S, (∀ e ∈ A, f i e = 0) → y = 0) :
    ∃ p ∈ A, ∀ i ∈ S, f i p = 1 := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show S.ncard ≠ 0 by omega)
  have a := idn.2 i (sub hi)
  have nz : f i ≠ 0 := by
    intro eq
    have clash := a.2 i (sub hi)
    simp [eq] at clash
  obtain ⟨p,hp,hit⟩ : ∃ p ∈ A, f i p ≠ 0 := by
    by_contra! hz
    have h := small i hi
    rw [zero i hi hz,sub_zero] at h
    have inc : support (f i) ∩ O ⊆ {i} ∪ (support (f i) ∩ ((O \ D) \ A)) := by
      rintro e ⟨he,ho⟩
      by_cases d : e ∈ D
      · exact .inl (by_contra fun ne ↦ he ((a.2 e d).trans (ite_eq_right (show e ≠ i from ne))))
      exact .inr ⟨he,⟨ho,d⟩,fun ha ↦ he (hz e ha)⟩
    have count := (size_le inc).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_singleton] at count
    have := large _ a.1 nz
    unfold size at *
    omega
  exact ⟨p,hp,fun j hj ↦ (same j hj i hi p hp).trans (bit_one hit)⟩

end GroupOptimization.GeneralDeltaIP.PairRepair
