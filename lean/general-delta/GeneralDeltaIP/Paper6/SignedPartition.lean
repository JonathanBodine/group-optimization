import GeneralDeltaIP.Paper6.SignedRaw

/-! # Packing across signed connected components -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Signed

open Matrix Polyhedra Finset Function Module Gain.Reading Stable.Clause Cap
open scoped Classical

variable {t m c : ℕ} {A : Mat ℤ m t} {B : Fin c → Finset (Fin t)} {p : Fin c → ℕ}
  (h : Components A B)

def idx (j : Fin t) : Fin c := (h.unique j).exists.choose

theorem idx_mem (j : Fin t) : j ∈ B (idx h j) := (h.unique j).exists.choose_spec

theorem idx_eq {j : Fin t} {i : Fin c} (hj : j ∈ B i) : idx h j = i :=
  (h.unique j).unique (idx_mem h j) hj

theorem idx_link {i j} (e : (physical A).ban i j) : idx h i.1 = idx h j.1 :=
  (idx_eq h ((h.closed _ i j e).mp (idx_mem h _))).symm

include h in
theorem localBad {S : Finset (Fin t)} (bad : ¬ Balanced (physical A) S) :
    ∃ i, ¬ Balanced (physical A) (S ∩ B i) := by
  by_contra! good
  choose color ok using good
  apply bad
  refine ⟨fun i ↦ color (idx h i) i,?_⟩
  intro i j hi hj e
  have eq := idx_link h e
  dsimp only
  rw [← eq]
  exact ok _ i j (mem_inter.mpr ⟨hi,idx_mem h _⟩)
    (mem_inter.mpr ⟨hj,(h.closed _ i j e).mp (idx_mem h _)⟩) e

include h in
theorem pack_sum (q : ∀ i, Maximum A (B i) (p i)) : Maximum A univ (∑ i, p i) := by
  constructor
  · choose P hP using fun i ↦ (q i).1
    let e : Fin (∑ i, p i) ≃ Σ i, Fin (p i) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp)).symm
    refine ⟨fun j ↦ P (e j).1 (e j).2,?_,fun i ↦ ⟨subset_univ _,((hP _).2 _).2⟩⟩
    have inj (i j : Σ k, Fin (p k)) (v) (hi : v ∈ P i.1 i.2) (hj : v ∈ P j.1 j.2) :
        i = j := by
      rcases i with ⟨a,i⟩
      rcases j with ⟨b,j⟩
      have eq : a = b := (h.unique v).unique (((hP _).2 _).1 hi) (((hP _).2 _).1 hj)
      subst b
      have eq : i = j := by_contra fun ne ↦ disjoint_left.mp ((hP _).1 ne) hi hj
      rw [eq]
    intro i j ne
    exact disjoint_left.mpr fun v hi hj ↦ ne (e.injective (inj _ _ v hi hj))
  intro r P z
  choose f bad using fun j ↦ localBad h (z.2 j).2
  have bound (i : Fin c) : Fintype.card {j // f j = i} ≤ p i := by
    let e := (Fintype.equivFin {j // f j = i}).symm
    refine (q i).2 (fun j ↦ P (e j).val ∩ B i) ⟨?_,?_⟩
    · intro a b ne
      exact Disjoint.mono inter_subset_left inter_subset_left
        (z.1 (fun eq ↦ ne (e.injective (Subtype.ext eq))))
    intro j
    refine ⟨inter_subset_right,?_⟩
    simpa only [(e j).property] using bad (e j).val
  rw [← Fintype.card_fin r,Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm,
    Fintype.card_sigma]
  exact Finset.sum_le_sum fun i _ ↦ bound i

end GroupOptimization.GeneralDeltaIP.Paper.S6.Signed
