import GeneralDeltaChallenges.ManyCorners
import GeneralDeltaIP.CubeReturn.Results
import GeneralDeltaIP.CubeDegree.Results
import GeneralDeltaIP.DifferenceBlocks.Results
import Mathlib.Data.Fintype.Pi

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

variable {K V J : Type} [AddCommGroup K] [DecidableEq V] [DecidableEq J]
  {B : Finset V} {U : Finset J} {d : ℕ} {t : J → Tile V (Fin d)}

omit [DecidableEq V] in
theorem Degree.zsmul {f : Finset V → K} (hf : Degree d f) (n : ℤ) :
    Degree d (fun X ↦ n • f X) := by
  obtain ⟨w, hw, law⟩ := hf
  refine ⟨fun Y ↦ n • w Y, fun Y h ↦ by simp [hw Y h], ?_⟩
  intro X
  simp only [law, evaluate, Finset.smul_sum]

private def corner (B : Finset V) (U : Finset J) (t : J → Tile V (Fin d))
    (A : Finset (Fin d)) (X : Finset J) :=
  B \ (X ∩ U).biUnion fun i ↦ (t i).cut A

/-- Disjoint whole tiles ensure that each physical bit depends on at most one switch. -/
private theorem unaryCorner
    (apart : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (t i).whole (t j).whole)
    (A : Finset (Fin d)) : UnaryMap (corner B U t A) := by
  intro v
  let R := U.filter fun i ↦ v ∈ (t i).cut A
  refine ⟨R, card_le_one.mpr ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨iu, vi⟩ := mem_filter.mp hi
    obtain ⟨ju, vj⟩ := mem_filter.mp hj
    by_contra ne
    exact disjoint_left.mp (apart i iu j ju ne) ((t i).cut_sub A vi) ((t j).cut_sub A vj)
  intro X Y same
  have test (Z : Finset J) : v ∈ corner B U t A Z ↔ v ∈ B ∧ ¬ ∃ i ∈ R, i ∈ Z := by
    simp only [corner, mem_sdiff, mem_biUnion, mem_inter, R, mem_filter]
    grind
  rw [test, test]
  exact and_congr_right fun _ ↦ not_congr (exists_congr fun i ↦ and_congr_right (same i))

omit [DecidableEq V] [DecidableEq J] in
private theorem constant_zero (pos : 0 < d) (a : K) :
    alternating (univ : Finset (Fin d)) (fun _ ↦ a) = 0 :=
  alternating_cancel (mem_univ (⟨0, pos⟩ : Fin d)) _ (fun _ _ ↦ rfl)

private theorem singleCorner {f : Finset V → K} (df : Degree d f) {i : J}
    (hi : i ∈ U) (h : (t i).Good B f) :
    alternating univ (fun A ↦ f (corner B U t A {i})) ≠ 0 := by
  have sub (j) : (t i).slots j ⊆ B \ (t i).common :=
    subset_sdiff.mpr ⟨h.slot_sub j, (h.free j).symm⟩
  have eq : alternating univ (fun A ↦ f (corner B U t A {i})) = top f (t i).slots := by
    rw [← anchorFree (by simpa using df : Degree (Fintype.card (Fin d)) f) h.apart sub]
    apply alternating_congr
    intro A _
    apply congrArg f
    rw [corner, inter_eq_left.mpr (singleton_subset_iff.mpr hi)]
    ext x
    simp [Tile.cut, and_assoc]
  exact eq ▸ h.active

theorem manyCorners : ManyCorners := by
  intro K G _ _ _ _ p q d e pos cop kp gq
  have kill (z : Finset (Fin d) → G) : q • z = 0 := funext fun i ↦ gq (z i)
  obtain ⟨k, choose⟩ := separate K (Finset (Fin d) → G) p q (max d e) cop kp kill
  refine ⟨k+1, Nat.succ_pos _, ?_⟩
  intro V J _ _ _ B f g a U t count df dg good apart fixed
  let H (X : Finset J) := alternating univ (fun A ↦ f (corner B U t A X))
  let Z (X : Finset J) (A : Finset (Fin d)) := g (corner B U t A X)
  have first : Degree d H := by
    exact Degree.sum (s := (univ : Finset (Fin d)).powerset)
      (f := fun A X ↦ (-1 : ℤ)^A.card • f (corner B U t A X))
      (fun A _ ↦ (substitution df (unaryCorner apart A)).zsmul _)
  have second : Degree e Z :=
    Degree.pi (f := fun A X ↦ g (corner B U t A X)) (fun A ↦ substitution dg (unaryCorner apart A))
  have zero : H ∅ = 0 := by simpa [H, corner] using constant_zero pos (f B)
  have different (i : J) (hi : i ∈ U) : H {i} ≠ H ∅ := by
    rw [zero]
    exact singleCorner df hi (good i hi)
  obtain ⟨X, sub, same, ne⟩ := choose U (by omega) H Z (first.weaken (le_max_left _ _))
    (second.weaken (le_max_right _ _)) different
  have flat (A : Finset (Fin d)) : f (corner B U t A X) = a := by
    have law := congrFun same A
    simp [Z, corner, inter_eq_left.mpr sub] at law
    rw [corner, inter_eq_left.mpr sub]
    exact fixed A X sub law
  apply ne
  rw [zero]
  simpa only [H, flat] using constant_zero pos a

end GroupOptimization.GeneralDeltaIP.PolyHit
