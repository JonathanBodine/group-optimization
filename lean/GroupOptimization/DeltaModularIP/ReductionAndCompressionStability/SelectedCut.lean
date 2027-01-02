import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.LiftCut
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.SelectedCutHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

private theorem selectedCut_aux_either {U : BinarySpace E} {R D : Set E}
    (simpR : Simplification U R) (shown : Shared.Wing.Shows U D Set.univ)
    (X : Set R) : Determines U X D ∨ Determines U Xᶜ D := by
  have opposite {S : Set R} {x y : E → ZMod 2} (hx : x ∈ U) (hy : y ∈ U)
      (left : ∀ i ∈ S, x i.val = 0) (right : ∀ i ∈ Sᶜ, y i.val = 0)
      (k : E) (ne : x k ≠ 0) : y k = 0 := by
    obtain ⟨j, hj, eq⟩ := (simpR.cover k).resolve_left (fun h ↦ ne (h x hx))
    exact (eq y hy).trans (right ⟨j, hj⟩ fun mem ↦ ne ((eq x hx).trans (left _ mem)))
  by_contra bad
  unfold Determines at bad
  push Not at bad
  obtain ⟨⟨x, hx, left, i, hi, ni⟩, ⟨y, hy, right, j, hj, nj⟩⟩ := bad
  have yi := opposite hx hy left right i ni
  have xj := opposite hy hx right (by simpa using left) j nj
  obtain ⟨k, _, eq⟩ := shown.sums i hi j hj ⟨x, hx, fun he ↦ ni (he.trans xj)⟩
  have xk : x k ≠ 0 := by rwa [eq x hx, xj, add_zero]
  have yk := opposite hx hy left right k xk
  rw [eq y hy, yi, zero_add] at yk
  exact nj yk

private theorem selectedCut_aux_count [Fintype C] {p : E → C} {M : Finset C} {R : Set E}
    {t : ↥M → Fin 3 → R} {X : Set R} {Z : Set E}
    (sub : ∀ i, Set.range (t i) ⊆ X → block p i.val ⊆ Z) :
    m t X ≤ blockCount p M Z := by
  rw [blockCount, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn Subtype.val
    (fun i hi ↦ Finset.mem_filter.mpr ⟨i.property, sub i hi⟩) Subtype.val_injective.injOn

/-- Equation (B.7), the cut condition of Claim B.J, applied to the triangles
in the simplified center in Lemma B.13. Each selected triple lists the three
directions of its block. Every cut keeping them whole has order at least
twice the smaller number of selected sets on a side. -/
theorem selectedCut [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J R : Set E) (M : Finset C) (sel : Selection V p J M)
    (simpR : Simplification (cleared V J) R) (t : ↥M → Fin 3 → R)
    (many : 6 ≤ M.card) (dis : DisjointTriples t)
    (directions : ∀ i, Set.range (fun j ↦ column (cleared V J) (t i j).val) =
      {φ | φ ∈ columnSpan (cleared V J) (block p i.val) ∧ φ ≠ 0})
    (X : Set R) (whole : KeepsWhole t X) :
    2 * min (m t X) (m t Xᶜ) ≤ conn (proj (cleared V J) R) X := by
  clear many dis
  let U := cleared V J
  have all (i : ↥M) (S : Set R) (sub : Set.range (t i) ⊆ S) :
      Determines U S (block p i.val) := by
    intro x hx hx0 k hk
    by_cases zero : column U k = 0
    · exact DFunLike.congr_fun zero ⟨x, hx⟩
    have mem : column U k ∈ columnSpan U (block p i.val) :=
      ⟨LinearMap.proj ⟨k, hk⟩, rfl⟩
    obtain ⟨j, eq⟩ := (show column U k ∈ Set.range
        (fun j ↦ column U (t i j).val) from by rw [directions]; exact ⟨mem, zero⟩)
    exact (DFunLike.congr_fun eq.symm ⟨x, hx⟩).trans (hx0 _ (sub (Set.mem_range_self j)))
  let L (c : C) := if h : c ∈ M then Set.range (t ⟨c, h⟩) ⊆ X
    else Determines U X (block p c)
  let Z := {e | L (p e)}
  have isLeft (i : ↥M) : L i.val ↔ Set.range (t i) ⊆ X := by simp [L, i.property]
  have hZ : Whole p Z := fun _ _ eq h ↦ show L _ from eq ▸ (show L _ from h)
  have assign : Assignment V p J R X Z := by
    refine ⟨sel.bases, simpR, hZ, ?_, ?_⟩
    · intro x hx hz e he
      change L (p e) at he
      by_cases h : p e ∈ M
      · exact all ⟨p e, h⟩ X ((isLeft _).mp he) x hx hz e rfl
      have det : Determines U X (block p (p e)) := by simpa [L, h] using he
      exact det x hx hz e rfl
    intro x hx hz e he
    change ¬ L (p e) at he
    by_cases h : p e ∈ M
    · let i : ↥M := ⟨p e, h⟩
      exact all i Xᶜ ((whole i).resolve_left (mt (isLeft i).mpr he)) x hx hz e rfl
    have no : ¬ Determines U X (block p (p e)) := by simpa [L, h] using he
    exact ((selectedCut_aux_either simpR (selectedCut_aux_shows sel (p e)) X).resolve_left no)
      x hx hz e rfl
  have left : m t X ≤ blockCount p M Z := by
    refine selectedCut_aux_count fun i sub e he ↦ ?_
    change L (p e)
    rw [show p e = i.val from he]
    exact (isLeft i).mpr sub
  have right : m t Xᶜ ≤ blockCount p M Zᶜ := by
    refine selectedCut_aux_count fun i sub e he ↦ ?_
    change ¬ L (p e)
    rw [show p e = i.val from he, isLeft]
    exact fun h ↦ sub (Set.mem_range_self 0) (h (Set.mem_range_self 0))
  obtain ⟨eq, le, same, _⟩ := liftCut V p J R X Z assign
  exact (Nat.mul_le_mul_left 2 (min_le_min left right)).trans
    ((sel.cuts Z hZ).trans (eq.trans_le (le.trans_eq same)))

end GroupOptimization.DeltaModularIP.Reduction
end
