import GeneralDeltaChallenges.ExteriorObserve
import GeneralDeltaIP.RepairCorrection.Results
import GeneralDeltaIP.RepairRows.Results
import GeneralDeltaIP.TransportPairs.Basic

/-! # Reading the marked rows of a graph after complementary pins -/

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Relations Binary PairRepair Transport Matrix
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M]

private theorem graph_test (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M)
    (b : Bits E) (x : Bits M) :
    Sum.elim b x ∈ dual (display W H) ↔ ∀ u ∈ W, u ⬝ᵥ b = H u ⬝ᵥ x := by
  have test (u : Bits E) :
      Sum.elim u (H u) ⬝ᵥ Sum.elim b x = 0 ↔ u ⬝ᵥ b = H u ⬝ᵥ x := by
    rw [dotProduct,Fintype.sum_sum_type]
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b) _ _
  have spec := (displaySpec W H).2.2.2
  rw [mem_dual]
  constructor
  · intro ann u hu
    exact (test u).mp (ann _ ((spec _).mpr ⟨hu,rfl⟩))
  intro eq y hy
  obtain ⟨hw,marks_eq⟩ := (spec y).mp hy
  have zero := (test _).mpr (eq _ hw)
  rwa [← marks_eq,expand] at zero

/-- On words pinned off the basis, pairing with a unit row extracts its
basis entry. These rows span the whole dual domain. -/
theorem pinned : Pinned := by
  intro E M _ _ T W H D v dualT rowsV b x off
  have read (i) (hi : i ∈ D) : v i ⬝ᵥ b = b i := by
    rw [dotProduct,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [(rowsV.2 i hi).2 i hi,ite_eq_left rfl,one_mul]
    intro j _ ne
    by_cases hj : j ∈ D
    · rw [(rowsV.2 i hi).2 j hj,ite_eq_right ne,zero_mul]
    rw [off j hj,mul_zero]
  rw [← dual_dual T,dualT,graph_test]
  constructor
  · exact fun eq i hi ↦ (read i hi).symm.trans (eq _ (rowsV.2 i hi).1)
  intro test
  let L := dotProductBilin (ZMod 2) (ZMod 2) b -
    (dotProductBilin (ZMod 2) (ZMod 2) x).comp H
  have iff (u) : u ∈ LinearMap.ker L ↔ u ⬝ᵥ b = H u ⬝ᵥ x := by
    rw [LinearMap.mem_ker]
    change b ⬝ᵥ u - x ⬝ᵥ H u = 0 ↔ _
    rw [sub_eq_zero,dotProduct_comm b,dotProduct_comm x]
  have incl : rows v D ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (iff _).mpr ((read i hi).trans (test i hi))
  rw [(rowsSection W D v rowsV D Set.Subset.rfl).1,Set.sdiff_self,cut_empty] at incl
  exact fun u hu ↦ (iff _).mp (incl hu)

/-- The identity chart of the full domain recovers the original table. -/
theorem tableSpec : TableSpec := by
  intro J M _ _ f b x
  let v := fun i : J ↦ (Pi.single i 1 : Bits J)
  have rowsV : IdentityRows ⊤ Set.univ v := by
    refine ⟨⟨fun z _ hz ↦ funext fun j ↦ hz j trivial,fun y ↦ ⟨y,trivial,fun _ _ ↦ rfl⟩⟩,?_⟩
    intro i _
    exact ⟨trivial,fun j _ ↦ by simp [v,Pi.single_apply]⟩
  have unit (j) : rowMap f (v j) = f j := by
    funext i
    change (Pi.single j 1 : Bits J) ⬝ᵥ (fun k ↦ f k i) = f j i
    rw [single_dotProduct,one_mul]
  rw [pinned (table f) ⊤ (rowMap f) Set.univ v (dual_dual _) rowsV b x (by simp)]
  simp only [Set.mem_univ,forall_true_left,unit]

/-- Repeated observations simply repeat the corresponding table rows. -/
theorem observation : Observation := by
  intro E M J _ _ _ T W H D v q dualT rowsV sub
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨mem,zero⟩ := mem_cut.mp hy
    have eq := (pinned T W H D v dualT rowsV (phys E M y) (marks E M y)
      (fun i hi ↦ zero _ ⟨i,hi,rfl⟩)).mp (by rwa [expand])
    have read : Replication.read (ZMod 2) (Sum.map q (id : M → M)) y =
        Sum.elim (phys E M y ∘ q) (marks E M y) := by
      funext i
      cases i <;> rfl
    rw [read,tableSpec]
    exact fun j ↦ eq _ (sub (Set.mem_range_self j))
  intro y hy
  have eq := (tableSpec (H ∘ v ∘ q) (phys J M y) (marks J M y)).mp (by rwa [expand])
  let b := D.indicator (fun i ↦ H (v i) ⬝ᵥ marks J M y)
  have off (i) (hi : i ∉ D) : b i = 0 := Set.indicator_of_notMem hi _
  have mem := (pinned T W H D v dualT rowsV b (marks J M y) off).mpr
    (fun i hi ↦ Set.indicator_of_mem hi _)
  refine ⟨_,mem_cut.mpr ⟨mem,?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact off i hi
  funext i
  cases i with
  | inl j =>
    change b (q j) = phys J M y j
    rw [show b (q j) = H (v (q j)) ⬝ᵥ marks J M y from
      Set.indicator_of_mem (sub (Set.mem_range_self j)) _]
    exact (eq j).symm
  | inr j => rfl

end GroupOptimization.GeneralDeltaIP.Exterior
