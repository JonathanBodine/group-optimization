import GeneralDeltaChallenges.CliqueTerminalRepair
import GeneralDeltaIP.CliqueVertices.Results

/-! # Elementary physical readings determined by terminal potentials -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Matrix Binary Relations Block Wing Function
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M]

theorem mem_insideWords (B : Relations.Rel E M) (w : Bits E) :
    w ∈ insideWords B ↔ Captured B w := by
  constructor
  · rintro ⟨y,hy,rfl⟩ z hz zero
    have eq := mem_dual.mp hy z hz
    rw [Vertices.split,zero,zero_dotProduct,add_zero,dotProduct_comm] at eq
    exact eq
  intro cap
  rw [← dual_dual (insideWords B)]
  refine mem_dual.mpr fun x hx ↦ ?_
  have mem : Sum.elim x (0 : Bits M) ∈ B := by
    rw [← dual_dual B]
    apply mem_dual.mpr
    intro y hy
    have eq := mem_dual.mp hx _ (show phys E M y ∈ insideWords B from ⟨y,hy,rfl⟩)
    simpa [dotProduct,Fintype.sum_sum_type,phys] using eq
  exact (dotProduct_comm x w).trans (cap _ mem rfl)

/-- Pin the physical zeros of the word and choose an elementary lift
meeting one of its nonzero positions. Minimality determines the projection. -/
theorem Vertices.through_word {B : Relations.Rel E M} {w : Bits E}
    (elem : Pair.Elementary (insideWords B) w) :
    ∃ y, Pair.Elementary (dual B) y ∧ phys E M y = w := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp elem.2.1
  let U := center (dual B) (Sum.inl '' (support w)ᶜ)
  obtain ⟨z,hz,eq⟩ := elem.1
  have mem : z ∈ U := by
    refine mem_center_iff.mpr ⟨hz,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact (congrFun eq i).trans (not_ne_iff.mp hi)
  have hit : ∃ y, Pair.Elementary U y ∧ y (.inl e) ≠ 0 := by
    by_contra! miss
    have sub : U ≤ LinearMap.ker
        (LinearMap.proj (.inl e) : Bits (E ⊕ M) →ₗ[ZMod 2] ZMod 2) :=
      (span_elementary U).trans (Submodule.span_le.mpr fun y hy ↦
        LinearMap.mem_ker.mpr (miss y hy))
    have zero : z (.inl e) = 0 := LinearMap.mem_ker.mp (sub mem)
    exact he ((congrFun eq e).symm.trans zero)
  obtain ⟨y,hy,nz⟩ := hit
  have sub : support (phys E M y) ⊆ support w := by
    intro i hi
    by_contra out
    exact hi ((mem_center_iff.mp hy.1).2 _ ⟨i,out,rfl⟩)
  have nonzero : phys E M y ≠ 0 := fun eq ↦ nz (congrFun eq e)
  have back := elem.2.2 _ (show phys E M y ∈ insideWords B from ⟨y,hy.1.1,rfl⟩) nonzero sub
  exact ⟨y,Generation.unpin hy,bits_equal (Set.Subset.antisymm sub back)⟩

theorem readPair : ReadPair := by
  intro E M _ _ _ B const gen
  refine ⟨?_,mem_insideWords B⟩
  intro w elem
  obtain ⟨y,hy,eq⟩ := Vertices.through_word elem
  have even : ∑ i, marks E M y i = 0 := by
    simpa [dotProduct,Fintype.sum_sum_type,marks] using mem_dual.mp hy.1 _ const
  obtain ⟨a,b,pairEq⟩ := Vertices.as_pair even ((pairCriterion _).mp gen _ hy)
  refine ⟨a,b,fun x hx ↦ ?_⟩
  have val := mem_dual.mp hy.1 x hx
  rw [Vertices.split,eq,pairEq,pair,dotProduct_add,dotProduct_single,dotProduct_single,
    mul_one,mul_one,dotProduct_comm] at val
  exact sum_zero.mp val

end GroupOptimization.GeneralDeltaIP.Clique
