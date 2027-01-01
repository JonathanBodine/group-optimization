import GeneralDeltaChallenges.AstraDiskLayers
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.ReadoutCycle.Results
import GeneralDeltaIP.ReadoutMiddle.Results
import GeneralDeltaIP.ReadoutOuter.Results

/-! # The square and ladder contain actual Fano minors (D.46) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Relations Binary Readout GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

private lemma seven_live : ∀ i, seven ![1,0,0] i ≠ 0 ∨ seven ![0,1,0] i ≠ 0 ∨
    seven ![0,0,1] i ≠ 0 := by decide

private lemma seven_distinct : ∀ i j, seven ![1,0,0] i = seven ![1,0,0] j →
    seven ![0,1,0] i = seven ![0,1,0] j → seven ![0,0,1] i = seven ![0,0,1] j →
    i = j := by decide

lemma fano_of_extract {X E : Type} {f : X → Bits E} (h : extracts f seven) : hasFano f := by
  obtain ⟨P,r,forw,back⟩ := h
  intro U present
  refine ⟨Grid.pinRead U P r,?_,(Grid.readMinor U _).mpr ⟨P,r,?_,?_,rfl⟩⟩
  · intro z
    rw [Grid.mem_pinRead]
    constructor
    · rintro ⟨v,hv,zero,rfl⟩
      obtain ⟨x,rfl⟩ := (present v).mp hv
      obtain ⟨y,eq⟩ := forw x zero
      exact ⟨y,eq.symm⟩
    rintro ⟨y,rfl⟩
    obtain ⟨x,zero,eq⟩ := back y
    exact ⟨f x,(present _).mpr ⟨x,rfl⟩,zero,eq⟩
  · intro i j e
    have equal (v) : seven v i = seven v j := by
      obtain ⟨x,_,eq⟩ := back v
      rw [← eq,Function.comp_apply,Function.comp_apply,e]
    exact seven_distinct i j (equal _) (equal _) (equal _)
  intro i hi
  have dead (v) : seven v i = 0 := by
    obtain ⟨x,k,eq⟩ := back v
    rw [← eq]
    exact k _ hi
  rcases seven_live i with u|u|u <;> exact u (dead _)

theorem fanoGadgets : FanoGadgets := by
  refine ⟨fano_of_extract cycleExtract,fun p ↦ fano_of_extract ?_⟩
  by_cases eq : p 1 = 2
  · exact middle p eq
  exact outer p eq

end GroupOptimization.GeneralDeltaIP.Astra.Disk
