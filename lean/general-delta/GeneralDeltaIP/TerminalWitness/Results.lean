import GeneralDeltaIP.TerminalFull.Results
import GeneralDeltaIP.CliqueTogether.Results
import GeneralDeltaIP.GroupFresh.Basic

/-! # A component witness exposes a line, without choosing a row basis -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

def combination [Fintype E] (a : E → K) : Bits E →ₗ[ZMod 2] K :=
  ∑ i, (LinearMap.proj i : Bits E →ₗ[ZMod 2] ZMod 2).smulRight (a i)

theorem combination_single [Fintype E] (a : E → K) (i : E) :
    combination a (Pi.single i 1) = a i := by
  simp only [combination,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,one_smul]
  · exact fun _ _ h ↦ by rw [Pi.single_eq_of_ne h,zero_smul]
  simp

theorem combination_columns [Fintype K] (X : Set K) :
    columns (combination (Subtype.val : X → K)) = X := by
  simp [columns,combination_single]

theorem elementary_line [Fintype E] {C : Set E} {m : Bits E →ₗ[ZMod 2] K}
    {z : Bits E} (hz : Pair.Elementary (center (B.comap m) Cᶜ) z) :
    IsLine (columns m) B (m z) := by
  refine ⟨(fun e ↦ m (Pi.single e 1)) '' support z,Set.image_subset_range _ _,?_⟩
  rw [lin_columns]
  obtain ⟨hb,hs⟩ := Pair.mem_onSet.mp hz.1
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    ⟨⟨z,mem_only.mpr Set.Subset.rfl,rfl⟩,hb⟩))
  rintro _ ⟨⟨v,hv,rfl⟩,h⟩
  by_cases zero : v = 0
  · rw [zero,map_zero]
    exact Submodule.zero_mem _
  have ss := mem_only.mp hv
  have same := hz.2.2 v (Pair.mem_onSet.mpr ⟨h,ss.trans hs⟩) zero ss
  rw [bits_equal (Set.Subset.antisymm ss same)]
  exact Submodule.mem_span_singleton_self _

theorem witness : Witness := by
  intro K _ _ _ X B rank strong outside f g hf hg
  let m := combination (Subtype.val : X → K)
  have hX : columns m = X := combination_columns X
  obtain ⟨C,comp,full⟩ := fullComponent m B rank (hX.symm ▸ strong : Strong (columns m) B)
    (by rw [hX]; exact outside)
  rw [← full] at hf hg
  obtain ⟨_,⟨x,hx,rfl⟩,fx⟩ := hf
  obtain ⟨_,⟨y,hy,rfl⟩,gy⟩ := hg
  obtain ⟨z,hz,fz,gz⟩ := together _ _ comp (f.comp m) (g.comp m)
    ⟨x,hx,fx⟩ ⟨y,hy,gy⟩
  exact ⟨m z,(Pair.mem_onSet.mp hz.1).1,by simpa only [hX] using elementary_line hz,fz,gz⟩

end GroupOptimization.GeneralDeltaIP.Terminal
