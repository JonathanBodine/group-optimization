import GeneralDeltaChallenges.DeviceRestore
import GeneralDeltaIP.DeviceBack.Results
import GeneralDeltaIP.DeviceSmall.Results
import GeneralDeltaIP.DeviceRead.Results

/-! # Small surviving devices give an expanded minor of the mark space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem Frame.independent_private (fr : Frame t s Y f) (P : Set E) (l : I → E) :
    Clique.Independent (privatePart Y f P l) (t ∘ l) := by
  rintro A _ ⟨x,hx,rfl⟩
  obtain ⟨⟨hy,ker⟩,pins⟩ := Wing.mem_center_iff.mp hx
  refine ⟨(t ⁻¹' A).indicator x,Wing.mem_center_iff.mpr
    ⟨⟨fr.blocks A x hy,LinearMap.mem_ker.mpr ?_⟩,?_⟩,?_⟩
  · rw [fr.blockMap A _ hy,LinearMap.mem_ker.mp ker]
    simp
  · intro e he
    by_cases hit : e ∈ t ⁻¹' A
    · exact (Set.indicator_of_mem hit _).trans (pins e he)
    exact Set.indicator_of_notMem hit _
  funext i
  exact (Set.indicator_comp_right (s := t ⁻¹' A) (g := x) l).symm

theorem smallSurvival : SmallSurvival := by
  intro E M C _ _ _ t s Y f fr U h I _ P l four few
  have sub : privatePart Y f P l ≤ survive U P l :=
    Submodule.map_mono (inf_le_inf_right _ h.2)
  obtain ⟨T,_,r,apart,free,ker,loc,dist⟩ := turnSmall _ _ _ four sub
    (fr.independent_private P l) few
  obtain ⟨Q,a,inj,off,eq⟩ := readBack t s Y f fr U h P l _ loc ker dist
  have small := (readMinor (U.map f) Q a inj off).2
  refine (turnDistance _ _ _ apart free).trans (Nat.mul_le_mul_left _ ?_)
  rw [eq]
  exact small

end GroupOptimization.GeneralDeltaIP.Device
