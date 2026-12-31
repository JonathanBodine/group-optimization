import GeneralDeltaIP.TerminalBlock.Line
import GeneralDeltaIP.TerminalMoves.Results

/-! # Extending a spanning drawing by one column -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}

theorem Traces.mono [Fintype M] (tr : Traces S Q t) (sub : X ⊆ S) :
    Traces X Q t := fun D hd ↦ tr D (hd.trans sub)

theorem addColumn : AddColumn := by
  intro K _ _ _ M V _ _ S Q t h d pub strong x hx tr
  apply of_light_even (d.parity pub hx)
  by_contra! high
  obtain ⟨g,root,many⟩ := parityMove S Q t h d strong x hx high
  exact obstruct S Q t h d pub x hx g ⟨root.restrictTo d hx,many⟩
    (tr.mono (Set.insert_subset_insert (fun _ hu ↦ hu.1)))

end GroupOptimization.GeneralDeltaIP.Terminal
