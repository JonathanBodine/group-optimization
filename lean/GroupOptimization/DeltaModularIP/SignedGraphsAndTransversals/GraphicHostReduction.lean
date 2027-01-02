import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.GraphicHostReductionHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles
open graphicHostReduction_aux_construction in
/-- Lemma 11.2 (Graphic host reduction). Given ungrounded lists, keep blocks with at most
three terminals unchanged and replace the others by TU blocks with at most three terminals each.
All output lists are ungrounded. Terminals at old vertices come from the replaced block,
and those at new vertices have sign +1.
The construction takes polynomial bit time and preserves the kernel by zero extension and the row
space and its μ by restriction. -/
theorem graphicHostReduction :
    ∃ (program : Program) (d e : ℕ), ∀ {n : ℕ} (S : TUBlocks n) (o : Fin S.m → Fin S.t),
      System S → PrivateRows S o → (∀ i, (S.Λ i).grounded = false) →
      BitRun program d e (n + S.m + S.v + S.t)
        (.pair S.input (.vec S.m fun u ↦ .idx (o u).val)) fun out ↦
        ∃ (m : ℕ) (S' : TUBlocks (n + m)) (o' : Fin S'.m → Fin S'.t),
          out = .pair S'.input (.vec S'.m fun u ↦ .idx (o' u).val) ∧
          Replaces S S' o o' ∧ HostSpaces S S' := by
  suffices pack : Compute.Pack by
    obtain ⟨p,d,e,run⟩ := Compute.finish pack
    refine ⟨p,d,e,?_⟩
    intro n S o h hp hg
    let A : Data := ⟨n,S,o,h,hp,hg⟩
    obtain ⟨t,out,he,hc,ht,hb,P,eq⟩ := run A
    exact ⟨t,out,he,hc,ht,hb,_,(family P).output,Piece.owner (family P).all,eq,verified P⟩
  exact Compute.pack

end GroupOptimization.DeltaModularIP
end
