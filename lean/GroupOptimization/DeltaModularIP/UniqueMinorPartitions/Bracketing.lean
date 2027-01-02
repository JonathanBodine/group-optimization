import GroupOptimization.DeltaModularIP.Shared.Packet.Select
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Observation D.32 (Bracketing). If a column distinguishes earlier and later copies,
there is a jump. Agreement with the later row gives a row-to-column arc and agreement
with the earlier row gives the reverse arc. -/
theorem bracketing {R C S T : Type} {p q t : ℕ} (B : ChartData R C S T)
    (L : Blocks p q S T) (rows : Fin t → Fin p → R) (cols : Fin t → Fin q → C)
    (ht : 3 ≤ t) (family : Homogeneous B L rows cols) (i : Fin p) (j : Fin q)
    (a b a' : Fin t) (early : a < b) (late : b < a')
    (different : B.A (rows a i) (cols b j) ≠ B.A (rows a' i) (cols b j)) :
    L.JumpEdge i j ∧
    (B.A (rows b i) (cols b j) = B.A (rows a' i) (cols b j) → L.arc (.inl i) (.inr j)) ∧
    (B.A (rows b i) (cols b j) = B.A (rows a i) (cols b j) → L.arc (.inr j) (.inl i)) := by
  have val (u v : Fin t) : B.A (rows u i) (cols v j) =
      if u < v then L.Bplus i j else if v < u then L.Bminus i j else L.B₀ i j :=
    congrArg (fun M ↦ M (u, i) (v, j)) family.2.2.1
  simp only [val, ite_eq_left early, ite_eq_right late.not_gt, ite_eq_left late, lt_self_iff_false,
    ite_false] at different ⊢
  have dir := Shared.Packet.direction (asChart B) (asBand L) rows cols (by omega)
    (recurringBlocks B L rows cols family) i j
  refine ⟨different, ?_, ?_⟩
  · intro eq
    apply dir true
    intro u v huv
    change u < v at huv
    change B.A (rows u i) (cols v j) ≠ B.A (rows v i) (cols v j)
    simpa only [val, ite_eq_left huv, lt_self_iff_false, ite_false, eq] using different
  · intro eq
    apply dir false
    intro u v hvu
    change v < u at hvu
    change B.A (rows u i) (cols v j) ≠ B.A (rows v i) (cols v j)
    simpa only [val, ite_eq_right hvu.not_gt, ite_eq_left hvu, lt_self_iff_false, ite_false, eq]
      using different.symm

end GroupOptimization.DeltaModularIP
end
