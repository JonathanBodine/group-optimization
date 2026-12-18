module

public import GroupOptimization.WallLines.Band

/-!
# Paper II, Claim C.D

For the g retained returns from Claim C.C and the fixed linkage J
through the chain, select lines and reserved paths in opposite
families, entirely inside the smallest closed middle band. The
traversals themselves use only chain and return arcs.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Lines

open DirectedPaths OrderedReturns Blocks Contacts

variable {V : Type*} [DecidableEq V] [Fintype V] {D : Digraph V}
    {W p u v s h g r n : ℕ} {P : Chain D W p} {F : Linkage D W}
    {R : Linkage D r} {T : Timing P R}

theorem lines (hu : 0 < u) (hv : 0 < v) (N : Normal P)
    (L : Layout T h u g) (e : Fin (middleCount u v s) ↪o Fin h)
    (hf : Rails P F) (hm : RelMinimal R F.arcGraph)
    (hw : 2*r + 2^g * max (u+s) (Sweep.K (u,v,s)*r) ≤ W) (hg : Sweep.z (u,v,s)+(u+s) ≤ g)
    (α ω : ℤ) (hz : Covers L e (T.d ⁻¹' Set.Icc α ω)) :
      ∃ (A : Linkage D (W-2*r)) (B : Linkage D g) (a : Fin (W-2*r) ↪ Fin W),
        (∀ i, (F.paths (a i)).toDirWalk.Avoids (T.X (α-1) ∪ T.X ω)) ∧
        (∀ i, IsClip (A.paths i) (F.paths (a i)) (T.d ⁻¹' Set.Icc α ω)) ∧
        (∀ i, IsClip (B.paths i) (R.paths (L.kept i)) (T.d ⁻¹' Set.Icc α ω)) ∧
        Choice (P.graph ⊔ R.arcGraph) (T.d ⁻¹' Set.Icc α ω) A B u v s := by
  have hn : 0 < middleCount u v s := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hv)
    (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega))
  obtain ⟨A,a,avoid,hA⟩ := forward_clips L hf N hn hz
  obtain ⟨B,hB⟩ := return_clips L hn hz
  obtain ⟨C⟩ := prepared L e hf N hz hA hB
  obtain ⟨ac,az⟩ := subset_arcs hA
  obtain ⟨bc,bz⟩ := subset_arcs hB
  exact ⟨A,B,a,avoid,hA,hB,choose hu hv N C (by omega) hg
    ⟨a,fun i ↦ (hA i).1⟩ ⟨L.kept,fun i ↦ (hB i).1⟩ hm le_sup_left
    (ac.trans (hf.arcs.trans le_sup_left)) (bc.trans le_sup_right) az bz⟩

end GroupOptimization.WallBridge.Lines
