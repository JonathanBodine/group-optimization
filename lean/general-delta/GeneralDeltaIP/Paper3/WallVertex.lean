import GeneralDeltaIP.WallGraphExtract.Results
import GeneralDeltaIP.Width.Relabel
import GeneralDeltaIP.Paper3.WallCone

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations WallGraph Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall Tracks
open scoped Classical

/-! ## Wall or vertex-width certificate -/

namespace Cone

variable {E V : Type} {a b : E → V} {g : ℕ}

theorem avoid (W : Drawing (left a) (right a b) Set.univ (3*g+6))
    (high : 3 ≤ g) (odd : g%2 = 1) :
    ∃ R : Drawing (left a) (right a b) Set.univ g, none ∉ Set.range R.nodes := by
  obtain ⟨R,hR⟩ := shortTranslate _ _ _ _ W g 1 1 high odd le_rfl le_rfl
    (by omega) (by omega) (by decide)
  by_cases miss : none ∈ Set.range R.nodes
  · obtain ⟨T,hT⟩ := shortTranslate _ _ _ _ W g (2*g+2) (2*g+2) high odd
      (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨T,fun other ↦ ?_⟩
    obtain ⟨z,hz⟩ := hR.sub miss
    have l := (coordinates _ _ _ _ _ _ _ W R hR).2.1 miss
    have r := (coordinates _ _ _ _ _ _ _ W T hT).2.1 other
    rw [← hz,patchRead] at l r
    omega
  exact ⟨R,miss⟩

theorem remove (R : Drawing (left a) (right a b) Set.univ g)
    (miss : none ∉ Set.range R.nodes) : Nonempty (Drawing a b Set.univ g) := by
  have someNode (x) : ∃ v, R.nodes x = some v := by
    cases h : R.nodes x with
    | none => exact (miss ⟨x,h⟩).elim
    | some v => exact ⟨v,rfl⟩
  choose u hu using someNode
  have step (i) : ∃ e : E, R.steps i = Sum.inl e ∧ a e ≠ b e := by
    have rightLive : right a b (R.steps i) ≠ none := by
      rcases R.reads i with ⟨_,r⟩ | ⟨_,r⟩ <;> rw [r,hu] <;> simp
    cases h : R.steps i with
    | inr v => rw [h] at rightLive; exact (rightLive rfl).elim
    | inl e =>
      refine ⟨e,rfl,fun eq ↦ rightLive ?_⟩
      simp [right,h,eq]
  choose e he diff using step
  refine ⟨⟨R.d,u,e,?_,?_,fun _ ↦ trivial,?_⟩⟩
  · exact fun x y eq ↦ R.vertices (by rw [hu,hu,eq])
  · exact fun x y eq ↦ R.edges (by rw [he,he,eq])
  intro i
  have edge := R.reads i
  simp only [Interior.join,he,left,right,Sum.elim_inl,Function.comp_apply,
    ite_eq_right (diff i),hu,Option.some.injEq] at edge
  exact edge

end Cone

theorem vertexWall : VertexWall := by
  intro h high even
  obtain ⟨w,draw⟩ := WallGraph.extract (3*(h+1)+6)
  refine ⟨2^w*4,?_⟩
  intro E V _ _ a b
  by_cases small : branchWidth (Cone.space a b) ≤ w
  · exact .inl (Cone.layout a b ((branchWidth_le_iff _ _).mp small))
  have wide : w < branchWidth (project (Cone.space a b) Set.univ) := by
    exact (not_le.mp small).trans_eq (branchWidth_equiv (Equiv.Set.univ _) _).symm
  obtain ⟨W⟩ := draw (Cone.left a) (Cone.right a b) _ wide
  obtain ⟨R,miss⟩ := Cone.avoid W (by omega) (by obtain ⟨k,hk⟩ := even; omega)
  exact .inr (Cone.remove R miss)

end GroupOptimization.GeneralDeltaIP.Paper.S3
