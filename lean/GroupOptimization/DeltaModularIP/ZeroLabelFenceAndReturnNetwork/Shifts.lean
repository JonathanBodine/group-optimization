import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Fence
open GainGraphs hiding Character

/-! ## Statements -/

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

open SignedGraph
open scoped Classical

omit [Fintype V] [Fintype E] [Fintype G] in
private theorem shifts_aux_follows {H : SignedGraph V E} (γ : E → G) {φ : State V → G}
    (hφ : Potential φ) {x y : State V} {l : List (E × Bool)} (hl : Follows (cover H) x l y) :
    (l.map (shift H γ φ ∘ Prod.fst)).sum =
      (l.map (γ ∘ Prod.fst)).sum + (φ x - φ y) := by
  induction l generalizing x with
  | nil =>
    simp only [Follows] at hl
    simp [hl]
  | cons a l ih =>
    rw [Follows] at hl
    have ha : H.CoverArc a.1 ((cover H).tail a) ((cover H).head a) := by
      rcases a with ⟨e, _ | _⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ih hl.2,
      shifts_aux_arc H γ hφ _ _ _ ha, hl.1]
    abel

omit [Fintype E] [Fintype G] in
private theorem shifts_aux_word [DecidableEq V] (H : SignedGraph V E) (γ : E → G)
    {φ : State V → G} (hφ : Potential φ) (S : Finset E) (hS : H.Word S) :
    (∑ e ∈ S, shift H γ φ e) = ∑ e ∈ S, γ e := by
  have sign (v : V) (z : ℤˣ) : (z : ℤ) • φ (v, 1) = φ (v, z) := by
    rcases Int.units_eq_one_or z with rfl | rfl
    · simp
    · simpa [mate] using (hφ (v, 1)).symm
  have edge (e : E) : shift H γ φ e =
      γ e + ∑ v, H.incidence v e • φ (v, 1) := by
    change γ e - φ (mate (H.right e, H.ε' e)) + φ (H.left e, H.ε e) = _
    rw [hφ]
    simp [incidence, add_smul, ite_smul, Finset.sum_add_distrib, sign]
    abel
  simp_rw [edge]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := S) (t := Finset.univ)]
  simp_rw [← Finset.sum_smul, hS.2]
  simp

/-- Lemma J.1 (Shifts). Both arcs receive the same new edge label. Walk labels
change by the endpoint difference. Closed walks, words and every generating
family retain their labels or generating property. The graph H itself is fixed,
so communication and all other properties stated without labels are unchanged. -/
theorem shifts [DecidableEq V] (hG : 2 ≤ Fintype.card G)
    (H : SignedGraph V E) (hH : Loopless H) (γ : E → G) (φ : State V → G) (hφ : Potential φ) :
    let γ' := shift H γ φ
    (∀ e x y, H.CoverArc e x y → γ' e = γ e - φ y + φ x) ∧
    (∀ W : Walk (cover H),
      Fence.label γ' W = Fence.label γ W + (φ W.start - φ W.finish)) ∧
    (∀ W : Walk (cover H), W.start = W.finish → Fence.label γ' W = Fence.label γ W) ∧
    (∀ S, H.Word S → (∑ e ∈ S, γ' e) = ∑ e ∈ S, γ e) ∧
    ∀ ρ Ω, Generating H γ ρ Ω ↔ Generating H γ' ρ Ω := by
  clear hH hG
  let γ' := shift H γ φ
  have step (W : Walk (cover H)) : Fence.label γ' W =
      Fence.label γ W + (φ W.start - φ W.finish) := shifts_aux_follows γ hφ W.follows
  have closed (W : Walk (cover H)) (h : W.start = W.finish) :
      Fence.label γ' W = Fence.label γ W := by simp [step, h]
  refine ⟨shifts_aux_arc H γ hφ, step, closed, shifts_aux_word H γ hφ, ?_⟩
  intro ρ Ω
  have eq (X : Finset V) :
      {z | ∃ C : SimpleCycle (cover H), (∀ x ∈ C.toWalk.verts, x ∈ Ω X) ∧
        Fence.label γ' C.toWalk = z} =
      {z | ∃ C : SimpleCycle (cover H), (∀ x ∈ C.toWalk.verts, x ∈ Ω X) ∧
        Fence.label γ C.toWalk = z} := by
    simp_rw [fun C : SimpleCycle (cover H) ↦ closed C.toWalk C.closed.symm]
  change Generating H γ ρ Ω ↔ Generating H γ' ρ Ω
  simp only [Generating, eq]

end GroupOptimization.DeltaModularIP
end
