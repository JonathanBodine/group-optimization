import GeneralDeltaIP.BalancedMatchings.Graph
import GroupOptimization.GroupConstrainedIP.Lemmas.FlowCompression

/-!
# Projecting packings to balanced matchings

Vertex-disjointness ensures injectivity of both channel maps on
the original arcs of the packing. Summing vertex potentials cancels
around each cycle and the return arcs contribute no difference.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Channels

open GainGraphs Finset
open scoped Classical

variable {C V A H : Type} [AddCommGroup H]

open GroupConstrainedIP.Decoding

omit [AddCommGroup H] in
private theorem potentials {E : Type} [DecidableEq E] {D : GainMultidigraph V E H} (Z : CyclePacking D)
    (φ : V → ℤ) :
    ∑ i ∈ Packed.selected Z, φ (D.tail i) = ∑ i ∈ Packed.selected Z, φ (D.head i) := by
  rw [Packed.unroll, Packed.unroll, Toll.uses]
  induction Z.cycles with
  | nil => rfl
  | cons C cs ih =>
    rw [List.flatMap_cons, List.map_append, List.map_append, List.sum_append,
      List.sum_append, ih]
    have h := follows_vertices C.follows
    rw [C.closed] at h
    have eq := congrArg (fun l ↦ (List.map φ l).sum) h
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, List.map_map, Function.comp_def] at eq
    omega

private theorem split_sum {B : Type} [AddCommMonoid B] (S : Finset (A ⊕ C))
    (f : A ⊕ C → B) :
    ∑ a ∈ S, f a = (∑ a ∈ S.toLeft, f (.inl a)) + ∑ c ∈ S.toRight, f (.inr c) := by
  have eq : S.toLeft.disjSum S.toRight = S := by
    ext x
    cases x <;> simp
  exact (congrArg (fun T ↦ ∑ a ∈ T, f a) eq.symm).trans (sum_disjSum _ _ _)

theorem decode {P : Channels C V A} {tag : A → H} (Z : CyclePacking (P.graph tag)) :
    ∃ S, P.Valid S ∧ ∑ a ∈ S, tag a = Z.totalGain := by
  refine ⟨(Packed.selected Z).toLeft, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb eq
    exact Sum.inl.inj (Packed.tails Z (mem_toLeft.mp ha) (mem_toLeft.mp hb)
      (congrArg Sum.inl eq))
  · intro a ha b hb eq
    exact Sum.inl.inj (Packed.heads Z (mem_toLeft.mp ha) (mem_toLeft.mp hb)
      (congrArg Sum.inr eq))
  · intro φ
    have eq := potentials Z (φ ∘ P.vertex ∘ forget)
    rw [split_sum (Packed.selected Z), split_sum (Packed.selected Z)] at eq
    have ret : (∑ e ∈ (Packed.selected Z).toRight, φ (P.vertex e.val.1)) =
        ∑ e ∈ (Packed.selected Z).toRight, φ (P.vertex e.val.2) :=
      sum_congr rfl fun e _ ↦ congrArg φ e.property
    simp only [Function.comp_apply, graph, Sum.elim_inl, Sum.elim_inr, forget, id_eq] at eq
    exact add_right_cancel (eq.trans (congrArg (_ + ·) ret.symm))
  · rw [← Packed.labels, split_sum (Packed.selected Z)]
    simp [graph]

end GroupOptimization.GeneralDeltaIP.Packing.Channels
