module

public import GroupOptimization.CongruencySubmodular.Lemmas.TransversalsOfPositiveSets

/-!
# Theorem 1.2. Positive-set transversal
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive

/-- Theorem 1.2 (Positive-set transversal). If a normalized supermodular function is
nonpositive on zero-label members, at most 12(|G| − 1) elements meet all positive members. -/
theorem positiveTransversal (V G : Type*) [DecidableEq V] [Fintype V]
    [AddCommGroup G] [Fintype G] :
    TransversalBound V G (12 * (Fintype.card G - 1)) := by
  classical
  -- The Section 3 statements quantify over small types. Transport the finite
  -- ground set and group to that universe and pull the transversal back.
  let : Small.{0} G := small_of_injective (Fintype.equivFin G).injective
  let e := (Fintype.equivFin V).symm
  let q := (Shrink.addEquiv.{0} (α := G)).symm
  intro L F g hL h0 hs hz hzero
  let D := Finset.univ.filter fun X ↦ Finset.map e.toEmbedding X ∈ L
  have mem (X) : X ∈ D ↔ X.map e.toEmbedding ∈ L := by simp [D]
  have ring : RingFamily D := by
    constructor
    · intro X hx Y hy
      apply (mem _).mpr
      rw [Finset.map_union]
      exact hL.closed.union ((mem _).mp hx) ((mem _).mp hy)
    · intro X hx Y hy
      apply (mem _).mpr
      rw [Finset.map_inter]
      exact hL.closed.inter ((mem _).mp hx) ((mem _).mp hy)
  let f (X) := F (Finset.map e.toEmbedding X)
  have sm : Supermodular D f := by
    intro X Y hx hy
    simpa only [Pi.neg_apply, f, Finset.map_inter, Finset.map_union] using
      hs ((mem _).mp hx) ((mem _).mp hy)
  have zero (X) (hx : X ∈ D) (h : (∑ x ∈ X, q (g (e x))) = 0) : f X ≤ 0 := by
    apply hzero _ ((mem _).mp hx)
    rw [Finset.sum_map]
    apply q.injective
    rw [map_sum, map_zero]
    exact h
  obtain ⟨P,hp,hit⟩ := positiveOfOrder _ (Shrink.{0} G) rfl _ D f (fun x ↦ q (g (e x)))
    ring (by simpa [D] using h0) sm (by simpa [f] using hz) zero
  rw [← Fintype.card_congr q.toEquiv] at hp
  refine ⟨P.map e.toEmbedding, by rwa [Finset.card_map], ?_⟩
  intro X hx hpos
  obtain ⟨Y,rfl⟩ := e.finsetCongr.surjective X
  change (Y.map e.toEmbedding ∩ P.map e.toEmbedding).Nonempty
  rw [← Finset.map_inter, Finset.map_nonempty]
  exact hit _ ((mem _).mpr hx) hpos

end GroupOptimization.CongruencySubmodular
