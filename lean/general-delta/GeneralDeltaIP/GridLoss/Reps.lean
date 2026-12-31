import GeneralDeltaChallenges.GridFamilies
import GeneralDeltaIP.GridGrowth.Pair

/-! # Representative labels in a flat

Over the binary field, two nonloop labels with the same singleton
hull agree on every word. A simplification therefore selects exactly
one label from each point in a flat.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block Function
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {D F : Set E} {i j : E}

theorem rep_live (rep : Simplifies U D) (hi : i ∈ D) : i ∉ hull U ∅ := by
  intro loop
  obtain ⟨x,hx,nz⟩ := rep.live _ hi
  exact nz ((mem_hull U ∅ i).mp loop x ⟨hx,LinearMap.mem_ker.mpr
    (funext fun e ↦ e.property.elim)⟩)

theorem reps_in_flat (rep : Simplifies U D) (flat : Flat U F) :
    (D ∩ F).ncard = pts U F := by
  let f (e : ↥(D ∩ F)) : Points U F :=
    ⟨hull U {e.val},singleton_point (sub_hull U _ e.property.2) (rep_live rep e.property.1)⟩
  have inj : Injective f := by
    intro e d eq
    exact Subtype.ext (rep.distinct _ e.property.1 _ d.property.1
      (Growth.same_column (congrArg Subtype.val eq)))
  have onto : Surjective f := by
    rintro ⟨P,hp⟩
    obtain ⟨x,_,live,eq⟩ := point_generator hp
    rcases rep.cover x with dead|⟨e,he,same⟩
    · exact (live ((mem_hull U ∅ x).mpr fun z hz ↦ dead z hz.1)).elim
    have read := (hull_singleton_eq same).symm.trans eq
    have mem := read.subset (sub_hull U {e} rfl)
    have inside : e ∈ F := (show hull U F = F from flat).subset (hp.2.2 mem)
    exact ⟨⟨e,he,inside⟩,Subtype.ext read⟩
  rw [pts,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)

theorem reps_bound (rep : Simplifies U D) (flat : Flat U F) :
    (D ∩ F).ncard ≤ 2 ^ rk U F :=
  (reps_in_flat rep flat).trans_le (pts_le_pow U F)

end GroupOptimization.GeneralDeltaIP.Grid
