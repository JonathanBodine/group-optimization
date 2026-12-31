import GeneralDeltaIP.GridPoints.Basic

/-! # Counting points and flats

One representative from each point spans the full hull. These labels
give distinct evaluation forms on the projection to the hull. Finally
the set of points contained in a flat identifies it.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block Module Function
open scoped Classical

variable {E : Type} [Fintype E] (U : Space E) (F : Set E)

theorem point_reps :
    ∃ r : Points U F → E, (∀ P, r P ∈ P.val ∧ hull U {r P} = P.val) ∧
      hull U (Set.range r) = hull U F := by
  choose r mem _live eq using fun P : Points U F ↦ point_generator P.property
  refine ⟨r,fun P ↦ ⟨mem P,eq P⟩,Set.Subset.antisymm ?_ ?_⟩
  · apply (flat_hull U F).contains_hull
    rintro _ ⟨P,rfl⟩
    exact P.property.2.2 (mem P)
  intro i hi
  by_cases loop : i ∈ hull U ∅
  · exact hull_mono U (Set.empty_subset _) loop
  let P : Points U F := ⟨hull U {i},singleton_point hi loop⟩
  have sub := hull_mono U (Set.singleton_subset_iff.mpr (Set.mem_range_self (f := r) P))
  rw [eq P] at sub
  exact sub (sub_hull U {i} rfl)

theorem rank_le_pts : rk U F ≤ pts U F := by
  obtain ⟨r,_,span⟩ := point_reps U F
  rw [← rank_hull U F,← span,rank_hull]
  refine (Capacity.card U _).trans ?_
  rw [pts,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization r) Set.rangeFactorization_surjective

theorem pts_le_pow : pts U F ≤ 2 ^ rk U F := by
  obtain ⟨r,rep,_⟩ := point_reps U F
  let H := hull U F
  let V := project U H
  let label (P : Points U F) : H := ⟨r P,P.property.2.2 (rep P).1⟩
  let col (P : Points U F) : V →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj (label P)).comp V.subtype
  have inj : Injective col := by
    intro P Q same
    apply Subtype.ext
    rw [← (rep P).2,← (rep Q).2]
    apply hull_singleton_eq
    intro x hx
    exact DFunLike.congr_fun same ⟨_,mem_project.mpr ⟨x,hx,rfl⟩⟩
  let _ := Fintype.ofInjective (fun f : V →ₗ[ZMod 2] ZMod 2 ↦ (f : V → ZMod 2))
    DFunLike.coe_injective
  have le := Fintype.card_le_of_injective col inj
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V →ₗ[ZMod 2] ZMod 2),
    Module.finrank_linearMap,Module.finrank_self,mul_one,ZMod.card,
    show finrank (ZMod 2) V = rk U F from rank_hull U F] at le
  rw [pts,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact le

theorem flats_le_pow :
    {G : Set E | Flat U G ∧ G ⊆ hull U F}.ncard ≤ 2 ^ pts U F := by
  let A := {G : Set E | Flat U G ∧ G ⊆ hull U F}
  let code (G : A) := {P : Points U F | P.val ∈ Points U G.val}
  have sub (G : A) : Points U G.val ⊆ Points U F := by
    intro P hp
    exact ⟨hp.1,hp.2.1,hp.2.2.trans ((flat_hull U _).contains_hull G.property.2)⟩
  have incl (G L : A) (le : code G ⊆ code L) : G.val ⊆ L.val := by
    refine Flat.contains_of_points L.property.1 ?_
    exact fun P hp ↦ le (show (⟨P,sub G hp⟩ : Points U F) ∈ code G from hp)
  have inj : Injective code := fun G L eq ↦
    Subtype.ext (Set.Subset.antisymm (incl G L eq.subset) (incl L G eq.symm.subset))
  have le := Fintype.card_le_of_injective code inj
  rw [Fintype.card_set] at le
  rw [pts,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact le

theorem pointCount : PointCount :=
  fun U F ↦ ⟨rank_le_pts U F,pts_le_pow U F,flats_le_pow U F⟩

end GroupOptimization.GeneralDeltaIP.Grid
