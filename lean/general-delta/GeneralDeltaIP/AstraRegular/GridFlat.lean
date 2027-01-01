import GeneralDeltaIP.AstraRegular.GridPrefix

/-! # Point and flat counts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type}

def hull (U : Space 𝕜 E) (S : Set E) := {i | rk U (insert i S) = rk U S}

def Flat (U : Space 𝕜 E) (F : Set E) := hull U F = F

def Points (U : Space 𝕜 E) (F : Set E) :=
  {P : Set E | Flat U P ∧ rk U P = 1 ∧ P ⊆ hull U F}

def pts (U : Space 𝕜 E) (F : Set E) := (Points U F).ncard

def FlatFacts (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E),
    (∀ S, S ⊆ hull U S ∧ Flat U (hull U S) ∧ rk U (hull U S) = rk U S) ∧
    Monotone (hull U) ∧ (∀ S i, i ∈ hull U S ↔ ∀ x ∈ center U S, x i = 0) ∧
    (∀ D S, hull (center U D) S = hull U (S ∪ D))

def PointCount (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set E),
    rk U F ≤ pts U F ∧ pts U F ≤ Fintype.card 𝕜 ^ rk U F ∧
      {P : Set E | Flat U P ∧ P ⊆ hull U F}.ncard ≤ 2 ^ pts U F

def Density (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ a : ℕ, 1 ≤ a ∧ ∀ {E : Type} [Fintype E] (U : Space 𝕜 E),
    OmitBoth n U → ∀ F : Set E, pts U F ≤ a * rk U F

end

section

variable {E : Type} (U : Space 𝕜 E)

theorem sub_hull (S : Set E) : S ⊆ hull U S := by
  intro i hi
  change rk U (insert i S) = rk U S
  rw [Set.insert_eq_of_mem hi]

variable [Fintype E]

theorem mem_hull (S : Set E) (i : E) :
    i ∈ hull U S ↔ ∀ x ∈ center U S, x i = 0 := by
  change rk U (insert i S) = rk U S ↔ _
  rw [rk,rk,Saturation.finrank_project_insert,Nat.add_eq_left,Submodule.finrank_eq_zero]
  constructor
  · intro eq x hx
    have mem := Submodule.mem_map_of_mem
      (f := (LinearMap.proj i : (E → 𝕜) →ₗ[𝕜] 𝕜)) hx
    unfold center at mem
    rw [eq] at mem
    exact mem
  intro zero
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact zero x hx

theorem hull_mono : Monotone (hull U) := by
  intro S T sub i hi
  apply (mem_hull U T i).mpr
  intro x hx
  exact (mem_hull U S i).mp hi x ⟨hx.1,LinearMap.mem_ker.mpr
    (funext fun j ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨j,sub j.property⟩)⟩

theorem center_hull (S : Set E) : center U (hull U S) = center U S := by
  apply le_antisymm
  · intro x hx
    exact ⟨hx.1,LinearMap.mem_ker.mpr
      (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,sub_hull U S i.property⟩)⟩
  intro x hx
  exact ⟨hx.1,LinearMap.mem_ker.mpr
    (funext fun i ↦ (mem_hull U S i).mp i.property x hx)⟩

theorem flat_hull (S : Set E) : Flat U (hull U S) := by
  unfold Flat
  ext i
  rw [mem_hull,center_hull,← mem_hull]

theorem rank_hull (S : Set E) : rk U (hull U S) = rk U S := by
  have h := Padded.dimension U (hull U S)
  rw [center_hull,← Padded.dimension U S] at h
  exact Nat.add_right_cancel h

theorem hull_center (D S : Set E) : hull (center U D) S = hull U (S ∪ D) := by
  ext i
  change rk (center U D) (insert i S) = rk (center U D) S ↔
    rk U (insert i (S ∪ D)) = rk U (S ∪ D)
  rw [← Set.insert_union,← Outside.pin_rank,← Outside.pin_rank]
  exact Nat.add_right_cancel_iff.symm

theorem flatFacts : FlatFacts 𝕜 := fun U ↦
  ⟨fun S ↦ ⟨sub_hull U S,flat_hull U S,rank_hull U S⟩,hull_mono U,mem_hull U,hull_center U⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F G P : Set E} {i j : E}

theorem Flat.contains_hull (flat : Flat U F) (sub : G ⊆ F) : hull U G ⊆ F :=
  (hull_mono U sub).trans (show hull U F = F from flat).subset

theorem points_mono (U : Space 𝕜 E) : Monotone (Points U) :=
  fun _ _ sub _ hp ↦ ⟨hp.1,hp.2.1,hp.2.2.trans (hull_mono U sub)⟩

theorem pts_mono (U : Space 𝕜 E) : Monotone (pts U) :=
  fun _ _ sub ↦ Set.ncard_le_ncard (points_mono U sub)

theorem rank_empty (U : Space 𝕜 E) : rk U ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using Capacity.card U ∅)

theorem rank_one_iff : rk U {i} = 1 ↔ i ∉ hull U ∅ := by
  change rk U {i} = 1 ↔ ¬ rk U (insert i ∅) = rk U ∅
  have le := Capacity.card U {i}
  rw [Set.ncard_singleton] at le
  rw [rank_empty,show insert i (∅ : Set E) = {i} by ext; simp]
  omega

theorem singleton_point (inside : i ∈ hull U F) (live : i ∉ hull U ∅) :
    hull U {i} ∈ Points U F :=
  ⟨flat_hull U _,(rank_hull U _).trans (rank_one_iff.mpr live),
    (flat_hull U _).contains_hull (Set.singleton_subset_iff.mpr inside)⟩

theorem point_eq_hull (hp : P ∈ Points U F) (hi : i ∈ P) (live : i ∉ hull U ∅) :
    hull U {i} = P := by
  have sub := Set.singleton_subset_iff.mpr hi
  apply Set.Subset.antisymm (Flat.contains_hull hp.1 sub)
  intro j hj
  change rk U (insert j {i}) = rk U {i}
  exact le_antisymm ((Linking.mono U (Set.insert_subset hj sub)).trans_eq
    (hp.2.1.trans (rank_one_iff.mpr live).symm)) (Linking.mono U (Set.subset_insert _ _))

theorem point_generator (hp : P ∈ Points U F) :
    ∃ i ∈ P, i ∉ hull U ∅ ∧ hull U {i} = P := by
  have no : ¬ P ⊆ hull U ∅ := by
    intro sub
    have le := Linking.mono U sub
    rw [hp.2.1,rank_hull,rank_empty] at le
    contradiction
  obtain ⟨i,hi,live⟩ := Set.not_subset.mp no
  exact ⟨i,hi,live,point_eq_hull hp hi live⟩

theorem hull_singleton_eq (same : ∀ x ∈ U, x i = x j) : hull U {i} = hull U {j} := by
  have mem {a b : E} (eq : ∀ x ∈ U, x a = x b) : hull U {a} ⊆ hull U {b} := by
    apply (flat_hull U _).contains_hull
    apply Set.singleton_subset_iff.mpr
    apply (mem_hull U _ _).mpr
    intro x hx
    rw [eq x hx.1]
    exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨b,rfl⟩
  exact Set.Subset.antisymm (mem same) (mem fun x hx ↦ (same x hx).symm)

theorem Flat.contains_of_points (hg : Flat U G) (sub : Points U F ⊆ Points U G) :
    F ⊆ G := by
  intro i hi
  by_cases loop : i ∈ hull U ∅
  · exact hg.contains_hull (Set.empty_subset G) loop
  have point := singleton_point (sub_hull U F hi) loop
  exact hg.contains_hull Set.Subset.rfl ((sub point).2.2 (sub_hull U {i} rfl))

end

section

variable {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set E)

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

theorem pts_le_pow [Fintype 𝕜] : pts U F ≤ Fintype.card 𝕜 ^ rk U F := by
  obtain ⟨r,rep,_⟩ := point_reps U F
  let H := hull U F
  let V := project U H
  let label (P : Points U F) : H := ⟨r P,P.property.2.2 (rep P).1⟩
  let col (P : Points U F) : V →ₗ[𝕜] 𝕜 := (LinearMap.proj (label P)).comp V.subtype
  have inj : Injective col := by
    intro P Q same
    apply Subtype.ext
    rw [← (rep P).2,← (rep Q).2]
    apply hull_singleton_eq
    intro x hx
    exact DFunLike.congr_fun same ⟨_,mem_project.mpr ⟨x,hx,rfl⟩⟩
  let _ := Fintype.ofInjective (fun f : V →ₗ[𝕜] 𝕜 ↦ (f : V → 𝕜))
    DFunLike.coe_injective
  have le := Fintype.card_le_of_injective col inj
  rw [Module.card_eq_pow_finrank (K := 𝕜) (V := V →ₗ[𝕜] 𝕜),
    Module.finrank_linearMap,Module.finrank_self,mul_one,
    show finrank 𝕜 V = rk U F from rank_hull U F] at le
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

theorem pointCount [Fintype 𝕜] : PointCount 𝕜 :=
  fun U F ↦ ⟨rank_le_pts U F,pts_le_pow U F,flats_le_pow U F⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
