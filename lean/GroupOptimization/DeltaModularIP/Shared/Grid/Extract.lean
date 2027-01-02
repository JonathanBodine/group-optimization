import GroupOptimization.DeltaModularIP.Shared.Grid.Thinning
import GroupOptimization.DeltaModularIP.Shared.Mark.Pool
import GroupOptimization.DeltaModularIP.Shared.Wing.Cost

/-! # Every pinned overlap is a lower bound for terminal connectivity -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block Module
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T J : Set E} {k : ℕ}

namespace Capacity

theorem submod (U : Space E) (S T : Set E) :
    rk U (S ∪ T) + rk U (S ∩ T) ≤ rk U S + rk U T :=
  finrank_project_submodular U S T

theorem subadd (U : Space E) (S T : Set E) : rk U (S ∪ T) ≤ rk U S + rk U T :=
  (Nat.le_add_right ..).trans (submod U S T)

theorem card (U : Space E) (S : Set E) : rk U S ≤ S.ncard := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← finrank_pi (R := ZMod 2)]
  exact Submodule.finrank_le _

theorem cut_pin (U : Space E) (J A : Set E) :
    cutOrder (center U J) A ≤ cutOrder U A := by
  have split := subadd U (A ∩ J) (Aᶜ ∩ J)
  rw [← Set.union_inter_distrib_right,Set.union_compl_self,Set.univ_inter] at split
  have left := submod U A J
  have right := submod U Aᶜ J
  have l := Outside.pin_rank U J A
  have r := Outside.pin_rank U J Aᶜ
  have total : rk U J + finrank (ZMod 2) (center U J) = finrank (ZMod 2) U :=
    finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) J)
  have cut (V : Space E) : cutOrder V A + finrank (ZMod 2) V = rk V A + rk V Aᶜ :=
    cutOrder_add_finrank V A
  rw [← @Nat.add_le_add_iff_right _ _ (finrank (ZMod 2) U),cut U,← total,
    add_comm (rk U J),← add_assoc,cut (center U J)]
  omega

theorem mono_left (U : Space E) (T : Set E) {A : Set E} (sub : S ⊆ A) :
    overlap U S T ≤ overlap U A T := by
  have h := submod U (S ∪ T) A
  have le := Linking.mono U (show S ⊆ (S ∪ T) ∩ A from Set.subset_inter Set.subset_union_left sub)
  have eq : (S ∪ T) ∪ A = A ∪ T := by
    rw [Set.union_right_comm,Set.union_eq_self_of_subset_left sub]
  rw [eq] at h
  unfold overlap
  omega

theorem connects_overlap (U : Space E) (S T : Set E) : Connects U S T (overlap U S T) := by
  intro A sub dis
  have other : T ⊆ Aᶜ := fun _ ht ha ↦ Set.disjoint_left.mp dis ha ht
  have h := mono_left U A other
  unfold overlap at h
  rw [Set.union_comm T A,Set.union_comm Aᶜ A,add_comm (rk U T),add_comm (rk U Aᶜ)] at h
  refine (mono_left U T sub).trans (h.trans ?_)
  have full : project U Set.univ = U.map (restrictCoords (ZMod 2) Set.univ) := rfl
  have dim : rk U Set.univ = finrank (ZMod 2) U := by
    have inj : Function.Injective (restrictCoords (ZMod 2) (Set.univ : Set E)) :=
      fun _ _ eq ↦ funext fun i ↦ congrFun eq ⟨i,Set.mem_univ _⟩
    rw [rk,full]
    exact (Submodule.equivMapOfInjective _ inj U).finrank_eq.symm
  rw [Set.union_compl_self,dim]
  exact le_rfl

end Capacity

theorem Connects.unpin (h : Connects (center U J) S T k) : Connects U S T k :=
  fun A sub dis ↦ (h A sub dis).trans (Capacity.cut_pin U J A)

theorem connects_capacity (U : Space E) (S T J : Set E) :
    Connects U S T (capacity U S T J) :=
  (Capacity.connects_overlap (center U J) S T).unpin

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # The capacity of a subset of a linking set -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Module Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T J H : Set E}

namespace Capacity

theorem sub_ind (hj : rk U J = J.ncard) (sub : H ⊆ J) : rk U H = H.ncard := by
  have h := subadd U H (J \ H)
  rw [Set.union_sdiff_cancel sub] at h
  have a := card U H
  have b := card U (J \ H)
  have c := Set.ncard_inter_add_ncard_sdiff_eq_ncard J H
  rw [Set.inter_eq_right.mpr sub] at c
  omega

theorem sub_skew (hj : rk U J = J.ncard) (add : rk U (S ∪ J) = rk U S + J.ncard)
    (sub : H ⊆ J) : rk U (S ∪ H) = rk U S + H.ncard := by
  have hi := sub_ind hj sub
  have le := mono_left U S sub
  unfold overlap at le
  rw [Set.union_comm H S, Set.union_comm J S] at le
  have := subadd U S H
  omega

end Capacity

theorem LinkingSet.subset (h : LinkingSet U S T J) (sub : H ⊆ J) : LinkingSet U S T H :=
  ⟨h.off.mono_right sub, Capacity.sub_ind h.ind sub,
    Capacity.sub_skew h.ind h.left sub, Capacity.sub_skew h.ind h.right sub⟩

theorem LinkingSet.formula (h : LinkingSet U S T H) :
    capacity U S T H = overlap U S T + nullity (center U (S ∪ T)) H := by
  have a := Outside.pin_rank U H S
  have b := Outside.pin_rank U H T
  have c := Outside.pin_rank U H (S ∪ T)
  have d := Outside.pin_rank U (S ∪ T) H
  rw [Set.union_comm H] at d
  have := Capacity.subadd U S T
  have := Capacity.card (center U (S ∪ T)) H
  have := h.ind
  have := h.left
  have := h.right
  unfold capacity overlap nullity
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Ranks and connectivity with padded labels

A pin restricts a space by at most one dimension per label. The rank
formula for the dual converts this to deletion with independent free
coordinates in the vacated positions.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block Module
open scoped Classical

namespace Padded

variable {E : Type} [Fintype E]

theorem dual_rank (U : Space E) (S : Set E) :
    rk (dual U) S + finrank (ZMod 2) U = S.ncard + rk U Sᶜ := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact finrank_project_dual_add_finrank U S

theorem dimension (U : Space E) (D : Set E) :
    rk U D + finrank (ZMod 2) (center U D) = finrank (ZMod 2) U :=
  finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) D)

theorem loss (U : Space E) (D S : Set E) :
    cutOrder U S ≤ cutOrder (center U D) S + D.ncard := by
  have cut (V : Space E) : cutOrder V S + finrank (ZMod 2) V = rk V S + rk V Sᶜ :=
    cutOrder_add_finrank V S
  have l := Linking.mono U (show S ⊆ S ∪ D from Set.subset_union_left)
  have r := Linking.mono U (show Sᶜ ⊆ Sᶜ ∪ D from Set.subset_union_left)
  rw [← Outside.pin_rank] at l r
  have dim := dimension U D
  have size := Capacity.card U D
  rw [← @Nat.add_le_add_iff_right _ _ (finrank (ZMod 2) U),cut U,← dim,
    add_comm (rk U D),← add_assoc,add_right_comm (cutOrder (center U D) S),
    cut (center U D)]
  omega

end Padded

theorem freeRank :
    open Finset Matrix Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (D S : Set E),
      rk (free U D) S = rk U (S \ D) + (S ∩ D).ncard := by
  intro E _ U D S
  have read := Padded.dual_rank (center (dual U) D) S
  have dim := Padded.dimension (dual U) D
  have pin := Outside.pin_rank (dual U) D Sᶜ
  have eq : (S \ D)ᶜ = Sᶜ ∪ D := by ext; simp; tauto
  have dualRank := Padded.dual_rank (dual U) (S \ D)
  rw [dual_dual,eq] at dualRank
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard S D
  have total := congrArg (fun r ↦ r + rk (dual U) D) read
  rw [add_assoc,add_assoc,add_comm _ (rk (dual U) D),dim,pin] at total
  unfold free
  omega

theorem outward :
    open Finset Matrix Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (S T D : Set E) (k : ℕ),
      Connects (free U D) S T k → Connects U S T k := by
  intro E _ U S T D k h A sub dis
  have bound := h A sub dis
  rw [free,cutOrder_dual] at bound
  exact (bound.trans (Capacity.cut_pin (dual U) D A)).trans_eq (cutOrder_dual U A)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Closure of a set of coordinates

A label lies in the hull exactly when its evaluation vanishes on the
pinned subspace. Pinning the entire hull therefore imposes no additional
equations. This gives both idempotence and rank preservation.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} (U : Space E)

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
      (f := (LinearMap.proj i : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2)) hx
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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Points as singleton hulls

Every nonloop label in a rank-one flat generates it. A flat contains
all loops and is specified by the rank-one flats it contains.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F G P : Set E} {i j : E}

theorem Flat.contains_hull (flat : Flat U F) (sub : G ⊆ F) : hull U G ⊆ F :=
  (hull_mono U sub).trans (show hull U F = F from flat).subset

theorem points_mono (U : Space E) : Monotone (Points U) :=
  fun _ _ sub _ hp ↦ ⟨hp.1,hp.2.1,hp.2.2.trans (hull_mono U sub)⟩

theorem pts_mono (U : Space E) : Monotone (pts U) :=
  fun _ _ sub ↦ Set.ncard_le_ncard (points_mono U sub)

theorem rank_empty (U : Space E) : rk U ∅ = 0 :=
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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Counting points and flats

One representative from each point spans the full hull. These labels
give distinct evaluation forms on the projection to the hull. Finally
the set of points contained in a flat identifies it.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Ladders of spanning layers -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} {U : Space E} {P Q : Set E} {F : ℕ → Set E} {t i j : ℕ}

theorem Ladder.flatAt (h : Ladder U F t) (hi : i ≤ t) : Flat U (F i) := by
  cases i with
  | zero => exact h.start
  | succ i => exact (h.step i hi).high

theorem Ladder.monoAt (h : Ladder U F t) (hij : i ≤ j) (hj : j ≤ t) : F i ⊆ F j := by
  induction j, hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.step j hj).sub

theorem Good.one (flat : Flat U P) (one : rk U P = 1) : Good U P :=
  ⟨fun _ ↦ P,0,⟨flat,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩,one,rfl⟩

theorem Good.extend (h : Good U P) (layer : Layer U P Q) : Good U Q := by
  obtain ⟨F,t,lad,one,rfl⟩ := h
  let G := fun i ↦ if i ≤ t then F i else Q
  have eq (i : ℕ) (hi : i ≤ t) : G i = F i := ite_eq_left hi
  have last : G (t+1) = Q := ite_eq_right (by omega)
  refine ⟨G,t+1,⟨?_,?_⟩,?_,last⟩
  · rw [eq 0 (Nat.zero_le _)]
    exact lad.start
  · intro i hi
    rw [eq i (by omega)]
    by_cases old : i < t
    · rw [eq (i+1) old]
      exact lad.step i old
    have : i = t := by omega
    rw [this,last]
    exact layer
  · rw [eq 0 (Nat.zero_le _),one]

variable [Fintype E] {S : Set E} {e a : E}

/-- A spanning subset of a flat has that flat as its hull. -/
theorem Flat.hull_eq_of_rank (h : Flat U P) (sub : S ⊆ P) (rank : rk U S = rk U P) :
    hull U S = P := by
  refine Set.Subset.antisymm (h.contains_hull sub) ?_
  intro i hi
  change rk U (insert i S) = rk U S
  exact le_antisymm ((Linking.mono U (Set.insert_subset hi sub)).trans_eq rank.symm)
    (Linking.mono U (Set.subset_insert _ _))

/-- An external contraction preserves the rank of every subset of the flat. -/
theorem Flat.rank_project (h : Flat U P) (he : e ∉ P) (sub : S ⊆ P) :
    rk (center U {e}) S = rk U S := by
  have ne : rk U (insert e S) ≠ rk U S := fun eq ↦ he (h.contains_hull sub eq)
  have lo := Linking.mono U (Set.subset_insert e S)
  have hi := Capacity.subadd U S {e}
  have one := Capacity.card U {e}
  rw [Set.ncard_singleton] at one
  have pin := Outside.pin_rank U {e} S
  rw [Set.union_comm,Set.singleton_union] at hi pin
  omega

theorem Flat.mem_project (h : Flat U P) (he : e ∉ P) (sub : S ⊆ P) (ha : a ∈ P) :
    a ∈ hull (center U {e}) S ↔ a ∈ hull U S := by
  change rk _ (insert a S) = rk _ S ↔ rk _ (insert a S) = rk _ S
  rw [h.rank_project he (Set.insert_subset ha sub),h.rank_project he sub]

theorem Layer.project (h : Layer U P Q) (he : e ∉ Q) :
    Layer (center U {e}) (hull (center U {e}) P) (hull (center U {e}) Q) := by
  let V := center U {e}
  refine ⟨flat_hull _ _,flat_hull _ _,hull_mono _ h.sub,?_,?_⟩
  · rw [rank_hull,rank_hull,h.high.rank_project he Set.Subset.rfl,
      h.high.rank_project he h.sub,h.rise]
  have sub : Q \ P ⊆ hull V Q \ hull V P := by
    rintro a ⟨ha,hp⟩
    exact ⟨sub_hull V Q ha,fun mem ↦ hp (h.low.contains_hull Set.Subset.rfl
      ((h.high.mem_project he h.sub ha).mp mem))⟩
  refine le_antisymm (Linking.mono _ Set.sdiff_subset) (le_trans ?_ (Linking.mono V sub))
  unfold V
  rw [rank_hull,h.high.rank_project he Set.Subset.rfl,
    h.high.rank_project he Set.sdiff_subset,h.span]

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Two-flat covers and projections of good flats -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q A B : Set E}

/-- Once the low flat is on one side of a cover, either that side spans
the high flat or the other side contains the whole spanning difference. -/
private theorem cover_step (h : Layer U P Q) (fa : Flat U A) (fb : Flat U B)
    (cov : Q ⊆ A ∪ B) (low : P ⊆ A) : Q ⊆ A ∨ Q ⊆ B := by
  by_cases sub : Q \ P ⊆ B
  · right
    exact (h.high.hull_eq_of_rank Set.sdiff_subset h.span).symm.subset.trans (fb.contains_hull sub)
  obtain ⟨e,⟨eq,ep⟩,eb⟩ := Set.not_subset.mp sub
  have ea := (cov eq).resolve_right eb
  have neq : rk U (insert e P) ≠ rk U P :=
    fun mem ↦ ep (h.low.contains_hull Set.Subset.rfl mem)
  have inside := Set.insert_subset eq h.sub
  have rank : rk U (insert e P) = rk U Q := by
    have := Linking.mono U (Set.subset_insert e P)
    have := Linking.mono U inside
    have := h.rise
    omega
  left
  exact (h.high.hull_eq_of_rank inside rank).symm.subset.trans
    (fa.contains_hull (Set.insert_subset ea low))

theorem goodCover :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (P A B : Set E),
      Good U P → Flat U A → Flat U B → P ⊆ A ∪ B → P ⊆ A ∨ P ⊆ B := by
  intro E _ U P A B good fa fb
  obtain ⟨F,t,lad,one,rfl⟩ := good
  induction t with
  | zero =>
    intro cov
    have pt : F 0 ∈ Points U (F 0) := ⟨lad.start,one,sub_hull _ _⟩
    obtain ⟨e,he,_,eq⟩ := point_generator pt
    rcases cov he with ha | hb
    · exact Or.inl (eq.symm.subset.trans (fa.contains_hull (Set.singleton_subset_iff.mpr ha)))
    · exact Or.inr (eq.symm.subset.trans (fb.contains_hull (Set.singleton_subset_iff.mpr hb)))
  | succ t ih =>
    intro cov
    have step := lad.step t (by omega)
    have before : Ladder U F t := ⟨lad.start,fun i hi ↦ lad.step i (by omega)⟩
    rcases ih before (step.sub.trans cov) with ha | hb
    · exact cover_step step fa fb cov ha
    · exact (cover_step step fb fa (cov.trans (Set.union_comm _ _).subset) hb).symm

theorem Ladder.project {F : ℕ → Set E} {t : ℕ} {e : E} (h : Ladder U F t) (he : e ∉ F t) :
    Ladder (center U {e}) (fun i ↦ hull (center U {e}) (F i)) t :=
  ⟨flat_hull _ _,fun i hi ↦ (h.step i hi).project (fun mem ↦ he (h.monoAt hi le_rfl mem))⟩

theorem goodProjection :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E) (e : E),
      Good U P → e ∉ P → Good (center U {e}) (hull (center U {e}) P) := by
  intro E _ U P e good
  obtain ⟨F,t,lad,one,rfl⟩ := good
  intro he
  refine ⟨_,_,lad.project he,?_,rfl⟩
  rw [rank_hull,(lad.flatAt le_rfl).rank_project he (lad.monoAt (Nat.zero_le _) le_rfl),one]

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Adjacent tight cuts at a critical label

After a pin the singleton has order zero, and the same holds after a
padded deletion by duality. Both placements of the label in a deficient
cut therefore stay deficient. Restoring the label can raise the order by
at most one, forcing equality with the terminal connectivity bound.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Binary Block Mark

namespace TightStep

variable {E : Type} [Fintype E] {U V : Space E} {S T : Set E} {k : ℕ} {e : E}

theorem zero (U : Space E) (e : E) : cutOrder (center U {e}) {e} = 0 := by
  have pin := Outside.pin_rank U {e} {e}
  rw [Set.union_self] at pin
  have le : cutOrder (center U {e}) {e} ≤ rk (center U {e}) {e} :=
    cutOrder_le_finrank_project _ _
  omega

theorem paired (con : Connects U S T k) (out : e ∉ S ∪ T)
    (fail : ¬ Connects V S T k) (trivial : cutOrder V {e} = 0)
    (loss : ∀ A, cutOrder U A ≤ cutOrder V A + 1) : PairedCuts U S T k e := by
  unfold Connects at fail
  push Not at fail
  obtain ⟨A,sub,sep,low⟩ := fail
  have tight (B) (sb : S ⊆ B) (bt : Disjoint B T) (le : cutOrder V B ≤ cutOrder V A) :
      Tight U S T k B := by
    have upper := loss B
    exact ⟨sb,bt,le_antisymm (by omega) (con B sb bt)⟩
  let D := A \ {e}
  have sd : S ⊆ D := fun x hx ↦ ⟨sub hx,fun eq ↦ out (.inl ((show x = e from eq) ▸ hx))⟩
  have dt : Disjoint D T := sep.mono_left Set.sdiff_subset
  have le : cutOrder V D ≤ cutOrder V A := by
    simpa [D,trivial] using cutOrder_diff_le V A {e}
  refine ⟨D,fun h ↦ h.2 rfl,tight D sd dt le,
    tight (insert e D) (sd.trans (Set.subset_insert e D)) ?_ ?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ (rfl|hit) ht
    · exact out (.inr ht)
    exact Set.disjoint_left.mp dt hit ht
  have union : insert e D = {e} ∪ D := by ext; simp
  rw [union]
  exact (cutOrder_union_le V {e} D).trans (by rwa [trivial,zero_add])

end TightStep

theorem tightStep :
    open Finset Matrix Module Function in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (k : ℕ) (e : E),
      Disjoint S T → Connects U S T k → e ∉ S ∪ T →
      (¬ Connects (center U {e}) S T k ∨ ¬ Connects (free U {e}) S T k) →
      PairedCuts U S T k e := by
  intro E _ U S T k e _ con out fail
  rcases fail with pin | del
  · exact TightStep.paired con out pin (TightStep.zero U e)
      (fun A ↦ by simpa using Padded.loss U {e} A)
  apply TightStep.paired con out del
  · rw [free,cutOrder_dual,TightStep.zero]
  intro A
  simpa [free] using Padded.loss (dual U) {e} A

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Distinct flats with the same image under contraction

The projected hull of a flat avoiding a label is obtained by adjoining
that label. Its rank in the original space is one larger.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F : Set (Set E)} {e : E}
  {P Q : Set E} {j : ℕ}

theorem overFlat_bounds (hp : P ∈ overFlat U F e Q) : e ∈ Q ∧ P ⊆ Q := by
  rw [← hp.2.2, hull_center]
  exact ⟨sub_hull U _ (.inr rfl), fun _ h ↦ sub_hull U _ (.inl h)⟩

namespace Collision

theorem rise (hp : Flat U P) (out : e ∉ P) :
    rk U (P ∪ {e}) = rk U P + 1 := by
  rw [← Outside.pin_rank, hp.rank_project out Set.Subset.rfl, rank_one_iff.mpr]
  exact fun h ↦ out (hp.contains_hull (Set.empty_subset _) h)

theorem above_of_many (level : Level U j F) (many : 2 ≤ (overFlat U F e Q).ncard) :
    Q ∈ above U j F := by
  have two : ¬ (overFlat U F e Q).Subsingleton :=
    fun one ↦ (Nat.not_lt_of_ge (Set.ncard_le_one_iff_subsingleton.mpr one)) many
  obtain ⟨P,hp,R,hr,ne⟩ := Set.not_subsingleton_iff.mp two
  obtain ⟨eq,sub⟩ := overFlat_bounds hp
  refine ⟨?_,?_,P,hp.1,R,hr.1,ne,sub,(overFlat_bounds hr).2,?_⟩
  · rw [← hp.2.2, hull_center]
    exact flat_hull _ _
  · obtain ⟨flat,rank⟩ := level P hp.1
    rw [← hp.2.2, hull_center, rank_hull, rise flat hp.2.1, rank]
  · exact fun cover ↦ (cover eq).elim hp.2.1 hr.2.1

theorem over_of_mem (level : Level U j F) (flat : Flat U Q) (rank : rk U Q = j+1)
    (hp : P ∈ F) (sub : P ⊆ Q) (inside : e ∈ Q) (out : e ∉ P) :
    P ∈ overFlat U F e Q := by
  refine ⟨hp,out,?_⟩
  rw [hull_center]
  apply flat.hull_eq_of_rank (Set.union_subset sub (Set.singleton_subset_iff.mpr inside))
  rw [rise (level P hp).1 out, (level P hp).2, rank]

end Collision

theorem collide :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)) (D : Set E),
      Level U j F → Simplifies U D → ∀ Q,
        Q ∈ above U j F ↔ ∃ e ∈ D, 2 ≤ (overFlat U F e Q).ncard := by
  intro E _ U j F D level simple Q
  constructor
  · rintro ⟨flat,rank,P,hp,R,hr,ne,sub,sub',miss⟩
    obtain ⟨a,ha,out⟩ := Set.not_subset.mp miss
    have live : ¬ ∀ x ∈ U, x a = 0 := by
      intro zero
      exact out (.inl ((level P hp).1.contains_hull Set.Subset.rfl
        ((mem_hull U P a).mpr fun x hx ↦ zero x hx.1)))
    obtain ⟨e,he,same⟩ := (simple.cover a).resolve_left live
    have iff (S : Set E) (fs : Flat U S) : a ∈ S ↔ e ∈ S := by
      have eq := hull_singleton_eq same
      constructor
      · intro h
        exact fs.contains_hull (Set.singleton_subset_iff.mpr h)
          (eq.symm.subset (sub_hull U {e} rfl))
      · intro h
        exact fs.contains_hull (Set.singleton_subset_iff.mpr h)
          (eq.subset (sub_hull U {a} rfl))
    have inside := (iff Q flat).mp ha
    have left := Collision.over_of_mem level flat rank hp sub inside
      (fun h ↦ out (.inl ((iff P (level P hp).1).mpr h)))
    have right := Collision.over_of_mem level flat rank hr sub' inside
      (fun h ↦ out (.inr ((iff R (level R hr).1).mpr h)))
    refine ⟨e,he,?_⟩
    by_contra! small
    exact ne (Set.ncard_le_one_iff_subsingleton.mp (Nat.le_of_lt_succ small) left right)
  · rintro ⟨e,_,many⟩
    exact Collision.above_of_many level many

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Counting losses under contraction

The flats avoiding the contracted label split into fibers over the image.
Each fiber costs its cardinality minus one, so only collisions contribute.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block Finset
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F : Set (Set E)} {e : E} {j : ℕ}

namespace Collision

omit [Fintype E] in
private theorem card (A : Set (Set E)) [Fintype A] : A.toFinset.card = A.ncard := by
  rw [Set.toFinset_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

theorem count (U : Space E) (F : Set (Set E)) (e : E) :
    {P ∈ F | e ∉ P}.ncard =
    (reduceAt U F e).ncard +
      ∑ Q ∈ (reduceAt U F e).toFinset, ((overFlat U F e Q).ncard - 1) := by
  let A := {P ∈ F | e ∉ P}
  let f := hull (center U {e})
  have maps : ∀ P ∈ A.toFinset, f P ∈ (reduceAt U F e).toFinset :=
    fun P hp ↦ Set.mem_toFinset.mpr ⟨P,Set.mem_toFinset.mp hp,rfl⟩
  calc
    _ = ∑ _P ∈ A.toFinset, (1 : ℕ) := by
      rw [sum_const,smul_eq_mul,mul_one,card]
    _ = ∑ Q ∈ (reduceAt U F e).toFinset, (1 + ((overFlat U F e Q).ncard - 1)) := by
      rw [← sum_fiberwise_of_maps_to maps]
      refine sum_congr rfl fun Q hq ↦ ?_
      have eq : A.toFinset.filter (fun P ↦ f P = Q) = (overFlat U F e Q).toFinset := by
        ext P
        rw [mem_filter, Set.mem_toFinset, Set.mem_toFinset]
        exact and_assoc
      obtain ⟨P,⟨hp,out⟩,same⟩ := Set.mem_toFinset.mp hq
      have pos : 0 < (overFlat U F e Q).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨P,hp,out,same⟩
      rw [sum_const,smul_eq_mul,mul_one,eq,card]
      omega
    _ = _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card]

theorem excess (level : Level U j F) (e : E) :
    ∑ Q ∈ (reduceAt U F e).toFinset, ((overFlat U F e Q).ncard - 1) =
    ∑ Q ∈ (above U j F).toFinset, ((overFlat U F e Q).ncard - 1) := by
  have sum_eq (A : Set (Set E)) (sub : ∀ Q, 2 ≤ (overFlat U F e Q).ncard → Q ∈ A) :
      ∑ Q ∈ A.toFinset, ((overFlat U F e Q).ncard - 1) =
      ∑ Q, ((overFlat U F e Q).ncard - 1) := by
    refine sum_subset (subset_univ _) fun Q _ out ↦ ?_
    have := mt (sub Q) (mt Set.mem_toFinset.mpr out)
    omega
  refine (sum_eq _ ?_).trans (sum_eq _ (fun _ ↦ above_of_many level)).symm
  intro Q many
  obtain ⟨P,mem,out,same⟩ := (Set.ncard_pos (overFlat U F e Q).toFinite).mp (by omega)
  exact ⟨P,⟨mem,out⟩,same⟩

end Collision

theorem lossFormula :
    open Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)) (e : E),
      Level U j F → e ∉ hull U ∅ →
      F.ncard = (reduceAt U F e).ncard + {P ∈ F | e ∈ P}.ncard +
        ∑ Q ∈ (above U j F).toFinset, ((overFlat U F e Q).ncard - 1) := by
  intro E _ U j F e level _
  have split : {P ∈ F | e ∈ P}.ncard + {P ∈ F | e ∉ P}.ncard = F.ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard F {P | e ∈ P}
  rw [Collision.count U, Collision.excess level] at split
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Cocircuits as minimal nonempty restricted supports -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F G C : Set E}

omit [Fintype E] in
theorem Cocut.nonempty (h : Cocut U F C) : C.Nonempty := by
  rcases C.eq_empty_or_nonempty with rfl | ne
  · have rank := h.rank
    rw [Set.sdiff_empty] at rank
    omega
  exact ne

/-- Enlarge a nonspanning set to a hyperplane of the restriction. -/
theorem Flat.cocut_avoiding (flat : Flat U F) (sub : G ⊆ F) (lt : rk U G < rk U F) :
    ∃ C ⊆ F \ G, Cocut U F C := by
  let family := {A : Set E | G ⊆ A ∧ A ⊆ F ∧ rk U A < rk U F}
  obtain ⟨A,⟨ga,af,low⟩,best⟩ := Set.exists_max_image family Set.ncard family.toFinite
    ⟨G,Set.Subset.rfl,sub,lt⟩
  have closed : Flat U A := by
    have top : rk U (hull U A) < rk U F := by rwa [rank_hull]
    exact (Set.eq_of_subset_of_ncard_le (sub_hull U A)
      (best _ ⟨ga.trans (sub_hull U A),flat.contains_hull af,top⟩)).symm
  obtain ⟨e,he,off⟩ := Set.not_subset.mp (show ¬ F ⊆ A from
    fun le ↦ low.not_ge (Linking.mono U le))
  have full : rk U F ≤ rk U (insert e A) := by
    by_contra! bad
    have le := best _ ⟨ga.trans (Set.subset_insert e A),Set.insert_subset he af,bad⟩
    rw [Set.ncard_insert_of_notMem off] at le
    omega
  have hi := Capacity.subadd U A {e}
  have one := Capacity.card U {e}
  rw [Set.ncard_singleton] at one
  rw [Set.union_comm,Set.singleton_union] at hi
  have diff : F \ (F \ A) = A := by
    ext i
    have : i ∈ A → i ∈ F := fun h ↦ af h
    simp only [Set.mem_sdiff]
    tauto
  refine ⟨F \ A,fun i hi ↦ ⟨hi.1,fun gi ↦ hi.2 (ga gi)⟩,Set.sdiff_subset,?_,?_⟩
  · rwa [diff]
  · rw [diff]
    omega

/-- A word separating one point from the hyperplane separates its entire complement. -/
theorem Cocut.word (co : Cocut U F C) (flat : Flat U F) :
    ∃ x ∈ U, activeOn F x = C := by
  obtain ⟨e,he⟩ := co.nonempty
  have out (i : E) (hi : i ∈ C) : i ∉ hull U (F \ C) :=
    fun h ↦ ((show hull U (F \ C) = F \ C from co.flat).subset h).2 hi
  have ne := out e he
  rw [mem_hull] at ne
  push Not at ne
  obtain ⟨x,hx,nz⟩ := ne
  have zero (i : E) (hi : i ∈ F \ C) : x i = 0 :=
    congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi⟩
  refine ⟨x,hx.1,Set.Subset.antisymm ?_ ?_⟩
  · rintro i ⟨hi,live⟩
    by_contra miss
    exact live (zero i ⟨hi,miss⟩)
  intro i hi
  refine ⟨co.sub hi,fun z ↦ nz ?_⟩
  have sub : insert i (F \ C) ⊆ F := Set.insert_subset (co.sub hi) Set.sdiff_subset
  have rank : rk U (insert i (F \ C)) = rk U F := by
    have rise : rk U (insert i (F \ C)) ≠ rk U (F \ C) := out i hi
    have lo := Linking.mono U (Set.subset_insert i (F \ C))
    have up := Linking.mono U sub
    have eq := co.rank
    omega
  have member := (flat.hull_eq_of_rank sub rank).symm.subset (co.sub he)
  apply (mem_hull U _ _).mp member x
  refine ⟨hx.1,LinearMap.mem_ker.mpr ?_⟩
  funext j
  change x j.val = 0
  rcases j.property with eq | hj
  · rwa [eq]
  exact zero _ hj

theorem coSupport :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (F : Set E), Flat U F →
      (0 < rk U F → ∃ C, Cocut U F C) ∧
      (∀ C, Cocut U F C → ∃ x ∈ U, activeOn F x = C) ∧
      (∀ x ∈ U, (activeOn F x).Nonempty → ∃ C ⊆ activeOn F x, Cocut U F C) := by
  intro E _ U F flat
  refine ⟨?_,fun _ co ↦ co.word flat,?_⟩
  · intro pos
    obtain ⟨C,_,co⟩ := flat.cocut_avoiding (Set.empty_subset F) (by rwa [rank_empty])
    exact ⟨C,co⟩
  rintro x hx ⟨i,hi,live⟩
  let G := F \ activeOn F x
  have pin : x ∈ center U G := by
    refine ⟨hx,LinearMap.mem_ker.mpr ?_⟩
    funext j
    change x j.val = 0
    by_contra nz
    exact j.property.2 ⟨j.property.1,nz⟩
  have sub : G ⊆ F := Set.sdiff_subset
  have lt : rk U G < rk U F := by
    refine lt_of_le_of_ne (Linking.mono U sub) ?_
    intro eq
    exact live ((mem_hull U G i).mp ((flat.hull_eq_of_rank sub eq).symm.subset hi) x pin)
  obtain ⟨C,avoids,co⟩ := flat.cocut_avoiding sub lt
  refine ⟨C,?_,co⟩
  intro j hj
  by_contra miss
  exact (avoids hj).2 ⟨(avoids hj).1,miss⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # A lightest cocircuit loses at most a factor of two on restriction -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F C D : Set E}

theorem Lightest.le_word (light : Lightest U F C D) (flat : Flat U F)
    {x : Bits E} (hx : x ∈ U) (live : (activeOn F x).Nonempty) :
    (D ∩ C).ncard ≤ (D ∩ activeOn F x).ncard := by
  obtain ⟨A,sub,co⟩ := (coSupport U F flat).2.2 x hx live
  exact (light.2 A co).trans (Set.ncard_le_ncard (Set.inter_subset_inter_right _ sub))

/-- The two lifts agree on the hyperplane and have complementary supports off it. -/
theorem coHalf :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (F C D : Set E), Flat U F →
      Lightest U F C D → ∀ B, Cocut U (F \ C) B → (D ∩ C).ncard ≤ 2 * (D ∩ B).ncard := by
  intro E _ U F C D flat light B co
  obtain ⟨x,hx,sx⟩ := light.1.word flat
  obtain ⟨y,hy,sy⟩ := co.word light.1.flat
  have same (i : E) (hi : i ∈ F \ C) : (x+y) i = y i := by
    have z : x i = 0 := by
      by_contra nz
      exact hi.2 (sx.subset ⟨hi.1,nz⟩)
    rw [Pi.add_apply,z,zero_add]
  obtain ⟨e,he⟩ := co.nonempty
  have live := sy.symm.subset he
  have lo := light.le_word flat hy ⟨e,live.1.1,live.2⟩
  have lo' := light.le_word flat (U.add_mem hx hy) ⟨e,live.1.1,by
    rw [same e live.1]
    exact live.2⟩
  let A := D ∩ activeOn F y
  let A' := D ∩ activeOn F (x+y)
  have union : A ∪ A' ⊆ (D ∩ C) ∪ (D ∩ B) := by
    intro i hi
    by_cases mem : i ∈ C
    · exact Or.inl ⟨hi.elim (fun h ↦ h.1) (fun h ↦ h.1),mem⟩
    right
    rcases hi with ⟨hd,hf,nz⟩ | ⟨hd,hf,nz⟩
    · exact ⟨hd,sy.subset ⟨⟨hf,mem⟩,nz⟩⟩
    · rw [same i ⟨hf,mem⟩] at nz
      exact ⟨hd,sy.subset ⟨⟨hf,mem⟩,nz⟩⟩
  have inter : A ∩ A' ⊆ D ∩ B := by
    rintro i ⟨⟨hd,hf,nz⟩,_,_,both⟩
    refine ⟨hd,sy.subset ⟨⟨hf,?_⟩,nz⟩⟩
    intro mem
    have cancel : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0 := by decide
    exact both (cancel _ _ (sx.symm.subset mem).2 nz)
  have up := (Set.ncard_le_ncard union).trans (Set.ncard_union_le _ _)
  have up' := Set.ncard_le_ncard inter
  have count := Set.ncard_union_add_ncard_inter A A'
  change (D ∩ C).ncard ≤ A.ncard at lo
  change (D ∩ C).ncard ≤ A'.ncard at lo'
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # An independent set attaining a prescribed connectivity

Choose a smallest set of pins witnessing the linking inequality. Replacing
it by a basis over either terminal set preserves the inequality, since the
other terminal rank decreases by at most the loss in the rank of the pins.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Mark Block Relations Module
open scoped Classical

namespace Maximum

variable {E : Type} [Fintype E] {U : Space E} {S T H J : Set E} {k : ℕ}

/-- Select a basis of the added labels relative to a given set. -/
theorem basis (U : Space E) (S H : Set E) :
    ∃ J ⊆ H, rk U (S ∪ J) = rk U (S ∪ H) ∧ rk U (S ∪ J) = rk U S + J.ncard := by
  induction H, Set.toFinite H using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.Subset.rfl,rfl,by simp⟩
  | @insert e H fresh _ ih =>
    obtain ⟨J,sub,same,ind⟩ := ih
    by_cases eq : rk U (S ∪ H) = rk U (S ∪ insert e H)
    · exact ⟨J,sub.trans (Set.subset_insert _ _),same.trans eq,ind⟩
    have lo := Linking.mono U (show S ∪ H ⊆ S ∪ insert e H from
      Set.union_subset_union_right _ (Set.subset_insert e H))
    have hi : rk U (S ∪ insert e H) ≤ rk U (S ∪ H) + 1 := by
      rw [Set.union_insert]
      exact Saturation.finrank_project_insert_le U _ _
    let A := S ∪ insert e J
    have un : A ∪ (S ∪ H) = S ∪ insert e H := by
      ext x
      have h := @sub x
      simp only [A,Set.mem_union,Set.mem_insert_iff]
      tauto
    have inside : S ∪ J ⊆ A ∩ (S ∪ H) :=
      Set.subset_inter (Set.union_subset_union_right _ (Set.subset_insert e J))
        (Set.union_subset_union_right _ sub)
    have order : rk U (A ∪ (S ∪ H)) + rk U (A ∩ (S ∪ H)) ≤ rk U A + rk U (S ∪ H) :=
      finrank_project_submodular U _ _
    rw [un] at order
    have low := Linking.mono U inside
    have high := Linking.mono U (show A ⊆ S ∪ insert e H from
      Set.union_subset_union_right _ (Set.insert_subset_insert sub))
    have off : e ∉ J := fun h ↦ fresh (sub h)
    refine ⟨insert e J,Set.insert_subset_insert sub,?_,?_⟩
    · change rk U A = _
      omega
    rw [Set.ncard_insert_of_notMem off]
    change rk U A = _
    omega

def Attains (U : Space E) (S T H : Set E) (k : ℕ) : Prop :=
  k + rk U H + rk U (S ∪ T ∪ H) ≤ rk U (S ∪ H) + rk U (T ∪ H)

omit [Fintype E] in
theorem Attains.swap (ok : Attains U S T H k) : Attains U T S H k := by
  unfold Attains at *
  rw [Set.union_comm T S,add_comm (rk U (T ∪ H))]
  exact ok

theorem Attains.restrict (ok : Attains U S T H k) (sub : J ⊆ H)
    (same : rk U (S ∪ J) = rk U (S ∪ H)) : Attains U S T J k := by
  have bound : rk U (T ∪ J ∪ H) + rk U ((T ∪ J) ∩ H) ≤ rk U (T ∪ J) + rk U H :=
    finrank_project_submodular U _ _
  rw [Set.union_assoc,Set.union_eq_self_of_subset_left sub] at bound
  have pins := Linking.mono U (Set.subset_inter (show J ⊆ T ∪ J from Set.subset_union_right) sub)
  have all := Linking.mono U (Set.union_subset_union_right (S ∪ T) sub)
  unfold Attains at *
  omega

theorem additive (ok : Attains U S T H k)
    (least : ∀ J ⊆ H, Attains U S T J k → H.ncard ≤ J.ncard) :
    rk U (S ∪ H) = rk U S + H.ncard := by
  obtain ⟨J,sub,same,ind⟩ := basis U S H
  have eq := Set.eq_of_subset_of_ncard_le sub (least J sub (ok.restrict sub same))
  exact eq ▸ ind

end Maximum

theorem maximumLink :
    open Finset Matrix Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (k : ℕ),
      Disjoint S T → Connects U S T k → ∃ J : Set E, LinkingSet U S T J ∧ k ≤ capacity U S T J := by
  intro E _ U S T k dis con
  obtain ⟨H,off,ok⟩ := Mark.link U Tᶜ S k (fun _ h ↦ Set.disjoint_left.mp dis h)
    (fun A sub out ↦ con A sub (Set.disjoint_left.mpr fun _ h ↦ out h))
  unfold Holds at ok
  rw [compl_compl] at ok
  let F := {J : Set E | J ⊆ H ∧ Maximum.Attains U S T J k}
  have start : H ∈ F := ⟨Set.Subset.rfl,ok⟩
  obtain ⟨J,⟨sub,att⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨_,start⟩
  have left := Maximum.additive att (fun I h m ↦ least _ ⟨h.trans sub,m⟩)
  have right := Maximum.additive att.swap (fun I h m ↦ least _ ⟨h.trans sub,m.swap⟩)
  have away : Disjoint (S ∪ T) J := by
    apply Set.disjoint_left.mpr
    intro x h hx
    exact h.elim (off (sub hx)).2 (off (sub hx)).1
  have bound : rk U (S ∪ J) + rk U (S ∩ J) ≤ rk U S + rk U J :=
    finrank_project_submodular U _ _
  have card : rk U J ≤ J.ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← finrank_pi (R := ZMod 2)]
    exact (project U J).finrank_le
  refine ⟨J,⟨away,by omega,left,right⟩,?_⟩
  have l := Outside.pin_rank U J S
  have r := Outside.pin_rank U J T
  have all := Outside.pin_rank U J (S ∪ T)
  unfold Maximum.Attains at att
  unfold capacity overlap
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Extending a restriction by just its rank increase -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

omit [Fintype E] in
theorem rank_univ (U : Space E) : rk U Set.univ = finrank (ZMod 2) U := by
  have inj : Injective (restrictCoords (ZMod 2) (Set.univ : Set E)) :=
    fun _ _ h ↦ funext fun i ↦ congrFun h ⟨i,Set.mem_univ _⟩
  exact (Submodule.equivMapOfInjective _ inj U).finrank_eq.symm

theorem rank_gain (U : Space E) (C : Set E) (sub : S ⊆ T) :
    rk U (T ∪ C) + rk U S ≤ rk U (S ∪ C) + rk U T := by
  have h : rk U (S ∪ C ∪ T) + rk U ((S ∪ C) ∩ T) ≤ rk U (S ∪ C) + rk U T :=
    finrank_project_submodular U _ _
  rw [Set.union_right_comm,Set.union_eq_self_of_subset_left sub] at h
  exact (Nat.add_le_add le_rfl (Linking.mono U (Set.subset_inter Set.subset_union_left sub))).trans h

theorem rank_extend (U : Space E) (S T : Set E) :
    ∃ C ⊆ T, Disjoint S C ∧ rk U (S ∪ C) = rk U (S ∪ T) ∧
      rk U (S ∪ C) = rk U S + C.ncard := by
  obtain ⟨C,sub,eq,add⟩ := Maximum.basis U S (T \ S)
  have union : S ∪ (T \ S) = S ∪ T := by ext; simp
  rw [union] at eq
  exact ⟨C,sub.trans Set.sdiff_subset,Set.disjoint_left.mpr fun _ h j ↦ (sub j).2 h,eq,add⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Equal fully linked terminals extend to two bases with the same complement -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

theorem commonBasis :
    ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E),
      Disjoint S T → S.ncard = T.ncard → Connects U S T S.ncard →
        ∃ C : Set E, Disjoint (S ∪ T) C ∧
          rk U (S ∪ C) = (S ∪ C).ncard ∧ rk U (T ∪ C) = (T ∪ C).ncard ∧
          rk U (S ∪ C) = finrank (ZMod 2) U ∧ rk U (T ∪ C) = finrank (ZMod 2) U := by
  intro E _ U S T off card linked
  obtain ⟨J,link,high⟩ := maximumLink U S T _ off linked
  have boundS := Capacity.card U S
  have boundT := Capacity.card U T
  have ind := link.ind
  have left := link.left
  have right := link.right
  have a := Outside.pin_rank U J S
  have b := Outside.pin_rank U J T
  have c := Outside.pin_rank U J (S ∪ T)
  have ls : S ∪ J ⊆ S ∪ T ∪ J := Set.union_subset_union_left _ Set.subset_union_left
  have rs : T ∪ J ⊆ S ∪ T ∪ J := Set.union_subset_union_left _ Set.subset_union_right
  have lo := Linking.mono U ls
  have ro := Linking.mono U rs
  have sum := Capacity.subadd (center U J) S T
  unfold capacity overlap at high
  have ht : rk U (S ∪ T ∪ J) = S.ncard + J.ncard := by omega
  obtain ⟨C,_,dis,whole,add⟩ := rank_extend U (S ∪ T ∪ J) Set.univ
  rw [Set.union_univ,rank_univ] at whole
  have l := rank_gain U C ls
  have r := rank_gain U C rs
  have lmax := Linking.mono U (Set.union_subset_union_left C ls)
  have rmax := Linking.mono U (Set.union_subset_union_left C rs)
  have dl := dis.mono_left ls
  have dr := dis.mono_left rs
  obtain ⟨sj,tj⟩ := Set.disjoint_union_left.mp link.off
  refine ⟨J ∪ C,Set.disjoint_union_right.mpr ⟨link.off,dis.mono_left Set.subset_union_left⟩,?_⟩
  rw [← Set.union_assoc,← Set.union_assoc T,Set.ncard_union_eq dl,Set.ncard_union_eq dr,
    Set.ncard_union_eq sj,Set.ncard_union_eq tj]
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Pinning inside the bottom flat of a spanning ladder -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Height

open Mark Block Relations

variable {E : Type} [Fintype E] {U : Space E} {F : ℕ → Set E}
    {P Q D : Set E} {t i : ℕ}

theorem pinned_rank (U : Space E) (sub : D ⊆ P) :
    rk (center U D) P + rk U D = rk U P := by
  rw [Outside.pin_rank,Set.union_eq_self_of_subset_right sub]

theorem pinned_flat (flat : Flat U P) (sub : D ⊆ P) : Flat (center U D) P := by
  rw [Flat,hull_center,Set.union_eq_self_of_subset_right sub]
  exact flat

theorem pinned_layer (step : Layer U P Q) (sub : D ⊆ P) : Layer (center U D) P Q := by
  have total := pinned_rank U (sub.trans step.sub)
  refine ⟨pinned_flat step.low sub,pinned_flat step.high (sub.trans step.sub),step.sub,?_,?_⟩
  · have := pinned_rank U sub
    have := step.rise
    omega
  have inc : Q \ P ⊆ (Q \ P) ∪ D := Set.subset_union_left
  have high := Linking.mono U (Set.union_subset (show Q \ P ⊆ Q from Set.sdiff_subset)
    (sub.trans step.sub))
  have low := Linking.mono U inc
  rw [step.span] at low
  have := Outside.pin_rank U D (Q \ P)
  omega

omit [Fintype E] in
theorem at_index (lad : Ladder U F t) (le : i ≤ t) :
    F 0 ⊆ F i ∧ Flat U (F i) ∧ rk U (F i) = rk U (F 0) + i := by
  induction i with
  | zero => exact ⟨Set.Subset.rfl,lad.start,rfl⟩
  | succ i ih =>
    obtain ⟨sub,_,dim⟩ := ih (by omega)
    have layer := lad.step i le
    exact ⟨sub.trans layer.sub,layer.high,by rw [layer.rise,dim]; omega⟩

theorem pinned (lad : Ladder U F t) (sub : D ⊆ F 0) : Ladder (center U D) F t :=
  ⟨pinned_flat lad.start sub,fun i lt ↦
    pinned_layer (lad.step i lt) (sub.trans (at_index lad lt.le).1)⟩

omit [Fintype E] in
theorem tail (lad : Ladder U F t) (le : i ≤ t) :
    Ladder U (fun j ↦ F (i+j)) (t-i) :=
  ⟨(at_index lad le).2.1,fun j lt ↦ lad.step (i+j) (by omega)⟩

theorem normalize {b : ℕ} (U : Space E) (P : Set E) (low : b ≤ rk U P) :
    ∃ D ⊆ P, rk (center U D) P = b := by
  obtain ⟨A,sub,_,span,ind⟩ := rank_extend U ∅ P
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  obtain ⟨D,ds,num⟩ := Set.exists_subset_card_eq (show rk U P - b ≤ A.ncard by omega)
  have dim := Capacity.sub_ind ind ds
  have eq := pinned_rank U (ds.trans sub)
  exact ⟨D,ds.trans sub,by omega⟩

end GroupOptimization.DeltaModularIP.Shared.Grid.Height

/-! # Contracting one label outside a flat preserves all its points -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q R S T F J : Set E}
    {i j e : E} {n b t : ℕ}

namespace Growth

theorem restrict_hull (hp : Flat U P) (sub : P ⊆ S) (hs : Flat U S) (off : i ∉ S) :
    hull (center U {i}) P ∩ S = P := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (sub_hull _ _) sub)
  intro j hj
  exact (show hull U P = P from hp).subset ((hs.mem_project off sub hj.2).mp hj.1)

theorem all_old (hp : Flat U P) (sub : P ⊆ Q) (off : i ∉ P)
    (small : pts (center U {i}) Q ≤ pts U P) :
    Points (center U {i}) Q = hull (center U {i}) '' Points U P := by
  have inside {R : Set E} (h : R ∈ Points U P) : R ⊆ P :=
    h.2.2.trans (show hull U P = P from hp).subset
  have inj : Set.InjOn (hull (center U {i})) (Points U P) := by
    intro R hr S hs same
    rw [← restrict_hull hr.1 (inside hr) hp off,same,restrict_hull hs.1 (inside hs) hp off]
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨R,hr,rfl⟩
    refine ⟨flat_hull _ _,?_,hull_mono _ ((inside hr).trans sub)⟩
    rw [rank_hull,hp.rank_project off (inside hr),hr.2.1]
  rw [inj.ncard_image]
  exact small

end Growth

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # A new binary point or the sum of two basis columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q R S T F J : Set E}
    {i j e : E} {n b t : ℕ}

namespace Growth

theorem same_column (eq : hull U {i} = hull U {j}) (x : Bits E) (hx : x ∈ U) :
    x i = x j := by
  have go {a b : E} (mem : a ∈ hull U {b}) (zero : x b = 0) : x a = 0 := by
    apply (mem_hull U _ _).mp mem x
    exact ⟨hx,LinearMap.mem_ker.mpr (funext fun h ↦ (congrArg x
      (show h.val = b from h.property)).trans zero)⟩
  have f := go (eq.subset (sub_hull U {i} rfl))
  have g := go (eq.symm.subset (sub_hull U {j} rfl))
  exact (by decide : ∀ a b : ZMod 2, (b = 0 → a = 0) → (a = 0 → b = 0) → a = b) _ _ f g

theorem live_pair (ind : rk U J = J.ncard) (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) :
    j ∉ hull (center U {i}) ∅ := by
  rw [hull_center,Set.empty_union]
  have rk2 := Capacity.sub_ind ind (Set.insert_subset hj (Set.singleton_subset_iff.mpr hi))
  rw [Set.ncard_insert_of_notMem (show j ∉ ({i} : Set E) from ne.symm),Set.ncard_singleton] at rk2
  have rk1 := Capacity.sub_ind ind (Set.singleton_subset_iff.mpr hi)
  rw [Set.ncard_singleton] at rk1
  change rk U (insert j {i}) ≠ rk U {i}
  omega

theorem lift_sum (hp : Flat U P) (hi : i ∉ P) (hj : j ∉ P) (he : e ∈ P)
    (eq : ∀ x ∈ center U {i}, x j = x e) :
    ∀ x ∈ U, x e = x i + x j := by
  have off : i ∉ hull U P := fun h ↦ hi ((show hull U P = P from hp).subset h)
  rw [mem_hull] at off
  push Not at off
  obtain ⟨z,hz,nz⟩ := off
  have one : z i = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nz
  have zero : z e = 0 := congrFun (LinearMap.mem_ker.mp hz.2) ⟨e,he⟩
  have form (x : Bits E) (hx : x ∈ U) : x j - x i * z j = x e := by
    have pin : x - x i • z ∈ center U {i} := by
      refine ⟨U.sub_mem hx (U.smul_mem _ hz.1),LinearMap.mem_ker.mpr ?_⟩
      funext r
      have a : r.val = i := r.property
      simp [a,one]
    simpa [zero] using eq _ pin
  have oj : z j = 1 := by
    apply (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1)
    intro n
    apply hj
    refine hp.contains_hull (Set.singleton_subset_iff.mpr he) ?_
    rw [mem_hull]
    intro x hx
    have a : x e = 0 := congrFun (LinearMap.mem_ker.mp hx.2) ⟨e,rfl⟩
    simpa [n,a] using form _ hx.1
  intro x hx
  rw [← form _ hx,oj,mul_one]
  exact (by decide : ∀ a b : ZMod 2, b - a = a + b) _ _

end Growth

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Rank and interval identities for circuit lists -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {C : ℕ → Set E} {i j a b c d : ℕ}

theorem band_subset (ha : a ≤ c) (hb : d ≤ b) : band C c d ⊆ band C a b := by
  rintro x ⟨k,hk,hk',hx⟩
  exact ⟨k,ha.trans hk,hk'.trans_le hb,hx⟩

theorem in_band (ha : a ≤ i) (hb : i < b) : C i ⊆ band C a b :=
  fun _ hx ↦ ⟨i,ha,hb,hx⟩

theorem band_nil (C : ℕ → Set E) (h : b ≤ a) : band C a b = ∅ := by
  ext x
  simp only [band,Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
  rintro ⟨k,_,_,_⟩
  omega

variable {U : Space E} {S T X Y : Set E}

theorem overlap_comm (U : Space E) (S T : Set E) : overlap U S T = overlap U T S := by
  rw [overlap,overlap,add_comm,Set.union_comm]

variable [Fintype E]

theorem overlap_right (U : Space E) (S T : Set E) : overlap U S T ≤ rk U T := by
  have := Linking.mono U (show S ⊆ S ∪ T from Set.subset_union_left)
  unfold overlap
  omega

theorem overlap_mono (U : Space E) (s : S ⊆ X) (t : T ⊆ Y) :
    overlap U S T ≤ overlap U X Y := by
  apply (Capacity.mono_left U _ s).trans
  rw [overlap_comm,overlap_comm U X Y]
  exact Capacity.mono_left U _ t

theorem overlap_pin (U : Space E) (X Y S : Set E) :
    overlap (center U S) X Y + overlap U S Y = overlap U (S ∪ X) Y := by
  have p := Outside.pin_rank U S X
  have q := Outside.pin_rank U S Y
  have r := Outside.pin_rank U S (X ∪ Y)
  rw [Set.union_comm] at p q
  rw [Set.union_comm _ S,← Set.union_assoc] at r
  have := Capacity.subadd (center U S) X Y
  have := Capacity.subadd U S Y
  have := Capacity.subadd U (S ∪ X) Y
  unfold overlap
  omega

theorem overlap_zero_iff (U : Space E) (S T : Set E) :
    overlap U S T = 0 ↔ rk U (S ∪ T) = rk U S + rk U T := by
  have := Capacity.subadd U S T
  unfold overlap
  omega

theorem nullity_mono (U : Space E) : Monotone (nullity U) := by
  intro S T h
  have size := Set.ncard_inter_add_ncard_sdiff_eq_ncard T S
  rw [Set.inter_eq_right.mpr h] at size
  have gain := Capacity.subadd U S (T \ S)
  rw [Set.union_sdiff_cancel h] at gain
  have := Capacity.card U (T \ S)
  unfold nullity
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Appending one circuit across the compressed interface -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {U V : Space E} {A B X D : Set E} {e f : E} {C : ℕ → Set E} {d j : ℕ}

theorem Compresses.lift (h : Compresses U V A B f) (c : Circuit V X) (avoid : f ∉ X) :
    Circuit U X := by
  have sub := h.off X c avoid
  refine ⟨by rw [← h.keep X sub]; exact c.dep,fun Y hy ↦ ?_⟩
  rw [← h.keep Y (hy.1.trans sub)]
  exact c.minimal Y hy

def appendAt (C : ℕ → Set E) (d : ℕ) (D : Set E) : ℕ → Set E :=
  fun i ↦ if i < d then C i else D

theorem early_band (C : ℕ → Set E) (D : Set E) (h : j ≤ d) :
    band (appendAt C d D) 0 j = band C 0 j := by
  ext x
  constructor
  · rintro ⟨i,lo,hi,hx⟩
    exact ⟨i,lo,hi,by simpa [appendAt,hi.trans_le h] using hx⟩
  · rintro ⟨i,lo,hi,hx⟩
    exact ⟨i,lo,hi,by simpa [appendAt,hi.trans_le h] using hx⟩

theorem late_band (C : ℕ → Set E) (D : Set E) (h : j ≤ d) :
    band (appendAt C d D) j (d+1) = D ∪ band C j d := by
  ext x
  constructor
  · rintro ⟨i,lo,hi,hx⟩
    by_cases lt : i < d
    · exact Or.inr ⟨i,lo,lt,by simpa [appendAt,lt] using hx⟩
    · exact Or.inl (by simpa [appendAt,lt] using hx)
  · rintro (hx|⟨i,lo,hi,hx⟩)
    · exact ⟨d,h,Nat.lt_succ_self d,by simpa [appendAt] using hx⟩
    · exact ⟨i,lo,Nat.lt_succ_of_lt hi,by simpa [appendAt,hi] using hx⟩

theorem appendMarked :
    ∀ {E : Type} [Fintype E] (U V : Space E) (C : ℕ → Set E) (D B : Set E)
      (e f : E) (d : ℕ), Ordered V C f d → Circuit U D → e ∉ D →
      Disjoint (insert e D) B → Compresses U V (insert e D) B f →
      ∃ L, Ordered U L e (d+1) := by
  intro E _ U V C D B e f d old circ avoid dis h
  have sub (i) (hi : i < d) := h.off _ (old.circuit i hi) (old.avoid i hi)
  have sep (i) (hi : i < d) : Disjoint D (C i) :=
    dis.mono (Set.subset_insert _ _) (sub i hi)
  have inside {a b : ℕ} (hb : b ≤ d) : band C a b ⊆ B := by
    rintro x ⟨i,_,hi,hx⟩
    exact sub i (hi.trans_le hb) hx
  refine ⟨appendAt C d D,?_,?_,?_,?_⟩
  · intro i hi
    unfold appendAt
    split
    · exact h.lift (old.circuit i ‹_›) (old.avoid i ‹_›)
    · exact circ
  · intro i hi j hj neq
    unfold appendAt
    split <;> split
    · exact old.apart i ‹_› j ‹_› neq
    · exact (sep i ‹_›).symm
    · exact sep j ‹_›
    · omega
  · intro i _
    unfold appendAt
    split
    · exact fun he ↦ Set.disjoint_left.mp dis (Set.mem_insert _ _) (sub i ‹_› he)
    · exact avoid
  · intro j hj
    rcases lt_or_eq_of_le hj with lt|rfl
    · have le : j ≤ d := Nat.le_of_lt_succ lt
      rw [early_band C D le,late_band C D le,← Set.insert_union,
        ← h.read _ (inside le) _ (inside le_rfl)]
      exact old.split j le
    · rw [band_nil _ le_rfl,show insert e (∅ : Set E) = {e} by ext; simp]
      exact (overlap_right _ _ _).trans ((Capacity.card _ _).trans_eq (Set.ncard_singleton _))

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Pruning low-rank cocircuits from the bottom flat of a layer -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} {U : Space E} {J B H D : Set E}

theorem center_union (U : Space E) (J B : Set E) :
    center U (J ∪ B) = center (center U J) B := by
  ext x
  simp only [Wing.mem_center_iff,Set.forall_mem_union,and_assoc]

variable [Fintype E]

/-- A complementary flat in the contraction contains all previously pinned
labels, so the cocircuit avoids those labels and lifts without modification. -/
theorem Cocut.unpin (h : Cocut (center U J) H B) (sub : J ⊆ H) :
    Cocut U H B ∧ B ⊆ H \ J := by
  have flat := h.flat
  rw [Flat,hull_center] at flat
  have avoid : J ⊆ H \ B := Set.subset_union_right.trans
    ((sub_hull U ((H \ B) ∪ J)).trans flat.subset)
  rw [Set.union_eq_self_of_subset_right avoid] at flat
  refine ⟨⟨h.sub,flat,?_⟩,fun i hi ↦ ⟨h.sub hi,fun hj ↦ (avoid hj).2 hi⟩⟩
  have := Height.pinned_rank U avoid
  have := Height.pinned_rank U sub
  have := h.rank
  omega

namespace Pruning

theorem consume {w k m : ℕ} (sub : J ⊆ H) (cut : Cocut (center U J) H B)
    (large : ∀ B, Cocut U H B → w < 2*k * (D ∩ B).ncard)
    (budget : 2*k * (D ∩ (H \ J)).ncard ≤ m * w) :
    2*k * (D ∩ (H \ (J ∪ B))).ncard + w < m * w := by
  obtain ⟨original,rest⟩ := cut.unpin sub
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (D ∩ (H \ J)) B
  have hit : D ∩ (H \ J) ∩ B = D ∩ B := by
    rw [Set.inter_assoc,Set.inter_eq_right.mpr rest]
  have left : (D ∩ (H \ J)) \ B = D ∩ (H \ (J ∪ B)) := by
    ext i
    simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_union]
    tauto
  rw [hit,left] at count
  rw [← count,Nat.mul_add] at budget
  have := large B original
  omega

theorem half {k : ℕ} (hk : 2 ≤ k) (cut : Cocut (center U J) H B)
    (low : k * rk (center U J) B ≤ rk (center U J) H) :
    rk (center U J) H ≤ 2 * rk (center U (J ∪ B)) H := by
  rw [center_union]
  have := Height.pinned_rank (center U J) cut.sub
  have := (Nat.mul_le_mul_right _ hk).trans low
  omega

end Pruning

theorem coPrune :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (F H J D : Set E) (k m w : ℕ),
      2 ≤ k → J ⊆ H → Layer (center U J) H F →
      (∀ B, Cocut U H B → w < 2*k * (D ∩ B).ncard) →
      2*k * (D ∩ (H \ J)).ncard ≤ m * w →
      ∃ A ⊆ H, Layer (center U A) H F ∧ Heavy (center U A) H k ∧
        rk (center U J) H ≤ 2 ^ m * rk (center U A) H := by
  intro E _ U F H J D k m w hk sub layer large budget
  induction m generalizing J with
  | zero =>
    refine ⟨J,sub,layer,?_,by simp⟩
    intro B cut
    have := Pruning.consume sub cut large budget
    rw [zero_mul] at this
    exact (Nat.not_lt_zero _ this).elim
  | succ m ih =>
    by_cases heavy : Heavy (center U J) H k
    · refine ⟨J,sub,layer,heavy,?_⟩
      exact Nat.le_mul_of_pos_left _ (by positivity)
    unfold Heavy at heavy
    push Not at heavy
    obtain ⟨B,cut,low⟩ := heavy
    have next := Pruning.consume sub cut large budget
    rw [Nat.succ_mul m w] at next
    have step := Height.pinned_layer layer cut.sub
    rw [← center_union] at step
    obtain ⟨A,inside,top,heavy,rank⟩ :=
      ih (J ∪ B) (Set.union_subset sub cut.sub) step (by omega)
    refine ⟨A,inside,top,heavy,(Pruning.half hk cut low).trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ rank

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Good flats under one step of growth and external contraction -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F : Set (Set E)} {j : ℕ}

/-- The second witness lies in the closure of the difference from the first.
An extra point outside both witnesses then raises the rank to the full level. -/
theorem Quality.upper (h : Quality U j F) : Quality U (j+1) (above U j F) := by
  refine ⟨fun _ hq ↦ ⟨hq.1,hq.2.1⟩,?_⟩
  rintro Q ⟨fq,rq,P,hp,R,hr,ne,pq,rqsub,out⟩
  obtain ⟨fp,rp⟩ := h.1 P hp
  obtain ⟨fr,rr⟩ := h.1 R hr
  have sub : R ⊆ hull U (Q \ P) := by
    have cov : R ⊆ P ∪ hull U (Q \ P) := by
      intro i hi
      by_cases hin : i ∈ P
      · exact .inl hin
      exact .inr (sub_hull U _ ⟨rqsub hi,hin⟩)
    refine (goodCover U R P _ (h.2 R hr) fp (flat_hull _ _) cov).resolve_left ?_
    intro incl
    exact ne ((fp.hull_eq_of_rank incl (rr.trans rp.symm)).symm.trans fr)
  obtain ⟨e,eq,miss⟩ := Set.not_subset.mp out
  obtain ⟨ep,er⟩ := not_or.mp miss
  have less : rk U R < rk U (insert e R) :=
    lt_of_le_of_ne (Linking.mono U (Set.subset_insert e R))
      (fun same ↦ er (fr.contains_hull Set.Subset.rfl same.symm))
  have more := Linking.mono U (Set.insert_subset (sub_hull U (Q \ P) ⟨eq,ep⟩) sub)
  rw [rank_hull] at more
  refine (h.2 P hp).extend ⟨fp,fq,pq,by omega,?_⟩
  exact le_antisymm (Linking.mono U Set.sdiff_subset) (by omega)

theorem Quality.reduced (h : Quality U j F) (e : E) :
    Quality (center U {e}) j (reduceAt U F e) := by
  constructor
  · rintro _ ⟨P,⟨hp,off⟩,rfl⟩
    obtain ⟨fp,rp⟩ := h.1 P hp
    refine ⟨flat_hull _ _,?_⟩
    rw [rank_hull,fp.rank_project off Set.Subset.rfl,rp]
  rintro _ ⟨P,⟨hp,off⟩,rfl⟩
  exact goodProjection U P e (h.2 P hp) off

/-- Intersecting the two projected witnesses with Q recovers the witnesses.
This preserves both their distinctness and the point outside their union. -/
theorem Level.reduce_above (h : Level U j F) (e : E) :
    reduceAt U (above U j F) e ⊆ above (center U {e}) j (reduceAt U F e) := by
  rintro _ ⟨Q,⟨⟨fq,rq,P,hp,R,hr,ne,pq,rqsub,out⟩,off⟩,rfl⟩
  have p := Growth.restrict_hull (h P hp).1 pq fq off
  have r := Growth.restrict_hull (h R hr).1 rqsub fq off
  refine ⟨flat_hull _ _,?_,_,⟨P,⟨hp,fun mem ↦ off (pq mem)⟩,rfl⟩,
    _,⟨R,⟨hr,fun mem ↦ off (rqsub mem)⟩,rfl⟩,?_,hull_mono _ pq,hull_mono _ rqsub,?_⟩
  · rw [rank_hull,fq.rank_project off Set.Subset.rfl,rq]
  · intro same
    rw [same,r] at p
    exact ne p.symm
  intro cover
  apply out
  intro i hi
  rcases cover (sub_hull _ _ hi) with mem | mem
  · exact .inl (p.subset ⟨mem,hi⟩)
  exact .inr (r.subset ⟨mem,hi⟩)

theorem upperQuality :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)),
      Quality U j F → Quality U (j+1) (above U j F) ∧
        ∀ e, Quality (center U {e}) j (reduceAt U F e) ∧
          reduceAt U (above U j F) e ⊆ above (center U {e}) j (reduceAt U F e) := by
  intro E _ U j F h
  exact ⟨h.upper,fun e ↦ ⟨h.reduced e,h.1.reduce_above e⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Links of bounded size which survive external deletions -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

namespace Sample

variable {E : Type} [Fintype E] {U : Space E} {S T J D : Set E}

theorem retained (U : Space E) (dis : Disjoint S D) : rk (free U D) S = rk U S := by
  have eq : S \ D = S := Set.Subset.antisymm Set.sdiff_subset fun i hi ↦
    ⟨hi,Set.disjoint_left.mp dis hi⟩
  rw [freeRank,eq,Set.disjoint_iff_inter_eq_empty.mp dis,Set.ncard_empty,add_zero]

theorem retained_pin (U : Space E) (dis : Disjoint (S ∪ J) D) :
    rk (center (free U D) J) S = rk (center U J) S := by
  have l := Outside.pin_rank (free U D) J S
  have r := Outside.pin_rank U J S
  rw [retained U dis,retained U (dis.mono_left Set.subset_union_right)] at l
  omega

theorem retained_capacity (U : Space E) (dis : Disjoint (S ∪ T ∪ J) D) :
    capacity (free U D) S T J = capacity U S T J := by
  have left : Disjoint (S ∪ J) D :=
    dis.mono_left (Set.union_subset_union_left _ Set.subset_union_left)
  have right : Disjoint (T ∪ J) D :=
    dis.mono_left (Set.union_subset_union_left _ Set.subset_union_right)
  rw [capacity,overlap,retained_pin U left,retained_pin U right,retained_pin U dis]
  rfl

theorem capacity_le (U : Space E) (S T J : Set E) : capacity U S T J ≤ S.ncard := by
  rw [capacity,overlap_comm]
  exact (overlap_right _ _ _).trans (Capacity.card _ _)

end Sample

theorem shortLink :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (p d h : ℕ),
      Trim U d h → S.ncard = p → Disjoint S T → Connects U S T p →
      ∃ J : Set E, J.ncard ≤ h * 2^p ∧
        ∀ D, Disjoint (S ∪ T ∪ J) D → Connects (free U D) S T (p-d) := by
  intro E _ U S T p d h trim size dis con
  obtain ⟨J,link,cap⟩ := maximumLink U S T p dis con
  have exactCap := le_antisymm ((Sample.capacity_le U S T J).trans_eq size) cap
  have null : nullity (center U (S ∪ T)) J ≤ p := by
    rw [link.formula] at exactCap
    omega
  obtain ⟨Y,sub,small,bound⟩ := trim (S ∪ T) J link.off
  refine ⟨Y,small.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) null)),?_⟩
  intro D away A sa at'
  have low := connects_capacity (free U D) S T Y A sa at'
  rw [Sample.retained_capacity U away,(link.subset sub).formula] at low
  rw [link.formula] at cap
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Sampling one link for every bipartition of the terminals -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block Finset
open scoped Classical

namespace Sample

variable {E : Type} [Fintype E] {U : Space E} {W T S R : Set E} {p d h : ℕ}

theorem connects (linked : FullyLinked U T) (s : S ⊆ T) (r : R ⊆ T)
    (ls : p ≤ S.ncard) (lr : p ≤ R.ncard) : Connects U S R p := by
  intro A sub dis
  have left : S ⊆ T ∩ A := Set.subset_inter s sub
  have right : R ⊆ T \ A := fun i hi ↦ ⟨r hi,Set.disjoint_left.mp dis.symm hi⟩
  have order := linked A
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at order
  exact (le_min (ls.trans (Set.ncard_le_ncard left)) (lr.trans (Set.ncard_le_ncard right))).trans order

/-- The link only depends on the partition induced on the sample, so the
same choice works for every cut inducing this partition. -/
theorem one (trim : Trim U d h) (linked : FullyLinked U T) (w : W ⊆ T) (p : ℕ) (A : Set E) :
    ∃ J : Set E, J.ncard ≤ h * 2^p ∧
      (A ⊆ W → p ≤ A.ncard → p ≤ (W \ A).ncard →
        ∀ D, Disjoint (W ∪ J) D → Connects (free U D) A (W \ A) (p-d)) := by
  by_cases ok : A ⊆ W ∧ p ≤ A.ncard ∧ p ≤ (W \ A).ncard
  · obtain ⟨S,sub,size⟩ := Set.exists_subset_card_eq ok.2.1
    have dis : Disjoint S (W \ A) := Set.disjoint_left.mpr fun _ hs h ↦ h.2 (sub hs)
    have con := connects linked (sub.trans (ok.1.trans w)) (Set.sdiff_subset.trans w)
      size.ge ok.2.2
    obtain ⟨J,small,keep⟩ := shortLink U S (W \ A) p d h trim size dis con
    refine ⟨J,small,fun _ _ _ D away X ax sep ↦ ?_⟩
    have inc : S ∪ (W \ A) ⊆ W := Set.union_subset (sub.trans ok.1) Set.sdiff_subset
    exact keep D (away.mono_left (Set.union_subset_union_left _ inc)) X (sub.trans ax) sep
  exact ⟨∅,by simp,fun a l r ↦ (ok ⟨a,l,r⟩).elim⟩

end Sample

theorem smallSample :
    open Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (T W : Set E) (p d h : ℕ),
      Trim U d h → FullyLinked U T → W ⊆ T → W.ncard = 3*p →
      ∃ X : Set E, X.ncard ≤ 3*p + 2^(6*p) * (h * 2^p) ∧ W ⊆ X ∧
        Balanced (free U Xᶜ) W p (p-d) := by
  intro E _ U T W p d h trim linked w size
  choose J small keep using Sample.one trim linked w p
  let part := fun A : Finset E ↦ (J (A : Set E)).toFinset
  let arena := W.toFinset.powerset.biUnion part
  let X := W ∪ (arena : Set E)
  have limit (A) (_ : A ∈ W.toFinset.powerset) : (part A).card ≤ h * 2^p := by
    unfold part
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact small _
  have cost : arena.card ≤ 2^(6*p) * (h * 2^p) := by
    refine (card_biUnion_le_card_mul _ _ _ limit).trans (Nat.mul_le_mul_right _ ?_)
    rw [card_powerset,Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨X,?_,Set.subset_union_left,?_⟩
  · apply (Set.ncard_union_le _ _).trans
    rw [size,Set.ncard_coe_finset]
    exact Nat.add_le_add_left cost _
  intro A left right
  have sub : W ∩ A ⊆ W := Set.inter_subset_left
  have inc : J (W ∩ A) ⊆ (arena : Set E) := by
    intro i hi
    apply mem_biUnion.mpr
    refine ⟨(W ∩ A).toFinset,mem_powerset.mpr (Set.toFinset_subset_toFinset.mpr sub),?_⟩
    simpa [part] using hi
  have off : Disjoint (W ∪ J (W ∩ A)) Xᶜ :=
    Set.disjoint_left.mpr fun _ mem out ↦ out (Set.union_subset_union_right W inc mem)
  have diff : W \ (W ∩ A) = W \ A := by ext; simp
  apply keep (W ∩ A) sub left (by rwa [diff]) _ off A Set.inter_subset_right
  rw [diff]
  exact Set.disjoint_left.mpr fun _ a h ↦ h.2 a

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Representative labels in a flat

Over the binary field, two nonloop labels with the same singleton
hull agree on every word. A simplification therefore selects exactly
one label from each point in a flat.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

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

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Counting losses by the flat where they occur

Incidences account for flats discarded directly. For the remaining
losses, sum first over the resulting flat. Each such flat has at least
one collision, and only its own representatives can contribute.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block Finset
open scoped Classical

namespace Loss

variable {E : Type} [Fintype E] {U : Space E} {D Q : Set E} {F : Set (Set E)} {j : ℕ}

theorem card {α : Type} (S : Set α) [Fintype S] : S.toFinset.card = S.ncard := by
  rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem incidences (D : Set E) (F : Set (Set E)) :
    ∑ e ∈ D.toFinset, {P ∈ F | e ∈ P}.ncard = ∑ P ∈ F.toFinset, (D ∩ P).ncard := by
  have count (e : E) : {P ∈ F | e ∈ P}.ncard =
      ∑ P ∈ F.toFinset, if e ∈ P then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card,sum_boole,Nat.cast_id]
    congr 1
    ext
    simp
  simp_rw [count]
  rw [sum_comm]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [sum_boole,Nat.cast_id,Set.ncard_eq_toFinset_card]
  congr 1
  ext
  simp

theorem fiber_bound (level : Level U j F) (rep : Simplifies U D)
    (hq : Q ∈ above U j F) :
    (∑ e ∈ D.toFinset, ((overFlat U F e Q).ncard - 1)) ≤ flatCost (j+1) := by
  have inside {e P} (hp : P ∈ overFlat U F e Q) : P ⊆ Q ∧ e ∈ Q := by
    rw [← hp.2.2,hull_center]
    exact ⟨Set.subset_union_left.trans (sub_hull U _),sub_hull U _ (.inr rfl)⟩
  have limit (e : E) : (overFlat U F e Q).ncard ≤ 2 ^ (2 ^ (j+1)) := by
    have sub : overFlat U F e Q ⊆ {P : Set E | Flat U P ∧ P ⊆ hull U Q} :=
      fun _ hp ↦ ⟨(level _ hp.1).1,(inside hp).1.trans (sub_hull U _)⟩
    have pts := pts_le_pow U Q
    rw [hq.2.1] at pts
    exact (Set.ncard_le_ncard sub).trans ((flats_le_pow U Q).trans
      (Nat.pow_le_pow_right (by decide) pts))
  have size := reps_bound rep hq.1
  rw [hq.2.1] at size
  calc
    _ ≤ ∑ _e ∈ (D ∩ Q).toFinset, 2 ^ (2 ^ (j+1)) := by
      rw [← sum_subset (s₁ := (D ∩ Q).toFinset) (s₂ := D.toFinset) ?sub ?away]
      · exact sum_le_sum fun e _ ↦ (Nat.sub_le _ _).trans (limit e)
      case sub => exact fun e he ↦ Set.mem_toFinset.mpr (Set.mem_toFinset.mp he).1
      case away =>
        intro e he off
        have empty : overFlat U F e Q = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hp ↦
            off (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp he,(inside hp).2⟩)
        simp [empty]
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,card,flatCost]
      exact Nat.mul_le_mul_right _ size

end Loss

theorem lossBounds_of_formula (h : (
    open Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)) (D : Set E),
      Level U j F → Simplifies U D → ∀ Q,
        Q ∈ above U j F ↔ ∃ e ∈ D, 2 ≤ (overFlat U F e Q).ncard)) (l : (
    open Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)) (e : E),
      Level U j F → e ∉ hull U ∅ →
      F.ncard = (reduceAt U F e).ncard + {P ∈ F | e ∈ P}.ncard +
        ∑ Q ∈ (above U j F).toFinset, ((overFlat U F e Q).ncard - 1))) :
    open Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)) (D : Set E),
      Level U j F → Simplifies U D →
        (above U j F).ncard ≤ totalLoss U F D ∧
        totalLoss U F D ≤ 2 ^ j * F.ncard + flatCost (j+1) * (above U j F).ncard := by
  intro E _ U j F D level rep
  let A := above U j F
  let c (Q : Set E) := ∑ e ∈ D.toFinset, ((overFlat U F e Q).ncard - 1)
  have formula : totalLoss U F D =
      (∑ P ∈ F.toFinset, (D ∩ P).ncard) + ∑ Q ∈ A.toFinset, c Q := by
    rw [← Loss.incidences]
    unfold c
    rw [sum_comm (s := A.toFinset),← sum_add_distrib]
    refine sum_congr rfl fun e he ↦ ?_
    have eq := l U j F e level (rep_live rep (Set.mem_toFinset.mp he))
    unfold A
    omega
  have lo (Q) (hq : Q ∈ A.toFinset) : 1 ≤ c Q := by
    obtain ⟨e,he,big⟩ := (h U j F D level rep Q).mp (Set.mem_toFinset.mp hq)
    exact (show 1 ≤ (overFlat U F e Q).ncard - 1 by omega).trans
      (single_le_sum (f := fun i ↦ (overFlat U F i Q).ncard - 1)
        (fun _ _ ↦ Nat.zero_le _) (Set.mem_toFinset.mpr he))
  rw [formula]
  constructor
  · refine le_trans ?_ (Nat.le_add_left _ _)
    simpa only [sum_const,smul_eq_mul,mul_one,Loss.card,A]
      using sum_le_sum lo
  refine Nat.add_le_add ?_ ?_
  · have up (P) (hP : P ∈ F.toFinset) : (D ∩ P).ncard ≤ 2 ^ j := by
      obtain ⟨flat,rank⟩ := level _ (Set.mem_toFinset.mp hP)
      exact (reps_bound rep flat).trans_eq (by rw [rank])
    simpa only [sum_const,smul_eq_mul,Loss.card,mul_comm]
      using sum_le_sum up
  have up (Q) (hq : Q ∈ A.toFinset) : c Q ≤ flatCost (j+1) :=
    Loss.fiber_bound level rep (Set.mem_toFinset.mp hq)
  simpa only [sum_const,smul_eq_mul,Loss.card,mul_comm,A]
    using sum_le_sum up

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Circuits and complementary hyperplanes in the dual -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {C : Set E}

theorem nullity_add_dual_rank (U : Space E) (S : Set E) :
    nullity U S + rk (dual U) Sᶜ = rk (dual U) Set.univ := by
  have d := Padded.dual_rank (dual U) S
  rw [dual_dual,← rank_univ] at d
  have := Capacity.card U S
  unfold nullity
  omega

theorem nullity_univ (U : Space E) :
    nullity U Set.univ = rk (dual U) Set.univ := by
  simpa only [Set.compl_univ,rank_empty,add_zero] using nullity_add_dual_rank U Set.univ

theorem overlap_add_nullity (U : Space E) (A : Set E) :
    overlap U A Aᶜ + nullity U A = rk (dual U) A := by
  have le := Capacity.subadd U A Aᶜ
  have d := Padded.dual_rank U A
  rw [← rank_univ] at d
  have := Capacity.card U A
  unfold overlap nullity
  rw [Set.union_compl_self] at le ⊢
  omega

omit [Fintype E] in
theorem Circuit.nonempty (h : Circuit U C) : C.Nonempty := by
  rcases C.eq_empty_or_nonempty with rfl | ne
  · have := h.dep
    rw [Set.ncard_empty] at this
    omega
  exact ne

theorem Circuit.card_eq (h : Circuit U C) : C.ncard = rk U C + 1 := by
  obtain ⟨i,hi⟩ := h.nonempty
  have strict : C \ {i} ⊂ C := ⟨Set.sdiff_subset,fun le ↦ (le hi).2 rfl⟩
  have bound := Linking.mono U strict.1
  rw [h.minimal _ strict,Set.ncard_sdiff_singleton_of_mem hi] at bound
  have := h.dep
  omega

theorem Circuit.nullity_eq (h : Circuit U C) : nullity U C = 1 := by
  unfold nullity
  rw [h.card_eq]
  omega

theorem Circuit.nullity_insert (h : Circuit U C) (e : E) :
    1 ≤ nullity U (insert e C) ∧ nullity U (insert e C) ≤ 2 := by
  by_cases hit : e ∈ C
  · rw [Set.insert_eq_of_mem hit,h.nullity_eq]
    omega
  have lo := Linking.mono U (Set.subset_insert e C)
  have hi := Capacity.subadd U {e} C
  have one := Capacity.card U {e}
  rw [Set.singleton_union] at hi
  rw [Set.ncard_singleton] at one
  unfold nullity
  rw [Set.ncard_insert_of_notMem hit,h.card_eq]
  omega

theorem Circuit.cocut (h : Circuit U C) : Cocut (Binary.dual U) Set.univ C := by
  have dim := nullity_add_dual_rank U C
  rw [h.nullity_eq,add_comm] at dim
  refine ⟨Set.subset_univ _,?_,by rwa [Set.sdiff_eq,Set.univ_inter]⟩
  rw [Set.sdiff_eq,Set.univ_inter]
  apply Set.Subset.antisymm _ (sub_hull _ _)
  intro i hi
  change rk (Binary.dual U) (insert i Cᶜ) = rk (Binary.dual U) Cᶜ at hi
  intro hit
  have strict : C \ {i} ⊂ C := ⟨Set.sdiff_subset,fun le ↦ (le hit).2 rfl⟩
  have eq : (C \ {i})ᶜ = insert i Cᶜ := by ext; simp; tauto
  have full := nullity_add_dual_rank U (C \ {i})
  rw [nullity,h.minimal _ strict,eq,hi] at full
  omega

theorem circuitDual :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (C : Set E),
      Circuit U C ↔ Cocut (dual U) Set.univ C := by
  intro E _ U C
  refine ⟨Circuit.cocut,fun co ↦ ?_⟩
  have dim := co.rank
  have flat := co.flat
  rw [Set.sdiff_eq,Set.univ_inter] at dim flat
  constructor
  · have eq := nullity_add_dual_rank U C
    unfold nullity at eq
    omega
  intro S strict
  obtain ⟨i,hi,out⟩ := Set.not_subset.mp strict.2
  have sub : Cᶜ ⊆ Sᶜ := Set.compl_subset_compl.mpr strict.1
  have lt : rk (dual U) Cᶜ < rk (dual U) Sᶜ := by
    refine lt_of_le_of_ne (Linking.mono _ sub) ?_
    intro eq
    have ins := Set.insert_subset (show i ∈ Sᶜ from out) sub
    have mem : i ∈ hull (dual U) Cᶜ := le_antisymm
      ((Linking.mono _ ins).trans_eq eq.symm) (Linking.mono _ (Set.subset_insert _ _))
    exact ((show hull (dual U) Cᶜ = Cᶜ from flat).subset mem) hi
  have eq := nullity_add_dual_rank U S
  have := Capacity.card U S
  unfold nullity at eq
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Initial contraction for a cocircuit

Representatives of the nonloop evaluations in a cocircuit span it.
Extending a basis from there to the ambient flat identifies the pins
in the complementary hyperplane that make the cocircuit spanning.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F C D : Set E}

theorem Cocut.rank_le (h : Cocut U F C) (flat : Flat U F) (rep : Simplifies U D) :
    rk U C ≤ (D ∩ C).ncard := by
  have sub : C ⊆ hull U (D ∩ C) := by
    intro i hi
    have live : ¬ ∀ x ∈ U, x i = 0 := by
      intro zero
      have inside := (mem_hull U (F \ C) i).mpr (fun x hx ↦ zero x hx.1)
      exact (h.flat.contains_hull Set.Subset.rfl inside).2 hi
    obtain ⟨e,he,same⟩ := (rep.cover i).resolve_left live
    have eq := hull_singleton_eq same
    have mem := flat.contains_hull (Set.singleton_subset_iff.mpr (h.sub hi))
      (eq.symm.subset (sub_hull U {e} rfl))
    have ec : e ∈ C := by
      by_contra miss
      have inside := h.flat.contains_hull (Set.singleton_subset_iff.mpr ⟨mem,miss⟩)
        (eq.subset (sub_hull U {i} rfl))
      exact inside.2 hi
    exact hull_mono U (Set.singleton_subset_iff.mpr (show e ∈ D ∩ C from ⟨he,ec⟩))
      (eq.subset (sub_hull U {i} rfl))
  exact (Linking.mono U sub).trans ((rank_hull U _).trans_le (Capacity.card U _))

theorem coStart :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (F C D : Set E) (k : ℕ),
      Flat U F → Simplifies U D → Lightest U F C D → Heavy U F k →
      let H := F \ C
      (rk U C ≤ (D ∩ C).ncard ∧
        ∃ J ⊆ H, Layer (center U J) H F ∧ rk (center U J) F = rk U C) := by
  intro E _ U F C D k flat rep light _
  have cut := light.1
  refine ⟨cut.rank_le flat rep,?_⟩
  obtain ⟨J,sub,_,span,dim⟩ := rank_extend U C (F \ C)
  rw [Set.union_sdiff_cancel cut.sub] at span
  have ind := Capacity.subadd U C J
  have card := Capacity.card U J
  have high := Height.pinned_rank U (sub.trans Set.sdiff_subset)
  have low := Height.pinned_rank U sub
  have rank := cut.rank
  refine ⟨J,sub,⟨Height.pinned_flat cut.flat sub, Height.pinned_flat flat
    (sub.trans Set.sdiff_subset), Set.sdiff_subset, by omega, ?_⟩, by omega⟩
  have diff : F \ (F \ C) = C := by
    ext i
    have := @cut.sub i
    simp only [Set.mem_sdiff]
    tauto
  rw [diff]
  have := Outside.pin_rank U J C
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Extracting circuits from a sequence with additive ranks -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Extract

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {m : ℕ} {X Y Z : Set E}

def later (D : Fin m → Set E) (i : Fin m) : Set E :=
  {x | ∃ j, i < j ∧ x ∈ D j}

theorem prepend (h : overlap U X (Y ∪ Z) = 0) (s : overlap U Y Z = 0) :
    overlap U Y (X ∪ Z) = 0 := by
  rw [overlap_zero_iff] at h s ⊢
  rw [Set.union_left_comm,h,s]
  have := Capacity.subadd U X Z
  have big := Capacity.subadd U Y (X ∪ Z)
  rw [Set.union_left_comm,h,s] at big
  omega

/-- If each block is skew to those that follow it, insert the earlier blocks
one by one, retaining trivial overlap with the chosen block. -/
theorem others (D : Fin m → Set E) (sep : ∀ i, overlap U (D i) (later D i) = 0)
    (i : Fin m) (S : Set E) (sub : ∀ x ∈ S, ∃ j, j ≠ i ∧ x ∈ D j) :
    overlap U (D i) S = 0 := by
  let rest := fun k : ℕ ↦ {x | ∃ j : Fin m, k ≤ j.val ∧ j ≠ i ∧ x ∈ D j}
  have walk (d : ℕ) (hd : d ≤ i.val) : overlap U (D i) (rest (i.val-d)) = 0 := by
    induction d with
    | zero =>
      refine Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl ?_).trans_eq (sep i))
      rintro x ⟨j,hj,ne,hx⟩
      exact ⟨j,by omega,hx⟩
    | succ d ih =>
      let j : Fin m := ⟨i.val-(d+1),by omega⟩
      have je : j.val = i.val-(d+1) := rfl
      have ji : j < i := by omega
      have tail : D i ∪ rest (i.val-d) ⊆ later D j := by
        rintro x (hx|⟨l,hl,_,hx⟩)
        · exact ⟨i,ji,hx⟩
        exact ⟨l,by omega,hx⟩
      have start := Nat.eq_zero_of_le_zero
        ((overlap_mono U Set.Subset.rfl tail).trans_eq (sep j))
      have less : rest (i.val-(d+1)) ⊆ D j ∪ rest (i.val-d) := by
        rintro x ⟨l,hl,ne,hx⟩
        by_cases eq : l = j
        · exact .inl (eq ▸ hx)
        exact .inr ⟨l,by omega,ne,hx⟩
      exact Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl less).trans_eq
        (prepend start (ih (by omega))))
  have inc : S ⊆ rest (i.val-i.val) := by
    intro x hx
    obtain ⟨j,ne,mem⟩ := sub x hx
    exact ⟨j,by omega,ne,mem⟩
  exact Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl inc).trans_eq (walk _ le_rfl))

theorem inside (A : Set E) (c : Circuit U X) :
    ∃ S ⊆ X, Circuit (center U A) S := by
  let F := {S | S ⊆ X ∧ rk (center U A) S < S.ncard}
  have dep : X ∈ F := by
    have := Outside.pin_rank U A X
    have := Capacity.subadd U X A
    have := c.dep
    exact ⟨Set.Subset.rfl,by omega⟩
  obtain ⟨S,⟨sub,lt⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨X,dep⟩
  refine ⟨S,sub,lt,fun T strict ↦ le_antisymm (Capacity.card _ _) ?_⟩
  exact le_of_not_gt (fun h ↦ (Set.ncard_lt_ncard strict).not_ge
    (least T ⟨strict.1.trans sub,h⟩))

theorem collect (A : Set E) (D : Fin m → Set E) (circ : ∀ i, Circuit U (D i))
    (apart : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (off : ∀ i, Disjoint A (D i))
    (sep : ∀ i, overlap (center U A) (D i) (later D i) = 0)
    (price : overlap U A (⋃₀ Set.range D) ≤ 1) :
    ∃ P : Set (Set E), P.ncard = m ∧ Blocks U A P := by
  choose S sub cyc using fun i ↦ inside A (circ i)
  have pair (i j : Fin m) (ne : i ≠ j) : Disjoint (S i) (S j) :=
    (apart i j ne).mono (sub i) (sub j)
  have inj : Function.Injective S := by
    intro i j eq
    by_contra ne
    obtain ⟨x,hx⟩ := (cyc i).nonempty
    exact Set.disjoint_left.mp (pair i j ne) hx (eq ▸ hx)
  refine ⟨Set.range S,by rw [Set.ncard_range_of_injective inj,Nat.card_fin],
    ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact (cyc i).nonempty
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact pair i j (fun eq ↦ ne (congrArg S eq))
  · apply Set.disjoint_left.mpr
    rintro x hx ⟨_,⟨i,rfl⟩,hi⟩
    exact Set.disjoint_left.mp (off i) hx (sub i hi)
  · rintro _ ⟨i,rfl⟩
    exact cyc i
  · rintro _ ⟨i,rfl⟩
    refine Nat.eq_zero_of_le_zero ((Capacity.mono_left _ _ (sub i)).trans_eq
      (others D sep i _ ?_))
    rintro x ⟨_,⟨⟨j,rfl⟩,ne⟩,hx⟩
    exact ⟨j,fun eq ↦ ne (congrArg S eq),sub j hx⟩
  · refine (overlap_mono U Set.Subset.rfl ?_).trans price
    rintro x ⟨_,⟨i,rfl⟩,hi⟩
    exact ⟨D i,⟨i,rfl⟩,sub i hi⟩

end GroupOptimization.DeltaModularIP.Shared.Grid.Extract

/-! # Distant skew circuits or consecutive blocks behind a single pin -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

namespace Extract

variable {E : Type} [Fintype E] {U : Space E} {m d : ℕ} {C : ℕ → Set E} {e : E}

theorem split (h : Ordered U C e d) (i : ℕ) (hi : i ≤ d) :
    overlap U (band C 0 i) (band C i d) ≤ 1 :=
  (overlap_mono U Set.Subset.rfl (Set.subset_insert _ _)).trans (h.split _ hi)

/-- With no interaction at distance m, take every m-th circuit. -/
theorem spaced (h : Ordered U C e d) (pos : 1 ≤ m) (size : d = 1 + (m-1)*m)
    (far : ∀ i < d, overlap U (C i) (band C (i+m) d) = 0) :
    ∃ P : Set (Set E), P.ncard = m ∧ Blocks U ∅ P := by
  let D := fun i : Fin m ↦ C (i.val*m)
  have top (i : Fin m) : i.val*m < d := by
    have := Nat.mul_le_mul_right m (show i.val ≤ m-1 by omega)
    omega
  refine collect ∅ D (fun i ↦ h.circuit _ (top i)) ?_ (fun _ ↦ disjoint_bot_left) ?_ ?_
  · intro i j ne
    apply h.apart _ (top i) _ (top j)
    exact fun eq ↦ ne (Fin.ext (Nat.eq_of_mul_eq_mul_right pos eq))
  · intro i
    have tail : later D i ⊆ band C (i.val*m+m) d := by
      rintro x ⟨j,gt,hx⟩
      have step := Nat.mul_le_mul_right m (show i.val+1 ≤ j.val from gt)
      rw [Nat.succ_mul] at step
      exact ⟨_,step,top j,hx⟩
    have zero : overlap U (D i) (later D i) = 0 :=
      Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl tail).trans_eq (far _ (top i)))
    have pin := overlap_pin U (D i) (later D i) ∅
    rw [Set.empty_union,zero] at pin
    omega
  rw [overlap_comm]
  exact (overlap_right _ _ _).trans ((rank_empty U).le.trans (Nat.zero_le _))

/-- If C i sees the distant tail, it uses up the one dimension of every
intervening cut. Pinning C i leaves the next m circuits mutually skew. -/
theorem consecutive (h : Ordered U C e d) {i : ℕ} (hi : i < d)
    (hit : overlap U (C i) (band C (i+m) d) ≠ 0) :
    ∃ P : Set (Set E), P.ncard = m ∧ Blocks U (C i) P := by
  have top : i+m < d := by
    by_contra! le
    rw [band_nil C le] at hit
    exact hit (Nat.eq_zero_of_le_zero ((overlap_right _ _ _).trans_eq (rank_empty U)))
  let idx := fun j : Fin m ↦ i+1+j.val
  let D := fun j ↦ C (idx j)
  have bounds (j : Fin m) : i < idx j ∧ idx j ≤ i+m := by unfold idx; omega
  have inside (j) : idx j < d := (bounds j).2.trans_lt top
  refine collect (C i) D (fun j ↦ h.circuit _ (inside j)) ?_ ?_ ?_ ?_
  · intro j k ne
    apply h.apart _ (inside j) _ (inside k)
    unfold idx
    omega
  · exact fun j ↦ h.apart _ hi _ (inside j) (bounds j).1.ne
  · intro j
    by_cases last : i+m ≤ idx j
    · have nil : later D j = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨k,gt,_⟩
        have := (bounds k).2
        unfold idx at last this
        omega
      rw [nil]
      exact Nat.eq_zero_of_le_zero ((overlap_right _ _ _).trans_eq (rank_empty _))
    let b := idx j + 1
    have between : b ≤ i+m := by unfold b; omega
    have lo := (bounds j).1
    have left : C i ∪ D j ⊆ band C 0 b :=
      Set.union_subset (in_band (Nat.zero_le _) (lo.trans (Nat.lt_succ_self _)))
        (in_band (Nat.zero_le _) (Nat.lt_succ_self _))
    have right : later D j ⊆ band C b d := by
      rintro x ⟨k,gt,hx⟩
      exact ⟨idx k,by unfold b idx; omega,inside k,hx⟩
    have upper := (overlap_mono U left Set.Subset.rfl).trans
      (split h b (between.trans top.le))
    have lower := overlap_mono U (show C i ⊆ C i from Set.Subset.rfl)
      (band_subset (C := C) (b := d) between le_rfl)
    have pin := overlap_pin U (D j) (band C b d) (C i)
    exact Nat.eq_zero_of_le_zero
      ((overlap_mono (center U (C i)) Set.Subset.rfl right).trans (by omega))
  · have right : ⋃₀ Set.range D ⊆ band C (i+1) d := by
      rintro x ⟨_,⟨j,rfl⟩,hx⟩
      exact ⟨_,(bounds j).1,inside j,hx⟩
    exact (overlap_mono U (in_band (Nat.zero_le _) (Nat.lt_succ_self i)) right).trans
      (split h (i+1) hi)

end Extract

theorem extractBlocks :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (C : ℕ → Set E) (e : E) (m : ℕ),
      1 ≤ m → Ordered U C e (1 + (m-1)*m) →
      ∃ A : Set E, ∃ P : Set (Set E), P.ncard = m ∧ Blocks U A P := by
  intro E _ U C e m pos h
  let d := 1 + (m-1)*m
  by_cases far : ∀ i < d, overlap U (C i) (band C (i+m) d) = 0
  · exact ⟨∅,Extract.spaced h pos rfl far⟩
  push Not at far
  obtain ⟨i,hi,hit⟩ := far
  exact ⟨C i,Extract.consecutive h hi hit⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # The component containing most of the balanced sample -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A B W S : Set E} {p k : ℕ}

omit [Fintype E] in
theorem rank_cut (U : Space E) (A : Set E) :
    overlap U A Aᶜ = cutOrder U A := by
  rw [overlap,Set.union_compl_self,rank_univ]
  rfl

theorem cut_add_nullity (U : Space E) (A : Set E) :
    cutOrder U A + nullity U A = rk (dual U) A := by
  rw [← rank_cut,overlap_add_nullity]

theorem find_circuit (h : rk U S < S.ncard) : ∃ C ⊆ S, Circuit U C := by
  let F := {C | C ⊆ S ∧ rk U C < C.ncard}
  obtain ⟨C,⟨sub,dep⟩,minC⟩ :=
    Set.exists_min_image F Set.ncard F.toFinite ⟨S,Set.Subset.rfl,h⟩
  refine ⟨C,sub,dep,fun D d ↦ le_antisymm (Capacity.card _ _) ?_⟩
  exact le_of_not_gt fun bad ↦ (Set.ncard_lt_ncard d).not_ge (minC D ⟨d.1.trans sub,bad⟩)

theorem ConnectedPart.longest (h : ConnectedPart U A) (big : 2 ≤ A.ncard) :
    ∃ C ⊆ A, Circuit U C ∧ 2 ≤ C.ncard ∧
      ∀ D ⊆ A, Circuit U D → D.ncard ≤ C.ncard := by
  obtain ⟨x,xA⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
  have s := Set.singleton_subset_iff.mpr xA
  have one := Set.ncard_singleton x
  have pos := h.2 {x} ⟨s,fun le ↦ by have := Set.ncard_le_ncard le; omega⟩ ⟨x,rfl⟩
  have le := Linking.mono (dual U) s
  rw [← cut_add_nullity,← cut_add_nullity,h.1] at le
  obtain ⟨D,d,c⟩ := find_circuit (U := U) (S := A) (by unfold nullity at le; omega)
  let F := {C | C ⊆ A ∧ Circuit U C}
  obtain ⟨C,⟨sub,circ⟩,maxC⟩ :=
    Set.exists_max_image F Set.ncard F.toFinite ⟨D,d,c⟩
  refine ⟨C,sub,circ,?_,fun B b i ↦ maxC B ⟨b,i⟩⟩
  by_contra! small
  have cp := h.2 C ⟨sub,fun le ↦ by have := Set.ncard_le_ncard le; omega⟩ circ.nonempty
  have rank : cutOrder U C ≤ rk U C := cutOrder_le_finrank_project _ _
  have := circ.dep
  omega

theorem Balanced.majority (bal : Balanced U W p k) (kp : 0 < k) (many : 3*p ≤ W.ncard)
    (cut : cutOrder U S = 0) (large : p ≤ (W ∩ S).ncard) :
    2*p < (W ∩ S).ncard := by
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard W S
  by_contra! no
  have := bal S large (by omega)
  omega

theorem Balanced.component (bal : Balanced U W p k) (kp : 0 < k) (many : 3*p ≤ W.ncard)
    (cut : cutOrder U A = 0) (large : p ≤ (W ∩ A).ncard) :
    ∃ B ⊆ A, ConnectedPart U B ∧ 2*p < (W ∩ B).ncard := by
  let F := {B | B ⊆ A ∧ cutOrder U B = 0 ∧ p ≤ (W ∩ B).ncard}
  obtain ⟨B,⟨sub,zero,big⟩,least⟩ :=
    Set.exists_min_image F Set.ncard F.toFinite ⟨A,Set.Subset.rfl,cut,large⟩
  have high := bal.majority kp many zero big
  refine ⟨B,sub,⟨zero,?_⟩,high⟩
  intro S ss ne
  by_contra! bad
  have low : (W ∩ S).ncard < p := lt_of_not_ge fun count ↦
    (Set.ncard_lt_ncard ss).not_ge
      (least S ⟨ss.1.trans sub,Nat.eq_zero_of_le_zero bad,count⟩)
  have z : cutOrder U (B \ S) = 0 := by
    have := cutOrder_diff_le U B S
    omega
  have count : p ≤ (W ∩ (B \ S)).ncard := by
    have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard (W ∩ B) S
    rw [Set.inter_assoc,Set.inter_eq_right.mpr ss.1] at eq
    have : W ∩ (B \ S) = (W ∩ B) \ S := by ext; simp; tauto
    rw [this]
    omega
  have strict : B \ S ⊂ B := by
    obtain ⟨x,xS⟩ := ne
    exact ⟨Set.sdiff_subset,fun le ↦ (le (ss.1 xS)).2 xS⟩
  exact (Set.ncard_lt_ncard strict).not_ge (least _ ⟨strict.1.trans sub,z,count⟩)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Disjoint families and the individual cost of a block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {U : Space E} {A B S C D : Set E} {P Q : Set (Set E)}

theorem Pieces.subset (p : Pieces P) (sub : Q ⊆ P) : Pieces Q :=
  ⟨fun C c ↦ p.nonempty C (sub c),fun C c D d ↦ p.apart C (sub c) D (sub d)⟩

theorem Pieces.rest (p : Pieces P) (c : C ∈ P) : Disjoint C (⋃₀ (P \ {C})) := by
  refine Set.disjoint_left.mpr ?_
  rintro x xc ⟨D,⟨d,ne⟩,xd⟩
  exact Set.disjoint_left.mp (p.apart D d C c ne) xd xc

variable [Fintype E]

theorem Bundle.subset (h : Bundle U P) (sub : Q ⊆ P) : Bundle U Q :=
  ⟨h.toPieces.subset sub,fun _ a d _ c ↦ h.whole _ (a.trans (Set.sUnion_mono sub)) d _ (sub c),
    fun _ c _ d ↦ h.pair _ (sub c) _ (sub d)⟩

theorem Blocks.one (h : Blocks U A P) (c : C ∈ P) : overlap U A C ≤ 1 :=
  (overlap_mono U Set.Subset.rfl (Set.subset_sUnion_of_mem c)).trans h.price

theorem Blocks.zero (h : Blocks U A P) (c : C ∈ P) (z : overlap U A C = 0) :
    Circuit U C := by
  have rank (S : Set E) (s : S ⊆ C) : rk (center U A) S = rk U S := by
    have l := Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl s).trans_eq z)
    have r := Outside.pin_rank U A S
    rw [Set.union_comm,(overlap_zero_iff _ _ _).mp l] at r
    omega
  have circ := h.circuit C c
  refine ⟨by rw [← rank C Set.Subset.rfl]; exact circ.dep,fun S s ↦ ?_⟩
  rw [← rank S s.1]
  exact circ.minimal S s

end GroupOptimization.DeltaModularIP.Shared.Grid

end
