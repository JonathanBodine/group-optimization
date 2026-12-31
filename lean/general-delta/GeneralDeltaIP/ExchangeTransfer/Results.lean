import GeneralDeltaIP.ExchangeCompare.Results
import GeneralDeltaIP.ExchangeExtra.Results
import GeneralDeltaIP.PortCutUnion.Results

/-! # Finding enough odd charges after removing the kernel of one list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

open PotentialTable TableCut Mark Switch

variable {T : Relations.Rel F V} {A B : Set V} {Y : Set W} {own : V → W}

variable {L : Submodule ℚ (F ⊕ E → ℚ)} {U : Relations.Rel F E} {H : Set F}

variable [Fintype F] [Fintype E] [Fintype V]

private theorem rank_on_live (A : Set V) (U : Relations.Rel F V) :
    Mark.rk U (Sum.inr '' A) ≤ {v ∈ A | ∃ w ∈ U, w (.inr v) ≠ 0}.ncard := by
  let B := {v ∈ A | ∃ w ∈ U, w (.inr v) ≠ 0}
  let sel := Sum.inr (α := F) (β := V)
  have small : U ⊓ LinearMap.ker (restrictCoords (ZMod 2) (sel '' B)) ≤
      U ⊓ LinearMap.ker (restrictCoords (ZMod 2) (sel '' A)) := by
    rintro w ⟨hw,miss⟩
    refine ⟨hw,LinearMap.mem_ker.mpr ?_⟩
    funext j
    obtain ⟨_,⟨v,hv,rfl⟩⟩ := j
    change w (.inr v) = 0
    by_contra live
    exact live (congrFun (LinearMap.mem_ker.mp miss) ⟨_,v,⟨hv,w,hw,live⟩,rfl⟩)
  have le := Submodule.finrank_mono small
  have big := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) (sel '' A))
  have few := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) (sel '' B))
  refine le_trans (b := Mark.rk U (sel '' B)) ?_
    ((Grid.Capacity.card U _).trans Set.ncard_image_le)
  change finrank (ZMod 2) (U.map (restrictCoords (ZMod 2) (sel '' A))) ≤
    finrank (ZMod 2) (U.map (restrictCoords (ZMod 2) (sel '' B)))
  omega

omit [Fintype F] [Fintype V] in
private theorem more (a z : E → V) (L : Submodule ℚ (F ⊕ E → ℚ)) (H J : Set F) :
    readings a z L (H ∪ J) ≤ off F V ℚ (readings a z L H) J := by
  rintro _ ⟨w,⟨hw,zero⟩,rfl⟩
  have atZero (i) (hi : i ∈ H ∪ J) : w (.inl i) = 0 :=
    congrFun (LinearMap.mem_ker.mp zero) ⟨_,i,hi,rfl⟩
  constructor
  · refine ⟨w,⟨hw,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    funext i
    obtain ⟨_,⟨i,hi,rfl⟩⟩ := i
    exact atZero i (.inl hi)
  apply LinearMap.mem_ker.mpr
  funext i
  obtain ⟨_,⟨i,hi,rfl⟩⟩ := i
  exact atZero i (.inr hi)

private theorem projected {X Y : Relations.Rel F V}
    (dist : distance X Y ≤ k) (Z : Set (F ⊕ V)) :
    Mark.rk Y Z ≤ Mark.rk X Z + k := by
  rw [distance_comm] at dist
  exact (finrank_le_finrank_add_distance (project Y Z) (project X Z)).trans
    (Nat.add_le_add_left ((distance_project_le Y X Z).trans dist) _)

theorem transfer : Transfer := by
  intro F E V _ _ _ a z L T A B d b cap exactSteps bal close tr
  obtain ⟨H,dim,left,right⟩ := tr
  let W := live a z (dual L) H
  let R := readings a z (dual L) H
  let Q := Block.center T (Sum.inl '' H)
  let c := Nat.log 2 d
  have near : distance W Q ≤ b + c :=
    (PathExchange.compare a z L T H b bal close).trans (Nat.add_le_add_left (Nat.log_mono_right cap) _)
  obtain ⟨lim,rank⟩ := rankControl a z L H exactSteps
  have upper : finrank ℚ R ≤ A.ncard + b + 2*c := by
    have cap' : Nat.log 2 (rho L) ≤ c := Nat.log_mono_right cap
    have le := finrank_le_finrank_add_distance W Q
    change finrank (ZMod 2) Q = A.ncard at dim
    change finrank ℚ R ≤ finrank (ZMod 2) W + _ at lim
    omega
  have enough : A.ncard ≤ finrank ℚ (project R (Sum.inr '' B)) + (b + c) := by
    rw [← dim,← show Mark.rk Q (Sum.inr '' B) = _ from right]
    exact (projected near _).trans (Nat.add_le_add_right (rank _) _)
  obtain ⟨J,small,faith⟩ := extraPins R B (graph a z L H exactSteps)
  have size : J.ncard ≤ 2*b + 3*c := by omega
  have sub := more a z (dual L) H J
  refine ⟨H ∪ J,?_,fun w hw ↦ faith w (sub hw),?_⟩
  · refine (Submodule.finrank_mono (sub.trans inf_le_left)).trans (upper.trans ?_)
    change A.ncard + b + 2*c ≤ A.ncard + (3*b + 4*c)
    omega
  let W' := live a z (dual L) (H ∪ J)
  have change : distance W' W ≤ J.ncard :=
    (distance_map_le _ _ (flux F (ZMod 2) a z)).trans (nested (dual L) H J).2
  have total : distance W' Q ≤ reserve b d := by
    have sum := distance_triangle W' W Q
    change distance W' Q ≤ 3*b + 4*c
    omega
  change A.ncard ≤ {v ∈ A | ∃ w ∈ W', w (.inr v) ≠ 0}.ncard + reserve b d
  calc
    _ = Mark.rk Q (Sum.inr '' A) := dim.symm.trans (Eq.symm left)
    _ ≤ _ := (projected total _).trans (Nat.add_le_add_right (rank_on_live A W') _)

end GroupOptimization.GeneralDeltaIP.PathExchange
