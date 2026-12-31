import GeneralDeltaChallenges.GridLayers
import GeneralDeltaIP.GridPoints.Basic

/-! # Ladders of spanning layers -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} {U : Space E} {P Q : Set E} {F : ℕ → Set E} {t i j : ℕ}

theorem Ladder.flatAt (h : Ladder U F t) (hi : i ≤ t) : Flat U (F i) := by
  cases i with
  | zero => exact h.start
  | succ i => exact (h.step i hi).high

theorem Ladder.rankAt (h : Ladder U F t) (hi : i ≤ t) : rk U (F i) = rk U (F 0) + i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [(h.step i hi).rise,ih (by omega),Nat.add_assoc]

theorem Ladder.monoAt (h : Ladder U F t) (hij : i ≤ j) (hj : j ≤ t) : F i ⊆ F j := by
  induction j, hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.step j hj).sub

theorem Good.flat (h : Good U P) : Flat U P := by
  obtain ⟨F,t,lad,_,rfl⟩ := h
  exact lad.flatAt le_rfl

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

end GroupOptimization.GeneralDeltaIP.Grid
