import GeneralDeltaIP.Paper3.BlocksSearch

/-!
# Recovering the shortest path to each mark from the table
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test


namespace Code

variable {I E K W J : Type}

variable [Fintype E] [Field K] {P H X : Set E} {a b : E → E → K}
    {v : E → Option (Chain E)} {n : ℕ} {y : E}

theorem endpoint (h : Layer P H X a b (Fintype.card E) v)
    {m : ℕ} {p c : ℕ → E} (path : Walk P H X a b m p c) (last : b (p m) y ≠ 0) :
    ∃ x, lastAt b v y x ∧ lengthAt v x ≤ m := by
  obtain ⟨n,q,d,walk⟩ := shortest (P := P) (H := H) (X := X) (a := a) (b := b)
    (y := y) ⟨m,p,c,path,last⟩
  have bound := Fintype.card_le_of_injective _ walk.distinct
  rw [Fintype.card_fin] at bound
  obtain ⟨w,hw,le⟩ := h.covers n (by omega) q d walk.toWalk
  exact ⟨q n,⟨by simp [hw],walk.last⟩,
    by simpa [lengthAt,hw] using le.trans (walk.best _ _ _ path last)⟩

theorem find_some {w : Chain E} (h : (findPath P H X a b y).out = some w) :
    Shortest P H X a b y w.n w.p w.c := by
  let v := (levels P H X a b (Fintype.card E)).out
  have correct : Layer P H X a b (Fintype.card E) v := table _ _ _ _ _ _
  change (best (lastAt b v y) (lengthAt v)).bind _ = _ at h
  obtain ⟨x,pick,found⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp found
  change v x = some u at hu
  obtain ⟨⟨_,nz⟩,lo⟩ := best_some pick
  obtain ⟨walk,endp,lim⟩ := correct.sound x u hu
  refine ⟨finalize (w := u) walk y, by simp [Chain.finish],?_,?_⟩
  · exact show b (u.p u.n) y ≠ 0 by rwa [endp]
  intro m p c path last
  obtain ⟨z,hz,le⟩ := endpoint correct path last
  simpa [lengthAt,hu,Chain.finish] using (lo z hz).trans le

theorem find_none (h : (findPath P H X a b y).out = none) :
    ¬ Reaches P H X a b y := by
  rintro ⟨n,p,c,path,last⟩
  let v := (levels P H X a b (Fintype.card E)).out
  have correct : Layer P H X a b (Fintype.card E) v := table _ _ _ _ _ _
  obtain ⟨z,hz,_⟩ := endpoint correct path last
  change (best (lastAt b v y) (lengthAt v)).bind _ = none at h
  cases pick : best (lastAt b v y) (lengthAt v) with
  | none => exact best_none pick z hz
  | some x =>
    have ins := (best_some pick).1.1
    cases old : v x with
    | none => simp [old] at ins
    | some w =>
      simp [pick] at h
      change v x = none at h
      rw [old] at h
      contradiction

theorem find_hit :
    (findPath P H X a b y).out.isSome ↔ Reaches P H X a b y := by
  cases h : (findPath P H X a b y).out with
  | none => simp [find_none h]
  | some w =>
    have hit := find_some h
    exact iff_of_true rfl ⟨_,_,_,hit.toWalk,hit.last⟩

end Code

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
