import GeneralDeltaChallenges.Representative
import GeneralDeltaIP.Profile.Finite

/-! # Small representatives at fixed cap

Take the minimum size among finite realizations with a regular projection,
then bound these minima on the finite set of profiles. This is an existence
argument and does not require a procedure for finding the representatives.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Panel

theorem representatives : Representatives := by
  intro D t
  let sizes (r : Profile t) : Set ℕ :=
    {n | ∃ (X : Type) (_ : Fintype X) (P : Panel X t),
      P.Bounded D ∧ Binary.Regular P.side.space ∧ P.profile = r ∧ Nat.card X = n}
  obtain ⟨n,hn⟩ := ((profile_finite D t).image (fun r ↦ sInf (sizes r))).bddAbove
  refine ⟨n,?_⟩
  intro X inst P hp hr
  have hs : (sizes P.profile).Nonempty := ⟨_,X,inst,P,hp,hr,rfl,rfl⟩
  obtain ⟨Y,i,Q,hq,hreg,he,hsz⟩ := Nat.sInf_mem hs
  exact ⟨Y,i,Q,hq,hreg,he,hsz.trans_le (hn ⟨_,⟨X,P,hp,rfl⟩,rfl⟩)⟩

/-- A single positive nondecreasing bound at fixed cap, valid for every
trace rank including zero. -/
theorem uniform_representatives (D : ℕ) :
    ∃ g : ℕ → ℕ, Monotone g ∧ (∀ t, 0 < g t) ∧
      ∀ (t : ℕ) {X : Type} [Fintype X] (P : Panel X t),
        P.Bounded D → Binary.Regular P.side.space →
        ∃ (X' : Type) (_ : Fintype X') (P' : Panel X' t),
          P'.Bounded D ∧ Binary.Regular P'.side.space ∧ P'.profile = P.profile ∧
          Nat.card X' ≤ g t := by
  choose n hn using representatives D
  refine ⟨fun t ↦ (Finset.range (t+1)).sup n + 1,?_,fun _ ↦ Nat.succ_pos _,?_⟩
  · intro i j hij
    exact Nat.succ_le_succ (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hij)))
  intro t X _ P hp hr
  obtain ⟨Y,i,Q,hq,hreg,he,hsz⟩ := hn t P hp hr
  have ht : n t ≤ (Finset.range (t+1)).sup n :=
    Finset.le_sup (f := n) (Finset.mem_range.mpr (Nat.lt_succ_self t))
  exact ⟨Y,i,Q,hq,hreg,he,hsz.trans (ht.trans (Nat.le_succ _))⟩

end GroupOptimization.GeneralDeltaIP.Panel
