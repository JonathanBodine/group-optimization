import GeneralDeltaChallenges.TrackNetCohort

/-! # Disjoint detours on a common route -/

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Packet

theorem parallel : Parallel := by
  intro R C S T K n m k A L U a i D p x co spans pos
  choose F sub _ path using fun u ↦ (co.2 u).1
  have loop := (path ⟨0,pos⟩).loop
  have first := (path ⟨0,pos⟩).first
  have last : p (Fin.last (m+1)) = a := loop.1.symm.trans first
  refine ⟨loop, ⟨fun j u ↦ (path u).visit j, ?_, ?_, ?_, ?_, spans⟩, fun u ↦ (path u).columns⟩
  · intro u v ne s t eq
    have h := sub u ((path u).inside s)
    rw [eq] at h
    exact Set.disjoint_left.mp (co.1 ne) h (sub v ((path v).inside t))
  · intro u v eq
    simp only [start, first] at eq
    by_contra ne
    have h := (co.2 u).2.1
    rw [eq] at h
    exact Set.disjoint_left.mp (co.1 ne) h (co.2 v).2.1
  · intro u v eq
    simp only [finish, last] at eq
    by_contra ne
    have h := (co.2 u).2.2
    rw [eq] at h
    exact Set.disjoint_left.mp (co.1 ne) h (co.2 v).2.2
  · intro u v
    change start L p x u < finish L p x v
    rw [start, finish, first, last]
    exact Fin.lt_def.mpr ((path u).low.trans_le (path v).high)

theorem crowded_of_across (bound : Across) : Crowded := by
  intro R C S T K n m k b A L U a i D p x co small j v crowded
  by_cases pos : 0 < k
  · choose F sub cl path using fun u ↦ (co.2 u).1
    have active := ((path ⟨0,pos⟩).used j).1.1
    exact bound L U _ F v (prevGap L p x j) (nextGap L p x j) (small _ active _)
      (fun u w ne ↦ (co.1 ne).mono (sub u) (sub w)) cl
      (fun u ↦ ⟨((path u).used j).1.2, ((path u).used j).2.2⟩) crowded
  omega

theorem sameRoute_of_spans (thin' : ThinSpans) (crowd : Crowded) : SameRoute := by
  intro f m b
  let t := f m + b + 2
  have pos : 0 < t := by unfold t; omega
  obtain ⟨r, thin⟩ := thin' m t pos
  refine ⟨r, ?_⟩
  intro R C S T K n k A L U a i D p x lim small co
  by_contra! large
  obtain ⟨e, cases⟩ := thin (prevGap L p x) (nextGap L p x) large.le
  have sub : cohort L U a i (D ∘ e) p (x ∘ e) :=
    ⟨fun _ _ ne ↦ co.1 (e.injective.ne ne), fun u ↦ co.2 (e u)⟩
  rcases cases with spaced | ⟨j, v, span⟩
  · obtain ⟨loop, family, columns⟩ := parallel L U a i _ p _ sub spaced pos
    have h := lim p _ loop family columns
    unfold t at h
    omega
  · have h := crowd L U a i _ p _ sub small j v span
    unfold t at h
    omega

end GroupOptimization.GeneralDeltaIP.TrackNet
