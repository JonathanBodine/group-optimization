import GeneralDeltaChallenges.JourneyNest
import GeneralDeltaIP.WallGraphSector.Results

/-! # Each line accounts for at most one ring straddling a height -/

namespace GroupOptimization.GeneralDeltaIP.Journey

open WallGraph
open scoped Classical

theorem straddle : Straddle := by
  rintro E V I k a b p Y R Q u v nest heights i z ⟨⟨x,hx,low⟩,y,hy,high⟩
  by_contra miss
  have below (w : V) (hw : w ∈ R i) (lt : u w < z) : v w < z := by
    by_contra! ge
    obtain ⟨j,hj⟩ := heights.jumps w (lt.trans_le ge)
    exact miss ⟨j,w,hj,hw,lt,ge⟩
  have all : R i ⊆ {w | u w < z} := by
    apply Tied.closed (nest.tied i) _ hx low
    intro r hr lt s hs adj
    have free := heights.free r s (Set.disjoint_left.mp (nest.inner i) hr)
      (Set.disjoint_left.mp (nest.outer i) hs) adj ⟨i,hr,hs⟩
    exact free.trans_lt (below r hr lt)
  exact (below y hy (all hy)).not_ge high

theorem rising : Rising := by
  intro E V I a b p Y Q H u v heights i j l
  induction l using Fin.induction with
  | zero => exact fun h ↦ (Nat.not_lt_zero j.val h).elim
  | succ l ih =>
    intro lt
    have step := (heights.step i l).1
    by_cases eq : j = l.castSucc
    · subst j
      exact step
    have prev : j < l.castSucc :=
      lt_of_le_of_ne (show j.val ≤ l.val from Nat.le_of_lt_succ lt) eq
    exact (ih prev).trans ((heights.node _).trans step)

theorem count : Count := by
  intro E V I _ k a b p Y R Q u v nest heights z
  let S := {i | straddles (R i) u v z}
  have witness (i : S) := straddle nest heights i.val z i.property
  choose j x used ring low high using witness
  have inj : Function.Injective j := by
    intro r s eq
    obtain ⟨l,hl⟩ := used r
    have mem : x s ∈ (Q.line (j r)).used := eq.symm ▸ used s
    obtain ⟨m,hm⟩ := mem
    rcases lt_trichotomy l m with lt | same | gt
    · have h := rising heights (j r) l m lt
      rw [hl,hm] at h
      exact ((low s).not_ge ((high r).trans h)).elim
    · apply Subtype.ext
      by_contra ne
      have samePoint : x r = x s := hl.symm.trans ((congrArg (Q.line (j r)).pos same).trans hm)
      exact Set.disjoint_left.mp (nest.apart ne) (ring r) (samePoint.symm ▸ ring s)
    have h := rising heights (j r) m l gt
    rw [hm,hl] at h
    exact ((low r).not_ge ((high s).trans h)).elim
  simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,S] using
    Fintype.card_le_of_injective j inj

end GroupOptimization.GeneralDeltaIP.Journey
