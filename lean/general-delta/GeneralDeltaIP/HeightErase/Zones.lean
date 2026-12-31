import GeneralDeltaChallenges.HeightErase
import GeneralDeltaIP.Mirror.Basic

/-! # A common bound on the number of changes to any one position -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

namespace Atlas

variable {D : Atlas n} {B : Finset D.V} {i : D.I} {u v : D.V}

theorem Close.flip (near : D.Close B r u) (st : D.G.Stable B) : D.Close B r (D.G.rev u) := by
  obtain ⟨x,hx,path⟩ := near
  exact ⟨_,st _ hx,path.flip (Mirror.Stable.univ _)⟩

theorem Close.next (near : D.Close B r u) (edge : D.G.adj u v) : D.Close B (r+1) v := by
  obtain ⟨x,hx,path⟩ := near
  exact ⟨x,hx,path.trans ⟨1,le_rfl,.step (mem_univ _) edge (.here (mem_univ _))⟩⟩

theorem Close.mono (near : D.Close B r u) (le : r ≤ a) : D.Close B a u := by
  obtain ⟨x,hx,path⟩ := near
  exact ⟨x,hx,path.mono (Subset.refl _) le⟩

theorem spread (loc : D.Local) (st : D.G.Stable B) (touch : D.touches B r i)
    (site : D.sites i v) (free : D.G.rev v ≠ v) : D.Close B (r+1) v := by
  obtain ⟨w,hw,fw,near⟩ := touch
  rcases loc.clique _ _ _ site hw free fw with eq|eq|edge|edge
  · exact eq.symm ▸ near.mono (Nat.le_succ _)
  · exact eq.symm ▸ (near.flip st).mono (Nat.le_succ _)
  · exact near.next (D.G.symm edge)
  exact (near.flip st).next (D.G.symm edge)

end Atlas

theorem zoneOverlap : ZoneOverlap := by
  intro n t b D r B loc st bound j
  let A := univ.filter fun i ↦ j ∈ D.zone (B i) r
  by_cases ne : A.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have hit : D.touches (B i) r (D.owner j) := (mem_filter.mp (mem_filter.mp hi).2).2
    obtain ⟨v,site,free,_⟩ := hit
    apply (card_le_card _).trans (bound v)
    intro k hk
    have touch : D.touches (B k) r (D.owner j) := (mem_filter.mp (mem_filter.mp hk).2).2
    obtain ⟨w,hw,path⟩ := Atlas.spread loc (st k) touch site free
    exact mem_filter.mpr ⟨mem_univ _,w,hw,path.symm⟩
  exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)).trans_le (Nat.zero_le _)

end GroupOptimization.GeneralDeltaIP.Terrain
