import GeneralDeltaChallenges.RegularHop
import GeneralDeltaIP.RegularRelation.Results

/-! # Composing the saved expansion relation without increasing the error -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open BinaryCode

theorem back_identity {n : ℕ} (D : Mat n) :
    space (back (n := n) (identityLink n) D) = space D := by
  ext x
  rw [mem_back]
  constructor
  · rintro ⟨y,h,e⟩
    rwa [(link_identity x y).mp e]
  exact fun h ↦ ⟨x,h,(link_identity x x).mpr rfl⟩

theorem back_chain {n p k : ℕ} (M : Mat (n+p)) (N : Mat (p+k)) (D : Mat k) :
    space (back (n := n) (chain (n := n) (p := p) (k := k) M N) D) =
      space (back (n := n) M (back (n := p) N D)) := by
  ext x
  rw [mem_back,mem_back]
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨y,xy,yz⟩ := (link_chain M N x z).mp h
    exact ⟨y,(mem_back N D y).mpr ⟨z,hz,yz⟩,xy⟩
  rintro ⟨y,hy,xy⟩
  obtain ⟨z,hz,yz⟩ := (mem_back N D y).mp hy
  exact ⟨z,hz,(link_chain M N x z).mpr ⟨y,xy,yz⟩⟩

theorem initialLifts {n : ℕ} (B : Mat n) (b : ℕ) :
    lifts (space B) b B (identityLink n) := by
  refine ⟨id,fun h D ok ↦ ?_⟩
  rwa [saved,close,back_identity]

theorem chainLifts : ChainLifts := by
  intro n p k b U B C M N l r
  refine ⟨r.1 ∘ l.1,fun h D ok ↦ ?_⟩
  rw [saved,close,back_chain (n := n) (p := p) (k := k)]
  exact l.2 h _ (r.2 h D ok)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
