import GeneralDeltaChallenges.GainHull
import GeneralDeltaIP.CutEquivalence.Primitive

/-! # A primitive integral row of nearly minimal width

Each integral row attains its width on a pair of points of the finite
set. Consequently the supremum of all common lower bounds is again a
common lower bound. Increasing it by half exposes a short row.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Flat

variable {n : ℕ} {S : Set (Fin (n+1) → ℝ)} {K : ℝ}

private theorem width_threshold (fin : S.Finite) (hK : 0 < K) (wide : Wide S K) :
    ∃ D : ℝ, K ≤ D ∧ Wide S D ∧ ¬ Wide S ((3/2 : ℝ) * D) := by
  classical
  let bounds := {d : ℝ | Wide S d}
  have ne : bounds.Nonempty := ⟨K,wide⟩
  have max_pair (a : Fin (n+1) → ℤ) (ha : a ≠ 0) :
      ∃ x ∈ S, ∃ y ∈ S, ∀ d ∈ bounds, d ≤ realGain a ⬝ᵥ (x - y) := by
    obtain ⟨x,hx,y,hy,_⟩ := wide a ha
    have pairs := fin.prod fin
    have somePair : pairs.toFinset.Nonempty :=
      ⟨(x,y),pairs.mem_toFinset.mpr ⟨hx,hy⟩⟩
    obtain ⟨p,hp,best⟩ := pairs.toFinset.exists_max_image
      (fun p ↦ realGain a ⬝ᵥ (p.1 - p.2)) somePair
    obtain ⟨h₁,h₂⟩ := pairs.mem_toFinset.mp hp
    refine ⟨p.1,h₁,p.2,h₂,fun d hd ↦ ?_⟩
    obtain ⟨v,hv,w,hw,le⟩ := (show Wide S d from hd) a ha
    exact le.trans (best (v,w) (pairs.mem_toFinset.mpr ⟨hv,hw⟩))
  obtain ⟨x,_,y,_,bound⟩ := max_pair (fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0))
  have bounded : BddAbove bounds := ⟨_,fun _ h ↦ bound _ h⟩
  have le : K ≤ sSup bounds := le_csSup bounded wide
  refine ⟨sSup bounds,le,?_,?_⟩
  · intro a ha
    obtain ⟨u,hu,w,hw,m⟩ := max_pair a ha
    exact ⟨u,hu,w,hw,csSup_le ne m⟩
  intro bigger
  have : (3/2 : ℝ) * sSup bounds ≤ sSup bounds := le_csSup bounded bigger
  linarith

theorem short_row (fin : S.Finite) (hK : 0 < K) (wide : Wide S K) :
    ∃ D : ℝ, K ≤ D ∧ Wide S D ∧ ∃ a b : Fin (n+1) → ℤ, b ⬝ᵥ a = 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, realGain a ⬝ᵥ (x - y) ≤ (3/2 : ℝ) * D := by
  obtain ⟨D,le,hd,fail⟩ := width_threshold fin hK wide
  unfold Wide at fail
  push Not at fail
  obtain ⟨v,hv,small⟩ := fail
  obtain ⟨a,b,m,hm,hab,rfl⟩ := primitive_gain v hv
  refine ⟨D,le,hd,a,b,hab,fun x hx y hy ↦ ?_⟩
  have bound := small x hx y hy
  have cast : realGain ((m : ℤ) • a) = (m : ℝ) • realGain a := by
    ext
    simp [realGain]
  rw [cast,smul_dotProduct,smul_eq_mul] at bound
  have one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_contra! gt
  exact bound.not_ge (gt.le.trans (le_mul_of_one_le_left (by linarith) one))

end GroupOptimization.GeneralDeltaIP.Gain.Flat
