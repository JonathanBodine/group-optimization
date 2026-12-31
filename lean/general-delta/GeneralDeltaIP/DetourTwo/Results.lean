import GeneralDeltaChallenges.DetourRows
import GeneralDeltaIP.DetourSub.Results
import GeneralDeltaIP.Binary.Metric

/-! # Two rational differences determine the pinned observations -/

namespace GroupOptimization.GeneralDeltaIP.Detour

open Module Binary BoxGrid Subdivision

variable {E V I : Type} [Fintype V] {a z : E → V} {C : I → V → ℚ} {e : E}

private theorem neutral_zero (neutral : Neutral C) (w : V → ℚ)
    (same : ∀ u v, w u = w v) : obs a z e C w = 0 := by
  funext j
  rcases j with i|i
  · exact sub_eq_zero.mpr (same (z i.val) (a i.val))
  change C i ⬝ᵥ w = 0
  calc
    C i ⬝ᵥ w = ∑ v, C i v * w (a e) :=
      Finset.sum_congr rfl (fun v _ ↦ congrArg (C i v * ·) (same v (a e)))
    _ = 0 := by rw [← Finset.sum_mul,neutral i,zero_mul]

theorem determined : Determined := by
  rintro E V I _ a z e C bypass neutral _ ⟨w,rfl⟩ zero
  apply neutral_zero neutral w
  exact constant a z e bypass w fun i ne ↦ (sub_eq_zero.mp (zero ⟨i,ne⟩)).symm

omit [Fintype V] in
private theorem tied_same {S : Set V} (tied : Tied a z S) (w : V → ℚ)
    (flat : ∀ j, a j ∈ S → z j ∈ S → w (a j) = w (z j)) (u v : V)
    (hu : u ∈ S) (hv : v ∈ S) : w u = w v := by
  let bit (x : ℚ) : ZMod 2 := if x = w v then 1 else 0
  have eq : bit (w u) = bit (w v) :=
    tied (bit ∘ w) (fun j h k ↦ congrArg bit (flat j h k)) u hu v hv
  by_contra ne
  simp [bit,ne] at eq

theorem twoParameters : TwoParameters := by
  intro E V I _ a z e C t neutral star
  obtain ⟨u,hu⟩ := star.1 none
  obtain ⟨v,hv⟩ := star.1 (some ())
  let f := obs a z e C
  let W := pinned (model a z e C) (pins a z e I t)
  let P := W.comap f
  let g := diff ℚ (fun b : Bool ↦ if b then a e else u)
    (fun b ↦ if b then z e else v)
  have sub : P ⊓ LinearMap.ker g ≤ P ⊓ LinearMap.ker f := by
    rintro w ⟨hw,zero⟩
    have vanish := LinearMap.mem_ker.mp zero
    have edge : w (z e) = w (a e) := sub_eq_zero.mp (congrFun vanish true)
    have pair : w v = w u := sub_eq_zero.mp (congrFun vanish false)
    have flat (j : E) (same : t (a j) = t (z j)) : w (a j) = w (z j) := by
      by_cases eq : j = e
      · exact eq.symm ▸ edge.symm
      let i : Others e := ⟨j,eq⟩
      have pin : Sum.inl i ∈ pins a z e I t := ⟨i,same,rfl⟩
      have h : f w ∈ W := hw
      exact (sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp h.2) ⟨_,pin⟩)).symm
    have reach (q) (x y : V) (hx : t x = q) (hy : t y = q) : w x = w y :=
      tied_same (star.2.1 q) w
        (fun j h k ↦ flat j ((show t (a j) = q from h).trans
          (show t (z j) = q from k).symm)) x y hx hy
    have fixed (x : V) : w x = w u := by
      rcases hx : t x with _|⟨⟩
      · exact reach _ x u hx hu
      exact (reach _ x v hx hv).trans pair
    exact ⟨hw,LinearMap.mem_ker.mpr
      (neutral_zero neutral w (fun x y ↦ (fixed x).trans (fixed y).symm))⟩
  have image : P.map f = W := by
    refine le_antisymm (Submodule.map_comap_le _ _) ?_
    intro y hy
    obtain ⟨w,rfl⟩ := hy.1
    exact ⟨w,hy,rfl⟩
  have cap : finrank ℚ (P.map g) ≤ 2 := by
    simpa only [finrank_pi,Fintype.card_bool] using (P.map g).finrank_le
  have left := finrank_map_add_finrank_inf_ker P f
  have right := finrank_map_add_finrank_inf_ker P g
  have ker := Submodule.finrank_mono sub
  rw [image] at left
  change finrank ℚ W ≤ 2
  omega

end GroupOptimization.GeneralDeltaIP.Detour
