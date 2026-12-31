import GeneralDeltaChallenges.TrackMesh

/-! # A grounded bottom row and one tooth for each odd column -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open BoxGrid Switch Relations

namespace Comb

variable {V E J : Type} [Fintype J] {a z : E → V} {X Y : V → ℕ} {n : ℕ}

private theorem lane_lt (l : J) : lane l < 2 * Fintype.card J := by
  have := ((Fintype.equivFin J) l).isLt
  unfold lane
  omega

private theorem labels (l : J) (j : ℕ) (pos : 0 < j) :
    bridgeTo (lane l) j = some l ∧ bridgeTo (J := J) (lane l + 1) j = none := by
  have h := lane_lt l
  have odd : lane l % 2 = 1 := by unfold lane; omega
  have small : lane l / 2 < Fintype.card J := by omega
  have eq : (⟨lane l / 2,small⟩ : Fin (Fintype.card J)) = Fintype.equivFin J l := by
    apply Fin.ext
    simp only [lane]
    omega
  constructor
  · rw [bridgeTo,dite_eq_left ⟨pos.ne',odd,small⟩,eq,Equiv.symm_apply_apply]
  rw [bridgeTo,dite_eq_right (by omega)]

private theorem location {l : J} {i j : ℕ} (h : bridgeTo i j = some l) :
    i = lane l ∧ 0 < j := by
  unfold bridgeTo at h
  split at h
  · rename_i valid
    obtain rfl := Option.some.inj h
    rw [lane,Equiv.apply_symm_apply]
    simp only
    omega
  contradiction

private theorem bottom (i : ℕ) : bridgeTo (J := J) i 0 = none := by simp [bridgeTo]

private theorem whole_cell {i j : ℕ} {c : Option J} (h : bridgeTo i j = c) :
    cell X Y i j ⊆ (fun v ↦ bridgeTo (X v) (Y v)) ⁻¹' {c} := by
  intro v hv
  change bridgeTo (X v) (Y v) = c
  rw [hv.1,hv.2,h]

private theorem pass {A B S : Set V} {w : Bits V} {u : V}
    (flat : ∀ e, a e ∈ S → z e ∈ S → w (a e) = w (z e))
    (left : A ⊆ S) (right : B ⊆ S) (edge : Bridge a z A B) (tied : Tied a z B)
    (old : ∀ v ∈ A, w v = w u) : ∀ v ∈ B, w v = w u := by
  intro v hv
  have same := tied w (fun e h k ↦ flat e (right h) (right k)) v hv
  obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := edge
  · exact (same _ k).trans ((flat e (left h) (right k)).symm.trans (old _ h))
  exact (same _ h).trans ((flat e (right h) (left k)).trans (old _ k))

private theorem connected (mesh : Mesh a z (2 * Fintype.card J) n X Y) (pos : 0 < n)
    (c : Option J) : Tied a z ((fun v ↦ bridgeTo (X v) (Y v)) ⁻¹' {c}) := by
  intro w flat
  have column (u : V) (i : ℕ) (hi : i ≤ 2 * Fintype.card J) (r j : ℕ) (le : r ≤ j)
      (endrow : j ≤ n) (color : ∀ k, r ≤ k → k ≤ j → bridgeTo i k = c)
      (base : ∀ v ∈ cell X Y i r, w v = w u) : ∀ v ∈ cell X Y i j, w v = w u := by
    induction j, le using Nat.le_induction with
    | base => exact base
    | succ j lo ih =>
      exact pass flat (whole_cell (color j lo (Nat.le_succ _)))
        (whole_cell (color _ (by omega) le_rfl)) (mesh.along i hi j endrow)
        (mesh.tied i hi _ endrow)
        (ih (by omega) (fun k hk h ↦ color k hk (by omega)))
  cases c with
  | none =>
    obtain ⟨u,hu⟩ := mesh.full 0 (by omega) 0 (by omega)
    have ground (i : ℕ) (hi : i ≤ 2 * Fintype.card J) :
        ∀ v ∈ cell X Y i 0, w v = w u := by
      induction i with
      | zero =>
        have sub := whole_cell (X := X) (Y := Y) (bottom (J := J) 0)
        exact fun v hv ↦ mesh.tied 0 hi 0 (by omega) w
          (fun e h k ↦ flat e (sub h) (sub k)) v hv u hu
      | succ i ih =>
        exact pass flat (whole_cell (bottom i)) (whole_cell (bottom (i+1)))
          (mesh.across i hi 0 (by omega)) (mesh.tied _ hi 0 (by omega)) (ih (by omega))
    have same (v : V) (h : bridgeTo (J := J) (X v) (Y v) = none) : w v = w u := by
      obtain ⟨hi,hj⟩ := mesh.bound v
      refine column u _ hi 0 _ (by omega) hj ?_ (ground _ hi) v ⟨rfl,rfl⟩
      intro k _ hk
      unfold bridgeTo at h ⊢
      split at h
      · contradiction
      rw [dite_eq_right (by omega)]
    exact fun v hv t ht ↦ (same v hv).trans (same t ht).symm
  | some l =>
    have hi := (lane_lt l).le
    obtain ⟨u,hu⟩ := mesh.full _ hi 1 pos
    have sub := whole_cell (X := X) (Y := Y) (labels l 1 Nat.one_pos).1
    have base (v) (hv : v ∈ cell X Y (lane l) 1) : w v = w u :=
      mesh.tied _ hi 1 pos w (fun e h k ↦ flat e (sub h) (sub k)) v hv u hu
    have same (v : V) (h : bridgeTo (X v) (Y v) = some l) : w v = w u := by
      obtain ⟨eq,hj⟩ := location h
      exact column u _ hi 1 _ hj (mesh.bound v).2 (fun k hk _ ↦ (labels l k hk).1)
        base v ⟨eq,rfl⟩
    exact fun v hv t ht ↦ (same v hv).trans (same t ht).symm

end Comb

open Comb in
theorem teeth : Teeth := by
  intro V E J _ a z n X Y mesh pos
  refine ⟨⟨?_,connected mesh pos,?_⟩,labels⟩
  · rintro (_|l)
    · obtain ⟨v,hv⟩ := mesh.full 0 (by omega) 0 (by omega)
      exact ⟨v,whole_cell (bottom 0) hv⟩
    obtain ⟨v,hv⟩ := mesh.full _ (lane_lt l).le 1 pos
    exact ⟨v,whole_cell (labels l 1 Nat.one_pos).1 hv⟩
  intro l
  obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := mesh.along _ (lane_lt l).le 0 pos
  · exact ⟨e,.inr ⟨whole_cell (bottom _) h,whole_cell (labels l 1 Nat.one_pos).1 k⟩⟩
  exact ⟨e,.inl ⟨whole_cell (labels l 1 Nat.one_pos).1 h,whole_cell (bottom _) k⟩⟩

end GroupOptimization.GeneralDeltaIP.Tracks
