import GeneralDeltaChallenges.TrackGuard
import GeneralDeltaIP.TrackTeeth.Results

/-! # Grounding the top row of a comb -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open BoxGrid Switch Relations

variable {V E J : Type} [Fintype J] {a z : E → V} {X Y : V → ℕ} {n : ℕ}

private theorem part {i j : ℕ} {c : Option J} (eq : safeLabel n i j = c) :
    cell X Y i j ⊆ (fun v ↦ safeLabel n (X v) (Y v)) ⁻¹' {c} := by
  rintro v ⟨hx,hy⟩
  change safeLabel n (X v) (Y v) = c
  rwa [hx,hy]

private theorem location {i j : ℕ} {l : J} (eq : safeLabel n i j = some l) :
    i = lane l ∧ 0 < j ∧ j < n := by
  unfold safeLabel at eq
  split at eq
  · unfold bridgeTo at eq
    split at eq
    · obtain rfl := Option.some.inj eq
      rw [lane,Equiv.apply_symm_apply]
      simp only
      omega
    contradiction
  contradiction

/-- All cells on the last row belong to the ground. The leftmost one was
already grounded in the original comb. -/
private theorem ground (mesh : Mesh a z (2 * Fintype.card J) n X Y)
    (old : Tied a z ((fun v ↦ bridgeTo (J := J) (X v) (Y v)) ⁻¹' {none})) :
    Tied a z ((fun v ↦ safeLabel (J := J) n (X v) (Y v)) ⁻¹' {none}) := by
  intro w flat
  have sub : (fun v ↦ bridgeTo (J := J) (X v) (Y v)) ⁻¹' {none} ⊆
      (fun v ↦ safeLabel (J := J) n (X v) (Y v)) ⁻¹' {none} := by
    intro v hv
    change bridgeTo (J := J) (X v) (Y v) = none at hv
    change safeLabel (J := J) n (X v) (Y v) = none
    simp [safeLabel,hv]
  have left (v : V) (hv : v ∈ cell X Y 0 n) : bridgeTo (J := J) (X v) (Y v) = none := by
    simp [hv.1,bridgeTo]
  obtain ⟨u,hu⟩ := mesh.full 0 (Nat.zero_le _) n le_rfl
  have orig := old w (fun e h k ↦ flat e (sub h) (sub k)) u (left u hu)
  have top (i : ℕ) : cell X Y i n ⊆
      (fun v ↦ safeLabel (J := J) n (X v) (Y v)) ⁻¹' {none} :=
    part (by simp [safeLabel])
  have across (i : ℕ) (hi : i ≤ 2 * Fintype.card J) :
      ∀ v ∈ cell X Y i n, w u = w v := by
    induction i with
    | zero => exact fun v hv ↦ orig v (left v hv)
    | succ i ih =>
      have tied := mesh.tied _ hi n le_rfl w (fun e h k ↦ flat e (top _ h) (top _ k))
      intro v hv
      obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := mesh.across i hi n le_rfl
      · exact (ih (by omega) _ h).trans ((flat e (top _ h) (top _ k)).trans (tied _ k v hv))
      exact (ih (by omega) _ k).trans ((flat e (top _ h) (top _ k)).symm.trans (tied _ h v hv))
  have same (v : V) (hv : safeLabel (J := J) n (X v) (Y v) = none) : w u = w v := by
    obtain ⟨hi,hj⟩ := mesh.bound v
    rcases hj.eq_or_lt with eq|lt
    · exact across _ hi v ⟨rfl,eq⟩
    rw [safeLabel,ite_eq_left lt] at hv
    exact orig v hv
  exact fun v hv t ht ↦ (same v hv).symm.trans (same t ht)

theorem safeTeeth : SafeTeeth := by
  intro V E J _ a z n X Y mesh size
  obtain ⟨star,labels⟩ := teeth a z n X Y mesh (by omega)
  have small (l : J) : lane l ≤ 2 * Fintype.card J := by
    have := ((Fintype.equivFin J) l).isLt
    unfold lane
    omega
  have tooth (l : J) (j : ℕ) (pos : 0 < j) (lt : j < n) :
      safeLabel n (lane l) j = some l ∧ safeLabel (J := J) n (lane l + 1) j = none := by
    simpa only [safeLabel,ite_eq_left lt] using labels l j pos
  have bottom (i : ℕ) : safeLabel (J := J) n i 0 = none := by simp [safeLabel,bridgeTo]
  refine ⟨⟨?_,?_,?_⟩,tooth⟩
  · rintro (_|l)
    · obtain ⟨v,hv⟩ := mesh.full 0 (by omega) 0 (by omega)
      exact ⟨v,part (bottom 0) hv⟩
    obtain ⟨v,hv⟩ := mesh.full _ (small l) 1 (by omega)
    exact ⟨v,part (tooth l 1 Nat.one_pos size).1 hv⟩
  · rintro (_|l)
    · exact ground mesh (star.2.1 none)
    intro w flat
    obtain ⟨u,hu⟩ := mesh.full _ (small l) 1 (by omega)
    have sub (j : ℕ) (pos : 1 ≤ j) (lt : j < n) :=
      part (X := X) (Y := Y) (tooth l j pos lt).1
    have local_tie (j : ℕ) (pos : 1 ≤ j) (lt : j < n) :=
      mesh.tied _ (small l) _ lt.le w (fun e h k ↦ flat e (sub j pos lt h) (sub j pos lt k))
    have column (j : ℕ) (pos : 1 ≤ j) (lt : j < n) :
        ∀ v ∈ cell X Y (lane l) j, w u = w v := by
      induction j, pos using Nat.le_induction with
      | base => exact local_tie 1 le_rfl lt u hu
      | succ j pos ih =>
        have prev := sub j pos (by omega)
        have next := sub (j+1) (by omega) lt
        have tied := local_tie (j+1) (by omega) lt
        have earlier := ih (by omega)
        intro v hv
        obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := mesh.along _ (small l) j (by omega)
        · exact (earlier _ h).trans ((flat e (prev h) (next k)).trans (tied _ k v hv))
        exact (earlier _ k).trans ((flat e (next h) (prev k)).symm.trans (tied _ h v hv))
    have same (v : V) (hv : safeLabel n (X v) (Y v) = some l) : w u = w v := by
      obtain ⟨eq,pos,lt⟩ := location hv
      exact column _ pos lt v ⟨eq,rfl⟩
    exact fun v hv t ht ↦ (same v hv).symm.trans (same t ht)
  intro l
  obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := mesh.along _ (small l) 0 (by omega)
  · exact ⟨e,.inr ⟨part (bottom _) h,part (tooth l 1 Nat.one_pos size).1 k⟩⟩
  exact ⟨e,.inl ⟨part (tooth l 1 Nat.one_pos size).1 h,part (bottom _) k⟩⟩

end GroupOptimization.GeneralDeltaIP.Tracks
