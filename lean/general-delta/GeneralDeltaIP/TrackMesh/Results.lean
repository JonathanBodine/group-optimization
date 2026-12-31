import GeneralDeltaChallenges.TrackMesh

/-! # Transposition and interval coarsening of rectangular meshes -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open BoxGrid Relations

theorem reverse : Reverse := by
  intro V E a z m n X Y mesh
  have swap (i j : ℕ) : cell Y X i j = cell X Y j i := by
    ext v
    exact and_comm
  refine ⟨fun v ↦ (mesh.bound v).symm,?_,?_,?_,?_⟩
  · intro i hi j hj
    rw [swap]
    exact mesh.full j hj i hi
  · intro i hi j hj
    rw [swap]
    exact mesh.tied j hj i hi
  · intro i hi j hj
    rw [swap,swap]
    exact mesh.along j hj i hi
  · intro i hi j hj
    rw [swap,swap]
    exact mesh.across j hj i hi

variable {E V : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p i j x y : ℕ} {f : ℕ → ℕ → ℕ}

private theorem part (eq : f x j = i) :
    cell X Y x j ⊆ cell (fun v ↦ f (X v) (Y v)) Y i j := by
  rintro v ⟨hx,hj⟩
  exact ⟨by simpa only [hx,hj] using eq,hj⟩

private theorem enlarge {A B S T : Set V} (edge : Bridge a z A B) (left : A ⊆ S)
    (right : B ⊆ T) : Bridge a z S T := by
  obtain ⟨e,⟨h,k⟩ | ⟨h,k⟩⟩ := edge
  · exact ⟨e,.inl ⟨left h,right k⟩⟩
  · exact ⟨e,.inr ⟨right h,left k⟩⟩

/-- A transition between successive bands occurs on a single horizontal edge. -/
private theorem transition (b : Bands m n p f) (hi : i < p) (hj : j ≤ n) :
    ∃ x < m, f x j = i ∧ f (x+1) j = i+1 := by
  obtain ⟨x,hx,left⟩ := b.full i hi.le j hj
  obtain ⟨y,hy,right⟩ := b.full (i+1) hi j hj
  have le : x ≤ y := by
    by_contra! lt
    have := b.mono y hy x hx j hj lt.le
    omega
  induction y, le using Nat.le_induction with
  | base => omega
  | succ y le ih =>
    have lo := b.mono x hx y (by omega) j hj le
    have up := b.mono y (by omega) (y+1) hy j hj (Nat.le_succ _)
    by_cases eq : f y j = i
    · exact ⟨y,hy,eq,right⟩
    exact ih (by omega) (by omega)

/-- A potential constant along internal edges propagates from the first old
cell through every old cell belonging to the same band. -/
private theorem along_band (mesh : Mesh a z m n X Y) (b : Bands m n p f) (hj : j ≤ n)
    (w : Bits V) (constant : ∀ e, a e ∈ cell (fun v ↦ f (X v) (Y v)) Y i j →
      z e ∈ cell (fun v ↦ f (X v) (Y v)) Y i j → w (a e) = w (z e))
    (hx : x ≤ m) (first : f x j = i) (u : V) (hu : u ∈ cell X Y x j)
    (le : x ≤ y) (hy : y ≤ m) (last : f y j = i) :
    ∀ v ∈ cell X Y y j, w u = w v := by
  have tied (r : ℕ) (hr : r ≤ m) (eq : f r j = i) :=
    mesh.tied r hr j hj w (fun e ha hz ↦ constant e (part eq ha) (part eq hz))
  induction y, le using Nat.le_induction with
  | base => exact tied x hx first u hu
  | succ y le ih =>
    have eq : f y j = i := by
      have lo := b.mono x hx y (by omega) j hj le
      have up := b.mono y (by omega) (y+1) hy j hj (Nat.le_succ _)
      omega
    intro v hv
    obtain ⟨e,⟨ha,hz⟩ | ⟨ha,hz⟩⟩ := mesh.across y hy j hj
    · exact (ih (by omega) eq _ ha).trans ((constant e (part eq ha) (part last hz)).trans
        (tied _ hy last _ hz v hv))
    · exact (ih (by omega) eq _ hz).trans ((constant e (part last ha) (part eq hz)).symm.trans
        (tied _ hy last _ ha v hv))

theorem coarsen : Coarsen := by
  intro V E a z m n p X Y f mesh b
  refine ⟨fun v ↦ ⟨b.bound _ (mesh.bound v).1 _ (mesh.bound v).2,(mesh.bound v).2⟩,
    ?_,?_,?_,?_⟩
  · intro i hi j hj
    obtain ⟨x,hx,eq⟩ := b.full i hi j hj
    exact (mesh.full x hx j hj).mono (part eq)
  · intro i _ j hj w constant u hu v hv
    have hu' : f (X u) j = i := hu.2 ▸ hu.1
    have hv' : f (X v) j = i := hv.2 ▸ hv.1
    rcases le_total (X u) (X v) with le | le
    · exact along_band mesh b hj w constant (mesh.bound u).1 hu' u ⟨rfl,hu.2⟩ le
        (mesh.bound v).1 hv' v ⟨rfl,hv.2⟩
    · exact (along_band mesh b hj w constant (mesh.bound v).1 hv' v ⟨rfl,hv.2⟩ le
        (mesh.bound u).1 hu' u ⟨rfl,hu.2⟩).symm
  · intro i hi j hj
    obtain ⟨x,hx,left,right⟩ := transition b hi hj
    exact enlarge (mesh.across x hx j hj) (part left) (part right)
  · intro i hi j hj
    obtain ⟨x,hx,left,right⟩ := b.join i hi j hj
    exact enlarge (mesh.along x hx j hj) (part left) (part right)

end GroupOptimization.GeneralDeltaIP.Tracks
