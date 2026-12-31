import GeneralDeltaChallenges.MosaicExpand

/-! # Blocks of consecutive vertices along one grid axis -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic.Expand

open Grid Prune Relations Function Replication

variable {m d : ℕ}

def size (m d : ℕ) := m * (d + 101) + (d + 100)

def pt (i : Fin (m+1)) (a : Fin (d+101)) : Fin (size m d + 1) :=
  ⟨i.val * (d+101) + a.val, by
    have := Nat.mul_le_mul_right (d+101) (Nat.le_of_lt_succ i.isLt)
    unfold size
    omega⟩

theorem pt_inj {i j : Fin (m+1)} {a b : Fin (d+101)} (h : pt i a = pt j b) :
    i = j ∧ a = b := by
  have eq : i.val * (d+101) + a.val = j.val * (d+101) + b.val := congrArg Fin.val h
  have same : i = j := by
    rcases lt_trichotomy i.val j.val with lt | eq | lt
    · have := Nat.mul_le_mul_right (d+101) (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at this
      omega
    · exact Fin.ext eq
    have := Nat.mul_le_mul_right (d+101) (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    omega
  subst j
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel eq)⟩

def block : Fin (size m d + 1) → Fin (m+1) :=
  extend (fun x : Fin (m+1) × Fin (d+101) ↦ pt x.1 x.2) Prod.fst 0

@[simp] theorem block_pt (i : Fin (m+1)) (a : Fin (d+101)) : block (pt i a) = i := by
  have inj : Injective (fun x : Fin (m+1) × Fin (d+101) ↦ pt x.1 x.2) := by
    intro x y h
    exact Prod.ext (pt_inj h).1 (pt_inj h).2
  exact inj.extend_apply Prod.fst 0 (i,a)

/-- Last segment before the next block. -/
def seam (d : ℕ) (i : Fin m) : Fin (size m d) :=
  ⟨i.val * (d+101) + (d+100), by
    have := Nat.mul_le_mul_right (d+101) i.isLt
    change (i.val+1)*(d+101) ≤ _ at this
    rw [Nat.succ_mul] at this
    unfold size
    omega⟩

theorem left (i : Fin m) :
    (seam d i).castSucc = pt i.castSucc (Fin.last (d+100)) := rfl

theorem right (i : Fin m) : (seam d i).succ = pt i.succ 0 := by
  apply Fin.ext
  simp [pt,seam,Nat.succ_mul,Nat.add_assoc]

theorem seam_inj : Injective (seam (m := m) d) := by
  intro i j h
  have eq := congrArg Fin.castSucc h
  rw [left,left] at eq
  exact Fin.ext (congrArg (@Fin.val (m+1)) (pt_inj eq).1)

theorem seam_out (i : Fin m) :
    block (seam d i).castSucc ≠ block (seam d i).succ := by
  rw [left,right,block_pt,block_pt]
  intro h
  have : i.val = i.val+1 := congrArg (@Fin.val (m+1)) h
  omega

/-- Vanishing on every internal segment makes a potential constant
over each block, including both endpoints. -/
theorem flat (u : Bits (Fin (size m d+1)))
    (h : ∀ i : Fin (size m d), block i.castSucc = block i.succ → u i.castSucc = u i.succ)
    (i : Fin (m+1)) (a : Fin (d+101)) : u (pt i a) = u (pt i 0) := by
  induction a using Fin.induction with
  | zero => rfl
  | succ a ih =>
    let j : Fin (size m d) := ⟨i.val * (d+101) + a.val,by
      have := Nat.mul_le_mul_right (d+101) (Nat.le_of_lt_succ i.isLt)
      unfold size
      omega⟩
    have l : j.castSucc = pt i a.castSucc := rfl
    have r : j.succ = pt i a.succ := rfl
    have eq := h j (by rw [l,r,block_pt,block_pt])
    rw [l,r] at eq
    exact eq.symm.trans ih

end GroupOptimization.GeneralDeltaIP.Mosaic.Expand
