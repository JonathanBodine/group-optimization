import GeneralDeltaChallenges.CylinderShell
import GeneralDeltaIP.SquareTestFaces.Results

/-! # The cyclic and radial steps of a clamped square layer -/

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open PairRepair SquareTest LinkedTest

variable {m : ℕ}

private theorem step {i j : Fin (m+1)} (h : i.val + 1 = j.val) : after m i = j := by
  cases i using Fin.lastCases with
  | last => simp at h; omega
  | cast i => simp [after, Fin.ext_iff, ← h]

private theorem next_label (a : Fin 4) (t : Fin (m+1)) :
    after (4*m+3) (label a t.castSucc) = label (m := m) a t.succ := by
  simp only [label, Fin.lastCases_castSucc]
  cases t using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, Fin.lastCases_last]
    have turn : cornerStep a = after 3 a :=
      (by decide : ∀ i, cornerStep i = after 3 i) a
    rw [turn]
    cases a using Fin.lastCases with
    | last =>
      have last : slot (Fin.last 3) (Fin.last m) = Fin.last (4*m+3) := by
        apply Fin.ext
        rw [(rimLabels.2 _ _).2.2]
        simp
        omega
      rw [last]
      simp only [after, Fin.lastCases_last]
      symm
      apply Fin.ext
      rw [(rimLabels.2 _ _).2.2]
      simp
    | cast a =>
      apply step
      change (slot a.castSucc (Fin.last m)).val + 1 =
        (slot (after 3 a.castSucc) (0 : Fin (m+1))).val
      rw [(rimLabels.2 _ _).2.2, (rimLabels.2 _ _).2.2]
      simp [after, Nat.add_mul, Nat.add_assoc]
  | cast t =>
    rw [← Fin.castSucc_succ, Fin.lastCases_castSucc]
    apply step
    change (slot a t.castSucc).val + 1 = (slot a t.succ).val
    rw [(rimLabels.2 _ _).2.2, (rimLabels.2 _ _).2.2]
    simp [Nat.add_assoc]

theorem aroundStep : Around := by
  intro m d a t
  exact ⟨.inl (place d a t.castSucc), Set.mem_univ _,
    .inl ⟨rfl, Prod.ext rfl (next_label a t)⟩⟩

theorem inward : Inward := by
  intro m d a t
  exact ⟨.inr (d,label a t), Set.mem_univ _, .inl ⟨rfl,rfl⟩⟩

private theorem outer (a : Fin 4) (t : Layer m) :
    boundary (label a t) = face 0 a t := by
  cases t using Fin.lastCases with
  | last =>
    fin_cases a <;>
      simp [boundary, label, cornerStep, slot, Function.uncurry, start, face]
  | cast t =>
    fin_cases a <;>
      simp [boundary, label, slot, Function.uncurry, start, face, Fin.ext_iff, Fin.val_rev] <;>
      omega

private theorem clip_rev {d : Layer m} (hd : d ≤ d.rev) (t : Layer m) :
    clip d t.rev = (clip d t).rev := by
  unfold clip
  apply Fin.ext
  simp only [Fin.val_max, Fin.val_min, Fin.val_rev]
  rw [Fin.le_def, Fin.val_rev] at hd
  omega

theorem belongs : Belongs := by
  intro m d hd a t
  refine ⟨hd, ?_⟩
  change clamp d (boundary (label a t)) = face d a (clip d t)
  rw [outer]
  have lo : clip d 0 = d := by simp [clip]
  have hi : clip d (Fin.last (m+1)) = d.rev := by
    rw [clip, min_eq_left (Fin.le_last _), max_eq_right hd]
  fin_cases a <;> simp [clamp, face, lo, hi, clip_rev hd]

end GroupOptimization.GeneralDeltaIP.Cylinder
