import GeneralDeltaChallenges.Bits
import TrimodularIP.Program
import GroupOptimization.Minimization.Selection

/-! # Addressing the consecutive blocks of the binary query

Both encoding and decoding use the explicit order of `Bits.enumerate`.
An offset is a sum of unary indices. The inverse lookup selects the
unique original coordinate whose half-open block contains the flat index.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupSFM GroupSFM.Machine Lattice.Bits

/-- Widths as small indices, as supplied by the proximity-window program. -/
abbrev widths {m : ℕ} (w : Fin m → ℕ) : Value := .vec m fun j ↦ .idx (w j)

section

variable {m : ℕ} (w : Fin m → ℕ)

def offset (j : Fin m) : ℕ := ∑ k : Fin j.val, max 1 (w (Fin.castLE j.isLt.le k))

theorem address (j : Fin m) (k : Fin (max 1 (w j))) :
    ((enumerate w).symm ⟨j, k⟩).val = offset w j + k.val := by
  change (finSigmaFinEquiv (n := fun i ↦ max 1 (w i)) ⟨j, k⟩).val = _
  rw [finSigmaFinEquiv_apply]
  rfl

theorem label_iff (t : Fin (total w)) (j : Fin m) :
    offset w j ≤ t.val ∧ t.val < offset w j + max 1 (w j) ↔ j = label w t := by
  constructor
  · rintro ⟨hl, hu⟩
    let k : Fin (max 1 (w j)) := ⟨t.val - offset w j, by omega⟩
    have e : (enumerate w).symm ⟨j, k⟩ = t := Fin.ext ((address w j k).trans
      (Nat.add_sub_of_le hl))
    rw [← e]
    simp [label]
  · rintro rfl
    have e := address w (enumerate w t).1 (enumerate w t).2
    rw [Sigma.eta, Equiv.symm_apply_apply] at e
    have h := (enumerate w t).2.isLt
    change offset w (enumerate w t).1 ≤ t.val ∧
      t.val < offset w (enumerate w t).1 + max 1 (w (enumerate w t).1)
    omega

end

variable {Ω : Type*} {E : Env Ω} {m : Ω → ℕ} {w : ∀ i, Fin (m i) → ℕ}

theorem blockCode {j : ∀ i, Fin (m i)}
    (hw : SP E (fun i ↦ widths (w i))) (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (max 1 (w i (j i)))) := by
  have b := hw.get (i := j) hj
  exact (((Run.one E).le b).iteIdx b (.one E)).congr fun _ ↦ by rw [max_def]

theorem totalCode (hw : SP E (fun i ↦ widths (w i))) :
    SP E (fun i ↦ .idx (total (w i))) :=
  hw.len.sumIdx fun _ l hj ↦ blockCode (hw.pull l) hj

theorem offsetCode {j : ∀ i, Fin (m i)}
    (hw : SP E (fun i ↦ widths (w i))) (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (offset (w i) (j i))) :=
  hj.sumIdx fun _ l hk ↦ blockCode (hw.pull l)
    (j := fun k : Steps (fun i ↦ (j i).val) ↦ Fin.castLE (j k.1).isLt.le k.2) hk

theorem addressCode {j : ∀ i, Fin (m i)} {k : ∀ i, Fin (max 1 (w i (j i)))}
    (hw : SP E (fun i ↦ widths (w i))) (hj : SP E (fun i ↦ .idx (j i).val))
    (hk : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .idx ((enumerate (w i)).symm ⟨j i, k i⟩).val) :=
  ((offsetCode hw hj).add hk).congr fun _ ↦ by rw [address]

theorem labelCode {t : ∀ i, Fin (total (w i))}
    (hw : SP E (fun i ↦ widths (w i))) (ht : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ .idx (label (w i) (t i)).val) := by
  have ex (i) : ∃ j, j = label (w i) (t i) := ⟨_, rfl⟩
  have sel := hw.len.selectIndex (R := fun i j ↦ j = label (w i) (t i)) ex fun _ l hj ↦ by
    have b := offsetCode (hw.pull l) hj
    exact ((b.le (ht.pull l)).conj ((ht.pull l).lt (b.add (blockCode (hw.pull l) hj)))).iff
      fun i ↦ label_iff _ (t i.1) i.2
  exact sel.congr fun i ↦ by rw [pick_spec (ex i)]

end GroupOptimization.GeneralDeltaIP.Pricing
