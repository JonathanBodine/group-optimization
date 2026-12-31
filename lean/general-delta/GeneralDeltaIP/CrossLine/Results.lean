import GeneralDeltaChallenges.CrossLine
import GeneralDeltaIP.CrossLinks.Results
import GeneralDeltaIP.CrossWalk.Results

/-! # Propagation along a line of spatial links -/

namespace GroupOptimization.GeneralDeltaIP.Cross

private theorem propagate {r : ℤ → ℤ → Prop}
    (refl : ∀ i, r i i) (symm : ∀ i j, r i j → r j i)
    (trans : ∀ i j k, r i j → r j k → r i k)
    (next : ∀ i, r i (i + 1)) (a b : ℤ) : r a b := by
  have forward (x y : ℤ) (h : x ≤ y) : r x y := by
    have run (n : ℕ) : r x (x + n) := by
      induction n with
      | zero => simpa using refl x
      | succ n ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact trans _ _ _ ih (next _)
    have eq : y = x + (y-x).toNat := by omega
    exact eq.symm ▸ run (y-x).toNat
  rcases le_total a b with h | h
  · exact forward a b h
  · exact symm _ _ (forward b a h)

theorem lineWalk : LineWalk := by
  intro R C S T P ord u v line a b
  have diag (i : ℤ) := (links P ord (u i) (v i)).1 ((line i i).2 (.inl rfl))
  have adj (i : ℤ) := (links P ord (u (i+1)) (v i)).1 ((line (i+1) i).2 (.inr rfl))
  have rows : tied P (.inl (u a)) (.inl (u b)) := by
    apply propagate (r := fun i j ↦ tied P (.inl (u i)) (.inl (u j))) _ _ _ _ a b
    · exact fun _ ↦ ⟨.refl, .refl⟩
    · exact fun _ _ h ↦ ⟨h.2, h.1⟩
    · exact fun _ _ _ h k ↦ ⟨h.1.trans k.1, k.2.trans h.2⟩
    · exact fun i ↦ ⟨(diag i).1.trans (adj i).2, (adj i).1.trans (diag i).2⟩
  exact ⟨rows, rows.1.trans (diag b).1, (diag b).2.trans rows.2⟩

theorem induced : Induced := by
  intro R C S T P ord u v line a b
  have bit : ∀ x y : ZMod 2, x + y = 1 ↔ x ≠ y := by decide
  change P.upper (u a) (v b) + P.lower (u a) (v b) = 1 ↔ _
  rw [bit, ← line]
  constructor
  · intro hit
    by_contra none
    have path := (lineWalk P ord u v line a b).2
    obtain ⟨irrefl, _, _, follow, _⟩ := beforeLaws P ord
    rcases (links P ord (u a) (v b)).2 none hit with h | h
    · exact irrefl _ (follow _ _ _ h.2 path.2)
    · exact irrefl _ (follow _ _ _ h.2 path.1)
  · exact fun h ↦ ((read P ord _ _).2 h).1

theorem firstAlong : FirstAlong := by
  intro R C S T P ord u v line
  obtain ⟨row, col⟩ := orientation P ord
  have diag (i : ℤ) := (line i i).2 (.inl rfl)
  have adj (i : ℤ) := (line (i+1) i).2 (.inr rfl)
  let f := fun i ↦ firstBit P (u i) (v i)
  have step (i : ℤ) : f i = f (i+1) :=
    (col _ _ _ (diag i) (adj i)).trans (row _ _ _ (adj i) (diag (i+1)))
  refine ⟨f 0, ?_⟩
  intro a c h
  apply (row _ _ _ ((line a c).2 h) (diag a)).trans
  exact propagate (r := fun i j ↦ f i = f j) (fun _ ↦ rfl)
    (fun _ _ h ↦ h.symm) (fun _ _ _ h k ↦ h.trans k) step a 0

end GroupOptimization.GeneralDeltaIP.Cross
