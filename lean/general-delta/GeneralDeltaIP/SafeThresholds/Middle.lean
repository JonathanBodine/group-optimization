import GeneralDeltaIP.SafeThresholds.Companions

/-! # Companions on both sides of a threshold

Increasing threshold indices give decreasing cuts. If a comparable
cut contains the middle cut, higher thresholds provide companions.
For a subset of the middle cut, lower thresholds work instead.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.SafeThresholds

open Finset

variable {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I]
    {q : ℕ} {D : CutSystem I V G}

def Separated {R : Type} [LinearOrder R] (D : CutSystem I V G) (X : R → Finset V) : Prop :=
  ∀ j k, j < k → ∀ Z W, X j ⊆ Z → W ⊆ X k → D.Apart Z W

omit [Fintype G] [Fintype I] in
theorem Separated.apart {R : Type} [LinearOrder R] {X : R → Finset V} (sep : Separated D X) :
    Pairwise (fun j k ↦ D.Apart (X j) (X k)) := by
  intro j k ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact sep j k lt _ _ (Subset.refl _) (Subset.refl _)
  exact fun i hj hk ↦ sep k j gt _ _ (Subset.refl _) (Subset.refl _) i hk hj

def mid (q : ℕ) : Fin (2*q+1) := ⟨q, by omega⟩

theorem middle (card : Fintype.card G ≤ q) (test : D.Test q)
    (X : Fin (2*q+1) → Finset V) (a : Fin (2*q+1) → I → Tag G) (l : G)
    (mem : ∀ j, X j ∈ D.L) (legal : ∀ j, D.Admits (X j) (a j))
    (quiet : ∀ j, ¬ D.Effective (X j)) (sep : Separated D X)
    (label : ∀ j, ∑ i, (a j i).1 = l) : D.Anchor (X (mid q)) := by
  refine ⟨mem _, quiet _, _, legal (mid q), ?_⟩
  intro Z hz side b ok eq
  have companions : ∃ f : Fin (Fintype.card G) → Fin (2*q+1),
      Function.Injective f ∧ ∀ j, D.Apart Z (X (f j)) := by
    rcases side with sub | sub
    · let f (j : Fin (Fintype.card G)) : Fin (2*q+1) := ⟨q+1+j.val, by omega⟩
      refine ⟨f, ?_, fun j ↦ sep _ _ ?_ _ _ sub (Subset.refl _)⟩
      · intro j k e
        exact Fin.ext (Nat.add_left_cancel (show q+1+j.val = q+1+k.val from congrArg Fin.val e))
      change q < q+1+j.val
      omega
    let f (j : Fin (Fintype.card G)) : Fin (2*q+1) := ⟨j.val, by omega⟩
    refine ⟨f, fun _ _ e ↦ Fin.ext (congrArg (@Fin.val (2*q+1)) e), ?_⟩
    intro j i hZ hj
    exact sep (f j) (mid q) (show j.val < q by omega) _ _ (Subset.refl _) sub i hj hZ
  obtain ⟨f, inj, away⟩ := companions
  exact force card test hz ok (X ∘ f) (a ∘ f) (fun _ ↦ mem _) (fun _ ↦ legal _)
    (fun _ ↦ quiet _) (fun _ _ ne ↦ sep.apart (inj.ne ne)) away
    (fun j ↦ (label (f j)).trans (eq.trans (label _)).symm)

end GroupOptimization.GeneralDeltaIP.Packing.SafeThresholds
