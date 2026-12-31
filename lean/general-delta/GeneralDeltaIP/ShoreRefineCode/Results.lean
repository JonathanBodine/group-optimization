import GeneralDeltaChallenges.ShoreRefine
import GeneralDeltaIP.ShorePosition.Results
import GeneralDeltaIP.DisplayRational.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open DisplayTree GroupSFM GroupSFM.Machine
open scoped Classical

private def emit {n : ℕ} (L : Rational n) (S : Family n)
    (a : Fin n) (j : Domain S a) : Finset (Fin n) :=
  let Q := segment L (S a) true
  if ∀ b, same Q j b → j ≤ b then (groupOf Q j).image (label S a) else ∅

private theorem emitCode (related : Related) {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {S : ∀ i, Family (n i)} {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {a : ∀ i, Fin (n i)} {j : ∀ i, Domain (S i) (a i)}
    (data : SP E (fun i ↦ OddPivot.input (H i))) (mask : SP E (fun i ↦ .mask (S i (a i))))
    (key : SP E (fun i ↦ .idx (j i).val))
    (cap : ∀ i, Cap.rho (segment (Cap.rowSpace (H i)) (S i (a i)) true) = 1) :
    SP E (fun i ↦ .mask (emit (Cap.rowSpace (H i)) (S i) (a i) (j i))) := by
  obtain ⟨d,B,mat,eq⟩ :=
    rationalSegment true (H := H) (X := fun i ↦ S i (a i)) data mask
  let Q i := segment (Cap.rowSpace (H i)) (S i (a i)) true
  have group : SP E (fun i ↦ .mask (groupOf (Q i) (j i))) := by
    refine mask.card.mask fun F l k ↦ ?_
    have h := related (E := F) (M := fun i ↦ B i.1) (a := fun i ↦ j i.1) (b := fun i ↦ i.2)
      (mat.pull l) (key.pull l) k (fun i ↦ by rw [eq]; exact cap _)
    exact h.iff fun i ↦ by simp [groupOf,eq,Q]
  have first : SP E (fun i ↦ .bit (decide (∀ b, same (Q i) (j i) b → j i ≤ b))) := by
    refine mask.card.all (R := fun i b ↦ same (Q i) (j i) b → j i ≤ b) fun _ l k ↦ ?_
    exact (((group.pull l).mem k).imp ((key.pull l).le k)).iff fun _ ↦ by
      simp [groupOf]
  have ids := mask.orderedIndices (r := fun i ↦ (S i (a i)).card) fun _ ↦ rfl
  refine mask.len.mask fun F l x ↦ ?_
  have hit : SP F (fun i ↦ .bit (decide (∃ b ∈ groupOf (Q i.1) (j i.1),
      label (S i.1) (a i.1) b = i.2))) := by
    refine (mask.card.pull l).any (R := fun (i : Steps n) (b : Domain (S i.1) (a i.1)) ↦ b ∈ groupOf (Q i.1) (j i.1) ∧
      label (S i.1) (a i.1) b = i.2) fun _ t b ↦ ?_
    have z := (ids.pull (t.trans l)).get (i := fun i ↦ i.2) b
    exact ((group.pull (t.trans l)).mem b).conj (z.eqFin (x.pull t))
  refine ((first.pull l).conj hit).iff fun i ↦ ?_
  unfold emit
  dsimp only [Q]
  split
  · next h => rw [and_iff_right h, Finset.mem_image]
  next h => simp [h]

private def refined {n : ℕ} (L : Rational n) {S : Family n} (part : Partition S) :
    Family n := fun x ↦ Sum.elim (fun z ↦ emit L S z.1 z.2) Empty.elim (cells part x)

theorem refineCodeOf (related : Related) : RefineCode := by
  intro Ω E n r S H data masks ok
  refine ⟨fun i ↦ refined (Cap.rowSpace (H i)) (ok i).1, ?_, ?_⟩
  · refine masks.len.vec fun F l x ↦ ?_
    obtain ⟨a,j,eq,part,key⟩ := position (S := fun i : Steps n ↦ S i.1)
      (e := fun i ↦ cells (ok i.1).1) (x := fun i ↦ i.2) (masks.pull l) x (fun _ ↦ rfl)
    have code := emitCode related (E := F) (H := fun i ↦ H i.1) (S := fun i ↦ S i.1)
      (a := a) (j := j) (data.pull l) ((masks.pull l).get part) key
      (fun i ↦ ((ok i.1).2 (a i)).2.1)
    exact code.congr fun i ↦ by simp [refined,eq]
  intro i b k
  have h : cells (ok i).1 (label (S i) b k) = .inl ⟨b,k⟩ :=
    (cells (ok i).1).apply_symm_apply (.inl ⟨b,k⟩)
  simp [refined,h,emit]

end GroupOptimization.GeneralDeltaIP.Shore
