import GeneralDeltaIP.ReadingBoundsCode.Rows

/-! # Minimum over matching readings

Prepend the default bound to the table and use it for all nonmatching
readings. This also handles a matrix with no rows.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.BoundsCode

open Matrix Finset GroupSFM.Machine
open Stable (Numbering)
open Stable.Clause (Literal)
open Stable.WalkLP (states statesCount atKey)
open scoped Classical

variable {Ω : Type} {E : Env Ω}

private theorem leastCode {X : Ω → Type} (L : ∀ i, Numbering (X i))
    (v : ∀ i, X i → ℤ) (m : Ω → ℤ)
    (low : ∀ i x, m i ≤ v i x) (hit : ∀ i, ∃ x, v i x = m i)
    (table : SP E (fun i ↦ (L i).table fun x ↦ .rat (v i x))) :
    SP E (fun i ↦ .rat (m i)) := by
  let a := fun i j ↦ v i ((L i).e j)
  let best := fun i j ↦ ∀ k, a i j ≤ a i k
  have attains (i) : ∃ j, a i j = m i := by
    obtain ⟨x,hx⟩ := hit i
    exact ⟨(L i).e.symm x,by simpa [a] using hx⟩
  have ex (i) : ∃ j, best i j := by
    obtain ⟨j,hj⟩ := attains i
    exact ⟨j, fun k ↦ hj.le.trans (low _ _)⟩
  have index := table.len.selectIndex (R := best) ex ?_
  · refine (table.get index).congr fun i ↦ ?_
    obtain ⟨j,hj⟩ := attains i
    have eq : a i (pick (ex i)) = m i := le_antisymm ((pick_spec (ex i) j).trans hj.le) (low _ _)
    exact congrArg (fun z : ℤ ↦ Value.rat z) eq
  intro _ l j
  refine (table.len.pull l).all (R := fun i k ↦ a i.1 i.2 ≤ a i.1 k) fun _ r k ↦ ?_
  have arr := table.pull (r.trans l)
  have one := arr.get (i := fun i ↦ i.1.2) (j.pull r)
  have two := arr.get (i := fun i ↦ i.2) k
  exact (one.leQ two).iff fun _ ↦ Int.cast_le

section

variable {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (I : Box N)
    (z : Fin N → ℤ) (k : ℤ) (v : Fin m → ℤ)

private def candidate : Unit ⊕ Literal (Fin N) → ℤ
  | .inl _ => k
  | .inr e => if row A e = v then rhs I z e else k

private theorem low (a : Unit ⊕ Literal (Fin N)) :
    minimum A I z k v ≤ candidate A I z k v a := by
  have d : minimum A I z k v ≤ k := min'_le _ _ (mem_insert_self ..)
  cases a with
  | inl => exact d
  | inr e =>
    rw [candidate]
    split
    · next eq => exact min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _
        (mem_filter.mpr ⟨mem_univ e,eq⟩)))
    exact d

private theorem hit : ∃ a, candidate A I z k v a = minimum A I z k v := by
  have mem : minimum A I z k v ∈ insert k
      ((univ.filter (fun e ↦ row A e = v)).image (rhs I z)) := min'_mem _ _
  rcases mem_insert.mp mem with eq | h
  · exact ⟨.inl (),eq.symm⟩
  obtain ⟨e,he,eq⟩ := mem_image.mp h
  exact ⟨.inr e,by rw [candidate,ite_eq_left (mem_filter.mp he).2,eq]⟩

end

theorem minimumCode {N m : Ω → ℕ} {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    {I : ∀ i, Box (N i)} {z : ∀ i, Fin (N i) → ℤ} {k : Ω → ℤ}
    {v : ∀ i, Fin (m i) → ℤ} (size : SP E (fun i ↦ .idx (m i)))
    (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (pins : SP E (fun i ↦ (I i).input)) (offset : SP E (fun i ↦ .integerVector (z i)))
    (cap : SP E (fun i ↦ .rat (k i))) (target : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .rat (minimum (A i) (I i) (z i) (k i) (v i))) := by
  let U : Stable.Numbering Unit := ⟨1,finOneEquiv⟩
  let L := fun i ↦ states (N i)
  let f := fun i ↦ candidate (A i) (I i) (z i) (k i) (v i)
  refine leastCode (fun i ↦ U.sum (L i)) f _ (fun i ↦ low _ _ _ _ _) (fun i ↦ hit _ _ _ _ _) ?_
  refine Stable.NumberLP.sumTable (fun _ ↦ U) L (fun i a ↦ .rat (f i a)) ?_ ?_
  · exact (Run.one E).vec fun _ l _ ↦ cap.pull l
  refine (statesCount matrix.len).vec fun D l j ↦ ?_
  have p := atKey (E := D) (fun i ↦ L i.1) j
  have same := matchesCode (size.pull l) (matrix.pull l) p (target.pull l)
  have value := rhsCode (pins.pull l) (offset.pull l) p
  refine (same.ite value (cap.pull l)).congr fun i ↦ ?_
  simp only [f,candidate]
  split <;> rfl

end GroupOptimization.GeneralDeltaIP.Gain.Reading.BoundsCode
