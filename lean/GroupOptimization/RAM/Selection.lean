import GroupOptimization.Minimization.PivotProgram

/-!
# Ordered indices of a mask

Converting a mask to its increasing list of indices lets us select
rows and columns with dynamic dimensions, including empty submatrices.
-/

namespace GroupOptimization.GroupSFM.Machine

variable {n : ℕ} (S : Finset (Fin n))

private def selected (k : ℕ) :=
  ((List.finRange n).take k).filter fun i ↦ decide (i ∈ S)

private theorem selected_step (i : Fin n) :
    selected S (i.val + 1) =
      if i ∈ S then selected S i.val ++ [i] else selected S i.val := by
  have hi : i.val < (List.finRange n).length := by simp
  have he : (List.finRange n)[i.val] = i := by simp
  simp only [selected, List.take_succ_eq_append_getElem hi, List.filter_append, he]
  by_cases h : i ∈ S <;> simp [h]

private theorem selected_sort : selected S n = S.sort := by
  rw [selected, List.take_of_length_le (by simp)]
  apply List.SortedLT.eq_of_mem_iff _ S.sortedLT_sort (by simp)
  exact ((List.sortedLT_finRange n).pairwise.filter _).sortedLT

namespace Run

variable {Ω : Type*} {E : Env Ω} {p r : Ω → ℕ}
  {X : ∀ u, Finset (Fin (p u))}

theorem selectedList (hX : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .list (fun i ↦ .idx i.val)
      ((List.finRange (p u)).filter fun i ↦ decide (i ∈ X u))) := by
  let s := fun u k ↦ Value.list (fun i ↦ .idx i.val) (selected (X u) k)
  have hs : Storage E p s (fun _ _ _ ↦ True) := by
    have ht := hX.len.idx_time
    constructor
    · refine (((ht.mul (ht.add (.const 1))).add ht).add (.const 1) |>.pull Sigma.fst).mono
        fun i ↦ ?_
      have hb : (selected (X i.1) i.2.val).length ≤ p i.1 :=
        (List.length_filter_le ..).trans ((List.length_take_le ..).trans i.2.isLt.le)
      apply (Value.list_words (w := p i.1 + 1) ?_).trans
      · gcongr
      · intro j _
        simp only [Value.words]
        omega
    · exact (Small.const 0).mono fun i ↦ Value.list_width fun _ _ ↦ le_rfl
  have hp : SP E (fun u ↦ s u (p u)) := by
    refine hX.len.fold ?_ hs ?_
    · refine (nil E (fun u (i : Fin (p u)) ↦ .idx i.val)).congr fun u ↦ ?_
      simp [s, selected]
    · intro D l hi hx
      have hi' := hi.singleton (e := fun (i : Steps p) (j : Fin (p i.1)) ↦ .idx j.val) (a := Sigma.snd)
      exact (((hX.pull l).mem hi).ite (hx.append hi') hx).congr fun i ↦ by
        unfold s
        rw [selected_step]
        split <;> rfl
  exact hp.congr fun u ↦ by simp [s, selected, List.take_of_length_le]

theorem orderedIndices (hX : SP E (fun u ↦ .mask (X u))) (hr : ∀ u, (X u).card = r u) :
    SP E (fun u ↦ .indices (fun i ↦ ((X u).orderEmbOfFin (hr u) i).val)) := by
  refine hX.selectedList.congr fun u ↦ ?_
  have h : ((List.finRange (p u)).filter fun i ↦ decide (i ∈ X u)) = (X u).sort := by
    simpa [selected, List.take_of_length_le] using selected_sort (X u)
  rw [h, ← Finset.listMap_orderEmbOfFin_finRange (X u) (hr u), Value.list_map]
  refine Value.vec_eq List.length_finRange fun i j he ↦ ?_
  simp [he]

end Run

end GroupOptimization.GroupSFM.Machine
