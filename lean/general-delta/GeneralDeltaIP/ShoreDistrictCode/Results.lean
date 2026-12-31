import GeneralDeltaChallenges.ShoreDistrict
import GeneralDeltaIP.DisplayBranch.Results
import GeneralDeltaIP.DisplayOrient.Results

namespace GroupOptimization.GeneralDeltaIP.Shore

open DisplayTree GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable
open scoped Classical

private theorem cross {n b k : ℕ} (S : SignedTree n b k) (home : Fin n → Fin b)
    (u : Fin b) (j : Fin k) (x y : Fin n) :
    ((S.tree.parent j = u ∧ x ∈ branch S home j ∧ y ∈ branch S home j) ∨
     (S.tree.child j = u ∧ x ∉ branch S home j ∧ y ∉ branch S home j)) ↔
    S.incident u j ∧ x ∈ shore S home u j ∧ y ∈ shore S home u j := by
  constructor
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · rw [shore_parent]
      exact ⟨.inl rfl,h⟩
    rw [shore_child]
    exact ⟨.inr rfl,Finset.mem_compl.mpr h.1,Finset.mem_compl.mpr h.2⟩
  rintro ⟨rfl|rfl,h⟩
  · rw [shore_parent] at h
    exact .inl ⟨rfl,h⟩
  rw [shore_child] at h
  exact .inr ⟨rfl,Finset.mem_compl.mp h.1,Finset.mem_compl.mp h.2⟩

private theorem regionCode {Ω : Type} {E : Env Ω} {n b k : Ω → ℕ}
    {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)}
    {u : ∀ i, Fin (b i)} {x y : ∀ i, Fin (n i)}
    (own : ∀ i, Owns (S i) (home i))
    (size : SP E (fun i ↦ .idx (n i))) (tree : SP E (fun i ↦ (S i).encode))
    (idx : SP E (fun i ↦ .idx (u i).val))
    (a : SP E (fun i ↦ .idx (x i).val)) (d : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide (y i ∈ region (S i) (home i) (u i) (x i)))) := by
  refine ((tree.fst.snd.len.any (R := fun i j ↦ (S i).incident (u i) j ∧
    x i ∈ shore (S i) (home i) (u i) j ∧ y i ∈ shore (S i) (home i) (u i) j)
    ?_).disj (d.eqFin a)).iff fun _ ↦ Iff.rfl
  intro F l j
  have mask := branchCode (E := F) (S := fun i ↦ S i.1) (home := fun i ↦ home i.1)
    (j := fun i ↦ i.2) (fun i ↦ own i.1) (size.pull l) (tree.pull l) j
  have left := mask.mem (a.pull l)
  have right := mask.mem (d.pull l)
  have ends := (tree.fst.snd.pull l).get (i := fun i ↦ i.2) j
  have pos := (ends.fst.eqFin (idx.pull l)).conj (left.conj right)
  have neg := (ends.snd.eqFin (idx.pull l)).conj (left.neg.conj right.neg)
  exact (pos.disj neg).iff fun i ↦ cross _ _ _ _ _ _

theorem districtCode : DistrictCode := by
  intro Ω E n b k S home u own size tree idx
  refine size.vec fun F l a ↦ ?_
  let R := fun i : Steps n ↦ region (S i.1) (home i.1) (u i.1) i.2
  have hits : SP F (fun i ↦ .mask (Finset.univ.filter (· ∈ R i))) := by
    refine (size.pull l).mask fun D t d ↦ ?_
    have read := regionCode (E := D) (S := fun i ↦ S i.1.1) (home := fun i ↦ home i.1.1)
      (u := fun i ↦ u i.1.1) (x := fun i ↦ i.1.2) (y := fun i ↦ i.2)
      (fun i ↦ own i.1.1) (size.pull (t.trans l)) (tree.pull (t.trans l))
      (idx.pull (t.trans l)) (a.pull t) d
    exact read.iff fun _ ↦ by simp [R]
  have first : SP F (fun i ↦ .bit (decide (∀ y ∈ R i, i.2 ≤ y))) := by
    refine (size.pull l).all (R := fun i y ↦ y ∈ R i → i.2 ≤ y) fun _ t d ↦ ?_
    exact (((hits.pull t).mem d).imp ((a.pull t).le d)).iff fun _ ↦ by simp
  refine (first.ite hits (size.pull l).empty).congr fun i ↦ ?_
  unfold district
  dsimp only [R]
  split <;> rfl

end GroupOptimization.GeneralDeltaIP.Shore
