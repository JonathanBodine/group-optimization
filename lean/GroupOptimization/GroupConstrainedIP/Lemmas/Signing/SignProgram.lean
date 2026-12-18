import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProject

noncomputable section
namespace GroupOptimization.GroupSFM.Machine.Run
open Polyhedra Matrix

variable {Ω : Type*} {E : Env Ω} {n p r : Ω → ℕ} {x : Ω → ℚ}
  {A : ∀ u, Mat ℚ (p u) (n u)} {C : ∀ u, Mat ℚ (n u) (r u)}
  {B : ∀ u, Mat ℤ (n u) (n u)}

theorem matrixMul (ha : SP E (fun u ↦ .mat (A u)))
    (hc : SP E (fun u ↦ .mat (C u))) (hr : SP E (fun u ↦ .idx (r u))) :
    SP E (fun u ↦ .mat (A u * C u)) := by
  refine ha.len.vec fun D l hi ↦ (hr.pull l).vector fun F k hj ↦ ?_
  exact (((ha.pull l).line hi).pull k).dot ((hc.pull (k.trans l)).matrixColumn hj)

theorem transposed (ha : SP E (fun u ↦ .mat (A u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (A u)ᵀ) :=
  hn.vec fun _ l hi ↦ (ha.pull l).matrixColumn hi

theorem unpackRow {j : ∀ u, Fin (r u * n u)} (hn : SP E (fun u ↦ .idx (n u)))
    (hk : SP E (fun u ↦ .idx (r u))) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .idx (finProdFinEquiv.symm (j u)).1.val) := by
  have v := hn.unpackVertex hk hj
  let R := fun u (i : Fin (r u)) ↦ finProdFinEquiv (i,(finProdFinEquiv.symm (j u)).2) = j u
  have eq (u) (i : Fin (r u)) : R u i ↔ i = (finProdFinEquiv.symm (j u)).1 := by
    unfold R
    rw [← Equiv.eq_symm_apply]
    exact ⟨fun h ↦ congrArg Prod.fst h,by rintro rfl; rfl⟩
  have hex : ∀ u, ∃ i, R u i := fun u ↦ ⟨_,(eq u _).mpr rfl⟩
  refine (hk.selectIndex (R := R) hex ?_).congr fun u ↦ ?_
  · intro _ l hi
    exact ((hn.pull l).packIndex hi (v.pull l)).eqFin (hj.pull l)
  rw [(eq u _).mp (pick_spec (hex u))]

end GroupOptimization.GroupSFM.Machine.Run
namespace GroupOptimization.GroupConstrainedIP.Resign

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical
variable {n p r s : ℕ} {A : Mat ℤ p n} {B : Mat ℤ r n} {K : Fin s → Fin n}

variable {Ω : Type*} {E : Env Ω} {N P R S : Ω → ℕ} {M : ∀ u, Mat ℚ (P u) (N u)}
    {A : ∀ u, Mat ℤ (P u) (N u)} {B : ∀ u, Mat ℤ (R u) (N u)}
    {K : ∀ u, Fin (S u) → Fin (N u)}

theorem projectProgram (ha : SP E (fun u ↦ .mat (M u))) (hn : SP E (fun u ↦ .idx (N u))) :
    SP E (fun u ↦ .mat (project (M u))) := by
  have hk := ha.greedyOrder ha.len.empty (fun _ ↦ rfl)
  have w : SP E (fun u ↦ .mat (reduced (M u))) := ha.pickRows hk
  have t := w.transposed hn
  have inv := (w.matrixMul t w.len).invertQ fun u ↦ reduced_gram (M u)
  have prod := (t.matrixMul inv w.len).matrixMul w hn
  refine hn.vec fun _ l hi ↦ (hn.pull l).vector fun _ r hj ↦ ?_
  exact ((((hn.identityMatrix.pull l).line hi).pull r).entry hj).subQ
    ((((prod.pull l).line hi).pull r).entry hj)

theorem readProgram (ha : SP E (fun u ↦ .mat (M u))) (hn : SP E (fun u ↦ .idx (N u)))
    (h : ∀ u, Active (M u)) :
    SP E (fun u ↦ .vec (N u) fun j ↦ .bit (negative (h u) j)) := by
  have hp := projectProgram ha hn
  refine hn.vec fun F l hi ↦ ?_
  have row := (hp.pull l).line hi
  have index := row.len.selectIndex (R := fun i j ↦ project (M i.1) i.2 j ≠ 0)
    (fun i ↦ (h i.1).hits i.2) fun U r hj ↦ (((row.pull r).entry hj).eqQ (Run.zeroQ U)).neg
  exact (row.entry index).ltQ (Run.zeroQ F)

theorem chartProgram (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hn : SP E (fun u ↦ .idx (N u))) (hk : SP E (fun u ↦ .indices fun j ↦ (K u j).val))
    (ht : ∀ u, TotallyUnimodular (A u)) (h : ∀ u, Basis (A u) (K u)) :
    SP E (fun u ↦ .mat (overQ (h u).table)) := by
  have m : SP E (fun u ↦ .mat (overQ (A u))) := ha
  have sub : SP E (fun u ↦ .mat (overQ ((A u).submatrix id (K u)))) := m.pickColumns hk
  have r := sub.greedyOrder sub.len.empty (fun u ↦ (h u).rank)
  have block : SP E (fun u ↦ .mat (overQ (h u).block)) := sub.pickRows r
  have rows : SP E (fun u ↦ .mat (overQ (h u).rows)) := m.pickRows r
  have inv : SP E (fun u ↦ .mat (overQ (h u).block⁻¹)) := by
    refine (block.invertQ ?_).congr fun u ↦ congrArg Value.mat ?_
    · intro u
      have hu := ((h u).invert (ht u)).map (Int.castRingHom ℚ)
      rw [RingHom.map_det] at hu
      exact hu.ne_zero
    apply inv_eq_left_inv
    rw [overQ,overQ,← Matrix.map_mul,nonsing_inv_mul _ ((h u).invert (ht u)),Matrix.map_one] <;> simp
  exact (inv.matrixMul rows hn).congr fun u ↦ by rw [Basis.table,overQ,overQ,overQ,Matrix.map_mul]

end GroupOptimization.GroupConstrainedIP.Resign
