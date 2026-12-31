import GeneralDeltaChallenges.ThreeRead
import GeneralDeltaIP.Cap.Duality
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ThreeRead

open Matrix Binary Actual GroupSFM GroupSFM.Machine GroupConstrainedIP IP
open scoped Classical

variable {N r : ℕ}

private def entry (H : Matrix (Fin r) (Fin N) ℤ) (x y z : Fin N) : Fractions N :=
  ⟨if relation x y z ∈ dual (Cap.rowSpace H) then
      Pi.single x 1 + Pi.single y 1 - Pi.single z 1 else 0,
    fun _ ↦ 1, fun _ ↦ Nat.one_pos⟩

private theorem entry_val (H : Matrix (Fin r) (Fin N) ℤ) (x y z : Fin N) :
    (entry H x y z).val =
      if relation x y z ∈ dual (Cap.rowSpace H) then relation x y z else 0 := by
  funext j
  by_cases h : relation x y z ∈ dual (Cap.rowSpace H) <;>
    simp [entry, h, Fractions.val]
  simp [relation, Pi.single_apply]

private def triples (H : Matrix (Fin r) (Fin N) ℤ) (j : Fin (N*N*N)) : Fractions N :=
  let p : Fin (N*N) × Fin N := finProdFinEquiv.symm j
  let q : Fin N × Fin N := finProdFinEquiv.symm p.1
  entry H q.1 q.2 p.2

private theorem entry_code {Ω : Type} {E : Env Ω} {r N : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ} {x y z : ∀ i, Fin (N i)}
    (size : SP E (fun i ↦ .idx (N i))) (data : SP E (fun i ↦ .integerMatrix (H i)))
    (a : SP E (fun i ↦ .idx (x i).val)) (b : SP E (fun i ↦ .idx (y i).val))
    (c : SP E (fun i ↦ .idx (z i).val)) :
    SP E (fun i ↦ .fractions (entry (H i) (x i) (y i) (z i))) := by
  have unit {u : ∀ i, Fin (N i)} (key : SP E (fun i ↦ .idx (u i).val)) :
      SP E (fun i ↦ .rats (Pi.single (u i) 1)) := by
    refine size.vector fun F l j ↦ ?_
    refine ((j.eqFin (key.pull l)).ite (Run.oneQ F) (Run.zeroQ F)).congr fun i ↦ ?_
    simp [Pi.single_apply, apply_ite Value.rat]
  have test : SP E (fun i ↦ .rats (relation (x i) (y i) (z i))) := by
    refine size.vector fun _ l j ↦ ?_
    exact ((((unit a).pull l).entry j).addQ (((unit b).pull l).entry j)).subQ
      (((unit c).pull l).entry j)
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data
  have accept : SP E (fun i ↦ .bit (decide
      (relation (x i) (y i) (z i) ∈ dual (Cap.rowSpace (H i))))) := by
    refine (mat.len.all (R := fun i j ↦
      overQ (H i) j ⬝ᵥ relation (x i) (y i) (z i) = 0) ?_).iff ?_
    · exact fun F l j ↦ (((mat.pull l).line j).dot (test.pull l)).eqQ (Run.zeroQ F)
    intro i
    rw [Cap.dual_rowSpace, LinearMap.mem_ker, mulVecLin_apply, funext_iff]
    rfl
  have zeros : SP E (fun i ↦ .rats (0 : Fin (N i) → ℚ)) :=
    size.vector fun F _ _ ↦ Run.zeroQ F
  have nums : SP E (fun i ↦ .integerVector (entry (H i) (x i) (y i) (z i)).num) := by
    refine (accept.ite test zeros).congr fun i ↦ ?_
    by_cases h : relation (x i) (y i) (z i) ∈ dual (Cap.rowSpace (H i)) <;>
      simp [h, Value.integerVector, entry] <;>
      congr 1
    funext j
    simp [relation, Pi.single_apply]
  have ones : SP E (fun i ↦ .rats (fun _ : Fin (N i) ↦ (↑(1 : ℕ) : ℚ))) :=
    size.vector fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp
  exact nums.both ones

theorem compile : Compile := by
  intro Ω E r N H size data
  refine ⟨fun i ↦ N i * N i * N i, fun i ↦ triples (H i), fun i ↦ by simp [pow_succ], ?_, ?_⟩
  · refine ((size.mul size).mul size).vec fun _ l j ↦ ?_
    have w := size.pull l
    exact entry_code w (data.pull l) (w.unpackRow w (w.unpackRow (w.mul w) j))
      (w.unpackVertex w (w.unpackRow (w.mul w) j))
      (w.unpackVertex (w.mul w) j)
  intro i
  constructor
  · rintro _ ⟨mem, x, y, z, rfl⟩
    refine ⟨finProdFinEquiv (finProdFinEquiv (x,y),z), ?_⟩
    simp [triples, entry_val, mem]
  rintro _ ⟨j, rfl⟩
  unfold triples
  dsimp only
  rw [entry_val]
  split
  · exact .inr ⟨by assumption, _, _, _, rfl⟩
  exact .inl rfl

end GroupOptimization.GeneralDeltaIP.ThreeRead
