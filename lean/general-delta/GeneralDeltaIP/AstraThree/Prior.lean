import GeneralDeltaIP.AstraThree.Coherent
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Register

/-! # Theorem 11.3. Compute an independent row basis, giving priority to private rows. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Terminals Systems
open Paper.S6.Arity.Local Paper.S6.Arity.Local.Splice

open GroupConstrainedIP.Certificates TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {F : ∀ i, Frame (n i)} {b : ∀ i, Fin (n i)}

theorem on_first {n : ℕ} (A : Frame n) (i : Fin (A.f+A.t)) :
    i ∈ first A ↔ i.val < A.f := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl i =>
    exact iff_of_true (mem_image.mpr ⟨i,mem_univ _,rfl⟩) i.isLt
  | inr i =>
    simp [first,finSumFinEquiv_apply_right]

theorem append {n : ℕ} (A : Frame n) : matrix A = overQ (stack A.M A.P) := by
  ext i j
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl i =>
    rw [matrix_left]
    change _ = ((Fin.append A.M.row A.P.row (i.castAdd _) j : ℤ) : ℚ)
    rw [Fin.append_left]; rfl
  | inr i =>
    rw [matrix_right]
    change _ = ((Fin.append A.M.row A.P.row (i.natAdd _) j : ℤ) : ℚ)
    rw [Fin.append_right]; rfl

theorem keepCode (a : SP E (fun i ↦ source (F i))) :
    SP E (fun i ↦ .mask (keep (F i))) := by
  have data := a.snd.snd.snd.snd
  have mat : SP E (fun i ↦ .mat (matrix (F i))) :=
    (stackProgram data.fst data.snd).congr fun i ↦ by rw [append]; rfl
  refine mat.greedyExtend (mat.len.mask fun V t j ↦ ?_)
  exact (j.lt (data.fst.len.pull t)).iff fun _ ↦ (on_first _ _).symm

theorem vertsCode (a : SP E (fun i ↦ source (F i))) :
    SP E (fun i ↦ .mask (verts (F i))) := by
  have mat := a.snd.snd.snd.snd
  refine mat.snd.len.mask fun V t j ↦ ?_
  refine ((keepCode a).pull t).mem (i := fun i ↦ finSumFinEquiv (.inr i.2))
    ((mat.fst.len.pull t).add j) |>.iff fun _ ↦ ?_
  exact ⟨fun h ↦ mem_filter.mpr ⟨mem_univ _,h⟩,fun h ↦ (mem_filter.mp h).2⟩

theorem rowsCode (a : SP E (fun i ↦ source (F i))) (u : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ .mask (rows (F i) (b i))) := by
  have m := a.snd.snd.snd.snd.fst
  have colList := a.snd.snd.fst.get u
  refine m.len.mask fun V t j ↦ ?_
  have belongs := ((keepCode a).pull t).mem (i := fun i ↦ i.2.castAdd (F i.1).t) j
  have row := (m.pull t).get (i := fun i ↦ i.2) j
  have s : SP V (fun i ↦ .mask ((F i.1).S (b i.1))) := colList.pull t
  refine (belongs.conj (s.len.any
    (R := fun (i : Steps (fun i ↦ (F i).f)) l ↦ l ∈ (F i.1).S (b i.1) ∧ (F i.1).M i.2 l ≠ 0) ?_)).iff
    fun _ ↦ ⟨fun h ↦ mem_filter.mpr ⟨mem_univ _,h⟩,fun h ↦ (mem_filter.mp h).2⟩
  intro W p l
  have c := (row.pull p).get (i := fun i ↦ i.2) l
  exact ((s.pull p).mem l).conj
    ((c.eqQ (Run.zeroQ W)).neg.iff fun _ ↦ by simp)

end GroupOptimization.GeneralDeltaIP.Astra.Three
