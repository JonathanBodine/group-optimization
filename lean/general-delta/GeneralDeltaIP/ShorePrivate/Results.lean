import GeneralDeltaIP.ShorePosition.Results
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

namespace GroupOptimization.GeneralDeltaIP.Shore

open GroupSFM GroupSFM.Machine PortMinor PortMap
open scoped Classical

private theorem entry {n : ℕ} (S : Family n) {p : Fin n → ℕ} (D : Boards (Domain S) p)
    (g : Rows p) (a : Fin n) (j : Domain S a) :
    (privateMat (base D) Empty g (.inl ⟨a,j⟩) : ℚ) =
      ∑ k : Domain S g.1, if g.1 = a ∧ k.val = j.val then
        ((D g.1).T g.2 k : ℚ) else 0 := by
  rcases g with ⟨u,v⟩
  by_cases h : u = a
  · subst a
    simp [privateMat, base, ← Fin.ext_iff]
  simp [privateMat,h]

private theorem entryCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {S : ∀ i, Family (n i)} {p : ∀ i, Fin (n i) → ℕ}
    {D : ∀ i, Boards (Domain (S i)) (p i)} {g : ∀ i, Rows (p i)}
    {a : ∀ i, Fin (n i)} {j : ∀ i, Domain (S i) (a i)}
    (data : SP E (fun i ↦ blocks (S i) (D i)))
    (row : SP E (fun i ↦ .pair (.idx (g i).1.val) (.idx (g i).2.val)))
    (part : SP E (fun i ↦ .idx (a i).val)) (col : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .rat (privateMat (base (D i)) Empty (g i) (.inl ⟨a i,j i⟩))) := by
  have info := data.get (i := fun i ↦ (g i).1) row.fst
  have line := info.fst.fst.get (i := fun i ↦ (g i).2) row.snd
  have hit := row.fst.eqFin part
  simp only [entry]
  refine line.len.sumQ fun F l k ↦ ?_
  have same := k.castQ.eqQ (col.pull l).castQ
  have val := (line.pull l).entry k
  refine (((hit.pull l).conj same).ite val (Run.zeroQ F)).congr fun i ↦ ?_
  simp [apply_ite Value.rat]

theorem privateCode : Private := by
  intro Ω E n S p D e f ρ masks data eq rows
  refine rows.len.vec fun _ l r ↦ (masks.len.pull l).vector fun F t c ↦ ?_
  have keys := ((rows.pull l).get (i := fun i ↦ i.2) r).pull t
  obtain ⟨a,j,h,part,col⟩ := position (e := fun i ↦ e i.1.1)
    (x := fun i ↦ i.2) (masks.pull (t.trans l)) c (fun i ↦ eq i.1.1)
  refine (entryCode (g := fun i ↦ ρ i.1.1 i.1.2) (a := a) (j := j)
    (data.pull (t.trans l)) keys part col).congr fun i ↦ ?_
  simp [h]

end GroupOptimization.GeneralDeltaIP.Shore
