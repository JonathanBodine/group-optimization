import GeneralDeltaIP.FarmLP.Model
import GeneralDeltaIP.NumberLP.Tables
import GeneralDeltaIP.Pricing.ReplicateIndex

/-! # Consecutive numbering for variable-width blocks, including empty blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm

open GroupSFM GroupSFM.Machine
open Pricing (widths)

def blocks {s : ℕ} (d : Fin s → ℕ) : Stable.Numbering (Index d) :=
  ⟨∑ i, d i,finSigmaFinEquiv.symm⟩

def full {s : ℕ} (n : ℕ) (d : Fin s → ℕ) : Stable.Numbering (Fin n ⊕ Index d) :=
  (Stable.Numbering.fin n).sum (blocks d)

theorem first {s n : ℕ} (d : Fin s → ℕ) (j : Fin n) :
    (full n d).e.symm (.inl j) = j.castAdd (blocks d).n := by
  rfl

variable {Ω : Type} {E : Env Ω} {s n : Ω → ℕ} {d : ∀ i, Fin (s i) → ℕ}

theorem totalCode (hw : SP E (fun i ↦ widths (d i))) :
    SP E (fun i ↦ .idx (blocks (d i)).n) :=
  hw.len.sumIdx fun _ l j ↦ (hw.pull l).get (i := fun u ↦ u.2) j

private theorem addressCode {j : ∀ i, Fin (s i)} {k : ∀ i, Fin (d i (j i))}
    (hw : SP E (fun i ↦ widths (d i))) (hj : SP E (fun i ↦ .idx (j i).val))
    (hk : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .idx ((blocks (d i)).e.symm ⟨j i,k i⟩).val) := by
  have prefixSum := hj.sumIdx (x := fun i a ↦ d i (Fin.castLE (j i).isLt.le a)) fun _ l a ↦
    (hw.pull l).get (i := fun u ↦ Fin.castLE (j u.1).isLt.le u.2) a
  exact (prefixSum.add hk).congr fun i ↦ by
    change _ = Value.idx (finSigmaFinEquiv (n := d i) ⟨j i,k i⟩).val
    rw [finSigmaFinEquiv_apply]

private theorem locate {t : ∀ i, Fin (blocks (d i)).n}
    (hw : SP E (fun i ↦ widths (d i))) (ht : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ .idx ((blocks (d i)).e (t i)).1.val) ∧
    SP E (fun i ↦ .idx ((blocks (d i)).e (t i)).2.val) := by
  let p := fun i ↦ (blocks (d i)).e (t i)
  have test (i) (j : Fin (s i)) (k : Fin (d i j)) :
      ((blocks (d i)).e.symm ⟨j,k⟩).val = (t i).val ↔ (⟨j,k⟩ : Index (d i)) = p i :=
    Fin.ext_iff.symm.trans (Equiv.symm_apply_eq _)
  have ex (i) : ∃ j, j = (p i).1 := ⟨_,rfl⟩
  have sel := hw.len.selectIndex (R := fun i j ↦ j = (p i).1) ex fun _ l hj ↦ by
    have len := (hw.pull l).get (i := fun u ↦ u.2) hj
    refine (len.any (R := fun i k ↦ (⟨i.2,k⟩ : Index (d i.1)) = p i.1) ?_).iff ?_
    · intro _ r hk
      have addr := addressCode (hw.pull (r.trans l)) (hj.pull r) hk
      exact (addr.eq (ht.pull (r.trans l))).iff fun i ↦ test _ _ _
    intro i
    constructor
    · rintro ⟨_,e⟩
      exact congrArg Sigma.fst e
    exact fun e ↦ by rw [e]; exact ⟨_,rfl⟩
  have hj : SP E (fun i ↦ .idx (p i).1.val) :=
    sel.congr fun i ↦ by rw [pick_spec (ex i)]
  refine ⟨hj,?_⟩
  have ex' (i) : ∃ k, k = (p i).2 := ⟨_,rfl⟩
  have sel' := (hw.get (i := fun i ↦ (p i).1) hj).selectIndex
      (R := fun i k ↦ k = (p i).2) ex' fun _ l hk ↦ by
    have addr := addressCode (hw.pull l) (hj.pull l) hk
    exact (addr.eq (ht.pull l)).iff fun i ↦ (test _ _ _).trans
      ⟨fun h ↦ eq_of_heq (Sigma.mk.inj h).2,fun h ↦ by rw [h]⟩
  exact sel'.congr fun i ↦ by rw [pick_spec (ex' i)]

theorem fullCode (f : ∀ i, Fin (n i) ⊕ Index (d i) → Value)
    (hw : SP E (fun i ↦ widths (d i)))
    (left : SP E (fun i ↦ .vec (n i) fun j ↦ f i (.inl j)))
    (right : SP E (fun i ↦ .vec (s i) fun j ↦ .vec (d i j) fun k ↦ f i (.inr ⟨j,k⟩))) :
    SP E (fun i ↦ (full (n i) (d i)).table (f i)) := by
  refine Stable.NumberLP.sumTable (fun i ↦ .fin (n i)) (fun i ↦ blocks (d i)) f left ?_
  refine (totalCode hw).vec fun _ l t ↦ ?_
  obtain ⟨j,k⟩ := locate (t := fun i ↦ i.2) (hw.pull l) t
  exact ((right.pull l).get j).get k

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm
