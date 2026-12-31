import GeneralDeltaChallenges.PartnersMark
import GeneralDeltaIP.RolesLines.Results

/-! # Sampling an unbounded family of broken adjacencies -/

namespace GroupOptimization.GeneralDeltaIP.Partners

open Sample Roles Mates Filter
open scoped Classical

theorem manyBreaksOf (mk : Marked) : ManyBreaks := by
  intro h k M large
  let bad (x : Mark h k) := ¬ keeps M x.world x.i x.bit
  have supply : many (fun z : Mark h k × Mark h k ↦ apart z.1 z.2 ∧ bad z.1) := by
    intro d
    obtain ⟨F, big⟩ := large d
    let B := breaks (M F)
    have card : d ≤ Fintype.card B := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact big.le
    let e : Fin d → B := fun i ↦ (Fintype.equivFin B).symm (Fin.castLE card i)
    have inj : Function.Injective e := fun _ _ eq ↦
      Fin.ext (congrArg (@Fin.val (Fintype.card B)) ((Fintype.equivFin B).symm.injective eq))
    let f (a : Fin d) : Mark h k :=
      ⟨F, (e a).val.1.val, (e a).val.2, (e a).val.1.val,
        by have := (e a).val.1.isLt; omega, by have := (e a).val.1.isLt; omega⟩
    refine ⟨f, ?_⟩
    intro a b ab
    constructor
    · refine ⟨rfl, fun same ↦ ?_⟩
      have ne : ((e a).val.1.val : ℤ) ≠ (e b).val.1.val := fun eq ↦
        ab.ne (inj (Subtype.ext (Prod.ext (Fin.ext (Int.ofNat_inj.mp eq)) same)))
      exact ⟨ne,ne⟩
    · let j := (e a).val.1
      have bound : j.val < F.n := j.isLt
      have left : site F (j.val : ℤ) = j.castSucc := by
        exact Fin.ext (Int.ofNat_inj.mp (site_val F j.val (by omega) (by omega)))
      have right : site F ((j.val : ℤ) + 1) = j.succ := by
        have := site_val F ((j.val : ℤ) + 1) (by omega) (by omega)
        apply Fin.ext
        rw [Fin.val_succ]
        omega
      change ¬keeps M F j.val (e a).val.2
      rw [keeps, left, right]
      exact (e a).property
  obtain ⟨A,i,_,b,world,idx,_,bit,fail⟩ := mk (fun z ↦ bad z.1) supply
  have miss : ∀ᶠ x in A.G.one, bad x := (Sample.project A.G bad).1.mpr fail
  refine ⟨Mark h k, A, i, b, ?_⟩
  filter_upwards [bit,miss] with x hx hbad
  rw [world,idx,← hx]
  exact hbad

end GroupOptimization.GeneralDeltaIP.Partners
