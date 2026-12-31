import GeneralDeltaIP.CliqueRepeated.Path

/-! # Repeated translates force a two-star chart

Order the translated indices along a path. Each edge has an unshifted
and a shifted label. The endpoints supply the sum of all path edges.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Matrix Function
open scoped Classical

namespace Translates

variable {M T ι : Type} [DecidableEq M] {A : Matrix M ι (ZMod 2)}
    {p : T → M → ZMod 2} {z : M → ZMod 2}

theorem differenceLabel (points : Points A p) {v w : M → ZMod 2}
    (hv : ∃ i, p i = v) (hw : ∃ i, p i = w) (ne : v ≠ w) :
    ∃ e, A.col e = v + w := by
  obtain ⟨i,rfl⟩ := hv
  obtain ⟨j,rfl⟩ := hw
  exact points.all i j (fun eq ↦ ne (congrArg p eq))

theorem pairLabel (points : Points A p) {i j : M} (ne : i ≠ j) :
    ∃ e, A.col e = unitAt i + unitAt j := by
  refine differenceLabel points (points.units i) (points.units j) ?_
  intro eq
  have h := congrFun eq i
  simp [unitAt,ne] at h

theorem shifted (points : Points A p) {i j : M} (ne : i ≠ j) (hi : z i = 0)
    (hj : ∃ t, p t = unitAt j + z) :
    ∃ e, A.col e = unitAt i + unitAt j + z := by
  rw [add_assoc]
  refine differenceLabel points (points.units i) hj ?_
  intro eq
  have h := congrFun eq i
  simp [unitAt,ne,hi] at h

theorem centerLabel (points : Points A p) {i : M} (nz : z ≠ 0)
    (hi : ∃ t, p t = unitAt i + z) : ∃ e, A.col e = z := by
  have ne : unitAt i ≠ unitAt i + z := fun eq ↦ nz (add_left_cancel
    (eq.symm.trans (add_zero _).symm))
  obtain ⟨a,ha⟩ := differenceLabel points (v := unitAt i) (points.units i) hi ne
  refine ⟨a,?_⟩
  rw [ha,← add_assoc,show unitAt i + unitAt i = 0 from
    funext fun j ↦ CharTwo.add_self_eq_zero (unitAt i j),zero_add]

end Translates

open Translates

theorem repeated : Repeated := by
  classical
  intro M T ι _ _ _ _ U A p h showing points limit z nz
  let S := {j | z j = 0 ∧ ∃ i, p i = unitAt j + z}
  change S.ncard ≤ h + 1
  by_contra! large
  obtain ⟨m,card⟩ := Nat.exists_eq_succ_of_ne_zero (show S.ncard ≠ 0 by omega)
  let e : Fin (m+1) ≃ S := (Fintype.equivFinOfCardEq (show Fintype.card ↥S = m+1 by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card])).symm
  let t := fun i ↦ (e i).val
  have inj : Injective t := Subtype.val_injective.comp e.injective
  have zero (i) : z (t i) = 0 := (e i).property.1
  have shift (i) : ∃ j, p j = unitAt (t i) + z := (e i).property.2
  have step (i : Fin m) : t i.castSucc ≠ t i.succ :=
    inj.ne (show i.castSucc < i.succ from Nat.lt_succ_self i.val).ne
  have ends : t 0 ≠ t (Fin.last m) := inj.ne (show 0 < Fin.last m from
    (show 0 < m by omega)).ne
  obtain ⟨a,ha⟩ := centerLabel points nz (shift 0)
  obtain ⟨x,hx⟩ := pairLabel points ends
  choose r hr using fun i ↦ pairLabel points (step i)
  choose q hq using fun i ↦ shifted points (step i) (zero i.castSucc) (shift i.succ)
  have star : StarChart U a x r q := chart showing inj zero nz ha hx hr
    (fun i ↦ by rw [hr,hq])
  have := limit a x r q star
  omega

end GroupOptimization.GeneralDeltaIP.Clique
