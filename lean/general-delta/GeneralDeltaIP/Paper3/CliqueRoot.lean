import GeneralDeltaIP.Paper3.CliqueForm
import GeneralDeltaIP.Pair.Cells

/-!
# Root deletion and parity restoration
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

variable {E V : Type} [Fintype V] [DecidableEq V] (o : V)

abbrev Others (o : V) := ↥({o}ᶜ : Set V)

def forget : Bits V →ₗ[ZMod 2] Bits (Others o) := restrictCoords _ _

theorem sum_split (x : Bits V) : (∑ j, forget o x j) + x o = ∑ j, x j := by
  change (∑ j : Others o, x j.val) + x o = _
  rw [Finset.sum_set_coe (f := x)]
  have eq : ({o}ᶜ : Set V).toFinset = Finset.univ.erase o := by ext; simp
  rw [eq]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ o)

def pad (x : Bits (Others o)) (i : V) :=
  if hi : i ∈ ({o}ᶜ : Set V) then x ⟨i,hi⟩ else 0

def restore : Bits (Others o) →ₗ[ZMod 2] Bits V where
  toFun x i := if hi : i ∈ ({o}ᶜ : Set V) then x ⟨i,hi⟩ else ∑ j, x j
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    split <;> simp [Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp [Finset.mul_sum]

theorem recover (x : Bits V) (he : ∑ j, x j = 0) :
    restore o (forget o x) = x := by
  ext i
  by_cases h : i = o
  · subst i
    have eq := (sum_split o x).trans he
    have same := (by decide : ∀ a b : ZMod 2, a+b=0 → a=b) _ _ eq
    simpa [restore] using same
  simp [restore,h,forget]

theorem even_restore (x : Bits (Others o)) : ∑ j, restore o x j = 0 := by
  rw [← sum_split o]
  have eq : forget o (restore o x) = x := by
    ext i
    change restore o x i.val = x i
    simp only [restore,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left i.property]
  rw [eq]
  simp [restore,CharTwo.add_self_eq_zero]

theorem light_restore (x : Bits (Others o)) (small : wt x ≤ 2) :
    wt (restore o x) = 0 ∨ wt (restore o x) = 2 := by
  have even := even_restore o x
  have small' : Nat.card (support (restore o x)) ≤ 3 := by
    have eq : forget o (restore o x) = x := by
      ext i
      change restore o x i.val = x i
      simp only [restore,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left i.property]
    have h := wt_restrict ({o}ᶜ : Set V) (restore o x)
    rw [compl_compl] at h
    change wt (forget o (restore o x)) = _ at h
    rw [eq] at h
    have b := Set.ncard_le_ncard
      (Set.subset_union_left : support (restore o x) ⊆ support (restore o x) ∪ {o})
    rw [← Set.ncard_sdiff_add_ncard,Set.ncard_singleton,← h] at b
    rw [Nat.card_coe_set_eq]
    omega
  have lim := Pair.support_le_two even small'
  rw [Pair.sum_eq_support_card] at even
  rw [Nat.card_coe_set_eq] at lim even
  unfold wt
  by_contra! hn
  rw [show (support (restore o x)).ncard = 1 by omega] at even
  exact (by decide : ((1 : ℕ) : ZMod 2) ≠ 0) even

theorem omit_root {U : Space E} {A : Mat V E} (shows : Shows U A)
    (even : ∀ e, ∑ j, A.col e j = 0) : Shows U (colMap (forget o) A) := by
  have dot (x : Bits V) (h : x o = 0) (e : E) :
      x ⬝ᵥ A.col e = forget o x ⬝ᵥ (colMap (forget o) A).col e := by
    have hz : restrictCoords (ZMod 2) (({o}ᶜ : Set V)ᶜ) x = 0 := by
      ext j
      exact (congrArg x (show j.val = o from not_not.mp j.property)).trans h
    rw [dotProduct_comm, dotProduct_restrictCoords _ _ _ hz, dotProduct_comm]
    rfl
  intro z
  rw [shows]
  constructor
  · rintro ⟨x,hx⟩
    let y := x + x o • (1 : Bits V)
    have h : y o = 0 := by simp [y,CharTwo.add_self_eq_zero]
    refine ⟨forget o y,fun e ↦ ?_⟩
    have zero : (1 : Bits V) ⬝ᵥ A.col e = 0 := by simpa [dotProduct] using even e
    rw [hx,← dot _ h]
    unfold y
    rw [add_dotProduct,smul_dotProduct,zero,smul_zero,add_zero]
  rintro ⟨x,hx⟩
  refine ⟨pad o x,fun e ↦ ?_⟩
  have eq : forget o (pad o x) = x := by
    ext i
    change pad o x i.val = x i
    simp only [pad,dite_eq_left i.property]
  rw [hx,dot _ (by simp [pad]),eq]

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
