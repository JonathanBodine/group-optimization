import GeneralDeltaIP.Paper6.ArityAtoms
import GeneralDeltaIP.PortRigidity.Vary
import GeneralDeltaIP.Triangular.Pairing

/-! # The normalized root condition survives binary reduction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Saturation

def bit {E H : Type} (A : Matrix H E ℤ) := A.map (Int.castRingHom F)

theorem cast_vec {E H T : Type} [Fintype E] [Ring T]
    (A : Matrix H E ℤ) (w : E → ℤ) :
    A.map (Int.castRingHom T) *ᵥ (fun i ↦ (w i : T)) = fun i ↦ ((A *ᵥ w) i : T) :=
  funext fun i ↦ ((Int.castRingHom T).map_mulVec A w i).symm

theorem Input.Ready.binary_root (r : B.Ready)
    {x : Bits (Fin n)} (hx : Pair.Elementary (dual (rowSpace B.privateRows)) x) :
    ∃ a b : Site m, bit B.exportRows *ᵥ x = root a b := by
  obtain ⟨cap,eq⟩ := tu_lift r.tu
  rw [← eq,← modTwo_dual] at hx
  obtain ⟨w,matchX,atomW⟩ := lift_elementary (Cap.atMost_dual_iff.mpr cap) hx
  rw [Cap.dual_rowSpace] at atomW
  obtain ⟨j,ne⟩ := Function.ne_iff.mp hx.2.1
  have bit1 : (w j : F) = 1 := (by decide : ∀ a : F, a ≠ 0 → a = 1) _
    (fun z ↦ ne ((congrFun matchX j).symm.trans z))
  have nz : (w j : ℚ) ≠ 0 := by
    have : w j ≠ 0 := fun z ↦ one_ne_zero (bit1.symm.trans (by simp [z]))
    exact_mod_cast this
  obtain ⟨a,b,exp⟩ := r.coherent _ (atomW.scale (inv_ne_zero nz)) ⟨j,inv_mul_cancel₀ nz⟩
  have casted := congrArg ((w j : ℚ) • ·) exp
  rw [mulVec_smul,smul_smul,mul_inv_cancel₀ nz,one_smul] at casted
  change B.exportRows.map (Int.castRingHom ℚ) *ᵥ (fun i ↦ (w i : ℚ)) = _ at casted
  rw [cast_vec] at casted
  have integer : B.exportRows *ᵥ w = w j • (root a b : Fin m → ℤ) := by
    ext i
    have ci := congrFun casted i
    simp only [root,unit,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at ci ⊢
    split_ifs at ci ⊢ <;> exact_mod_cast ci
  refine ⟨a,b,?_⟩
  rw [← matchX,bit,cast_vec,integer]
  ext i
  simp [root,unit,bit1]

def finish (m : ℕ) : Bits (Fin m) →ₗ[F] Bits (Site m) where
  toFun x := Fin.snoc x (-∑ i, x i)
  map_add' x y := by
    ext i
    cases i using Fin.lastCases <;> simp [sum_add_distrib,add_comm]
  map_smul' a x := by
    ext i
    cases i using Fin.lastCases <;> simp [Finset.mul_sum]

@[simp] theorem finish_last (x : Bits (Fin m)) : finish m x (Fin.last m) = -∑ i, x i := by
  simp [finish]

@[simp] theorem finish_at (x : Bits (Fin m)) (i : Fin m) :
    finish m x i.castSucc = x i := by simp [finish]

theorem finish_sum (x : Bits (Fin m)) : ∑ i, finish m x i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [finish_at,finish_last,add_neg_cancel]

theorem finish_root (a b : Site m) :
    finish m (root a b) = Pi.single a 1 - Pi.single b 1 := by
  let y : Bits (Site m) := Pi.single a (1 : F) - Pi.single b 1
  have same (i : Fin m) : finish m (root a b) i.castSucc = y i.castSucc := by
    simp [y,root,unit,Pi.single_apply]
  have zero : ∑ i, y i = 0 := by simp [y,sum_sub_distrib]
  ext i
  cases i using Fin.lastCases with
  | cast i => exact same i
  | last =>
    have eq := (finish_sum (root a b)).trans zero.symm
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc y] at eq
    simp only [same] at eq
    exact add_left_cancel eq

namespace Input

def read (B : Input h m n) := (finish m).comp (bit B.exportRows).mulVecLin

theorem Ready.parity (r : B.Ready) :
    Pair.Mapping (dual (rowSpace B.privateRows)) B.read := by
  refine ⟨fun _ _ ↦ finish_sum _,fun x hx ↦ ?_⟩
  obtain ⟨a,b,eq⟩ := r.binary_root hx
  have sub : support (B.read x) ⊆ ({a,b} : Set (Site m)) := by
    change support (finish m (bit B.exportRows *ᵥ x)) ⊆ _
    rw [eq,finish_root]
    intro i hi
    by_contra miss
    simp at miss
    exact hi (by simp [Pi.single_eq_of_ne miss.1,Pi.single_eq_of_ne miss.2])
  rw [Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard sub).trans (by by_cases eq : a = b <;> simp [eq])

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
