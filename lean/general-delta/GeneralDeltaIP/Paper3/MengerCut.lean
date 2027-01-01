import GeneralDeltaChallenges.Paper3Menger
import GeneralDeltaIP.Paper3.MengerHall
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Turning a failed Hall test into a directed vertex separation

Adjoin one marker per requested path. The left side of a deficient Hall
inequality has more markers than its neighborhood. Hence it includes some
marker but no target, and its neighborhood includes every source.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Menger

open GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

variable {n k : ℕ} (G : Table n) (X Y : Set (Fin n))

def loc (k : ℕ) (x : Fin n) : Fin (n+k) := finSumFinEquiv (.inl x)
def mark (n : ℕ) (i : Fin k) : Fin (n+k) := finSumFinEquiv (.inr i)

def step : Fin n ⊕ Fin k → Fin n ⊕ Fin k → Prop
  | .inl x, .inl y => x = y ∨ G x y
  | .inl x, .inr _ => x ∈ Y
  | .inr _, .inl y => y ∈ X
  | .inr _, .inr _ => False

def route (k : ℕ) : Table (n+k) := fun x y ↦
  step G X Y (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)

@[simp] theorem route_step (x y : Fin n ⊕ Fin k) :
    route G X Y k (finSumFinEquiv x) (finSumFinEquiv y) ↔ step G X Y x y := by
  simp only [route,Equiv.symm_apply_apply]

def decode (L : Finset (Fin (n+k))) := L.map (finSumFinEquiv.symm.toEmbedding)

theorem mem_decode (L : Finset (Fin (n+k))) (x : Fin n ⊕ Fin k) :
    x ∈ decode L ↔ finSumFinEquiv x ∈ L := by
  simp [decode]

def flag (m : ℕ) := feasible (route G X Y (m+1))

def A (m : ℕ) : Set (Fin n) :=
  {x | loc (m+1) x ∈ neighbors (route G X Y (m+1)) (test (route G X Y (m+1)))}

def B (m : ℕ) : Set (Fin n) := {x | loc (m+1) x ∉ test (route G X Y (m+1))}

theorem split (m : ℕ) (bad : ¬ flag G X Y m) :
    TrackNet.Split G X Y (A G X Y m) (B G X Y m) ∧
      (A G X Y m ∩ B G X Y m).ncard ≤ m := by
  let R := route G X Y (m+1)
  let L : Finset (Fin n ⊕ Fin (m+1)) := decode (test R)
  let N : Finset (Fin n ⊕ Fin (m+1)) := decode (neighbors R (test R))
  have fail : N.card < L.card := by
    simp only [N,L,decode,card_map]
    exact lt_of_not_ge bad
  have into {x y} (hx : x ∈ L) (e : step G X Y x y) : y ∈ N :=
    (mem_decode _ _).mpr ((mem_neighbors R).mpr
      ⟨_,(mem_decode _ _).mp hx,(route_step G X Y x y).mpr e⟩)
  have sub : L.toLeft ⊆ N.toLeft :=
    fun _ h ↦ mem_toLeft.mpr (into (mem_toLeft.mp h) (Or.inl rfl))
  have cl := card_toLeft_add_card_toRight (u := L)
  have cn := card_toLeft_add_card_toRight (u := N)
  have cs := card_le_card sub
  have fewer : N.toRight.card < L.toRight.card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < L.toRight.card by omega)
  have bound : L.toRight.card ≤ m+1 := by simpa using L.toRight.card_le_univ
  have ea : A G X Y m = ↑N.toLeft := by
    ext x
    exact ((mem_toLeft.trans (mem_decode _ _))).symm
  have eb : B G X Y m = (L.toLeft : Set (Fin n))ᶜ := by
    ext x
    exact not_congr (mem_toLeft.trans (mem_decode _ _)).symm
  rw [ea,eb]
  refine ⟨⟨?_,fun x hx ↦ mem_toLeft.mpr (into (mem_toRight.mp hi) hx),?_,?_⟩,?_⟩
  · exact Set.eq_univ_of_forall fun x ↦ (em (x ∈ L.toLeft)).imp (fun h ↦ sub h) id
  · intro y hy h
    have all : (univ : Finset (Fin (m+1))) ⊆ N.toRight :=
      fun _ _ ↦ mem_toRight.mpr (into (mem_toLeft.mp h) hy)
    have := card_le_card all
    simp only [card_univ,Fintype.card_fin] at this
    omega
  · intro x y hx hy edge
    exact hy (mem_toLeft.mpr (into (mem_toLeft.mp (by_contra hx)) (Or.inr edge)))
  · change ((N.toLeft : Set (Fin n)) \ (L.toLeft : Set (Fin n))).ncard ≤ m
    rw [← coe_sdiff,Set.ncard_coe_finset,card_sdiff_of_subset sub]
    omega

end GroupOptimization.GeneralDeltaIP.Paper.S3.Menger
