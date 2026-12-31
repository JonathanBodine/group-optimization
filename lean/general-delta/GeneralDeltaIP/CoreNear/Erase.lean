import GeneralDeltaChallenges.SignedCore
import GeneralDeltaIP.Binary.Metric

/-! # Deleting the values on exceptional rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Core

open Finset Matrix Module Cap
open scoped Classical

variable {m n : ℕ} (K : Type) [Field K] (A : Matrix (Fin m) (Fin n) ℤ)

def erase : (Fin m → K) →ₗ[K] (Fin m → K) where
  toFun x e := if Simple (A e) then x e else 0
  map_add' := by intros; funext e; by_cases h : Simple (A e) <;> simp [h]
  map_smul' := by intros; funext e; by_cases h : Simple (A e) <;> simp [h]

def columns := Submodule.span K (Set.range (A.map (Int.castRingHom K)).col)

theorem columns_rank : finrank K (columns K A) = (A.map (Int.castRingHom K)).rank :=
  (rank_eq_finrank_span_cols _).symm

theorem columns_clean : columns K (clean A) = (columns K A).map (erase K A) := by
  unfold columns
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i j
  by_cases h : Simple (A j) <;> simp [erase,clean,h]

theorem erase_distance :
    Binary.distance (columns K A) (columns K (clean A)) ≤ (exceptions A).card := by
  rw [columns_clean]
  let U := columns K A
  let r := Binary.restrictCoords K (exceptions A : Set (Fin m))
  have le : U ⊓ LinearMap.ker r ≤ U ⊓ U.map (erase K A) := by
    rintro x ⟨hx,h⟩
    refine ⟨hx,x,hx,?_⟩
    funext i
    by_cases ok : Simple (A i)
    · simp [erase,ok]
    have mem : i ∈ exceptions A := by simp [exceptions,ok]
    have z : x i = 0 := congrFun (LinearMap.mem_ker.mp h) ⟨i,mem⟩
    simp [erase,ok,z]
  have h := Submodule.finrank_mono le
  have sum := Binary.finrank_map_add_finrank_inf_ker U r
  have dim := Submodule.finrank_le (U.map r)
  rw [finrank_pi,← Nat.card_eq_fintype_card] at dim
  change finrank K (U.map r) ≤ Nat.card (exceptions A) at dim
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at dim
  have sub := Submodule.finrank_map_le (erase K A) U
  change Binary.distance U (U.map (erase K A)) ≤ _
  unfold Binary.distance
  omega

theorem rank_loss :
    (A.map (Int.castRingHom K)).rank ≤ ((clean A).map (Int.castRingHom K)).rank +
      (exceptions A).card := by
  rw [← columns_rank,← columns_rank K (clean A)]
  exact (Binary.finrank_le_finrank_add_distance _ _).trans (Nat.add_le_add_left
    (erase_distance K A) _)

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Core
