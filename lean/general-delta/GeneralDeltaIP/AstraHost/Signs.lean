import GeneralDeltaChallenges.AstraHostCoordinate
import GeneralDeltaIP.AstraHost.Board
import GeneralDeltaIP.AstraHost.Directions

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program


/-! # Compatible unimodular matrices in residual coordinates -/

open SignedSums findingSeparation_aux_search
open private SignedSums.signedRows SignedSums.signedColumns SignedSums.signedProduct
  SignedSums.signed_minor SignedSums.append_unit_columns from GroupOptimization.TU.SignedFactorization

variable {p n m r k : ℕ}

def relative (t : Choice) := t.1 ^^ t.2

def adjust (t : Choice) {k : ℕ} (j : Fin (width k)) : ℤˣ :=
  if j.val = 0 then findingSeparation_aux_search.unit t.1
  else if j.val = 1 then findingSeparation_aux_search.unit t.2
  else -findingSeparation_aux_search.unit t.1

theorem reorient (hk : k ≤ 2) (t : Choice) (i : Fin k) (j : Fin (width k)) :
    tri (relative t) k i j = signs t i * template k i j * (adjust t j : ℤ) := by
  rcases t with ⟨a,b⟩
  interval_cases k <;> unfold width at j <;> fin_cases i <;> fin_cases j <;> cases a <;> cases b <;> rfl

theorem fresh_tri (hk : k ≤ 2) (t : Choice) (U : Mat ℤ r k) (i : Fin r) (j : Fin (width k)) :
    (U * tri (relative t) k) i j = fresh U t i j * (adjust t j : ℤ) := by
  unfold fresh
  change (U * tri (relative t) k) i j = (scaled U t * template k) i (show Fin (arity k) from j) * _
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [reorient hk]
  simp [scaled,mul_assoc]

theorem change_signs {I J : Type} {A B : Matrix I J ℤ} (h : A.IsTotallyUnimodular)
    (a : I → ℤˣ) (b : J → ℤˣ) (he : ∀ i j, B i j = (a i : ℤ) * A i j * (b j : ℤ)) :
    B.IsTotallyUnimodular := by
  have e : B = (fun i j ↦ (a i : ℤ) * A i j * (b j : ℤ)) := funext fun i ↦ funext (he i)
  rw [e]
  exact tu_signs h a b

theorem left_tu {D : Mat ℤ r n} {U : Mat ℤ r k} {t : Choice}
    (hk : k ≤ 2) (h : (D.fromCols (fresh U t)).IsTotallyUnimodular) :
    (D.fromCols (U * tri (relative t) k)).IsTotallyUnimodular := by
  let s := Sum.elim (fun _ : Fin n ↦ (1 : ℤˣ)) (adjust (k := k) t)
  change TotallyUnimodular _
  apply change_signs h (fun _ ↦ 1) s
  rintro i (j|j)
  · change D i j = ((1 : ℤˣ) : ℤ) * D i j * (1 : ℤˣ)
    simp
  change (U * tri (relative t) k) i j = ((1 : ℤˣ) : ℤ) * fresh U t i j * (adjust t j : ℤ)
  simpa using fresh_tri hk t U i j

variable {M : Matroid (Fin m)} {X : Finset (Fin m)} {A : Mat ℤ r m}

theorem one_tu (B : CutBlocks A M X) (U : Mat ℤ B.topSize 1)
    (V : Matrix (Fin 1) ↥(Xᶜ) ℤ) (p : Fin 1 → Fin B.topSize) (hu : IsUnit (U.submatrix p id).det)
    (huv : B.C = U * V) :
    (fromBlocks V (1 : Mat ℤ 1 1) B.E 0).IsTotallyUnimodular := by
  have hu' : IsUnit (U (p 0) 0) := by simpa [det_fin_one] using hu
  obtain ⟨u,h⟩ := hu'
  let s := Sum.elim (fun _ : Fin 1 ↦ u⁻¹) (fun _ : Fin B.bottomSize ↦ 1)
  have base := B.tu.submatrix (Sum.map p id) Sum.inr
  have hz : TotallyUnimodular (V.fromRows B.E) := by
    apply change_signs base s (fun _ ↦ 1)
    rintro (i|i) j
    · fin_cases i
      simp [s,huv,Matrix.mul_apply,← h,← mul_assoc]
    simp [s]
  have e : fromBlocks V (1 : Mat ℤ 1 1) B.E 0 = (V.fromRows B.E).fromCols ((1 : Mat ℤ 1 1).fromRows 0) := by
    ext (i|i) (j|j) <;> rfl
  rw [e]
  refine SignedSums.append_unit_columns hz ((1 : Mat ℤ 1 1).fromRows (0 : Mat ℤ B.bottomSize 1))
    (fun _ t ↦ ⟨.inl t,1,?_⟩)
  ext (i|i) <;> simp [Matrix.one_apply,Pi.single_apply]

theorem two_tu (B : CutBlocks A M X) (ground : M.E = Set.univ)
    (hp : findingSeparation_aux_search.Earlier M 2) (hs : Split M 2 X)
    (U : Mat ℤ B.topSize 2) (V : Matrix (Fin 2) ↥(Xᶜ) ℤ)
    (p : Fin 2 → Fin B.topSize) (hu : IsUnit (U.submatrix p id).det) (huv : B.C = U * V)
    (t : Choice) (hl : (B.D.fromCols (fresh U t)).IsTotallyUnimodular) :
    (fromBlocks V (tri (relative t) 2) B.E 0).IsTotallyUnimodular := by
  let u := @signs 2 t
  let W := SignedSums.signedRows V u
  have h := rightTU B ground hp hs (SignedSums.signedColumns U u) W p
    (SignedSums.signed_minor U p u hu)
    (huv.trans (SignedSums.signedProduct U V u).symm) hl
  have base : (fromBlocks W triangleMatrix B.E 0).IsTotallyUnimodular := by
    convert h.submatrix finSumFinEquiv id using 1
    ext i j
    simp [rightBlock]
  let a := Sum.elim u (fun _ : Fin B.bottomSize ↦ 1)
  let b := Sum.elim (fun _ : ↥(Xᶜ) ↦ 1) (adjust (k := 2) t)
  change TotallyUnimodular _
  apply change_signs base a b
  rintro (i|i) (j|j)
  · change V i j = (u i : ℤ) * (((u i)⁻¹ : ℤˣ) * V i j) * (1 : ℤˣ)
    simp [← mul_assoc]
  · exact reorient (by decide : 2 ≤ 2) t i j
  · change B.E i j = ((1 : ℤˣ) : ℤ) * B.E i j * (1 : ℤˣ)
    simp
  change (0 : ℤ) = ((1 : ℤˣ) : ℤ) * 0 * (adjust (k := 2) t j : ℤ)
  simp

theorem right_tu (B : CutBlocks A M X) (ground : M.E = Set.univ)
    (hp : findingSeparation_aux_search.Earlier M k) (hs : Split M k X)
    (hk : k ≤ 2) (U : Mat ℤ B.topSize k) (V : Matrix (Fin k) ↥(Xᶜ) ℤ)
    (p : Fin k → Fin B.topSize) (hu : IsUnit (U.submatrix p id).det) (huv : B.C = U * V)
    (t : Choice) (hl : (B.D.fromCols (fresh U t)).IsTotallyUnimodular) :
    (fromBlocks V (tri (relative t) k) B.E 0).IsTotallyUnimodular := by
  interval_cases k
  · let f : Fin 0 ⊕ Fin B.bottomSize → Fin B.bottomSize := Sum.elim Fin.elim0 id
    let g : ↥(Xᶜ) ⊕ Fin (width 0) → ↥(Xᶜ) := Sum.elim id Fin.elim0
    have ht : B.E.IsTotallyUnimodular := B.tu.submatrix Sum.inr Sum.inr
    convert ht.submatrix f g using 1
    ext (i|i) (j|j)
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · rfl
    exact Fin.elim0 j
  · exact one_tu B U V p hu huv
  exact two_tu B ground hp hs U V p hu huv t hl

end GroupOptimization.GeneralDeltaIP.Astra.Host
