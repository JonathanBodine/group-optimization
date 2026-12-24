import TrimodularIP.Representatives.SignedWalk

/-! # Heller's bound for three columns (Appendix B.1) -/
set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function
open scoped Classical

variable {ι : Type} {M : Matrix ι (Fin 3) ℤ}

namespace Heller

theorem minor (h : M.IsTotallyUnimodular) {n : ℕ} (r : Fin n → ι) (c : Fin n → Fin 3) :
    |(M.submatrix r c).det| ≤ 1 :=
  (Polyhedra.sign_iff_abs_le _).mp ((h.submatrix r c) n id id injective_id injective_id)

theorem sign (h : M.IsTotallyUnimodular) {i : ι} {a : Fin 3} (ha : M i a ≠ 0) :
    IsSign (M i a) := by
  have hb := abs_le.mp (minor h ![i] ![a])
  simp only [det_fin_one,submatrix_apply] at hb
  simp at hb
  unfold IsSign
  omega

/-- A fully supported two by two minor must vanish. -/
theorem cross (h : M.IsTotallyUnimodular) {i j : ι} {a b : Fin 3}
    (ha : M i a ≠ 0) (hb : M i b ≠ 0) (hc : M j a ≠ 0) (hd : M j b ≠ 0) :
    M i a * M j b = M i b * M j a := by
  have ht := abs_le.mp (minor h ![i,j] ![a,b])
  simp only [det_fin_two,submatrix_apply] at ht
  simp at ht
  have h1 := (sign h ha).mul (sign h hd)
  have h2 := (sign h hb).mul (sign h hc)
  unfold IsSign at *
  omega

def supp (M : Matrix ι (Fin 3) ℤ) (i : ι) := univ.filter fun a ↦ M i a ≠ 0

theorem mem_supp {i : ι} {a : Fin 3} : a ∈ supp M i ↔ M i a ≠ 0 := by simp [supp]

theorem support_eq (h : M.IsTotallyUnimodular) {i j : ι}
    (hn : M i ≠ 0) (he : supp M i = supp M j) :
    M i = M j ∨ M i = -M j := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  change M i a ≠ 0 at ha
  have same (b) : M i b ≠ 0 ↔ M j b ≠ 0 := by rw [← mem_supp,← mem_supp,he]
  have hc := (same a).mp ha
  have eq (b) : M i a * M j b = M i b * M j a := by
    by_cases hb : M i b ≠ 0
    · exact cross h ha hb hc ((same b).mp hb)
    rw [not_ne_iff.mp hb,not_ne_iff.mp (mt (same b).mpr hb),mul_zero,zero_mul]
  rcases (sign h ha).cases (sign h hc) with e|e
  · left
    ext b
    apply mul_left_cancel₀ ha
    rw [eq,e,mul_comm]
  right
  ext b
  apply mul_left_cancel₀ ha
  rw [Pi.neg_apply,mul_neg,eq,e,mul_neg,neg_neg,mul_comm]

/-- The doubletons would give a determinant of magnitude two because
each agrees with the full row up to sign on its support. -/
theorem forbidden (h : M.IsTotallyUnimodular) {x y z t : ι}
    (hx : supp M x = {1,2}) (hy : supp M y = {0,2})
    (hz : supp M z = {0,1}) (ht : supp M t = univ) : False := by
  have X : M x 0 = 0 := by simpa [supp] using (show 0 ∉ supp M x by rw [hx];decide)
  have Y : M y 1 = 0 := by simpa [supp] using (show 1 ∉ supp M y by rw [hy];decide)
  have Z : M z 2 = 0 := by simpa [supp] using (show 2 ∉ supp M z by rw [hz];decide)
  have T (a) : M t a ≠ 0 := mem_supp.mp (by rw [ht];simp)
  have xa : M x 1 ≠ 0 := mem_supp.mp (by rw [hx];decide)
  have xb : M x 2 ≠ 0 := mem_supp.mp (by rw [hx];decide)
  have ya : M y 2 ≠ 0 := mem_supp.mp (by rw [hy];decide)
  have yb : M y 0 ≠ 0 := mem_supp.mp (by rw [hy];decide)
  have za : M z 0 ≠ 0 := mem_supp.mp (by rw [hz];decide)
  have zb : M z 1 ≠ 0 := mem_supp.mp (by rw [hz];decide)
  have eq : M x 1 * M y 2 * M z 0 = M x 2 * M y 0 * M z 1 := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (T 2) (T 0)) (T 1))
    calc
      _ = (M x 1 * M t 2) * (M y 2 * M t 0) * (M z 0 * M t 1) := by ring
      _ = _ := by rw [cross h xa xb (T _) (T _),cross h ya yb (T _) (T _),
          cross h za zb (T _) (T _)]; ring
  have hd := abs_le.mp (minor h ![x,y,z] id)
  simp only [det_fin_three,submatrix_apply] at hd
  simp [X,Y,Z] at hd
  have hs := ((sign h xa).mul (sign h ya)).mul (sign h za)
  rcases hs with e|e <;> linarith

end Heller

open Heller

theorem heller_three [Fintype ι] (M : Matrix ι (Fin 3) ℤ) (h : M.IsTotallyUnimodular)
    (hn : ∀ i, M i ≠ 0) (hd : ∀ i j, i ≠ j → M i ≠ M j ∧ M i ≠ -M j) :
    Fintype.card ι ≤ 6 := by
  have inj : Injective (supp M) := by
    intro i j e
    by_contra hij
    exact (support_eq h (hn i) e).elim (hd i j hij).1 (hd i j hij).2
  let A := univ.image (supp M)
  let B := (univ : Finset (Finset (Fin 3))).erase ∅
  have sub : A ⊆ B := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    refine mem_erase.mpr ⟨fun e ↦ hn i ?_,mem_univ _⟩
    ext a
    by_contra ha
    have hm := mem_supp.mpr (show M i a ≠ 0 from ha)
    simp [e] at hm
  have strict : A ⊂ B := by
    refine ⟨sub,fun rev ↦ ?_⟩
    obtain ⟨x,_,hx⟩ := mem_image.mp (rev (show {1,2} ∈ B by decide))
    obtain ⟨y,_,hy⟩ := mem_image.mp (rev (show {0,2} ∈ B by decide))
    obtain ⟨z,_,hz⟩ := mem_image.mp (rev (show {0,1} ∈ B by decide))
    obtain ⟨t,_,ht⟩ := mem_image.mp (rev (show univ ∈ B by decide))
    exact forbidden h hx hy hz ht
  have lt := card_lt_card strict
  rw [show A.card = Fintype.card ι from (card_image_of_injective _ inj).trans card_univ,
    show B.card = 7 by decide] at lt
  omega

end GroupOptimization.TrimodularIP.Representatives
