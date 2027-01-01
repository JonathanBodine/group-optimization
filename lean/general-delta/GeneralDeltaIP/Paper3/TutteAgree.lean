import GeneralDeltaIP.Paper3.TutteWitness

/-!
# Agreement of the relative row signs on every ordinary component
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Tutte

open Binary Relations Function Matrix
open Module (finrank)
open scoped Classical


variable {I J K : Type} {A T : Matrix I J ℤ} {B : Matrix I J (ZMod 2)}
    {a b x y : I} {e f c d : J}

theorem sign_abs (s : ℤˣ) : |(s : ℤ)| = 1 := by
  rcases Int.isUnit_iff.mp s.isUnit with h|h <;> rw [h] <;> decide

theorem sign_opposite {s t : ℤˣ} (h : (s : ℤ) ≠ t) : (s : ℤ) = -(t : ℤ) := by
  rcases Int.isUnit_iff.mp s.isUnit with a|a <;>
    rcases Int.isUnit_iff.mp t.isUnit with b|b <;> omega

theorem Fault.impossible [Fintype I] [Fintype J] (h : Fault A e f a b) :
    ¬ Signable (red A) := by
  rintro ⟨T,tu,eq⟩
  have first := h.both.2
  have second := h.both.1
  unfold After at first second
  obtain ⟨s,u,l⟩ := align (tu.submatrix id (rest f)) first
    (congrArg (fun M ↦ M.submatrix id (rest f)) eq)
  obtain ⟨t,v,r⟩ := align (tu.submatrix id (rest e)) second
    (congrArg (fun M ↦ M.submatrix id (rest e)) eq)
  let p (i) : ZMod 2 := if (s i : ℤ) = t i then 0 else 1
  have agree (i j) (off : j ∈ ordinary e f) (nz : red A i j ≠ 0) :
      (s i : ℤ) = t i ↔ (u ⟨j,off.2⟩ : ℤ) = v ⟨j,off.1⟩ := by
    have neq : T i j ≠ 0 := by
      intro z
      rw [← eq,red_apply,z,Int.cast_zero] at nz
      contradiction
    have cross : (s i : ℤ) * T i j * u ⟨j,off.2⟩ = t i * T i j * v ⟨j,off.1⟩ :=
      (l i ⟨j,off.2⟩).symm.trans (r i ⟨j,off.1⟩)
    constructor
    · intro same
      rw [same] at cross
      exact mul_left_cancel₀ (mul_ne_zero (Units.ne_zero _) neq) cross
    intro same
    rw [same] at cross
    exact mul_right_cancel₀ neq (mul_right_cancel₀ (Units.ne_zero _) cross)
  have fixed : Fixed (red A) (ordinary e f) p := by
    intro j hj i hi l hl
    simp only [p,agree i j hj hi,agree l j hj hl]
  have match_sign : (s a : ℤ) * t b = t a * s b := by
    have pa := h.linked p fixed
    by_cases eq : (s a : ℤ) = t a
    · have bb : (s b : ℤ) = t b := by simpa [p,eq] using pa
      rw [eq,bb]
    have bb : (s b : ℤ) ≠ t b := by simpa [p,eq] using pa
    rw [sign_opposite eq,sign_opposite bb,neg_mul,mul_neg]
  let U : ℤˣ := u ⟨e,h.ne⟩
  let V : ℤˣ := v ⟨f,h.ne.symm⟩
  have left (i : I) : A i e = s i * T i e * U := l i ⟨e,h.ne⟩
  have right (i : I) : A i f = t i * T i f * V := r i ⟨f,h.ne.symm⟩
  have bd : box A a b e f = ((s a : ℤ) * t b * U * V) * box T a b e f := by
    unfold box
    rw [left,left,right,right]
    linear_combination ((U : ℤ) * V * T a f * T b e) * match_sign
  have det := (Polyhedra.sign_iff_abs_le _).mp
    ((isTotallyUnimodular_iff T).mp tu 2 ![a,b] ![e,f])
  rw [det_fin_two] at det
  have bad := h.bad
  rw [bd,abs_mul,abs_mul,abs_mul,abs_mul,sign_abs,sign_abs,sign_abs,sign_abs,
    one_mul,one_mul,one_mul,one_mul] at bad
  exact bad.not_ge det

theorem Fault.remove_column [Fintype I] [Fintype J] (h : Fault A e f a b)
    (safe : Safe (red A)) (off : d ∈ ordinary e f) :
    ¬ Linked (red A) (ordinary e f \ {d}) a b := by
  intro linked
  let g : Away d := ⟨e,Ne.symm off.1⟩
  let k : Away d := ⟨f,Ne.symm off.2⟩
  have sub : Fault (A.submatrix id (rest d)) g k a b := by
    refine ⟨fun eq ↦ h.ne (congrArg Subtype.val eq),⟨?_,?_⟩,h.bad,?_⟩
    · exact h.both.1.sub id (rest d ∘ rest g) (fun j same ↦ j.property (Subtype.ext same))
    · exact h.both.2.sub id (rest d ∘ rest k) (fun j same ↦ j.property (Subtype.ext same))
    intro p col
    refine linked p ?_
    rintro j ⟨hj,nj⟩
    exact col ⟨j,nj⟩ ⟨fun eq ↦ hj.1 (congrArg Subtype.val eq),
      fun eq ↦ hj.2 (congrArg Subtype.val eq)⟩
  exact sub.impossible ((safe _ .base).2 d)

theorem Fault.remove_row [Fintype I] [Fintype J] (h : Fault A e f a b)
    (safe : Safe (red A)) (ax : a ≠ x) (bx : b ≠ x) :
    ¬ Linked ((red A).submatrix (rest x) id) (ordinary e f) ⟨a,ax⟩ ⟨b,bx⟩ := by
  intro linked
  have sub : Fault (A.submatrix (rest x) id) e f ⟨a,ax⟩ ⟨b,bx⟩ := by
    refine ⟨h.ne,⟨?_,?_⟩,h.bad,linked⟩
    · exact h.both.1.sub (rest x) (rest e) (fun j ↦ j.property)
    · exact h.both.2.sub (rest x) (rest f) (fun j ↦ j.property)
  exact sub.impossible ((safe _ .base).1 x)

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3
