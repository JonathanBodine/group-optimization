import GeneralDeltaIP.Paper3.TutteColors
import GeneralDeltaIP.Paper3.TutteSchur

/-!
# Reducing a signing obstruction to a bad square with connected rows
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


def box (A : Matrix I J ℤ) (a b : I) (e f : J) :=
  A a e * A b f - A a f * A b e

structure Fault (A : Matrix I J ℤ) (e f : J) (a b : I) : Prop where
  ne : e ≠ f
  both : Both A e f
  bad : 1 < |box A a b e f|
  linked : Linked (red A) (ordinary e f) a b

theorem Fault.distinct (h : Fault A e f a b) : a ≠ b := by
  rintro rfl
  have := h.bad
  simp [box,mul_comm] at this

theorem linked_rows (h : Both A e f) (ne : e ≠ f)
    (ctl : Controls (red A) (ordinary e f)) (bad : 1 < |box A a b e f|) :
    Linked (red A) (ordinary e f) a b := by
  have lim (i j : I) : |A i e * A j f| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (h.small ne i e) (h.small ne j f) (abs_nonneg _) (by decide)).trans
      (by decide)
  unfold box at bad
  have u : A a e ≠ 0 := by
    intro eq
    rw [eq,zero_mul,zero_sub,abs_neg,mul_comm] at bad
    exact bad.not_ge (lim b a)
  have v : A b e ≠ 0 := by
    intro eq
    rw [eq,mul_zero,sub_zero] at bad
    exact bad.not_ge (lim a b)
  exact fun p hp ↦ ctl p hp e (Set.mem_univ _) a ((h.bit ne a e).not.mpr u)
    b ((h.bit ne b e).not.mpr v)

theorem pivot_fault [Fintype I] [Fintype J] (h : Both A e f) (ne : e ≠ f)
    (ctl : Controls (red A) (ordinary e f))
    {n : ℕ} (u : Fin n → I) (v : Fin n → J) (hu : Injective u) (hv : Injective v)
    (bad : 1 < |(A.submatrix u v).det|) :
    ∃ T : Matrix I J ℤ, Pivots (red A) (red T) ∧ ∃ a b, Fault T e f a b := by
  induction n generalizing A with
  | zero => simp at bad
  | succ n ih =>
    by_cases lt : 2 < n+1
    · obtain ⟨i,j,off,off',unit⟩ := choose_unit h ne hv lt bad
      let T := pivot A (u i) (v j)
      have nz : red A (u i) (v j) ≠ 0 := by
        rw [Ne,h.bit ne]
        intro eq
        rw [eq,abs_zero] at unit
        contradiction
      have ctl' : Controls (red T) (ordinary e f) := by
        unfold T
        rw [red_pivot]
        exact ctl.pivot nz ⟨off,off'⟩
      have smaller : 1 < |(T.submatrix (u ∘ i.succAbove) (v ∘ j.succAbove)).det| := by
        change 1 < |((pivot A (u i) (v j)).submatrix u v |>.submatrix i.succAbove j.succAbove).det|
        rw [pivot_sub A hu hv,det_pivot _ i j unit]
        exact bad
      obtain ⟨X,ps,hx⟩ := ih (h.pivot unit off off') ctl' _ _
        (hu.comp Fin.succAbove_right_injective) (hv.comp Fin.succAbove_right_injective) smaller
      refine ⟨X,?_,hx⟩
      have p : Pivots (red A) (red T) := by
        unfold T
        rw [red_pivot]
        exact Pivots.step .base nz
      exact p.trans ps
    have n1 : n = 1 := by
      cases n with
      | zero =>
        rw [det_fin_one, submatrix_apply] at bad
        exact False.elim (bad.not_ge (h.small ne _ _))
      | succ n => omega
    subst n
    have occurs {d} (drop : After A d) : v 0 = d ∨ v 1 = d := by
      by_contra! miss
      have tu := drop.sub u v (by intro j; fin_cases j; exact miss.1; exact miss.2)
      have det := (isTotallyUnimodular_iff _).mp tu 2 id id
      rw [submatrix_id_id] at det
      exact bad.not_ge ((Polyhedra.sign_iff_abs_le _).mp det)
    have high : 1 < |box A (u 0) (u 1) e f| := by
      rw [det_fin_two] at bad
      simp only [submatrix_apply] at bad
      rcases occurs h.1 with left|left <;> rcases occurs h.2 with right|right
      · exact (ne (left.symm.trans right)).elim
      · rw [left,right] at bad
        exact bad
      · rw [left,right,← neg_sub,abs_neg] at bad
        exact bad
      exact (ne (left.symm.trans right)).elim
    exact ⟨A,.base,u 0,u 1,ne,h,high,linked_rows h ne ctl high⟩

theorem expose [Fintype I] [Fintype J] (wide : Fintype.card I ≤ Fintype.card J)
    (safe : Safe B) (bad : ¬ Signable B) :
    ∃ (A : Matrix I J ℤ) (e f : J) (a b : I), Safe (red A) ∧ Fault A e f a b := by
  obtain ⟨e,f,ne,ctl⟩ := choose_pair wide bad
  obtain ⟨A,rfl,h⟩ := glue ne ((safe _ .base).2 e) ((safe _ .base).2 f)
  have no : ¬ A.IsTotallyUnimodular := fun tu ↦ bad ⟨A,tu,rfl⟩
  unfold IsTotallyUnimodular at no
  push Not at no
  obtain ⟨n,u,v,hu,hv,det⟩ := no
  obtain ⟨T,piv,a,b,fault⟩ :=
    pivot_fault h ne ctl u v hu hv (lt_of_not_ge (mt (Polyhedra.sign_iff_abs_le _).mpr det))
  exact ⟨T,e,f,a,b,safe.pivots piv,fault⟩

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3
