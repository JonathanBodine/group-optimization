import GeneralDeltaIP.AstraPlanar.Thin
import GeneralDeltaIP.AstraPlanar.Visits
import GeneralDeltaIP.AstraBalance.Charges

/-! # Signed proximity with rational step charges (12.4) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open GroupOptimization.GeneralDeltaIP.Flow Flow.Tables Flow.Tables.Instance GainGraphs
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Flow.Tables.Instance G}
  {y z : J.Word} {I : Type} {D : J.Series I} {S T : Finset I}

open Paper.S6.Compact

/-- Restrict an offer to one slot. The other entries cannot change
because an entry is determined by its trace and label. -/
theorem perTable (h : D.Offered) (r : D.Reaches T y) (i : Fin J.s) :
    (J.T i).c (y i) - (J.T i).c (J.x i) ≤ portion D.slot D.pay T i := by
  let V := T.filter fun l ↦ D.slot l = i
  obtain ⟨w,b,c,le⟩ := h V
  have split {A : Type} [AddCommMonoid A] (f : I → A) (j : Fin J.s) :
      portion D.slot f V j = if j = i then portion D.slot f T j else 0 := by
    unfold Instance.portion V
    rw [sum_filter]
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl]
      refine sum_congr rfl fun l _ ↦ ?_
      split <;> rfl
    rw [ite_eq_right e]
    refine sum_eq_zero fun l _ ↦ ?_
    by_cases u : D.slot l = i
    · simp [u,Ne.symm e]
    simp [u]
  have equal : w i = y i := by
    apply (J.T i).distinct
    apply Prod.ext
    · apply (sub_left_inj (a := (J.T i).q (J.x i))).mp
      exact (b i).trans ((split D.step i).trans ((ite_eq_left rfl).trans (r.1 i).symm))
    apply (sub_left_inj (a := (J.T i).h (J.x i))).mp
    exact (c i).trans ((split D.gain i).trans ((ite_eq_left rfl).trans (r.2.1 i).symm))
  have rest (j : Fin J.s) (ne : j ≠ i) : w j = J.x j := by
    apply (J.T j).distinct
    apply Prod.ext
    · exact sub_eq_zero.mp ((b j).trans ((split D.step j).trans (ite_eq_right ne)))
    exact sub_eq_zero.mp ((c j).trans ((split D.gain j).trans (ite_eq_right ne)))
  unfold cost at le
  rw [← sum_sub_distrib, sum_eq_single i] at le
  · rw [equal] at le
    simpa only [V, sum_filter, Instance.portion] using le
  · intro j _ ne
    rw [rest j ne, sub_self]
  · simp

theorem exactTable (h : D.Tight S z) (i : Fin J.s) :
    (J.T i).c (z i) - (J.T i).c (J.x i) = portion D.slot D.pay S i := by
  have b := Finset.sum_eq_sum_iff_of_le (s := univ)
    (fun j _ ↦ perTable h.offered h.looks j)
  refine b.mp ?_ i (mem_univ _)
  rw [sum_sub_distrib, total_portions]
  exact h.exactCost

theorem signedProximity : SignedProximity := by
  refine ⟨nativeExchange,?_⟩
  intro G _ _ J ex placed opt target
  let d := fun i ↦ 3*(J.T i).size + 1
  let m := univ.sup d
  let g := Fintype.card G
  let a : ℤ := dilation (27*g) m
  have pos : 0 < a := by unfold a; exact_mod_cast dilation_pos (27*g) m
  let K : Flow.Tables.Instance G := {J with T := fun i ↦ Balance.scale (J.T i) a}
  have p (i) : (K.T i).Exchange := Balance.uniform (ex i)
    (le_sup (f := d) (mem_univ i)) le_rfl
  have eq (w : J.Word) : cost K.T w = a * cost J.T w := by
    simp only [cost,K,Balance.scale,mul_sum]
  have best (w : K.Word) (e : total K.A K.T w = total K.A K.T K.x) :
      cost K.T K.x ≤ cost K.T w := by
    exact (eq J.x).trans_le ((mul_le_mul_of_nonneg_left (opt w e) pos.le).trans_eq (eq w).symm)
  obtain ⟨I,D,S,z,h⟩ := thinMoves (J := K) p best target
  have matchSite : ∀ j k, K.A j k = none → ∀ w, K.move j w k = 0 := placed
  have few := decompose matchSite h
  let R : J.Series I := ⟨D.slot,D.step,D.gain,D.pay⟩
  have lists : StepLists R S z := by
    refine ⟨a,pos,?_,?_⟩
    · intro U _
      obtain ⟨w,r⟩ := h.offered U
      refine ⟨w,r.1,r.2.1,fun i ↦ ?_⟩
      rw [mul_sub]
      exact perTable h.offered r i
    intro i
    rw [mul_sub]
    exact exactTable h i
  refine ⟨z,⟨h.best.1,?_⟩,⟨I,R,S,h.directions,h.looks.1,h.looks.2.1,lists,few⟩,
    fun i k ↦ (change_bound matchSite h few i k).1,
    fun u i k ↦ (change_bound matchSite h few i k).2 u⟩
  intro w e
  exact (mul_le_mul_iff_right₀ pos).mp
    ((eq z).symm.trans_le ((h.best.2 w e).trans_eq (eq w)))

end GroupOptimization.GeneralDeltaIP.Astra.Planar
