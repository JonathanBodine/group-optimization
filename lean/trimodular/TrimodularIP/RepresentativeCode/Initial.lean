import TrimodularIP.Toolkit.Initial
import TrimodularIP.Toolkit.SplitMatrix
import TrimodularIP.Program

/-! # Lemma 4.3(a), a valid coloring under the setup hypotheses alone -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open Sites Program GroupConstrainedIP.Certificates Toolkit
namespace Coloring

structure Input where
  m : ℕ
  n : ℕ
  T : Mat ℤ m n
  I : Finset (Fin n)
  p : ℕ
  r : Vec ℤ n
  setup : ColoringSetup (null T) I p r

namespace Input
variable (R : Input)

def source := Value.pair (.integerMatrix R.T)
  (.pair (.mask R.I) (.fractions (integralCost (1 : Vec ℤ R.p))))

theorem setup' : ColoringSetup (image (Resign.project (overQ R.T))) R.I R.p R.r := by
  rw [image_null]
  exact R.setup

def c := Toolkit.initial R.setup'

theorem valid : Valid (null R.T) R.I R.c := by
  have h : Valid (image (Resign.project (overQ R.T))) R.I R.c := Toolkit.initialValid R.setup'
  rw [image_null] at h
  exact h

theorem compute {Ω : Type} {E : Env Ω} {Q : Ω → Input}
    (h : Act E (fun i ↦ (Q i).source)) :
    Act E (fun i ↦ .indices fun j ↦ ((Q i).c j).val) := by
  have hu := seedOfFractions h.snd.snd (fun i ↦ (Q i).setup.pos)
  refine mapAct hu h fun D v ↦ ?_
  have ha : SP D (fun i ↦ .mat (overQ (Q i).T)) := v.fst
  exact initialCodeFor (fun i ↦ (Q i).setup') (Resign.projectProgram ha v.snd.fst.len)
    v.snd.fst.len v.snd.fst v.snd.snd.fst.len

end Input
end Coloring

theorem timedInitial :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ} (T : Mat ℤ m n) (I : Finset (Fin n)) (p : ℕ)
      (r : Vec ℤ n), ColoringSetup (null T) I p r →
      Runs q d e (m+n) (.pair (.integerMatrix T)
        (.pair (.mask I) (.fractions (integralCost (1 : Vec ℤ p)))))
        (fun out ↦ ∃ c : Fin n → Fin p, out = .indices (fun j ↦ (c j).val) ∧ Valid (null T) I c) := by
  let N := fun i : Coloring.Input ↦ i.m + i.n
  let src := Coloring.Input.source
  have h : Time N (fun i ↦ (src i).words) := by
    have hm : Time N Coloring.Input.m := Small.base.mono fun _ ↦ Nat.le_add_right ..
    have hn : Time N Coloring.Input.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
    have hp : Time N Coloring.Input.p := (Small.const 3).mono fun R ↦ by
      have := R.setup.modulus;omega
    have row := (hn.add hn).add (.const 1)
    have mat := ((hm.mul row).add hm).add (.const 1)
    have cnt := (hp.add hp).add (.const 1)
    have cls := (cnt.add cnt).add (.const 1)
    simp only [src,Coloring.Input.source,Value.integerMatrix,Value.words,Value.integerVector,
      Value.rats_words,Value.fractions,Value.mask_words,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul]
    exact (mat.add ((row.add cls).add (.const 1))).add (.const 1)
  let D := make N src h
  have a : Act D src := Act.arg _ rfl
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := h)
    (accept := fun i out ↦ ∃ c : Fin i.n → Fin i.p, out = .indices (fun j ↦ (c j).val) ∧
      Valid (null i.T) i.I c) (Coloring.Input.compute (Q := id) a)
      (fun i ↦ ⟨i.c,rfl,i.valid⟩)
  exact ⟨q,d,e,fun {m n} T I p w hw ↦ r ⟨m,n,T,I,p,w,hw⟩⟩

end GroupOptimization.TrimodularIP.RepresentativeCode
