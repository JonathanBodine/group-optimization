import GeneralDeltaIP.AstraSystems.Summand
import GeneralDeltaIP.AstraBoxes.Theorem

/-! # Theorem 18.2. Discover coordinate summands, solve and combine their label tables. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open PortSign PortMinor Paper.S6 Gain.Reading
open GroupConstrainedIP.Certificates TrimodularIP.Program

variable {n h t s r q : ℕ} {F : Frame n}
    {M : Matrix (Fin h) (Fin n) ℤ} {P : Matrix (Fin t) (Fin n) ℤ}


theorem stack_form (M : Matrix (Fin h) (Fin n) ℤ) (P : Matrix (Fin t) (Fin n) ℤ) (p : Bool) :
    (if p then LinearMap.ker (overQ (combine M P)).mulVecLin else Cap.rowSpace (combine M P)) =
      polar p (Cap.rowSpace M ⊔ Cap.rowSpace P) := by
  rw [← combine_space]
  cases p
  · rfl
  exact (Cap.dual_rowSpace _).symm

theorem components {I : RawBox} {A : Frame I.n} {p : Bool} {g : ℕ}
    (ok : Coupled A) (pack : ComponentBound A q) (eq : I.space = polar p A.space)
    (group : I.L.m ≤ g) : LocalCap I.normal (2^q) g := by
  refine ⟨I.convert_ok.1,group,?_⟩
  rw [I.normal_space,eq]
  intro j
  obtain ⟨i,hi,_⟩ := ok.partition j
  obtain ⟨V,b,c,r⟩ := Portion.choose pack i
  exact ⟨Portion.coords A V,mem_biUnion.mpr ⟨i,b,hi⟩,
    Portion.summand ok c p,Portion.projection ok c r ⟨i,b⟩ p⟩

theorem whole : Whole := by
  intro g q hg
  let Ω := {I : RawBox // I.L.m ≤ g ∧ LocalCap I.normal (2^q) g}
  let I : Ω → RawBox := Subtype.val
  let N := fun i ↦ (I i).n + (I i).m
  let src := fun i ↦ (I i).input
  have hw := RawBox.words (U := I) (g := g) Small.base (fun i ↦ i.2.1)
  let E := make N src hw
  have arg : Act E src := Act.arg _ rfl
  have input := RawBox.convertAct (U := I) arg
  have size : Time E.N (fun i ↦ (I i).n) := Small.base.mono fun i ↦ Nat.le_add_right _ _
  obtain ⟨_,_,_,r⟩ := localCapSolver (2^q) g (Nat.one_le_pow _ _ (by decide)) hg
  obtain ⟨out,hout,ok⟩ := subroutine input size fun i ↦ r _ i.2.2
  obtain ⟨a,d,b,run⟩ := Act.finish (N := N) (src := src) (h := hw)
    (accept := fun i y ↦ ∃ x, y = .ipAnswer x ∧ (I i).Correct x) hout (fun i ↦ by
      obtain ⟨x,he,hx⟩ := ok i
      exact ⟨x,he,((I i).correct x).mp hx⟩)
  exact ⟨a,d,b,fun J _ _ k l e h ↦ run ⟨J,h,components k l e h⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Systems
