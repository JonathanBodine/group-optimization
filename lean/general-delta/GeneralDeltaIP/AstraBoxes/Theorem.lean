import GeneralDeltaIP.AstraBoxes.Format

/-! # Theorem 1.2 and Corollary 1.4. Optimization and least-modulus pricing for both input formats -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Paper.S1 GroupConstrainedIP.Certificates TrimodularIP.Program

namespace RawBox

variable {D g : ℕ} {Ω : Type*} {U : Ω → RawBox} {N : Ω → ℕ}

theorem words (size : Time N (fun i ↦ (U i).n + (U i).m)) (hg : ∀ i, (U i).L.m ≤ g) :
    Time N (fun i ↦ (U i).input.words) := by
  let J : Ω → Center.Data := fun i ↦ ⟨(U i).m, (U i).n, (U i).L,
    ⟨(U i).B, 0, (U i).lower, (U i).upper⟩, (U i).a⟩
  have s : Time N (fun i ↦ (J i).size) :=
    (size.add (.const g)).mono fun i ↦
      Nat.add_le_add (le_of_eq (Nat.add_comm _ _)) (hg i)
  obtain ⟨k,t⟩ := centerInputWords
  have time : Time N (fun i ↦ (J i).input.words) :=
    ((s.add (.const 2)).pow k).mono fun i ↦ by simpa using t (J i) 0 trivial
  refine ((time.add (size.add size)).add (.const 16)).mono fun i ↦ ?_
  simp only [input, J, Center.Data.input, Value.words, Value.integerVector, Value.rats_words]
  omega

end RawBox

theorem boxOptimization : BoxOptimization := by
  intro D g hD hg
  let Ω := {I : RawBox // I.Promised D g}
  let I : Ω → RawBox := Subtype.val
  let N := fun i ↦ (I i).n + (I i).m
  let src := fun i ↦ (I i).input
  have hw := RawBox.words (U := I) (g := g) Small.base (fun i ↦ i.2.2)
  let E := make N src hw
  have arg : Act E src := Act.arg _ rfl
  have input := RawBox.convertAct (U := I) arg
  have size : Time E.N (fun i ↦ (I i).n) := Small.base.mono fun i ↦ Nat.le_add_right _ _
  obtain ⟨q,d,e,r⟩ := boxSolver _ _ hD hg
  obtain ⟨out,hout,ok⟩ := subroutine input size fun i ↦
    r _ (RawBox.promise (I := I i) i.2)
  obtain ⟨p,a,b,run⟩ := Act.finish (N := N) (src := src) (h := hw)
    (accept := fun i y ↦ ∃ x, y = .ipAnswer x ∧ (I i).Correct x) hout (fun i ↦ by
      obtain ⟨x,he,hx⟩ := ok i
      exact ⟨x,he,((I i).correct x).mp hx⟩)
  exact ⟨p,a,b,fun J h ↦ run ⟨J,h⟩⟩

theorem boxPricing : BoxPricing := by
  obtain ⟨-,least,price⟩ := boxAndPricing
  refine ⟨least, fun D hD ↦ ?_⟩
  obtain ⟨R,L,Z,go⟩ := price D hD
  refine ⟨R,L,Z,fun g hg ↦ ?_⟩
  obtain ⟨M,q,d,e,r⟩ := go g hg
  let Ω := {I : RawBox // I.Promised D g}
  let I : Ω → RawBox := Subtype.val
  let N := fun i ↦ (I i).n + (I i).m
  let src := fun i ↦ (I i).input
  have hw := RawBox.words (U := I) (g := g) Small.base (fun i ↦ i.2.2)
  let E := make N src hw
  have arg : Act E src := Act.arg _ rfl
  have input := RawBox.convertAct (U := I) arg
  have size : Time E.N (fun i ↦ (I i).n) := Small.base.mono fun i ↦ Nat.le_add_right _ _
  obtain ⟨out,hout,ok⟩ := subroutine input size fun i ↦
    r _ (RawBox.promise (I := I i) i.2)
  obtain ⟨p,a,b,run⟩ := Act.finish (N := N) (src := src) (h := hw)
    (accept := fun i ↦ (I i).Priced D g R L Z M) (input.snd.snd.fst.pair hout)
    (fun i ↦ ⟨_,_,_, (I i).convert_ok, rfl, ok i⟩)
  exact ⟨M,p,a,b,fun J h ↦ run ⟨J,h⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra
