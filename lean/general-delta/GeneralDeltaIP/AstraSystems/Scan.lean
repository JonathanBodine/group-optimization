import GeneralDeltaIP.AstraSystems.Family

/-! # Lemma 3.3. Linear scan of the explicitly encoded leaves. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open Approx


variable {n : ℕ}

namespace Bundle

variable {S T : Bundle n} {P Q : Factor n} {out : Fin n → Value}


theorem chosen (P : Factor n) (b : Bool) (i : Fin n) (y : Value) :
    (scan b i.val P.data).1 = some y ↔
      (P.p = b ∧ ∀ j ∈ P.carrier, i ≤ j) ∧ P.data = y := by
  have test : ((List.finRange n).all fun j ↦
      decide (i.val ≤ j.val) || (match Value.bit (decide (j ∈ P.carrier)) with
        | .bit true => false | _ => true)) = true ↔ ∀ j ∈ P.carrier, i ≤ j := by
    rw [List.all_eq_true]
    constructor
    · intro h j hj
      simpa [hj] using h j (by simp)
    intro h j _
    by_cases hj : j ∈ P.carrier
    · simp [show i.val ≤ j.val from h j hj]
    simp [hj]
  simp only [Factor.data,sheet,Value.mask,scan]
  split
  · rename_i h
    obtain ⟨e,f⟩ := Bool.and_eq_true _ _ |>.mp h
    rw [Option.some.injEq]
    exact ⟨fun h ↦ ⟨⟨(eq_of_beq e).symm,test.mp f⟩,h⟩,And.right⟩
  rename_i h
  have ne : ¬(P.p = b ∧ ∀ j ∈ P.carrier, i ≤ j) := fun z ↦
    h ((Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr z.1.symm,test.mpr z.2⟩)
  simp only [ne,false_and,reduceCtorEq]

theorem unique (g : Good out S) (b : Bool) (P : Factor n) (h : P ∈ S.side b) :
    ∃! i : Fin n, i ∈ P.carrier ∧ (scan b i.val (out i)).1 = some P.data := by
  obtain ⟨m,p⟩ := mem_filter.mp h
  have pos : P.carrier.Nonempty :=
    ⟨_,in_carrier.mpr ⟨⟨0,(g.legal P m).1⟩,rfl⟩⟩
  have e := P.carrier.min'_mem pos
  refine ⟨_,⟨e,?_⟩,?_⟩
  · rw [g.record P m _ e,chosen]
    exact ⟨⟨p,fun _ a ↦ P.carrier.min'_le _ a⟩,rfl⟩
  rintro j ⟨a,z⟩
  rw [g.record P m _ a,chosen] at z
  exact le_antisymm (z.1.2 _ e) (P.carrier.min'_le _ a)

theorem recover (g : Good out S) (all : S.support = univ) (b : Bool) (i : Fin n)
    (y : Value) (hy : (scan b i.val (out i)).1 = some y) :
    ∃ P ∈ S.side b, i ∈ P.carrier ∧ y = P.data := by
  obtain ⟨P,hP,hi⟩ := in_support.mp (show i ∈ S.support by simp [all])
  rw [g.record P hP i hi,chosen] at hy
  exact ⟨P,mem_filter.mpr ⟨hP,hy.1.1⟩,hi,hy.2.symm⟩

theorem work (g : Good out S) (all : S.support = univ) (b : Bool) :
    (∑ i : Fin n, (scan b i.val (out i)).2) ≤ (Value.vec n out).words := by
  rw [Value.words]
  have h : ∀ i : Fin n, (scan b i.val (out i)).2 ≤ (out i).words := by
    intro i
    obtain ⟨P,m,v⟩ := in_support.mp (show i ∈ S.support by simp [all])
    rw [g.record P m i v]
    simp only [Factor.data,sheet,Value.mask,scan,Value.words,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one]
    omega
  have := sum_le_sum (s := univ) (fun i _ ↦ h i)
  omega

end Bundle

end GroupOptimization.GeneralDeltaIP.Astra.Systems
