import GeneralDeltaIP.TestPivot.Equality

/-! # Residuals at unpaired tests vanish in a minimal failure -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

open Wing

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x y : Bits (E ⊕ M)}
    {z : Bits M} {d e : E} {a b : M} {i j : I} {F G : Set M}
    {D Z : Set E} {P Q : E → Set M}

variable [Fintype M]

theorem pivot_valid (v : Valid L g D Z P) (hy : y ∈ pinned T Z)
    {g' : M → I} (typed : ∀ e ∈ D, Typed (pivot L y d) g' e (Q e)) :
    Valid (pivot L y d) g' {e ∈ D | Q e ≠ ∅} (Z ∪ {e ∈ D | Q e = ∅}) Q := by
  constructor
  · rintro e (he|⟨he,hq⟩) x hx
    · rcases mem_bump.mp (mem_center_iff.mp hx).1 with h | ⟨u,hu,rfl⟩
      · exact v.1 he _ h
      rw [Pi.add_apply,(mem_pinned.mp hy).2 _ he,v.1 he u hu,add_zero]
    rw [(typed e he).1 x hx,hq,parity_empty]
  rintro e ⟨he,ne⟩
  have h := typed e he
  obtain ⟨i,hi⟩ := h.2.resolve_left ne
  exact ⟨i,hi,h.1⟩

theorem zeroUnpaired : ZeroUnpaired := by
  intro E M I _ _ _ T L s r g C D Z P even mx grp all valid smaller fail d hd i prop unpaired x hx
  by_contra nz
  have lit : Literal L g d i (P d) := ⟨prop,(valid.typed hd).1⟩
  obtain ⟨y,hy,more,hit⟩ := exposeResidual T L grp.sectioned all Z valid.1 d (P d) lit.2 ⟨x,hx,nz⟩
  obtain ⟨j,gr,act⟩ := exchange T L s r g C y d i (P d) even mx grp all more lit hit
  let Q := fun e ↦ changeSet (P e) (P d) (residual e (P e) y)
  have typed : ∀ e ∈ D, Typed (pivot L y d) (transfer g (P d) j) e (Q e) := by
    intro e he
    exact update T L s r g C y d i _ even mx grp all more lit hit j gr act e _
      (valid.typed he) (fun eq ↦ unpaired ⟨e,he,eq⟩)
  obtain ⟨w,hw,clear,same⟩ := valid.clear grp all prop hy
  have eq : tests T D Z P = tests T D Z Q := pivot_tests hw clear same
  have zero : Q d = ∅ := by
    simp [Q,hit,changeSet]
  apply fail
  rw [eq,blank_eq]
  apply smaller _ _ gr act _ _ _ (pivot_valid valid hy typed)
  exact Set.ncard_lt_ncard ⟨fun _ h ↦ h.1,fun sub ↦ (sub hd).2 zero⟩

end GroupOptimization.GeneralDeltaIP.Relations
