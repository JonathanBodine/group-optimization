import GeneralDeltaChallenges.RelationTests
import GeneralDeltaIP.GroupExchange.Update
import GeneralDeltaIP.GroupExpose.Results

/-! # Testing a family of readings with exterior pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

open Wing

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x y : Bits (E ⊕ M)}
    {z : Bits M} {d e : E} {a b : M} {i j : I} {F G : Set M}
    {D Z : Set E} {P Q : E → Set M}

theorem mem_pinned : x ∈ pinned T Z ↔ x ∈ T ∧ ∀ d ∈ Z, x (.inl d) = 0 := by
  rw [pinned,mem_center_iff]
  refine and_congr_right fun _ ↦ ⟨fun h d hd ↦ h _ ⟨d,hd,rfl⟩,?_⟩
  rintro h _ ⟨e,he,rfl⟩
  exact h e he

variable [Fintype M]

theorem mem_tests :
    z ∈ tests T D Z P ↔ ∃ x ∈ pinned T Z, ∀ d ∈ D, residual d (P d) x = parity (P d) z :=
  Iff.rfl

theorem blank_eq (T : Rel E M) (D Z : Set E) (P : E → Set M) :
    tests T D Z P = tests T {d ∈ D | P d ≠ ∅} (Z ∪ {d ∈ D | P d = ∅}) P := by
  ext z
  rw [mem_tests,mem_tests]
  constructor
  · rintro ⟨x,hx,read⟩
    obtain ⟨ht,zero⟩ := mem_pinned.mp hx
    refine ⟨x,mem_pinned.mpr ⟨ht,?_⟩,fun d hd ↦ read d hd.1⟩
    rintro e (he|⟨he,eq⟩)
    · exact zero e he
    simpa only [eq,residual_apply,parity_empty,add_zero] using read e he
  rintro ⟨x,hx,read⟩
  obtain ⟨ht,zero⟩ := mem_pinned.mp hx
  refine ⟨x,mem_pinned.mpr ⟨ht,fun d hd ↦ zero d (.inl hd)⟩,fun d hd ↦ ?_⟩
  by_cases eq : P d = ∅
  · rw [eq,residual_apply,zero d (.inr ⟨hd,eq⟩),zero_add,parity_empty,parity_empty]
  exact read d ⟨hd,eq⟩

theorem Valid.typed (v : Valid L g D Z P) (hd : d ∈ D) : Typed L g d (P d) := by
  obtain ⟨k,lit⟩ := v.2 d hd
  exact ⟨lit.2,.inr ⟨k,lit.1⟩⟩

theorem Valid.clear [Fintype I] (v : Valid L g D Z P) (grp : Grouped T L s r g C)
    (all : active L = Set.univ) (hf : proper g i F) (hy : y ∈ pinned T Z) :
    ∃ w ∈ pinned T Z, parity F (marks E M w) = 0 ∧
      ∀ e ∈ D, residual e (P e) w = residual e (P e) y := by
  obtain ⟨a,ha⟩ := hf.1
  obtain ⟨b,hb,nb⟩ := Set.not_subset.mp hf.2.2
  obtain ⟨u,sw⟩ := grp.swap all ((show g a = i from hf.2.1 ha).trans (show g b = i from hb).symm)
  have mem : u ∈ pinned T Z :=
    mem_pinned.mpr ⟨grp.le sw.1,fun d hd ↦ v.1 hd u sw.1⟩
  refine ⟨_,(pinned T Z).sub_mem hy ((pinned T Z).smul_mem (parity F (marks E M y)) mem),?_,?_⟩
  · rw [map_sub,map_sub,map_smul,map_smul,sw.2,Regroup.crosses ha nb,
      smul_eq_mul,mul_one,sub_self]
  intro e he
  rw [map_sub,map_smul,reads_iff.mp (v.typed he).1 u sw.1,smul_zero,sub_zero]

end GroupOptimization.GeneralDeltaIP.Relations
