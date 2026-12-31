import GeneralDeltaChallenges.PartialDeviceAlign
import GeneralDeltaIP.Binary.Projection
import GeneralDeltaIP.Replication.Read

/-! # Aligning the retained coordinates in both polarities -/

namespace GroupOptimization.GeneralDeltaIP.PartialDevice

open Binary Relations Replication
open scoped Classical

variable {E I F : Type}

theorem dual_copies_equiv [Fintype E] [Fintype F] (Z : Space F) (e : E ≃ F) :
    dual (copies Z e) = copies (dual Z) e := by
  have dot (x y : Bits F) : read (ZMod 2) e x ⬝ᵥ read (ZMod 2) e y = x ⬝ᵥ y :=
    e.sum_comp (fun i ↦ x i * y i)
  ext z
  constructor
  · intro hz
    have eq : read (ZMod 2) e (z ∘ e.symm) = z := funext fun i ↦ congrArg z (e.symm_apply_apply i)
    refine ⟨_,mem_dual.mpr ?_,eq⟩
    intro x hx
    rw [← dot,eq]
    exact mem_dual.mp hz _ ⟨x,hx,rfl⟩
  rintro ⟨y,hy,rfl⟩
  apply mem_dual.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (dot x y).trans (mem_dual.mp hy x hx)

private theorem embed_mem (U : Space E) (S : Set E) (x : Bits S) :
    embed S x ∈ U ↔ x ∈ sectionSpace U S := by
  rw [mem_sectionSpace]
  constructor
  · intro h
    exact ⟨embed S x,h,funext fun i ↦ dite_eq_right (show i.val ∉ S from i.property),
      funext fun i ↦ dite_eq_left i.property⟩
  rintro ⟨y,hy,zero,rfl⟩
  suffices embed S (restrictCoords (ZMod 2) S y) = y by rwa [this]
  funext i
  by_cases hi : i ∈ S
  · exact dite_eq_left hi
  exact (dite_eq_right hi).trans (congrFun zero ⟨i,hi⟩).symm

/-- Testing a word supported entirely on the right uses exactly the
right coordinates of the dual space. -/
private theorem right_mem [Fintype E] [Fintype I] (T : Relations.Rel I E) (x : Bits E) :
    Sum.elim (0 : Bits I) x ∈ T ↔ x ∈ dual ((dual T).map (marks I E)) := by
  have dot (y : Bits (I ⊕ E)) : y ⬝ᵥ Sum.elim (0 : Bits I) x = marks I E y ⬝ᵥ x := by
    rw [dotProduct,Fintype.sum_sum_type]
    change phys I E y ⬝ᵥ 0 + marks I E y ⬝ᵥ x = _
    rw [dotProduct_zero,zero_add]
  conv_lhs => rw [← dual_dual T]
  constructor
  · intro h
    apply mem_dual.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact (dot y).symm.trans (mem_dual.mp h y hy)
  intro h
  exact mem_dual.mpr fun y hy ↦ (dot y).trans (mem_dual.mp h _ ⟨y,hy,rfl⟩)

theorem align : Align := by
  intro E I F _ _ _ U S Z j e agree
  have proj (W : Space F) : (copies W e).map (marks I S) = copies W j := by
    change copies (copies W e) Sum.inr = _
    rw [copies_comp,show e ∘ Sum.inr = j from funext agree]
  have sections : (∀ x : Bits S, Sum.elim (0 : Bits I) x ∈ copies Z e ↔ embed S x ∈ U) ↔
      project (dual U) S = copies (dual Z) j := by
    simp only [right_mem,dual_copies_equiv,proj,embed_mem]
    have eq : dual (project (dual U) S) = sectionSpace U S := by rw [dual_project,dual_dual]
    rw [← eq]
    constructor
    · intro h
      simpa using congrArg dual (SetLike.ext fun x ↦ (h x).symm)
    intro h x
    rw [h]
  rw [Shares,proj,sections,eq_comm (a := copies Z j)]
  rfl

end GroupOptimization.GeneralDeltaIP.PartialDevice
