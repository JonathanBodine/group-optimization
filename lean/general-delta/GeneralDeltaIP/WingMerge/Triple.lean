import GeneralDeltaIP.WingMerge.Compatible
import GeneralDeltaIP.WingTriple.Results

/-! # A fourth label supplies the missing direction of a triple -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} {U V : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {P : Set ι → Prop} {D I R X K : Set ι}

theorem third_sum {i j l k : ι} (shape : X = {i,j,l}) (hi : ∀ x ∈ U, x i = 0)
    (hk : ∀ x ∈ U, x k = x j + x l) : Sums U X Set.univ := by
  rintro m hm n hn ⟨x,_,ne⟩
  rw [shape] at hm hn
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm hn
  rcases hm with hm | hm | hm <;> rcases hn with hn | hn | hn <;>
    rw [hm,hn] at ne ⊢
  · exact (ne rfl).elim
  · exact ⟨j,Set.mem_univ _,fun y hy ↦ by rw [hi y hy,zero_add]⟩
  · exact ⟨l,Set.mem_univ _,fun y hy ↦ by rw [hi y hy,zero_add]⟩
  · exact ⟨j,Set.mem_univ _,fun y hy ↦ by rw [hi y hy,add_zero]⟩
  · exact (ne rfl).elim
  · exact ⟨k,Set.mem_univ _,hk⟩
  · exact ⟨l,Set.mem_univ _,fun y hy ↦ by rw [hi y hy,add_zero]⟩
  · exact ⟨k,Set.mem_univ _,fun y hy ↦ (hk y hy).trans (add_comm _ _)⟩
  exact (ne rfl).elim

variable [Fintype ι]

theorem spare {A : Set R} (hn : Nat.card X = 3) (hm : 4 ≤ Nat.card A) :
    ∃ j ∈ A, j.val ∉ X := by
  by_contra! h
  let f : A → X := fun j ↦ ⟨j.val.val,h _ j.property⟩
  have hi : Injective f := fun _ _ he ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : X → ι) he))
  have := Nat.card_le_card_of_injective f hi
  omega

theorem triple_base (h3 : ThreeConnected U) (ha : Active U X)
    (hn : Nat.card X = 3) (hg : PrivateGain U I X) :
    (∀ i ∈ X, i ∉ I) ∧ X.indicator (1 : ι → ZMod 2) ∈ center U I := by
  have hoff : ∀ i ∈ X, i ∉ I := by
    intro i hi hi'
    have hcard := (Triple.ranks ha hn).2
    have hpos : 0 < Nat.card ↥(X ∩ I) := by
      rw [Nat.card_coe_set_eq]
      exact (Set.ncard_pos (X ∩ I).toFinite).mpr ⟨i,hi,hi'⟩
    unfold PrivateGain at hg
    omega
  have hm : (1 : X → ZMod 2) ∈ sectionSpace U X := by
    rw [(triple_section h3 ha hn).2]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨x,hx,hzero,hone⟩ := mem_sectionSpace.mp hm
  have he : X.indicator (1 : ι → ZMod 2) = x := by
    funext i
    by_cases hi : i ∈ X
    · rw [Set.indicator_of_mem hi]
      exact (congrFun hone ⟨i,hi⟩).symm
    rw [Set.indicator_of_notMem hi]
    exact (congrFun hzero ⟨i,hi⟩).symm
  rw [he]
  exact ⟨hoff,hx,LinearMap.mem_ker.mpr (funext fun i ↦
    congrFun hzero ⟨i,fun hi ↦ hoff i hi i.property⟩)⟩

theorem triple_supply {A : Set R} (h3 : ThreeConnected U) (ha : Active U X)
    (hn : Nat.card X = 3) (hg : PrivateGain U I X)
    (hr : Simplifies (center U I) R) (hm : 4 ≤ Nat.card A)
    (hl : ∀ k ∈ A, Reads (center U I) X (LinearMap.proj k.val)) :
    ∃ i ∈ X, Private U X {i} ∧ Sums (center U (mergePins I X {i})) X Set.univ ∧
      X.indicator (1 : ι → ZMod 2) ∈ center U I := by
  obtain ⟨hoff,h1⟩ := triple_base h3 ha hn hg
  obtain ⟨k,hk,ho⟩ := spare hn hm
  obtain ⟨i,j,l,shape,_,_,_,he⟩ :=
    pair_reading hn h1 k ho (hl k hk) (hr.live k k.property)
  have hi : i ∈ X := shape.symm ▸ Set.mem_insert _ _
  refine ⟨i,hi,triple_pin h3 ha hn i hi,third_sum shape (k := k.val) ?_
    (fun x hx ↦ he x (merge_member hoff hx)),h1⟩
  exact fun x hx ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,Or.inl ⟨hi,rfl⟩⟩

end GroupOptimization.GeneralDeltaIP.Wing
