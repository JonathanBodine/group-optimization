import GeneralDeltaIP.BlockReplace.Join

/-! # Replacing the two families at cost at most twice the budget

Enlarge the replacement by allowing the whole joint projection on H.
The enlargement contains the original space as well. Its excess over
the replacement is at most q. Its excess over the original is at most
2q because the joint section contains both the separate H sections
and the joint L section on disjoint coordinates.
-/

namespace GroupOptimization.GeneralDeltaIP.Block

open Binary Module Finset
open scoped Classical

namespace Replacement

variable {ι : Type} [Fintype ι] {P Q : Space ι} {S T : Set ι}

theorem distance_assemble (B : Space ι) (h : On P S) (g : On Q T)
    (d : Disjoint S T) (sub : P ≤ B) (read : ∀ x ∈ B, T.indicator x ∈ Q)
    {q : ℕ} (left : finrank (ZMod 2) (project B S) ≤ finrank (ZMod 2) P + q)
    (right : finrank (ZMod 2) Q ≤ finrank (ZMod 2) (sectionSpace B T) + q) :
    distance B (assemble B S T P Q) ≤ 2 * q := by
  let V := assemble B S T P Q
  let Y := assemble B S T (pad S (project B S)) Q
  have onS := pad_on S (project B S)
  have inside : P ≤ pad S (project B S) := fun x hx ↦
    mem_pad.mpr ⟨mem_project.mpr ⟨x,sub hx,rfl⟩,h x hx⟩
  have bound : B ⊔ V ≤ Y := by
    apply sup_le
    · intro x hx
      refine (mem_assemble B onS g d x).mpr ⟨mem_project.mpr ⟨x,hx,rfl⟩,?_,read x hx⟩
      refine mem_pad.mpr ⟨mem_project.mpr ⟨x,hx,?_⟩,fun _ hi ↦ Set.indicator_of_notMem hi x⟩
      exact funext fun i ↦ (Set.indicator_of_mem i.property x).symm
    intro x hx
    obtain ⟨out,hx₁,hx₂⟩ := (mem_assemble B h g d x).mp hx
    exact (mem_assemble B onS g d x).mpr ⟨out,inside hx₁,hx₂⟩
  have onT := pad_on T (sectionSpace B T)
  have joint := Submodule.finrank_mono ((h.sup onT).le_section
    (sup_le sub (on_section B T)))
  rw [h.rank onT d,pad_rank,pad_rank] at joint
  have upper := Submodule.finrank_mono bound
  unfold Y at upper
  rw [rank_assemble B onS g d,pad_rank] at upper
  have total := finrank_sectionSpace_add_finrank_project B (S ∪ T)
  have overlap := Submodule.finrank_sup_add_finrank_inf_eq B V
  have rank : finrank (ZMod 2) V = _ := rank_assemble B h g d
  change distance B V ≤ _
  rw [distance_le_iff]
  omega

end Replacement

open Replacement

theorem replace_eq : Replace := by
  intro ι C _ _ B p H L q dis sides regH regL
  let M := fun c ↦ sectionSpace B (fiber p c)
  let N := fun c ↦ project B (fiber p c)
  have h := pack_on p H M
  have g := pack_on p L N
  have d : Disjoint (region p H) (region p L) :=
    Set.disjoint_left.mpr fun _ hi hj ↦ Finset.disjoint_left.mp dis hi hj
  have union : region p (H ∪ L) = region p H ∪ region p L := by
    ext i
    simp [region]
  refine ⟨assemble B (region p H) (region p L) (pack p H M) (pack p L N),?_,?_,?_⟩
  · intro x
    rw [union,mem_assemble B h g d,pack_iff,pack_iff]
  · refine distance_assemble B h g d (pack_sections_le p H B) ?_ ?_ ?_
    · exact fun x hx ↦ pack_indicator p L N (fun _ _ ↦ mem_project.mpr ⟨x,hx,rfl⟩)
    · rw [pack_rank]
      exact sides.1
    rw [pack_rank]
    exact sides.2
  rw [union]
  exact cost_assemble B h g d (pack_regular p H M regH) (pack_regular p L N regL)

end GroupOptimization.GeneralDeltaIP.Block
