import GeneralDeltaChallenges.BlockLift
import GeneralDeltaIP.Binary.Projection

/-! # Counting distinct nonzero coordinate forms

Each label of a simple binary space gives a distinct nonzero element of
the dual of any projection retaining that label. The zero form is missed,
which gives a strict bound even for an empty set of labels.
-/

namespace GroupOptimization.GeneralDeltaIP.Block

open Binary Function Module
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}

theorem Simplifies.simple {R : Set ι} (h : Simplifies U R) : Simple (project U R) := by
  refine ⟨fun i _ ↦ ?_,fun i _ j _ eq ↦ ?_,fun i ↦ .inr ⟨i,Set.mem_univ _,fun _ _ ↦ rfl⟩⟩
  · obtain ⟨x,hx,ne⟩ := h.live i i.property
    exact ⟨_,mem_project.mpr ⟨x,hx,rfl⟩,ne⟩
  exact Subtype.ext (h.distinct _ i.property _ j.property
    (fun x hx ↦ eq _ (mem_project.mpr ⟨x,hx,rfl⟩)))

theorem simpleBound : SimpleBound := by
  intro ι _ B h S
  let P := project B S
  let col : S → (P →ₗ[ZMod 2] ZMod 2) := fun i ↦ (LinearMap.proj i).comp P.subtype
  have inj : Injective col := by
    intro i j eq
    apply Subtype.ext
    apply h.distinct i (Set.mem_univ _) j (Set.mem_univ _)
    intro x hx
    exact DFunLike.congr_fun eq ⟨_,mem_project.mpr ⟨x,hx,rfl⟩⟩
  have miss : ¬ Surjective col := by
    intro surj
    obtain ⟨i,hi⟩ := surj 0
    obtain ⟨x,hx,ne⟩ := h.live i (Set.mem_univ _)
    exact ne (DFunLike.congr_fun hi ⟨_,mem_project.mpr ⟨x,hx,rfl⟩⟩)
  let _ := Fintype.ofInjective (fun f : P →ₗ[ZMod 2] ZMod 2 ↦ (f : P → ZMod 2))
    DFunLike.coe_injective
  have lt := Fintype.card_lt_of_injective_not_surjective col inj miss
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := P →ₗ[ZMod 2] ZMod 2),
    Module.finrank_linearMap,Module.finrank_self,mul_one,
    ZMod.card] at lt
  rw [Nat.card_eq_fintype_card]
  exact lt

theorem Simple.rank_gap [Fintype ι] {X : Set ι} (hs : Simple U)
    (hl : 2 ^ cutOrder U X ≤ Nat.card X) :
    cutOrder U X < finrank (ZMod 2) (project U X) := by
  by_contra! le
  exact (hl.trans_lt (simpleBound U hs X)).not_ge
    (Nat.pow_le_pow_right (by decide) le)

end GroupOptimization.GeneralDeltaIP.Block
