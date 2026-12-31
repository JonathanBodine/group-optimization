import GeneralDeltaChallenges.CliqueSpanning
import GeneralDeltaIP.Replication.Read

/-! # Joint potentials for a spanning complete list

Read the clique coordinates of a physical word as differences of
vertex potentials. Every potential occurs, and the spanning property
makes the physical word unique for each potential.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Replication

private theorem orient_arc {n : ℕ} (e : Arc (Fin n)) :
    ∃ i : Edge n, ∀ y : Bits (Fin n), difference n y i = y e.val.1 + y e.val.2 := by
  rcases lt_or_gt_of_ne e.property with lt | gt
  · exact ⟨⟨e.val,lt⟩,fun y ↦ by simp [difference,sub_eq_add_neg,CharTwo.neg_eq]⟩
  exact ⟨⟨(e.val.2,e.val.1),gt⟩,fun y ↦ by
    simp [difference,sub_eq_add_neg,CharTwo.neg_eq,add_comm]⟩

theorem completePotentials : CompletePotentials := by
  rintro E _ U n q ⟨_,image,total⟩
  let P := phys E (Fin n)
  let M := marks E (Fin n)
  let B := U.comap P ⊓ LinearMap.ker ((read (ZMod 2) q).comp P - (difference n).comp M)
  have mem (x) : x ∈ B ↔ P x ∈ U ∧ read (ZMod 2) q (P x) = difference n (M x) := by
    rw [show B = _ ⊓ _ from rfl,Submodule.mem_inf,Submodule.mem_comap,LinearMap.mem_ker,
      LinearMap.sub_apply,sub_eq_zero]
    rfl
  choose edge cast using fun e : Arc (Fin n) ↦ orient_arc e
  refine ⟨B,q ∘ edge,⟨?_,?_,?_⟩,?_,?_⟩
  · apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ((mem x).mp hx).1
    intro x hx
    have h : read (ZMod 2) q x ∈ gradient n :=
      image ▸ (show read (ZMod 2) q x ∈ copies U q from mem_copies.mpr ⟨x,hx,rfl⟩)
    obtain ⟨y,eq⟩ := h
    exact ⟨Sum.elim x y,(mem _).mpr ⟨hx,eq.symm⟩,rfl⟩
  · refine (mem _).mpr ⟨U.zero_mem,?_⟩
    change read (ZMod 2) q 0 = difference n 1
    funext e
    simp [difference]
  · intro x hx e
    exact (congrFun ((mem x).mp hx).2 (edge e)).trans (cast e (M x))
  · apply eq_top_iff.mpr
    intro y _
    have h : difference n y ∈ copies U q := by rw [image]; exact ⟨y,rfl⟩
    obtain ⟨x,hx,eq⟩ := mem_copies.mp h
    exact ⟨Sum.elim x y,(mem _).mpr ⟨hx,eq⟩,rfl⟩
  intro x hx zero
  obtain ⟨px,eq⟩ := (mem x).mp hx
  change M x = 0 at zero
  rw [zero,map_zero] at eq
  have vanish := total (P x) px (fun e ↦ congrFun eq e)
  funext i
  cases i with
  | inl a => exact congrFun vanish a
  | inr a => exact congrFun zero a

end GroupOptimization.GeneralDeltaIP.Clique
