import GeneralDeltaChallenges.Minors
import GeneralDeltaChallenges.Replication
import GeneralDeltaIP.Splitting.Basic

/-! # Transferring cleared binary words to a rational minor

Pinning private labels commutes with saturation by surjectivity on the
private section. Any subsequent restriction retaining the outside labels
is injective on the pinned binary space, so it commutes as well. The
argument permits any number of surviving labels on the private shore.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.One

open Binary Replication Saturation Module

variable {ι : Type} [Fintype ι]

private theorem project_of_trivial_kernel (L : Submodule ℚ (ι → ℚ)) (T : Set ι)
    (hk : modTwo L ⊓ LinearMap.ker (restrictCoords (ZMod 2) T) = ⊥) :
    project (modTwo L) T = modTwo (project L T) := by
  apply (project_modTwo_eq_iff L T).mpr
  have hr := finrank_map_add_finrank_inf_ker (modTwo L) (restrictCoords (ZMod 2) T)
  rw [hk, finrank_bot, add_zero, finrank_modTwo] at hr
  exact le_antisymm (finrank_project_modTwo_le L T) ((finrank_project_le L T).trans_eq hr.symm)

theorem transfer (L : Submodule ℚ (ι → ℚ)) (X : Set ι) {r : ℕ}
    (J : Fin r → X) (Z : Set ι)
    (hEq : sectionSpace (modTwo L) X = modTwo (sectionSpace L X))
    (hJ : Function.Bijective (fun x : modTwo (sectionSpace L X) => fun i => x.val (J i)))
    (hz : Xᶜ ⊆ Z) (hdis : ∀ i, (J i).val ∉ Z) :
    ∃ (κ : Type) (_ : Fintype κ) (M : Submodule ℚ (κ → ℚ)),
      Minor L M ∧ Nat.card κ = Nat.card Z ∧
      ∃ f : Z → κ, project (modTwo L ⊓ LinearMap.ker (read (ZMod 2) (Subtype.val ∘ J))) Z =
        copies (modTwo M) f := by
  classical
  let Y := Splitting.survivors (r := fun _ : Unit => r) (fun _ => X) (fun _ => J)
  have hY : sectionSpace (modTwo L) Y = modTwo (sectionSpace L Y) := by
    apply Splitting.pinning
    · exact fun _ _ h => False.elim (h (Subsingleton.elim _ _))
    · exact fun _ => hJ.2
  have hZY : Z ⊆ Y := by
    intro j hj _ i he
    exact hdis i (he ▸ hj)
  have hp (x : ι → ZMod 2) : restrictCoords (ZMod 2) Yᶜ x = 0 ↔
      read (ZMod 2) (Subtype.val ∘ J) x = 0 := by
    constructor
    · intro hx
      funext i
      exact congrFun hx ⟨(J i).val, fun he => he () i rfl⟩
    · intro hx
      funext j
      have h : ¬ ∀ i, j.val ≠ (J i).val := fun he => j.property (fun _ => he)
      obtain ⟨i, hi⟩ := not_forall.mp h
      change x j.val = 0
      rw [not_not.mp hi]
      exact congrFun hx i
  let T : Set Y := {j | j.val ∈ Z}
  let e : Z ≃ T :=
    { toFun := fun j => ⟨⟨j.val, hZY j.property⟩, j.property⟩
      invFun := fun j => ⟨j.val.val, j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hk : modTwo (sectionSpace L Y) ⊓ LinearMap.ker (restrictCoords (ZMod 2) T) = ⊥ := by
    rw [← hY]
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨x, hx, hxY, hxy⟩ := mem_sectionSpace.mp hy.1
    have hxT := LinearMap.mem_ker.mp hy.2
    rw [← hxy] at hxT
    have hxc : restrictCoords (ZMod 2) Xᶜ x = 0 := by
      funext i
      exact congrFun hxT (e ⟨i.val, hz i.property⟩)
    have hxS : restrictCoords (ZMod 2) X x ∈ modTwo (sectionSpace L X) := by
      rw [← hEq]
      exact mem_sectionSpace.mpr ⟨x, hx, hxc, rfl⟩
    have he : (⟨_, hxS⟩ : modTwo (sectionSpace L X)) = 0 := hJ.1 ((hp x).mp hxY)
    have hxX : restrictCoords (ZMod 2) X x = 0 := congrArg Subtype.val he
    rw [Submodule.mem_bot, ← hxy]
    funext j
    by_cases hj : j.val ∈ X
    · exact congrFun hxX ⟨_, hj⟩
    · exact congrFun hxc ⟨_, hj⟩
  refine ⟨T, inferInstance, project (sectionSpace L Y) T, (Minor.refl.sectionSpace Y).project T,
    Nat.card_congr e.symm, e, ?_⟩
  rw [← project_of_trivial_kernel _ _ hk, ← hY]
  ext x
  constructor
  · rintro ⟨u, ⟨hu, huJ⟩, rfl⟩
    exact ⟨_, mem_project.mpr ⟨_, mem_sectionSpace.mpr
      ⟨u, hu, (hp u).mpr (LinearMap.mem_ker.mp huJ), rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨u, hu, huY, rfl⟩ := mem_sectionSpace.mp hy
    exact ⟨u, ⟨hu, LinearMap.mem_ker.mpr ((hp u).mp huY)⟩, rfl⟩

end GroupOptimization.GeneralDeltaIP.One
