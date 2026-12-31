import GeneralDeltaChallenges.DeviceNear
import GeneralDeltaIP.DeviceGrade.Results
import GeneralDeltaIP.DeviceWords.Basic

/-! # Stability of small blocks and regularity on up to three labels -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations Function Module
open scoped Classical

variable {E M : Type} [Fintype E] {U : Space E}

theorem Pieces.copies (h : Pieces U) {l : M → E} (inj : Injective l) :
    Pieces (Replication.copies U l) := by
  obtain ⟨C,inst,t,ind,size⟩ := h
  refine ⟨C,inst,t ∘ l,?_,?_⟩
  · rintro A _ ⟨x,hx,rfl⟩
    refine ⟨_,ind A x hx,?_⟩
    funext i
    by_cases hi : t (l i) ∈ A <;> simp [hi]
  intro c
  exact (Set.ncard_le_ncard_of_injOn l (fun _ h ↦ h) inj.injOn).trans (size c)

theorem Pieces.project (h : Pieces U) (S : Set E) : Pieces (Binary.project U S) :=
  h.copies (l := (Subtype.val : S → E)) Subtype.val_injective

theorem Pieces.dual (h : Pieces U) : Pieces (Binary.dual U) := by
  obtain ⟨C,inst,t,ind,size⟩ := h
  refine ⟨C,inst,t,?_,size⟩
  intro S x hx
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [Words.dot]
  exact mem_dual.mp hx _ (ind S y hy)

namespace Product

theorem rank_one (U : Space E) (le : finrank (ZMod 2) U ≤ 1) : Regular U := by
  by_cases empty : U = ⊥
  · exact empty.symm ▸ regular_bot
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot empty
  let r : Bits Unit →ₗ[ZMod 2] ZMod 2 := LinearMap.proj ()
  let f := r.smulRight x
  have top : Regular (⊤ : Space Unit) := by
    have eq : dual (⊥ : Space Unit) = ⊤ := by ext; simp [mem_dual]
    rw [← eq]
    exact regular_bot.dual
  have reg : Regular ((⊤ : Space Unit).map f) := by
    apply copyBits _ _ top
    intro i
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x i) with off | one
    · exact .inl fun y _ ↦ show y () * x i = 0 by rw [off,mul_zero]
    exact .inr ⟨(),fun y _ ↦ show y () * x i = y () by rw [one,mul_one]⟩
  have eq : (⊤ : Space Unit).map f = U := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨y,_,rfl⟩
      exact U.smul_mem _ hx
    have mem : x ∈ (⊤ : Space Unit).map f := ⟨1,Submodule.mem_top,one_smul _ x⟩
    exact le.trans ((finrank_span_singleton nz).symm.le.trans
      (Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr mem))))
  exact eq ▸ reg

theorem three (U : Space E) (le : Fintype.card E ≤ 3) : Regular U := by
  have rank : finrank (ZMod 2) U + finrank (ZMod 2) (dual U) = Fintype.card E :=
    finrank_add_finrank_dual U
  by_cases small : finrank (ZMod 2) U ≤ 1
  · exact rank_one U small
  have hd : finrank (ZMod 2) (dual U) ≤ 1 := by omega
  exact regular_dual_iff.mp (rank_one (dual U) hd)

end Product

end GroupOptimization.GeneralDeltaIP.Device
