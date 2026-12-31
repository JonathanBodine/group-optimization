import GeneralDeltaIP.TerminalPivot.Basic

/-! # Dropping the contracted column and preserving all public traces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

theorem Pivot.zero (h : Pivot S Q H e p) : p e = 0 :=
  (h.shifts _ h.mem).trans (twice e)

theorem Pivot.nz (h : Pivot S Q H e p) : e ≠ 0 :=
  fun eq ↦ h.mem.2 (eq.symm ▸ H.zero_mem)

theorem Pivot.fixed (h : Pivot S Q H e p) : Q.map p = Q := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rwa [h.fixes x (h.public_le hx)]
  exact fun x hx ↦ ⟨x,hx,h.fixes _ (h.public_le hx)⟩

theorem Pivot.map_insert (h : Pivot S Q H e p) (X : Set K) :
    (lin (insert e X)).map p = lin (p '' X) := by
  rw [lin,Submodule.map_span,Set.image_insert_eq,h.zero,Submodule.span_insert_zero,lin]

theorem projectSpan : ProjectSpan := by
  intro K _ _ _ S Q H e p h
  have hs : (lin S).map p = lin (drop S e p) := by
    have eq : insert e (S \ {e}) = S := by
      ext x
      by_cases eq : x = e <;> simp [eq,h.mem.1]
    simpa only [eq,drop] using h.map_insert (S \ {e})
  have hall := h.onto
  rw [whole,Submodule.map_sup,h.fixed,hs] at hall
  exact hall

theorem Pivot.saturate (h : Pivot S Q H e p) {U : Submodule (ZMod 2) K}
    (sub : U ≤ whole S Q) (he : e ∈ U) (hx : x ∈ whole S Q) :
    p x ∈ U.map p ↔ x ∈ U := by
  refine ⟨?_,fun hit ↦ ⟨x,hit,rfl⟩⟩
  rintro ⟨y,hy,eq⟩
  have inc : lin {e} ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he)
  have mem : x - y ∈ lin {e} := h.ker.le ⟨Submodule.sub_mem _ hx (sub hy),
    LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
  exact (U.sub_mem_iff_left hy).mp (inc mem)

theorem pivotTraces : PivotTraces := by
  intro K _ _ _ M _ S Q H e p t h tr X sub
  let D := (S \ {e}) ∩ (p ⁻¹' X)
  have hd : insert e D ⊆ S := Set.insert_subset h.mem.1 fun _ hz ↦ hz.1.1
  have im : p '' D = X := by
    apply Set.Subset.antisymm
    · exact fun _ ⟨_,hv,eq⟩ ↦ eq ▸ hv.2
    intro x hx
    obtain ⟨y,hy,rfl⟩ := sub hx
    exact ⟨y,⟨hy,hx⟩,rfl⟩
  suffices eq : lin X ⊓ Q = lin (insert e D) ⊓ Q by
    rw [eq]
    exact tr _ hd
  ext x
  simp only [Submodule.mem_inf]
  apply and_congr_left
  intro hq
  have iff := h.saturate (U := lin (insert e D)) ((Submodule.span_mono hd).trans le_sup_right)
    (Submodule.subset_span (Set.mem_insert _ _)) (h.sub (h.public_le hq))
  rwa [h.fixes _ (h.public_le hq),h.map_insert,im] at iff

end GroupOptimization.GeneralDeltaIP.Terminal
