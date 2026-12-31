import GeneralDeltaChallenges.Components
import GeneralDeltaIP.Sum.Projection
import GeneralDeltaIP.Descent.Basic
import GeneralDeltaIP.Packing.Results

/-! # Summands, zero cuts and changes of labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Binary

open Module Replication Triangular
open scoped Classical

variable {ι κ η : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {V : Submodule (ZMod 2) (κ → ZMod 2)} {W : Submodule (ZMod 2) (η → ZMod 2)}
    {a : ℕ}

theorem mem_copies_equiv (e : κ ≃ ι) {y : κ → ZMod 2} :
    y ∈ copies U e ↔ y ∘ e.symm ∈ U := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa [Function.comp_def] using hx
  exact fun h ↦ ⟨_, h, funext fun j ↦ congrArg y (e.symm_apply_apply j)⟩

theorem copies_sumComm (U : Submodule (ZMod 2) (ι → ZMod 2))
    (V : Submodule (ZMod 2) (κ → ZMod 2)) :
    copies (directSum U V) (Equiv.sumComm κ ι) = directSum V U := by
  ext x
  rw [mem_copies_equiv, mem_directSum, mem_directSum]
  exact and_comm

theorem copies_sumAssoc (U : Submodule (ZMod 2) (ι → ZMod 2))
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (W : Submodule (ZMod 2) (η → ZMod 2)) :
    copies (directSum (directSum U V) W) (Equiv.sumAssoc ι κ η).symm =
      directSum U (directSum V W) := by
  ext x
  rw [mem_copies_equiv, mem_directSum, mem_directSum, mem_directSum, mem_directSum]
  exact and_assoc

theorem copies_sumEmpty (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    copies U (Equiv.sumEmpty ι Empty) = directSum U ⊤ := by
  ext x
  rw [mem_copies_equiv, mem_directSum]
  exact ⟨fun h ↦ ⟨h, Submodule.mem_top⟩, fun h ↦ h.1⟩

theorem Summand.refl (U : Submodule (ZMod 2) (ι → ZMod 2)) : Summand U U :=
  ⟨Empty, ⊤, Equiv.sumEmpty _ _, copies_sumEmpty U⟩

theorem Summand.trans (hv : Summand V U) (hw : Summand W V) : Summand W U := by
  obtain ⟨α,X,e,he⟩ := hv
  obtain ⟨β,Y,f,hf⟩ := hw
  refine ⟨β ⊕ α, directSum Y X,
    ((Equiv.sumAssoc _ _ _).symm.trans (f.sumCongr (Equiv.refl α))).trans e, ?_⟩
  change copies U (e ∘ (Sum.map f id ∘ (Equiv.sumAssoc η β α).symm)) = _
  rw [← copies_comp, he, ← copies_comp, copies_directSum, hf, copies_id, copies_sumAssoc]

theorem ComponentTest.summand (h : ComponentTest U a) (hv : Summand V U) :
    ComponentTest V a :=
  fun X hs ↦ h X (hv.trans hs)

theorem copies_inl (U : Submodule (ZMod 2) (ι → ZMod 2))
    (V : Submodule (ZMod 2) (κ → ZMod 2)) :
    copies (directSum U V) Sum.inl = U := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (mem_directSum.mp hy).1
  intro hx
  exact ⟨Sum.elim x 0, mem_directSum.mpr ⟨hx,V.zero_mem⟩, rfl⟩

theorem copies_inr (U : Submodule (ZMod 2) (ι → ZMod 2))
    (V : Submodule (ZMod 2) (κ → ZMod 2)) :
    copies (directSum U V) Sum.inr = V := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (mem_directSum.mp hy).2
  intro hx
  exact ⟨Sum.elim 0 x, mem_directSum.mpr ⟨U.zero_mem,hx⟩, rfl⟩

variable [Fintype ι]

theorem Summand.regularDistance_le [Fintype κ] (h : Summand V U) :
    regularDistance V ≤ regularDistance U := by
  obtain ⟨η,Y,e,he⟩ := h
  have hV := regularDistance_copies_le (e ∘ Sum.inl) U
  rwa [← copies_comp, he, copies_inl] at hV

theorem componentTest_of_le (h : regularDistance U ≤ a) : ComponentTest U a :=
  fun _ hs _ _ ↦ hs.regularDistance_le.trans h

theorem split_of_order_zero (S : Set ι) (h : cutOrder U S = 0) :
    copies U (Equiv.Set.sumCompl S) = directSum (project U S) (project U Sᶜ) := by
  have he : U = cutSum S (project U S) (project U Sᶜ) := by
    refine Submodule.eq_of_le_of_finrank_eq (le_cutSum_project U S) ?_
    rw [finrank_cutSum, ← cutOrder_add_finrank, h, zero_add]
  exact (congrArg (fun X ↦ copies X (Equiv.Set.sumCompl S)) he).trans (copies_cutSum _ _ _)

theorem summand_project (S : Set ι) (h : cutOrder U S = 0) :
    Summand (project U S) U :=
  ⟨↥(Sᶜ),project U Sᶜ,Equiv.Set.sumCompl S,split_of_order_zero S h⟩

end GroupOptimization.GeneralDeltaIP.Binary
