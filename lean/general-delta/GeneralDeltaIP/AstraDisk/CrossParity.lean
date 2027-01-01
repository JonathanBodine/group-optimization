import GeneralDeltaIP.AstraDisk.SegmentParity

/-! # Polygonal crossing parity -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}

lemma chainParity (hs : S.Finite) (h : Jordan (OnePoint.some '' carrier S))
    (s : Splits (OnePoint.some '' carrier S)ᶜ U V)
    (chain : Chain true x y A B) (good : GeneralPosition A B S) :
    ((x : Sphere) ∈ U ↔ (y : Sphere) ∈ U) ↔ Even (A ∩ carrier S).ncard := by
  induction chain with
  | start =>
    have off := Set.disjoint_iff_inter_eq_empty.mp good.2.2
    rw [off,ncard_empty]
    simp
  | @step y z A B c last ih =>
    obtain ⟨fin,tips',bends⟩ := good
    have f : (A ∩ carrier S).Finite :=
      fin.subset (inter_subset_inter_left _ subset_union_left)
    have g : (seg y z ∩ carrier S).Finite :=
      fin.subset (inter_subset_inter_left _ subset_union_right)
    have no : ∀ w ∈ insert z (B ∪ A ∩ seg y z), w ∉ carrier S :=
      fun _ mem ↦ Set.disjoint_left.mp bends mem
    have left := ih ⟨f,tips'.mono_left subset_union_left,
      bends.mono_left (subset_union_left.trans (subset_insert ..))⟩
    have right := segmentParity hs h s (no y (.inr (.inl c.endpoints.2.2.2.1)))
      (no z (.inl rfl)) (last rfl).1 g (tips'.mono_left subset_union_right)
    have dis : Disjoint (A ∩ carrier S) (seg y z ∩ carrier S) :=
      Set.disjoint_left.mpr fun w ha hb ↦ no w (.inr (.inr ⟨ha.1,hb.1⟩)) ha.2
    rw [union_inter_distrib_right,Set.ncard_union_eq dis f g,Nat.even_add,← left,← right]
    tauto

theorem crossParity : CrossParity := by
  intro S hs h U V s x y A B path good
  exact chainParity hs h s path.1 good

end GroupOptimization.GeneralDeltaIP.Astra.Disk
