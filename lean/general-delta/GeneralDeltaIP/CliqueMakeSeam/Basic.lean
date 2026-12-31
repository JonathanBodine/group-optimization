import GeneralDeltaChallenges.CliquePoles
import GeneralDeltaIP.CliqueTracePins.Results
import GeneralDeltaIP.CliqueSeamRelation.Words

/-! # Splitting and splicing the physical readings of a trace -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Matrix Binary Block Function
open scoped Classical

variable {E M C : Type} [Fintype E] [Fintype M] {k : ℕ} {X U : Space E}
    {J : Set E} {t : E → C} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : Bits E →ₗ[ZMod 2] Bits (Fin k)} {x y : Bits E} {p : Bits M} {u : Bits (Fin k)}

theorem Traced.congr (h : Traced (center X Jᶜ) f g x p u) (eq : Set.EqOn x y J) :
    Traced (center X Jᶜ) f g y p u := by
  intro z hz
  rw [← Pasting.dot_eq (Pair.mem_onSet.mp hz).2 eq]
  exact h _ hz

theorem Traced.congr_outside (h : Traced (center X J) f g x p u) (eq : Set.EqOn x y Jᶜ) :
    Traced (center X J) f g y p u := by
  rw [← compl_compl J] at h ⊢
  exact h.congr eq

theorem Independent.traced_iff (split : Independent X t) (I : Set C) :
    Traced X f g x p u ↔ Traced (center X (t ⁻¹' I)ᶜ) f g x p u ∧
      Traced (center X (t ⁻¹' I)) f g x p u := by
  let J := t ⁻¹' I
  constructor
  · exact fun h ↦ ⟨fun z hz ↦ h z hz.1,fun z hz ↦ h z hz.1⟩
  rintro ⟨inside,outside⟩ z hz
  have left : J.indicator z ∈ center X Jᶜ :=
    Wing.mem_center_iff.mpr ⟨split _ _ hz,fun _ he ↦ Set.indicator_of_notMem he z⟩
  have right : Jᶜ.indicator z ∈ center X J :=
    Wing.mem_center_iff.mpr ⟨split Iᶜ _ hz,fun e he ↦
      Set.indicator_of_notMem (show e ∉ Jᶜ from fun hn ↦ hn he) z⟩
  have sum : z = J.indicator z + Jᶜ.indicator z := by
    funext e
    by_cases h : e ∈ J <;> simp [h]
  rw [sum,add_dotProduct,inside _ left,outside _ right,map_add,map_add,
    add_dotProduct,add_dotProduct]
  ac_rfl

theorem Independent.splice (split : Independent X t) (I : Set C)
    (inside : Traced (center X (t ⁻¹' I)ᶜ) f g x p u)
    (outside : Traced (center X (t ⁻¹' I)) f g y p u) :
    Traced X f g ((t ⁻¹' I).piecewise x y) p u := by
  apply (split.traced_iff I).mpr
  exact ⟨inside.congr (fun _ h ↦ (Set.piecewise_eq_of_mem _ _ _ h).symm),
    outside.congr_outside (fun _ h ↦ (Set.piecewise_eq_of_notMem _ _ _ h).symm)⟩

omit [Fintype E] in
private theorem empty_indep (X : Space E) : ∀ z ∈ X, support z ⊆ (∅ : Set E) → z = 0 := by
  intro z _ sub
  exact funext fun i ↦ by_contra fun ne ↦ (sub (show i ∈ support z from ne)).elim

theorem mem_iff_traced (dualEq : dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g) :
    x ∈ U ↔ ∃ p u, Traced X f g x p u := by
  constructor
  · intro hx
    apply (tracePins U X ∅ f g dualEq (empty_indep X)).1 x
    exact Wing.mem_center_iff.mpr ⟨hx,fun _ h ↦ h.elim⟩
  rintro ⟨p,u,h⟩
  rw [← dual_dual U,dualEq]
  apply mem_dual.mpr
  rintro z ⟨⟨hz,hf⟩,hg⟩
  rw [h z hz,LinearMap.mem_ker.mp hf,LinearMap.mem_ker.mp hg,zero_dotProduct,zero_dotProduct,zero_add]

theorem exists_traced (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (p : Bits M) (u : Bits (Fin k)) :
    ∃ x, Traced X f g x p u := by
  obtain ⟨x,_,hx⟩ := (tracePins _ X ∅ f g (dual_dual _) (empty_indep X)).2 p u
  exact ⟨x,hx⟩

end GroupOptimization.GeneralDeltaIP.Clique
