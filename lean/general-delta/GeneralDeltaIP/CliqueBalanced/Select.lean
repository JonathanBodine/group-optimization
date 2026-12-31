import GeneralDeltaChallenges.CliqueRegion
import GeneralDeltaIP.CliqueSurvive.Results
import GeneralDeltaIP.CliqueDropCenters.Results
import GeneralDeltaIP.CliqueKeep.Results

/-! # Preserving the specified labels when the representatives move -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {L : Fin n → Set (M ⊕ E)} {D H : Set (M ⊕ E)}

variable [Fintype M]

theorem onEdges_comp {t : ℕ} (a : Fin s ↪o Fin n) (b : Fin t ↪o Fin s) :
    onEdges (b.trans a) = onEdges a ∘ onEdges b := rfl

theorem ClassModel.reselect (model : ClassModel A P tag f q p r)
    (a : Fin s ↪o Fin n) (v : Fin s → M) (eq : ∀ i, p (v i) = p (r (a i))) :
    ClassModel A P tag f (q ∘ onEdges a) p v := by
  refine ⟨model.classes,?_,model.labels.comp (onEdges_injective a),?_⟩
  · have same : p ∘ v = (p ∘ r) ∘ a := funext eq
    rw [same]
    exact model.sep.comp a.injective
  intro e
  obtain ⟨w,u,z,word,val,left,right⟩ := model.pairs (onEdges a e)
  exact ⟨w,u,z,word,val,left.trans (eq _).symm,right.trans (eq _).symm⟩

theorem region_of_model [Fintype E] (model : ClassModel A P tag f q p r)
    (small : ∀ i, (boundary A tag f i).ncard ≤ 3) (hn : 5 ≤ n)
    (inside : B ⊆ retained Y) (cl : Closed (stars (boundary A tag f)) (retained Y) B)
    (avoid : ∀ i x, p x = p (r i) → x ∉ Y)
    (full : Full (stars (boundary A tag f)) L) (sub : ∀ i, L i ⊆ B)
    (ordinary : ∀ i x, Sum.inl x ∈ L i ↔ x ∈ publicPart B ∧ p x = p (r i)) :
    ∃ v, Region A P tag f q p v Y B := by
  choose v mem using touchesOrdinary _ _ small hn full
  have eq (i) := ((ordinary i _).mp (mem i)).2
  have rep : ClassModel A P tag f q p v := model.reselect (OrderIso.refl _).toOrderEmbedding v eq
  exact ⟨v,rep,inside,cl,fun i x h ↦ avoid i x (h.trans (eq i)),
    fun i ↦ ((ordinary i _).mp (mem i)).1,L,full,sub,fun i x ↦ by rw [eq]; exact ordinary i x⟩

omit [Fintype M] in
theorem stars_parallel {T : C → Set M} {R : C → M → ZMod 2 → Prop}
    (existsBit : ∀ i, ∀ x ∈ T i, ∃ a, R i x a) : Parallel (stars T) (arms T R) := by
  rintro (x|i) (y|j)
  · exact Iff.rfl
  · constructor
    · rintro ⟨_,hx,_⟩
      obtain ⟨a,ha⟩ := existsBit j x hx
      exact ⟨a,hx,ha⟩
    rintro ⟨_,hx,_⟩
    exact ⟨0,hx,trivial⟩
  · constructor
    · rintro ⟨_,hy,_⟩
      obtain ⟨a,ha⟩ := existsBit i y hy
      exact ⟨a,hy,ha⟩
    rintro ⟨_,hy,_⟩
    exact ⟨0,hy,trivial⟩
  exact Iff.rfl

end GroupOptimization.GeneralDeltaIP.Clique
