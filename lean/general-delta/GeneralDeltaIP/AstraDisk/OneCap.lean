import GeneralDeltaIP.AstraDisk.Survey
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaChallenges.Faces

/-! # The disk cycle equation as a double perpendicular -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V F : Type} {m n k : ℕ} {a b : E → V}
    {v : V → Plane} {p : Fin (m+1) → V} {y : Fin (n+1) → V}
    {u : E → Plane} {J : E × Bool → Set Plane} {U W : Set Sphere}
    {l r : E → F} {q : Fin (m+1) → F} {d : Fin (n+1) → F}
    {A : Set Plane} {f : F → Set Plane}

open Matrix Relations Binary Transport PairRepair WallGraph

abbrev solo (m : ℕ) := fun _ : Unit ↦ m
def single {K : Type} (p : Fin (m+1) → K) (i : Gleams (solo m)) := p i.2

def primal (a b : E → V) (p : Fin (m+1) → V) :=
  graph (Sum.elim a p) (Sum.elim b (p ∘ finRotate _))

def other (l r : E → F) (q : Fin (m+1) → F) :=
  graph (Sum.inl ∘ Sum.elim l q) (Sum.elim (Sum.inl ∘ r) (fun _ ↦ Sum.inr ()))

lemma onPrimal (w : Bits (E ⊕ Fin (m+1))) :
    w ∈ primal a b p ↔ border a b (single p) (w ∘ Sum.inl) (single (w ∘ Sum.inr)) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,rfl,fun _ _ ↦ rfl⟩
  rintro ⟨x,eq,h⟩
  refine ⟨x,funext ?_⟩
  rintro (e|i)
  · exact congrFun eq.symm e
  exact (h () i).symm

lemma onOther (z : Bits E) (t : Bits (Fin (m+1))) :
    Sum.elim z t ∈ other l r q ↔ Faces.sides l r univ q z t := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun i ↦ x (.inl i) + x (.inr ()),?_,funext fun i ↦ congrFun h (.inr i)⟩
    intro e _
    rw [add_add_add_comm,doubleZero,add_zero]
    exact congrFun h (.inl e)
  rintro ⟨f,k,rfl⟩
  refine ⟨Sum.elim f 0,funext ?_⟩
  rintro (e|i)
  · exact k e trivial
  exact add_zero _

variable [Fintype E]

lemma againstOther (w : Bits (E ⊕ Fin (m+1))) :
    w ∈ dual (other l r q) ↔ rimTests l r (single q) (w ∘ Sum.inl) (single (w ∘ Sum.inr)) := by
  have dot (x : Bits (F ⊕ Unit)) :
      w ⬝ᵥ Clique.cuts (Sum.inl ∘ Sum.elim l q)
        (Sum.elim (Sum.inl ∘ r) (fun _ ↦ Sum.inr ())) x =
      (w ∘ Sum.inl) ⬝ᵥ Clique.cuts l r (x ∘ Sum.inl) +
      ∑ i, w (.inr i) * (x (.inl (q i)) + x (.inr ())) := by
    rw [dotProduct,Fintype.sum_sum_type]
    rfl
  rw [mem_dual]
  constructor
  · intro h f g
    have k := h _ ⟨Sum.elim f g,rfl⟩
    rw [dotProduct_comm,dot] at k
    rw [Fintype.sum_unique]
    exact k
  rintro h _ ⟨x,rfl⟩
  rw [dotProduct_comm,dot]
  have k := h (x ∘ Sum.inl) (x ∘ Sum.inr)
  rw [Fintype.sum_unique] at k
  exact k

lemma againstPrimal (z : Bits E) (t : Bits (Fin (m+1))) :
    Sum.elim z t ∈ dual (primal a b p) ↔ Faces.cycle a b univ p z t := by
  have dot (x : Bits V) :
      Clique.cuts (Sum.elim a p) (Sum.elim b (p ∘ finRotate _)) x ⬝ᵥ Sum.elim z t =
        Surface.word a b univ x ⬝ᵥ z + Faces.rim p x t := by
    have eq : Surface.word a b univ x = Clique.cuts a b x :=
      show univ.indicator _ = _ from indicator_univ _
    rw [eq,dotProduct,Fintype.sum_sum_type]
    rfl
  rw [mem_dual]
  constructor
  · intro h x
    rw [← dot]
    exact h _ ⟨x,rfl⟩
  rintro h _ ⟨x,rfl⟩
  rw [dot]
  exact h x

lemma Survey.witness {q : Gleams (solo m) → F}
    (h : Survey a b v u J (fun _ ↦ U) (single p) l r q f A) :
    Faces.Witness a b univ p l r (fun i ↦ q ⟨(),i⟩) := by
  let d := fun i : Fin (m+1) ↦ q ⟨(),i⟩
  have eq : primal a b p = dual (other l r d) := by
    ext w
    rw [onPrimal,againstOther,show single d = q from by funext ⟨⟨⟩,i⟩; rfl]
    exact h.law ..
  refine ⟨fun z t ↦ ?_,?_⟩
  · rw [← againstPrimal,eq,dual_dual,onOther]
  intro x f same
  obtain ⟨z,g,k⟩ := h.fan x f (fun e ↦ same e trivial)
  refine ⟨z,fun e _ ↦ g e,?_⟩
  rintro i (e|e)
  · exact (k () i e).1
  have l := (k () (finRotate _ i) e).2
  simpa only [Equiv.symm_apply_apply] using l

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
