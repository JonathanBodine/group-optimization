import GeneralDeltaIP.AstraDisk.Survey
import GeneralDeltaIP.TransportSphere.Results

/-! # The finite annular dual from two vacant cap faces -/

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

abbrev sizes (m n : ℕ) (t : Bool) := if t then n else m
def double (U W : Set Sphere) (t : Bool) := if t then W else U

def together {K : Type} (p : Fin (m+1) → K) (y : Fin (n+1) → K) :
    Gleams (sizes m n) → K
  | ⟨false,i⟩ => p i
  | ⟨true,j⟩ => y j

lemma Belt.caps (h : Belt a b v u J U W p y) :
    Caps a b v u J (double U W) (together p y) := by
  refine ⟨h.toPicture,?_,?_,?_⟩
  · rintro (_|_)
    · exact h.outer
    exact h.inner
  · rintro (_|_) (_|_) ne
    · contradiction
    · exact h.apart
    · exact h.apart.symm
    contradiction
  rintro (_|_)
  · exact h.enclosed.mono_right subset_union_left
  exact h.enclosed.mono_right subset_union_right

variable [Fintype E]

omit [Fintype E] in
lemma rimGraph (w : Bits (E ⊕ (Fin (m+1) ⊕ Fin (n+1)))) :
    w ∈ graph (starts a (Sum.elim p y)) (ends b (Sum.elim p y) (after m) (after n)) ↔
    border a b (together p y) (w ∘ Sum.inl)
      (together (fun i ↦ w (.inr (.inl i))) (fun j ↦ w (.inr (.inr j)))) := by
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨x,rfl,?_⟩
    rintro (_|_) i
    · change x (p i) + x (p (after m i)) = x (p i) + x (p (finRotate _ i))
      rw [rotate]
    change x (y i) + x (y (after n i)) = x (y i) + x (y (finRotate _ i))
    rw [rotate]
  rintro ⟨x,eq,h⟩
  refine ⟨x,funext ?_⟩
  rintro (e|(i|j))
  · exact congrFun eq.symm e
  · change x (p i) + x (p (after m i)) = _
    rw [rotate]
    exact (h false i).symm
  change x (y j) + x (y (after n j)) = _
  rw [rotate]
  exact (h true j).symm

lemma rimDot (w : Bits (E ⊕ (Fin (m+1) ⊕ Fin (n+1)))) (z : Bits (F ⊕ Bool)) :
    w ⬝ᵥ Clique.cuts (faces l (Sum.elim q d)) (caps _ _ r) z =
      (w ∘ Sum.inl) ⬝ᵥ Clique.cuts l r (z ∘ Sum.inl) +
        ∑ s : Bool, ∑ i : Fin (sizes m n s + 1),
          together (fun i ↦ w (.inr (.inl i))) (fun j ↦ w (.inr (.inr j))) ⟨s,i⟩ *
          (z (.inl (together q d ⟨s,i⟩)) + z (.inr s)) := by
  simp only [dotProduct,Fintype.sum_sum_type,Fintype.sum_bool]
  congr 1
  rw [add_comm]
  rfl

lemma rimDual (w : Bits (E ⊕ (Fin (m+1) ⊕ Fin (n+1)))) :
    w ∈ dual (graph (faces l (Sum.elim q d)) (caps _ _ r)) ↔
    rimTests l r (together q d) (w ∘ Sum.inl)
      (together (fun i ↦ w (.inr (.inl i))) (fun j ↦ w (.inr (.inr j)))) := by
  rw [mem_dual]
  constructor
  · intro h z g
    have k := h _ ⟨Sum.elim z g,rfl⟩
    rw [dotProduct_comm,rimDot] at k
    exact k
  rintro h _ ⟨z,rfl⟩
  rw [dotProduct_comm,rimDot]
  exact h (z ∘ Sum.inl) (z ∘ Sum.inr)

lemma Survey.atlas [Fintype F] [Fintype V]
    {q : Gleams (sizes m n) → F}
    (h : Survey a b v u J (double U W) (together p y) l r q f A) :
    Angular.Atlas a b p y l r (fun i ↦ q ⟨false,i⟩) (fun i ↦ q ⟨true,i⟩) := by
  constructor
  · apply (sphereDual ..).mpr
    ext w
    rw [rimGraph,rimDual]
    have eq : together (m := m) (n := n) (fun i ↦ q ⟨false,i⟩) (fun i ↦ q ⟨true,i⟩) = q := by
      funext ⟨s,i⟩
      cases s <;> rfl
    rw [eq]
    exact h.law ..
  intro x z same
  obtain ⟨k,g,m⟩ := h.fan x z same
  exact ⟨k,g,fun i eq ↦ (m false i eq).1⟩

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
