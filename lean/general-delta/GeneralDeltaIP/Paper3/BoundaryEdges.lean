import GeneralDeltaIP.Paper3.BoundaryFlatten

/-!
# The surviving edges are distinct physical coordinates
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Boundary

open PairRepair Interpolation Matrix SquareTest CyclicTest WallGraph

variable {I J E L V F M N : Type} {m n d k c h t : ℕ}

variable {a b : I → V} {l r : J → M} {S : Set I} {R : M → Set V}

theorem descend (model : Model a b S l r R) (x : Bits V)
    (pin : ∀ i h, a i ∈ R h → b i ∈ R h → Clique.cuts a b x i = 0) :
    ∃ y : Bits M, ∀ h, ∀ v ∈ R h, x v = y h := by
  choose c hc using model.live
  refine ⟨x ∘ c, fun h v hv ↦ model.tied h x ?_ v hv (c h) (hc h)⟩
  rintro u hu w hw ⟨i,_,hit⟩
  have eq : ∀ t s : ZMod 2, t + s = 0 → t = s := by decide
  rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact eq _ _ (pin i h hu hw)
  · exact (eq _ _ (pin i h hw hu)).symm

theorem extend (model : Model a b S l r R) (y : Bits M) :
    ∃ x : Bits V, ∀ h, ∀ v ∈ R h, x v = y h := by
  refine ⟨fun v ↦ if h : ∃ t, v ∈ R t then y h.choose else 0, ?_⟩
  intro h v hv
  have mem : ∃ t, v ∈ R t := ⟨h,hv⟩
  simp only [dite_eq_left mem]
  exact congrArg y (model.apart _ _ v mem.choose_spec hv)


open Interior

theorem simple {e f : Grid.Edge n}
    (h : (left e = left f ∧ right e = right f) ∨
      (left e = right f ∧ right e = left f)) : e = f := by
  rcases e with ⟨x,y⟩|⟨x,y⟩ <;> rcases f with ⟨u,v⟩|⟨u,v⟩ <;>
    simp [left,right,Fin.ext_iff] at h ⊢ <;> omega

theorem separate (e : Grid.Edge n) : left e ≠ right e := by
  rcases e with ⟨x,y⟩|⟨x,y⟩ <;> simp [left,right,Fin.ext_iff]

def internalEdges (a b : I → V) (B : M → Set V) : Set I :=
  {e | ∃ v, a e ∈ B v ∧ b e ∈ B v}

theorem coordinates {B : Grid.Vertex n → Set V}
    (model : Model a b Set.univ Interior.left Interior.right B) :
    ∃ g : Grid.Edge n → I, Injective g ∧ (∀ i, g i ∉ internalEdges a b B) ∧
      ∀ (x : Bits V) (y : Bits (Grid.Vertex n)), (∀ i, ∀ v ∈ B i, x v = y i) →
        Clique.cuts a b x ∘ g = Grid.difference n y := by
  have edges (j : Grid.Edge n) : ∃ i, (a i ∈ B (left j) ∧ b i ∈ B (right j)) ∨
      (a i ∈ B (right j) ∧ b i ∈ B (left j)) := by
    obtain ⟨u,hu,v,hv,i,_,h⟩ := model.crosses j
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨i,.inl ⟨hu,hv⟩⟩
    exact ⟨i,.inr ⟨hv,hu⟩⟩
  choose g h using edges
  refine ⟨g,?_,?_,?_⟩
  · intro i j eq
    have hi := h i
    rw [eq] at hi
    apply simple
    rcases hi with ⟨s,t⟩|⟨s,t⟩ <;> rcases h j with ⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨model.apart _ _ _ s u,model.apart _ _ _ t v⟩
    · exact .inr ⟨model.apart _ _ _ s u,model.apart _ _ _ t v⟩
    · exact .inr ⟨model.apart _ _ _ t v,model.apart _ _ _ s u⟩
    exact .inl ⟨model.apart _ _ _ t v,model.apart _ _ _ s u⟩
  · rintro i ⟨v,u,w⟩
    apply separate i
    rcases h i with ⟨s,t⟩|⟨s,t⟩
    · exact (model.apart _ _ _ s u).trans (model.apart _ _ _ w t)
    exact (model.apart _ _ _ t w).trans (model.apart _ _ _ u s)
  intro x y flat
  funext i
  have read : Grid.difference n y i = y (left i) - y (right i) := by cases i <;> rfl
  rw [read,Function.comp_apply]
  change x (a (g i)) + x (b (g i)) = _
  rcases h i with ⟨u,v⟩|⟨u,v⟩ <;> rw [flat _ _ u,flat _ _ v] <;>
    simp [sub_eq_add_neg,CharTwo.neg_eq,add_comm]

end Boundary

end GroupOptimization.GeneralDeltaIP.Paper.S3
