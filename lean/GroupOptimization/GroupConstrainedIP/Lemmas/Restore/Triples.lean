import GroupOptimization.GroupConstrainedIP.Lemmas.Restore.StarData

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Restore

open Polyhedra Matrix StarRefinement Assembly Signed Finset
open scoped Classical

theorem addSelf (a : Binary) : a + a = 0 := by
  rw [← sub_neg_eq_add, ZMod.neg_eq_self_mod_two, sub_self]

namespace Triples

variable {α : Type} [Fintype α] {e : ℕ} (f : α × Fin 3 ≃ Fin e)
  {R : Type} [CommRing R]

def graph : Graph 3 e := ⟨fun i ↦ (f.symm i).2, fun i ↦ (f.symm i).2 + 1⟩

def arm (a : α) : Fin 3 ↪ Fin e :=
  ⟨fun i ↦ f (a,i), fun _ _ h ↦ (Prod.mk.inj (f.injective h)).2⟩

omit [Fintype α] in
theorem loopless : (graph f).Loopless := by
  intro i
  change (f.symm i).2 ≠ (f.symm i).2 + 1
  simp

theorem criterion (x : Fin e → R) :
    Kernel (.graphic 3 (graph f)) x ↔
      ∀ i j : Fin 3, ∑ a, x (f (a,i)) = ∑ a, x (f (a,j)) := by
  let s := fun j : Fin 3 ↦ ∑ a, x (f (a,j))
  have calcRow (i : Fin 3) :
      ((Digraph.incidence (graph f)).map (Int.castRingHom R) *ᵥ x) i = s (i-1) - s i := by
    simp only [s, mulVec, dotProduct, ← f.sum_comp, Fintype.sum_prod_type]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.map_apply, Digraph.incidence, graph, Equiv.symm_apply_apply]
    fin_cases i <;> simp [Fin.sum_univ_three,show (-1 : Fin 3) = 2 by decide] <;> ring
  change ((Digraph.incidence (graph f)).map (Int.castRingHom R) *ᵥ x = 0) ↔ _
  rw [funext_iff]
  simp only [calcRow, Pi.zero_apply, sub_eq_zero]
  constructor
  · intro h
    have h1 : s 0 = s 1 := h 1
    have h2 : s 1 = s 2 := h 2
    change ∀ i j, s i = s j
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h1,h2]
  · exact fun h i ↦ h _ _

theorem line (a : α) :
    LineOn (Set.range (arm f a)) (Kernel (R := R) (.graphic 3 (graph f))) := by
  intro y hy
  have val (j : Fin 3) : ∑ b, y (f (b,j)) = y (arm f a j) := by
    refine sum_eq_single_of_mem a (mem_univ _) fun b _ hn ↦ hy _ ?_
    rintro ⟨k,hk⟩
    exact hn (Prod.mk.inj (f.injective hk)).1.symm
  rw [criterion]
  simp only [val]
  exact ⟨fun h _ ⟨i,hi⟩ _ ⟨j,hj⟩ ↦ hi ▸ hj ▸ h i j,
    fun h i j ↦ h _ ⟨i,rfl⟩ _ ⟨j,rfl⟩⟩

theorem form (a : α) : MarkerForm (Set.range (arm f a)) (.graphic 3 (graph f)) := by
  refine ⟨line f a,line f a,?_⟩
  change DirectedTriangle (graph f) _
  refine ⟨by rw [Set.ncard_range_of_injective (arm f a).injective]; simp,
    Function.Embedding.refl _,fun i ↦ ⟨f (a,i),⟨i,rfl⟩,?_⟩⟩
  simp [graph]

theorem extend (a b : α) (hne : a ≠ b) (w : Vec Binary 3) :
    ∃ y, Kernel (.graphic 3 (graph f)) y ∧ y ∘ arm f a = w := by
  let y := fun t ↦ (if (f.symm t).1 = a then w (f.symm t).2 else 0) +
    (if (f.symm t).1 = b then w (f.symm t).2 else 0)
  refine ⟨y,(criterion f y).mpr ?_,funext fun i ↦ by change y (f (a,i)) = _; simp [y,hne]⟩
  intro i j
  simp [y,sum_add_distrib,addSelf]

end Triples
end GroupOptimization.GroupConstrainedIP.Restore
