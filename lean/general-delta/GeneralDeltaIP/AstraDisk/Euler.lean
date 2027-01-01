import GeneralDeltaIP.AstraDisk.Trail

/-! # Splicing unused dual incidences into a maximal trail -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {I J E V F : Type} {a b : E → V} {c d : E → F}
    {l r : I → F} {x y z : F} {u v : V}
    {s t : Mark I F} {L M N : List (Mark I F)}
    {S T : Finset I} {i : I}

lemma Local.tour [Fintype I] (g : Local l r S) (m : i ∈ S) :
    ∃ L x, Trail l r L x x ∧ used L = S := by
  obtain ⟨L,x,y,t,ne,sub,maximal⟩ := g.maximal m
  have close : x = y := by
    by_contra k
    let f : Bits F := fun z ↦ if z = y then 1 else 0
    have eq : ∑ j ∈ used L, (f (l j) + f (r j)) = 0 := by
      rw [Finset.sum_subset sub _]
      · exact g.even f
      intro j h fresh
      have miss : ¬(l j = y ∨ r j = y) := by
        intro inc
        obtain ⟨z,N,k,e⟩ := t.extend fresh inc
        exact maximal j h fresh ⟨_,_,_,k,e⟩
      simp [f,(not_or.mp miss).1,(not_or.mp miss).2]
    unfold used at eq
    rw [t.sum f] at eq
    simp [f,k] at eq
  subst y
  refine ⟨L,x,t,Finset.Subset.antisymm sub ?_⟩
  let A := {z | ∃ j ∈ used L, l j = z ∨ r j = z}
  have out (j) (h : j ∈ S) (fresh : j ∉ used L) (z : F) (inc : l j = z ∨ r j = z) :
      z ∉ A := by
    rintro ⟨i,m,k⟩
    obtain ⟨N,p,e⟩ := t.rotate m k
    obtain ⟨w,M,q,eq⟩ := p.extend (show j ∉ used N by rwa [e]) inc
    exact maximal j h fresh ⟨_,_,_,q,by rw [eq,e]⟩
  let f : Bits F := fun z ↦ if z ∈ A then 1 else 0
  have flat (j) (h : j ∈ S) : f (l j) = f (r j) := by
    by_cases m : j ∈ used L
    · exact (ite_eq_left (show l j ∈ A from ⟨j,m,.inl rfl⟩)).trans
        (ite_eq_left (show r j ∈ A from ⟨j,m,.inr rfl⟩)).symm
    simp [f,out j h m _ (.inl rfl),out j h m _ (.inr rfl)]
  obtain ⟨v,same⟩ := g.same f flat
  obtain ⟨j,h⟩ := ne
  have one : 1 = v := (ite_eq_left (show l j ∈ A from ⟨j,h,.inl rfl⟩)).symm.trans (same j (sub h)).1
  intro k hk
  by_contra miss
  have zero : 0 = v := (ite_eq_right (out k hk miss _ (.inl rfl))).symm.trans (same k hk).1
  exact one_ne_zero (one.trans zero.symm)

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
