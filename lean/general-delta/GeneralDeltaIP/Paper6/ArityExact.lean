import GeneralDeltaIP.Paper6.ArityApart

/-! # Every nonzero marker of a second-round cell is elementary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

variable {E J R : Type} {A : Space E} {D T : Set E}
  {g : Bits E →ₗ[F] Bits R} {q p : E → J}

theorem Three.no_split (h : Three q D) (left : Single q (D ∩ T))
    (right : Single q (D ∩ Tᶜ)) : False := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := h
  by_cases a : x ∈ T <;> by_cases b : y ∈ T
  · exact xy (left ⟨hx,a⟩ ⟨hy,b⟩)
  · by_cases c : z ∈ T
    · exact xz (left ⟨hx,a⟩ ⟨hz,c⟩)
    exact yz (right ⟨hy,b⟩ ⟨hz,c⟩)
  · by_cases c : z ∈ T
    · exact yz (left ⟨hy,b⟩ ⟨hz,c⟩)
    exact xz (right ⟨hx,a⟩ ⟨hz,c⟩)
  exact xy (right ⟨hx,a⟩ ⟨hy,b⟩)

theorem Levels.whole (h : Levels A g q p) (j : J) :
    Whole q (fiber p j) :=
  fun i k eq mem ↦ (h.coarse i k eq).symm.trans mem

variable [Fintype E] [Fintype J] [Fintype R]

theorem Levels.elementary (h : Levels A g q p) (j : J) (z : Bits R)
    (hz : z ∈ (keep A (fiber p j)).map g) (nz : z ≠ 0) :
    ∃ y, Pair.Elementary (keep A (fiber p j)) y ∧ g y = z := by
  by_contra no
  obtain ⟨S,a,b,d,az,bz⟩ := division (h.small j) hz nz no
  rcases h.wide j with tiny|large
  · obtain ⟨x,hx,rfl⟩ := hz
    have ne : x ≠ 0 := fun eq ↦ nz (by rw [eq,map_zero])
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have low : width A g (fiber p j) ≤ 1 := by
      rw [tiny.whole (h.whole j) (supported_keep hx hi)]
      exact h.thin _
    have eq : g (S.indicator x) = 0 := by
      by_contra nx
      have same := one_direction low ⟨_,d.left _ hx,rfl⟩ ⟨x,hx,rfl⟩ nx nz
      exact az ((congrArg a same.symm).trans (d.zero _ hx))
    have same : g (Sᶜ.indicator x) = g x := by
      have z := congrArg g (split_compl S x)
      rwa [map_add,eq,zero_add] at z
    exact bz ((congrArg b same.symm).trans (d.away _ hx))
  obtain ⟨T,w,l,r⟩ := d.apart h.inside (h.whole j) h.thin
  exact large.no_split
    (h.low j _ Set.inter_subset_left (whole_inter (h.whole j) w) l)
    (h.low j _ Set.inter_subset_left (whole_inter (h.whole j) w.compl) r)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
