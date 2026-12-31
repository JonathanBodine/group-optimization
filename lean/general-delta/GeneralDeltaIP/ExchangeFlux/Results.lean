import GeneralDeltaIP.ExchangeFlux.Basic

/-! # Characterizing the physical and canonical images under flux -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Matrix Binary Relations Subdivision PotentialTable Replication
open scoped Classical

variable {E V F : Type} [Fintype E] [Fintype V] [Fintype F]

/-- A zero physical part makes the flux pairing independent of the
physical coordinates of the test word. -/
private theorem no_charge (a z : E → V) (L : Submodule ℚ (F ⊕ E → ℚ))
    (proj : copies L Sum.inr = tension ℚ a z) (w : F ⊕ E → ℚ)
    (hw : w ∈ dual L) (zero : side F V ℚ (flux F ℚ a z w) = 0) :
    flux F ℚ a z w = 0 := by
  apply dotProduct_eq_zero
  intro t
  let u := fun v ↦ t (.inr v)
  have hit : diff ℚ a z u ∈ copies L (Sum.inr : E → F ⊕ E) := by
    rw [proj]
    exact ⟨u,rfl⟩
  obtain ⟨y,hy,eq⟩ := hit
  let q := fun i ↦ y (.inl i)
  have test : Sum.elim q (diff ℚ a z u) = y := by
    funext i
    cases i with
    | inl j => rfl
    | inr e => exact (congrFun eq e).symm
  calc
    _ = flux F ℚ a z w ⬝ᵥ Sum.elim q u := by
      apply Finset.sum_congr rfl
      rintro (i|v) _
      · rw [show flux F ℚ a z w (.inl i) = 0 from congrFun zero i,zero_mul,zero_mul]
      · rfl
    _ = 0 := by
      rw [transpose a z w q u,test,dotProduct_comm]
      exact mem_dual.mp hw _ hy

theorem graph : Graph := by
  intro E V F _ _ _ a z L H proj
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply no_charge a z L proj _ ((dual L).sub_mem hx.1 hy.1)
  rw [map_sub,map_sub,sub_eq_zero]
  exact eq

/-- The unconstrained flux image is the orthogonal of the preimage
under the potential display. -/
private theorem unpinned (a z : E → V) (U : Relations.Rel F E) :
    (dual U).map (flux F (ZMod 2) a z) = PotentialTable.canonical a z U := by
  have adj (w : Bits (F ⊕ E)) (t : Bits (F ⊕ V)) :
      flux F (ZMod 2) a z w ⬝ᵥ t = w ⬝ᵥ emit F a z t := by
    have eta : Sum.elim (phys F V t) (marks F V t) = t := by
      funext i
      cases i <;> rfl
    exact (congrArg (fun x ↦ flux F (ZMod 2) a z w ⬝ᵥ x) eta.symm).trans
      (transpose a z w (phys F V t) (marks F V t))
  rw [PotentialTable.canonical,← dual_dual ((dual U).map (flux F (ZMod 2) a z))]
  apply congrArg dual
  ext t
  constructor
  · intro h
    change emit F a z t ∈ U
    rw [← dual_dual U]
    exact mem_dual.mpr fun w hw ↦ (adj w t).symm.trans (mem_dual.mp h _ ⟨w,hw,rfl⟩)
  intro h
  apply mem_dual.mpr
  rintro _ ⟨w,hw,rfl⟩
  rw [adj,dotProduct_comm]
  exact mem_dual.mp hw _ h

theorem canonical : Canonical := by
  intro E V F _ _ _ a z T H balanced
  have image := (unpinned a z (display a z T)).trans ((uniqueness a z T).mpr balanced)
  ext x
  constructor
  · rintro ⟨w,⟨hw,zero⟩,rfl⟩
    refine ⟨image ▸ (show flux F (ZMod 2) a z w ∈
      (dual (display a z T)).map (flux F (ZMod 2) a z) from ⟨w,hw,rfl⟩),?_⟩
    apply LinearMap.mem_ker.mpr
    funext j
    obtain ⟨_,i,hi,rfl⟩ := j
    exact congrFun (LinearMap.mem_ker.mp zero) ⟨.inl i,Set.mem_image_of_mem _ hi⟩
  rintro ⟨hx,zero⟩
  rw [← image] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  refine ⟨w,⟨hw,?_⟩,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext j
  obtain ⟨_,i,hi,rfl⟩ := j
  exact congrFun (LinearMap.mem_ker.mp zero) ⟨.inl i,Set.mem_image_of_mem _ hi⟩

end GroupOptimization.GeneralDeltaIP.PathExchange
