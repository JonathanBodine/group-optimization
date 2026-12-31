import GeneralDeltaIP.TerminalCells.Triangle
import GeneralDeltaIP.TerminalLoad.Basic

/-! # Descending the marker representation to the original labels -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Function
open scoped Classical

private theorem factor {A E N : Type}
    (r : Bits A →ₗ[ZMod 2] Bits E) (h : Bits A →ₗ[ZMod 2] Bits N)
    (kill : ∀ x, r x = 0 → h x = 0) :
    ∃ u : Bits E →ₗ[ZMod 2] Bits N, ∀ x, u (r x) = h x := by
  obtain ⟨p,hp⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q,hq⟩ := p.exists_extend
  refine ⟨h.comp q,fun x ↦ ?_⟩
  have eq : r (q (r x)) = r x := by
    rw [show q (r x) = p (r.rangeRestrict x) from DFunLike.congr_fun hq (r.rangeRestrict x)]
    exact congrArg Subtype.val (DFunLike.congr_fun hp (r.rangeRestrict x))
  have zero := kill (q (r x) - x) (by rw [map_sub,eq,sub_self])
  rw [map_sub] at zero
  exact sub_eq_zero.mp zero

private theorem simple_even {N : Type} [Fintype N] {x : Bits N} (h : Simple x) :
    parity Set.univ x = 0 := by
  rcases h with rfl|⟨a,b,rfl⟩
  · exact map_zero _
  exact parity_pair_zero.mpr (by simp)

theorem markerCells : MarkerCells := by
  intro E C J M R _ _ _ _ _ A p g X c f stage V _ h renders simple
  have zero (w) : h w = 0 ↔ load X c w ∈ A ∧ f (load X c w) = 0 := by
    simpa only [map_zero,Submodule.mem_comap,LinearMap.comp_apply] using renders w 0
  obtain ⟨u,hu⟩ := factor (load X c) h fun w hw ↦ (zero w).mpr (by simp [hw])
  have piece_simple (j) (x) (hx : x ∈ piece X c j) : Simple (u x) := by
    let a : Marker X c := ⟨j,x,hx⟩
    have eq : load X c (Pi.single a 1) = x := load_single X c a
    rw [← eq,hu]
    exact simple a
  refine ⟨u,?_,stage.split,?_,?_⟩
  · intro x z
    have eq (hx : x ∈ X) : u x = terminal M V z ↔ x ∈ A ∧ f x = z := by
      rw [← load_range stage.split] at hx
      obtain ⟨w,rfl⟩ := hx
      rw [hu,renders]
      rfl
    exact ⟨fun a ↦ (eq a.1).mp a.2,fun a ↦
      ⟨stage.contains a.1,(eq (stage.contains a.1)).mpr a⟩⟩
  · intro x hx
    suffices parity Set.univ (u x) = 0 by simpa [parity] using this
    rw [← sum_pieces c x,map_sum,map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ simple_even (piece_simple j _ (mem_piece.mpr
      ⟨stage.split {j} x hx,Set.support_indicator_subset ..⟩))
  intro j
  have small : ∀ z ∈ (piece X c j).map u, Simple z := by
    rintro _ ⟨x,hx,rfl⟩
    exact piece_simple j x hx
  obtain ⟨W,bound,sub⟩ := simple_support _ small
  exact ⟨W,bound,fun x hx hs ↦ sub _ ⟨x,mem_piece.mpr ⟨hx,hs⟩,rfl⟩⟩

end GroupOptimization.GeneralDeltaIP.Terminal
