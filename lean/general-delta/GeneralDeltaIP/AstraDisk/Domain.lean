import GeneralDeltaChallenges.AstraDiskThicken
import GeneralDeltaIP.AstraDisk.PChains

/-! # Closed polygonal disks and boundary incidences -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

lemma PDomain.make (p : PTrace U) (j : Jordan U) (v : Region Uᶜ V) : PDomain V := by
  rw [PDomain,j.frontier v]
  exact ⟨p,j,v⟩

lemma PDomain.front (h : PDomain U) : OnePoint.some '' lip U = frontier U := by
  refine Subset.antisymm (image_preimage_subset _ _) ?_
  intro z hz
  obtain ⟨p,rfl⟩ := h.1.plane hz
  exact ⟨p,hz,rfl⟩

lemma PDomain.poly (h : PDomain U) : PolySet (lip U) := by
  rw [PolySet,h.front]
  exact h.1

lemma PDomain.closed (h : PDomain U) : closure U = U ∪ frontier U :=
  h.2.1.closure h.2.2

lemma PDomain.openSide (h : PDomain U) : IsOpen U := h.2.1.isOpen h.2.2

lemma PDomain.outside (h : PDomain U) : Splits (frontier U)ᶜ U (closure U)ᶜ :=
  h.2.1.outside h.2.2

lemma PDomain.lip (h : PDomain U) : Disk.lip U = shade U \ finitePart U := by
  rw [Disk.lip,h.openSide.frontier_eq,shade,finitePart,preimage_sdiff]

lemma lip_sub : lip U ⊆ shade U := preimage_mono frontier_subset_closure

lemma PDomain.pair (h : PDomain U) (hx : x ∈ Disk.lip U) : twoDirections (Disk.lip U) x := by
  obtain ⟨S,hs,e⟩ := h.poly.pieces
  have j : Jordan (OnePoint.some '' carrier S) := by rw [e,h.front]; exact h.2.1
  rw [← e] at hx ⊢
  exact (jordanSectors S hs j x hx).1

lemma PDomain.keep (h : PDomain U) (x : Plane)
    (hx : x ∈ Disk.lip U) (off : (x : Sphere) ∉ closure V)
    {W : Set Sphere} (w : PDomain W) (eq : closure W = closure U ∪ closure V) :
    x ∈ Disk.lip W := by
  have hm : (x : Sphere) ∈ closure W := eq.ge (.inl (lip_sub hx))
  rw [w.lip]
  refine ⟨hm,?_⟩
  intro m
  have sub : W \ closure V ⊆ closure U := fun p hp ↦
    (eq.le (subset_closure hp.1)).resolve_right hp.2
  have inc := interior_maximal sub (w.openSide.sdiff isClosed_closure)
  rw [(h.2.1.disk h.2.2).2.2.1] at inc
  exact h.2.2.2.1 (inc ⟨m,off⟩) hx

end GroupOptimization.GeneralDeltaIP.Astra.Disk
