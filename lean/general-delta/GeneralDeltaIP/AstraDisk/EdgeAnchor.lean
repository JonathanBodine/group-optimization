import GeneralDeltaIP.AstraDisk.MoveSites
import GeneralDeltaIP.AstraDisk.Diameter

/-! # A straight interior mark on each polygonal arc -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric
open scoped Classical

namespace Clusters

variable {x y d : Plane} {A B C : Set Plane}

structure SplitAt (x y : Plane) (A : Set Plane) (m d : Plane) (B C : Set Plane) : Prop where
  point : m ∈ A \ {x,y}
  left : Arm x m B
  right : Arm y m C
  polyL : PolySet B
  polyR : PolySet C
  union : B ∪ C = A
  meet : B ∩ C = {m}
  unit : ‖d‖ = 1
  dirL : directions B m = {d}
  dirR : directions C m = {-d}

lemma splitAt (p : PolySet A) (h : Arm x y A) :
    ∃ m d B C, SplitAt x y A m d B C := by
  obtain ⟨S,s,k⟩ := p.pieces
  have inf : A.Infinite := by
    intro f
    obtain ⟨d,e⟩ := Arm.one h p
    rw [PolySet.pointDirs _ f] at e
    exact (e.ge (mem_singleton d))
  obtain ⟨m,v,off⟩ := inf.exists_notMem_finite ((tips_finite s).union (toFinite {x,y}))
  have q : m ∈ A \ {x,y} := ⟨v,fun e ↦ off (.inr e)⟩
  obtain ⟨B,C,b,c,un,hit,u,w⟩ := Arm.bisect h p q
  obtain ⟨d,hd⟩ := Arm.one b.reverse u
  obtain ⟨e,he⟩ := Arm.one c.reverse w
  have eq : directions (carrier S) m = {d,e} := by
    rw [k,← un,PolySet.unionDirs u w,hd,he,singleton_union]
  have ne := diameter s (k.ge v) (fun k ↦ off (.inl k)) eq
  have norm : ‖d‖ = 1 := (show d ∈ directions B m from hd.ge rfl).1
  exact ⟨_,_,_,_,q,b,c,u,w,un,hit,norm,hd,by rw [he,ne]⟩

def point (x : Plane) : XY := (x 0,x 1)

lemma point.continuous : Continuous point := by unfold point; fun_prop

lemma point.inject : Injective point := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  exact congrArg Prod.snd h

lemma point.line (x d : Plane) (t : ℝ) : point (x + t • d) = point x + t • point d := rfl

lemma point.neg (d : Plane) : point (-d) = -point d := rfl

lemma point.nz (h : ‖d‖ = 1) : point d ≠ 0 := by
  intro e
  have k := point.inject (show point d = point 0 from e)
  simp [k] at h

lemma armConnected (h : Arm x y A) : IsConnected A := by
  have r := h.connected.preimage_of_isOpenMap OnePoint.coe_injective
    OnePoint.isOpenEmbedding_coe.isOpenMap (image_subset_range _ _)
  rwa [preimage_image_eq _ OnePoint.coe_injective] at r

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
