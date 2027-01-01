import GeneralDeltaIP.AstraDisk.ContourCycle
import GeneralDeltaIP.AstraDisk.Kink

/-! # The integer ports switch sides exactly at crossings -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {E V F : Type} {a b : E → V} {c d : E → F}
    {i j : Port E} {A : List (Port E)} {z : Plane} {x : F}
    {L : List (Record E F)}
    {S : Set E} {U W C : Set Sphere} {n : ℕ} {t : ℝ}

open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings

def curve (A : List (Port E)) (a b : E → V) (S : Set E) :=
  OnePoint.some '' trace A a b S

def marker (U : Set Sphere) (n : ℕ) := horizontal ((n:ℝ)-1/2) ∈ U

lemma inCurve : z ∈ trace A a b S ↔ ∃ i, i.1 ∈ S ∧ z ∈ bend A a b i := by
  constructor
  · intro m
    obtain ⟨e,l,k⟩ := mem_iUnion₂.mp m
    exact k.elim (fun b ↦ ⟨(e,false),l,b⟩) (fun b ↦ ⟨(e,true),l,b⟩)
  rintro ⟨⟨e,u⟩,l,m⟩
  exact mem_iUnion₂.mpr ⟨e,l,by cases u; exact .inl m; exact .inr m⟩

lemma bend_sub (h : i.1 ∈ S) : OnePoint.some '' bend A a b i ⊆ curve A a b S :=
  image_mono (fun _ k ↦ inCurve.mpr ⟨i,h,k⟩)

lemma onAxis (m : horizontal t ∈ curve A a b S) : ∃ i : Port E, i.1 ∈ S ∧ t = loc A i := by
  obtain ⟨i,k,h⟩ := inCurve.mp (show point t 0 ∈ trace A a b S from
    OnePoint.coe_injective.mem_set_image.mp m)
  have e : point t 0 = axis (loc A i) := h.elim (fun m ↦ ray_zero m rfl) (fun m ↦ ray_zero m rfl)
  exact ⟨i,k,congrArg (fun x : Plane ↦ x 0) e⟩

lemma gap (l : t ∈ Ioo ((n:ℝ)-1) (n:ℝ)) : horizontal t ∉ curve A a b S := by
  rintro m
  obtain ⟨i,_,rfl⟩ := onAxis m
  have g : (loc A i : ℝ)+1 ≤ (n:ℝ) := by
    exact_mod_cast (show loc A i + 1 ≤ n from by exact_mod_cast l.2)
  linarith [l.1]

lemma before_port (s : Splits (curve A a b S)ᶜ U W) (l : t ∈ Ioo ((n:ℝ)-1) (n:ℝ)) :
    horizontal t ∈ U ↔ marker U n := by
  have sub : horizontal '' Ioo ((n:ℝ)-1) n ⊆ (curve A a b S)ᶜ := by
    rintro _ ⟨x,h,rfl⟩; exact gap h
  have p := mem_image_of_mem horizontal l
  have q := mem_image_of_mem horizontal (show (n:ℝ)-1/2 ∈ Ioo ((n:ℝ)-1) n from
    ⟨by linarith,by linarith⟩)
  rcases s.determine (isPreconnected_Ioo.image _ horizontal_cont.continuousOn) sub with m|m
  · exact iff_of_true (m p) (m q)
  exact iff_of_false (fun l ↦ disjoint_left.mp s.apart l (m p))
    (fun l ↦ disjoint_left.mp s.apart l (m q))

lemma marker_other (s : Splits (curve A a b S)ᶜ U W) (n) :
    marker W n ↔ ¬marker U n := by
  have k : horizontal ((n:ℝ)-1/2) ∈ U ∪ W := s.cover.ge
    (gap (n := n) ⟨by linarith,by linarith⟩)
  exact ⟨fun l r ↦ disjoint_left.mp s.apart r l,k.resolve_left⟩

lemma off_port (h : Fold a b A) (s : Splits (curve A a b S)ᶜ U W) (e : i.1 ∉ S) :
    (marker U (loc A i) ↔ (axis (loc A i) : Sphere) ∈ U) ∧ (marker U (loc A i) ↔ marker U (loc A i+1)) := by
  let n := loc A i
  let B := Ioo ((n:ℝ)-1) ((n:ℝ)+1)
  have sub : horizontal '' B ⊆ (curve A a b S)ᶜ := by
    rintro _ ⟨t,⟨l,r⟩,rfl⟩ m
    obtain ⟨j,p,rfl⟩ := onAxis m
    have hi : n < loc A j + 1 := by exact_mod_cast (by linarith : (n:ℝ) < loc A j + 1)
    have hj : loc A j < n+1 := by exact_mod_cast r
    exact e ((congrArg Prod.fst (loc_inj (h.top.complete j)
      (show loc A j = n by omega))) ▸ p)
  have p := mem_image_of_mem horizontal (show (n:ℝ)-1/2 ∈ B from ⟨by linarith,by linarith⟩)
  have q := mem_image_of_mem horizontal (show (n:ℝ) ∈ B from ⟨by linarith,by linarith⟩)
  have r := mem_image_of_mem horizontal (show ((n+1:ℕ):ℝ)-1/2 ∈ B from
    ⟨by push_cast; linarith,by push_cast; linarith⟩)
  rcases s.determine (isPreconnected_Ioo.image _ horizontal_cont.continuousOn) sub with m|m
  · exact ⟨iff_of_true (m p) (m q),iff_of_true (m p) (m r)⟩
  have no : ¬marker U n := fun l ↦ disjoint_left.mp s.apart l (m p)
  exact ⟨iff_of_false no (fun l ↦ disjoint_left.mp s.apart l (m q)),
    iff_of_false no (fun l ↦ disjoint_left.mp s.apart l (m r))⟩

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
