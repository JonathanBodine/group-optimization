import GeneralDeltaIP.AstraDisk.Indicators
import GeneralDeltaIP.AstraDisk.Rooms

/-! # From flag markers to the actual regions containing each edge -/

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

variable {f : F → Prop} {e : E}

structure Coded (A : List (Port E)) (a b : E → V) (c d : E → F)
    (f : F → Prop) (S : Set E) (U W : Set Sphere) : Prop where
  drawing : Fold a b A
  cut : partitionBy c d f S
  circle : Jordan (curve A a b S)
  sides : Splits (curve A a b S)ᶜ U W
  axis_value : ∀ i : Port E, i.1 ∉ S → ((axis (loc A i) : Sphere) ∈ U ↔ f (c i.1))

lemma code (h : Fold a b (names L)) (j : Jordan (curve (names L) a b S))
    (q : partitionBy c d f S) (k : Cluster a b c d (active a b) L x) :
    ∃ U W, Coded (names L) a b c d f S U W := by
  obtain ⟨U,W,t⟩ := j.partition
  obtain ⟨U,W,t,start⟩ : ∃ U W, Splits (curve (names L) a b S)ᶜ U W ∧ (marker U 0 ↔ f x) := by
    by_cases v : marker U 0 ↔ f x
    · exact ⟨_,_,t,v⟩
    exact ⟨_,_,t.symm,by rw [marker_other t]; tauto⟩
  refine ⟨_,_,h,q,j,t,?_⟩
  intro i m
  obtain ⟨s,p,rfl⟩ := List.mem_map.mp (k.complete i)
  have sound := k.trail.step s p
  obtain ⟨K,M,rfl⟩ := List.mem_iff_append.mp p
  obtain ⟨_,v,rfl,_⟩ := Thread.append.mp k.trail.spells
  rw [← (off_port h t m).1,marked_pos k.trail.unique,follow h j t q k.trail start rfl v]
  rcases pairCases sound with ⟨r,_⟩|⟨r,_⟩
  · rw [r]; rfl
  rw [r]
  exact ((q _).mp m).symm

lemma Coded.flip (h : Coded A a b c d f S U W) : Coded A a b c d (fun y ↦ ¬f y) S W U := by
  refine ⟨h.drawing,fun e ↦ ?_,h.circle,h.sides.symm,?_⟩
  · rw [h.cut e]; tauto
  intro i m
  rw [← h.axis_value i m,← (off_port h.drawing h.sides m).1,
    ← (off_port h.drawing h.sides.symm m).1]
  exact marker_other h.sides _

lemma Fold.midOn (h : Fold a b A) (e : E) : (Book.lower A e : Sphere) ∈ curve A a b S ↔ e ∈ S := by
  constructor
  · intro m
    obtain ⟨i,l,r⟩ := inCurve.mp (OnePoint.coe_injective.mem_set_image.mp m)
    exact h.down r ▸ l
  exact fun m ↦ bend_sub (i := (e,false)) m (Arc.right (bend_arm A a b (e,false)).2)

lemma Fold.inner (h : Fold a b A) (off : i.1 ∉ S) :
    OnePoint.some '' bend A a b i \
      {(Book.upper A a b (owner a b i) : Sphere),(Book.lower A i.1 : Sphere)} ⊆ (curve A a b S)ᶜ := by
  rintro _ ⟨⟨z,l,rfl⟩,m⟩ n
  obtain ⟨j,p,q⟩ := inCurve.mp (OnePoint.coe_injective.mem_set_image.mp n)
  have ne : i ≠ j := by rintro rfl; exact off p
  exact m ((h.meet ne l q).imp (fun r ↦ congrArg OnePoint.some r.2)
    (fun r ↦ congrArg OnePoint.some r.2))

lemma Coded.closed (k : Coded A a b c d f S U W) (off : i.1 ∉ S) (yes : f (c i.1)) :
    OnePoint.some '' bend A a b i ⊆ closure U := by
  obtain ⟨con,eq⟩ := Arc.remove (bend_arm A a b i).2
  rw [←eq]
  apply closure_mono
  refine k.sides.region.include con (k.drawing.inner off) ?_
  refine ⟨_,(k.axis_value i off).mpr yes,⟨_,.inl (left_mem_segment ..),rfl⟩,?_⟩
  rintro (e|e)
  · have eq := OnePoint.coe_injective e
    exact (upper_above A a b (owner a b i)).ne (congrArg (fun z : Plane ↦ z 1) eq)
  have eq := OnePoint.coe_injective (mem_singleton_iff.mp e)
  exact (lower_below A i.1).ne' (congrArg (fun z : Plane ↦ z 1) eq)

lemma Coded.edges (k : Coded A a b c d f S U W) (off : e ∉ S) (yes : f (c e)) :
    OnePoint.some '' strand (bend A a b) e ⊆ closure U := by
  rw [strand,image_union]
  exact union_subset (k.closed (i := (e,false)) off yes) (k.closed (i := (e,true)) off yes)

lemma Coded.mid (k : Coded A a b c d f S U W) (off : e ∉ S) :
    (lower A e : Sphere) ∈ U ↔ f (c e) := by
  have m := Arc.right (bend_arm A a b (e,false)).2
  have no := mt (k.drawing.midOn (S := S) e).mp off
  constructor
  · intro q
    by_contra bad
    have n := k.flip.closed (i := (e,false)) off bad m
    rw [k.circle.closure k.sides.symm.region] at n
    exact disjoint_left.mp k.sides.apart q (n.resolve_right no)
  intro y
  have n := k.closed (i := (e,false)) off y m
  rw [k.circle.closure k.sides.region] at n
  exact n.resolve_right no

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
