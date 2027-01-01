import GeneralDeltaIP.AstraDisk.OwnedChoice
import GeneralDeltaIP.TrackPull.Results
import GeneralDeltaIP.TrackLift.Results

/-! # Simultaneous placement on the subdivided wall -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}
    {I : Type} {S : I → Site r} {L R : I → Grid.Vertex n}
    {F : I → Bool → Site r → Prop} {d e : I}
    {D : Link r → ℕ} {v : I → Mark D}

open Grid

structure Placement (c : ℕ) (D : Link r → ℕ) (v : I → Mark D)
    (w : I → Bool → Vertex n) (q : (I → Bool) → Mark D → Vertex n) : Prop where
  model : ∀ a, Switch.Model (source (lo r) D) (target (hi r) D) Interior.left Interior.right (q a)
  diff : ∀ d, w d true ≠ w d false
  apart : ∀ d e, d ≠ e → ∀ a b, Gap (w d a).1.val (w e b).1.val (c+2) ∨
    Gap (w d a).2.val (w e b).2.val (c+2)
  depth : ∀ d, central (owner D (v d)) → Paper.S3.Sparse.deep c (w d true)
  read : ∀ a d, q a (v d) = w d (a d)
  fixed : ∀ a x, x ∉ range v → q a x = q (fun _ ↦ false) x

lemma placement (g : Proper r n) (large : 1000*(c+2) ≤ r)
    (ok : ∀ d, noncorner (owner D (v d))) (far : spreadWall (owner D ∘ v) (2000*(c+2))) :
    ∃ (w : I → Bool → Vertex n) (q : (I → Bool) → Mark D → Vertex n), Placement c D v w q := by
  choose L R F h using fun d ↦ g.find (ok d)
  have batch : Batch r n c (owner D ∘ v) L R F := ⟨g,far,h⟩
  obtain ⟨q,w,md,diff,small,ends⟩ := batch.choose (v := v) rfl
  obtain ⟨k,fixed,read⟩ := pathChoices (lo r) (hi r) D v q w (isolated far) ends
  refine ⟨w,fun a ↦ q a ∘ pull (lo r) (hi r) D (k a),?_,diff,
    fun d e ne a b ↦ g.apart far ne (small d a) (small e b),
    fun d u ↦ g.deep large (small d true) u,read,fixed⟩
  intro a
  have collapse := pullCollapse (lo r) (hi r) D (k a)
  have lift := liftParts _ _ _ _ _ collapse
  exact ⟨(md a).onto.comp collapse.1,fun i ↦ lift.1 _ ((md a).cells i),
    simple,fun e ↦ lift.2 _ _ ((md a).edges e)⟩

namespace Placement
variable {w : I → Bool → Vertex n} {q : (I → Bool) → Mark D → Vertex n}
    (p : Placement c D v w q)
include p

lemma unique {x' y' : Bool} (h : w d x' = w e y') : d = e := by
  by_contra ne
  have k := p.apart d e ne x' y'
  rw [h] at k
  unfold Gap at k
  omega

lemma separated : Paper.S3.Sparse.separated c (range fun i ↦ w i true) := by
  rintro _ ⟨d,rfl⟩ _ ⟨e,rfl⟩ ne
  have m := p.apart d e (fun eq ↦ ne (congrArg (fun d ↦ w d true) eq)) true true
  unfold Gap at m
  dsimp
  omega

lemma same (d : I) (a : I → Bool) (x : Mark D) (hx : x ≠ v d) :
    q a x = w d true ↔ q (fun _ ↦ false) x = w d true := by
  by_cases h : x ∈ range v
  · obtain ⟨e,rfl⟩ := h
    rw [p.read,p.read]
    exact iff_of_false (fun u ↦ hx (congrArg v (p.unique u))) (fun u ↦ hx (congrArg v (p.unique u)))
  rw [p.fixed a x h]

end Placement

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk
