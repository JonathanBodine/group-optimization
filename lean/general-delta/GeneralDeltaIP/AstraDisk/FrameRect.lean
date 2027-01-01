import GeneralDeltaIP.AstraDisk.FrameEdges

/-! # A rectangle homeomorphism with prescribed vertical sides -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Metric Topology Filter EuclideanGeometry Schoenflies.Plane
open scoped OnePoint

variable {U V C D A B E F S T K L : Set Sphere} {p q : Bridge C D U V}
    {x y : Sphere}

structure Rectangle (a : Bar p) (b : Bar q) (A E S : Set Sphere) where
  f : square → Sphere
  cont : Continuous f
  inj : Injective f
  cover : range f = closure S
  left : ∀ t, f (0,t) = a.f t
  right : ∀ t, f (1,t) = b.f t
  lower_iff : ∀ {z}, f z ∈ A ↔ z.2 = 0
  upper_iff : ∀ {z}, f z ∈ E ↔ z.2 = 1

namespace Frame

lemma carry (h : PDomain U) (j : Jordan C) (s : Region Cᶜ V)
    (e : frontier U ≃ₜ C) :
    ∃ f : Sphere ≃ₜ Sphere, f '' closure U = closure V ∧
      ∀ x : frontier U, f x.val = (e x).val := by
  obtain ⟨_,m⟩ := extendSphere (e.trans j.some)
  obtain ⟨a,ma,sa⟩ := m.normalize h.2.2
  obtain ⟨_,n⟩ := extendSphere j.some
  obtain ⟨b,mb,sb⟩ := n.normalize s
  refine ⟨a.trans b.symm,?_,fun z ↦ ?_⟩
  · rw [show ⇑(a.trans b.symm) = b.symm ∘ a from rfl,image_comp,
      a.image_closure,sa,← sb,← b.image_closure,image_reverse]
  rw [Homeomorph.trans_apply,ma z,Homeomorph.trans_apply,← mb (e z),b.symm_apply_apply]

lemma fit {f : square → Sphere} (hi : Injective f) (k : Trace K x y)
    (t : unitInterval) (eq : ∀ i, f (i,t) = k.f i) {z : square} :
    f z ∈ K ↔ z.2 = t := by
  constructor
  · intro m
    obtain ⟨i,he⟩ := k.cover.ge m
    exact congrArg Prod.snd (hi (he.symm.trans (eq i).symm))
  intro he
  exact (eq z.1 ▸ k.mem z.1 : f (z.1,t) ∈ K) |> fun m ↦
    (show (z.1,t) = z from Prod.ext rfl he.symm) ▸ m

end Frame

open GroupOptimization.GeneralDeltaIP.Astra.Disk.Frame

lemma rectangle (h : Gates p q) (k : AnnularHalf p q A E S) (a : Bar p) (b : Bar q) :
    Nonempty (Rectangle a b A E S) := by
  let c := k.upper.trace
  let d := k.lower.trace
  obtain ⟨W,t,inc,sh,br,_⟩ := boxDisk 0 (by norm_num : (0 : ℝ) < 1)
  have front : Frame.rim = frontier W := by rw [rim_eq,← br,t.front]
  have whole : range grid = closure W := by
    rw [grid_range,← sh]
    exact Subset.antisymm (image_preimage_subset _ _) (by
      intro z hz
      obtain ⟨y,_,rfl⟩ := inc hz
      exact ⟨y,hz,rfl⟩)
  have al := Frame.align a b c d h k
  rw [front] at al
  obtain ⟨e,r⟩ := al.realize
  obtain ⟨g,im,m⟩ := carry t k.jordan k.region e
  let f := g ∘ grid
  have inject : Injective f := g.injective.comp grid_inj
  have law (i : Frame.param) : g (source i) = target a b c d i := by
    let z : frontier W := ⟨source i,al.coversLeft.le (mem_range_self i)⟩
    exact (m z).trans (r i z rfl)
  refine ⟨f,g.continuous.comp grid_cont,inject,?_,fun i ↦ law (.inl (.inl (.inl i))),
    fun i ↦ law (.inl (.inl (.inr i))),fun {_} ↦ Frame.fit inject d 0 (fun i ↦ law (.inr i)),
    fun {_} ↦ Frame.fit inject c 1 (fun i ↦ law (.inl (.inr i)))⟩
  unfold f
  rw [range_comp,whole,im]

end GroupOptimization.GeneralDeltaIP.Astra.Disk
