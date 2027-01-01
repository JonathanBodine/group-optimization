import GeneralDeltaIP.AstraDisk.Traces

/-! # Topological separation gives the nested cuts and face labels -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V F : Type} {m n k : ℕ} {a b : E → V}
    {v : V → Plane} {p : Fin (m+1) → V} {y : Fin (n+1) → V}
    {u : E → Plane} {J : E × Bool → Set Plane} {U W : Set Sphere}
    {l r : E → F} {q : Fin (m+1) → F} {d : Fin (n+1) → F}
    {A : Set Plane} {f : F → Set Plane}

open Relations WallGraph Traversal
variable {C D H : Set Sphere} {X Z : Set V} {R : Fin k → Set V}

lemma Picture.separate (h : Picture a b v u J) (s : Splits Cᶜ D H)
    (sub : C ⊆ traceOn a b v J X) (t : whole a b Z)
    (l : ∃ x ∈ Z, (v x : Sphere) ∈ D) (r : ∃ y ∈ Z, (v y : Sphere) ∈ H) :
    meets X Z := by
  by_contra miss
  have off (x) (m : x ∈ Z) : x ∉ X := fun a ↦ miss ⟨_,a,m⟩
  obtain ⟨x,hx,px⟩ := l
  obtain ⟨y,hy,py⟩ := r
  let z : Bits V := fun i ↦ if (v i : Sphere) ∈ D then 1 else 0
  have same : z x = z y := by
    apply t z _ x hx y hy
    rintro _ hi _ hj ⟨e,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · simp only [z,h.stays s.region sub (off _ hi) (off _ hj)]
    simp only [z,h.stays s.region sub (off _ hj) (off _ hi)]
  have no : (v y : Sphere) ∉ D := fun m ↦ disjoint_left.mp s.apart m py
  simp [z,px,no] at same

lemma Belt.nest (h : Belt a b v u J U W p y) (g : Separators a b v J U W R) :
    Journey.Nest a b p (range y) R := by
  have out (i) : (v (p i) : Sphere) ∈ closure U := frontier_subset_closure (h.outer.onRim i)
  have inn (i) : (v (y i) : Sphere) ∈ closure W := frontier_subset_closure (h.inner.onRim i)
  refine ⟨g.apart,g.tied,?_,?_,?_⟩
  · intro i
    obtain ⟨C,D,H,_,s,_,inc,l,_⟩ := g.layers i
    apply disjoint_left.mpr
    rintro _ m ⟨j,rfl⟩
    exact s.region.2.1 (l (out j)) (inc ⟨_,⟨_,m,rfl⟩,rfl⟩)
  · intro i
    obtain ⟨C,D,H,_,s,_,inc,_,r,_⟩ := g.layers i
    apply disjoint_left.mpr
    rintro _ m ⟨j,rfl⟩
    exact s.symm.region.2.1 (r (inn j)) (inc ⟨_,⟨_,m,rfl⟩,rfl⟩)
  intro i Z t first last
  obtain ⟨C,D,H,_,s,sub,_,l,r,outer,inner⟩ := g.layers i
  apply h.separate s sub t
  · rcases first with ⟨_,⟨j,rfl⟩,m⟩|⟨j,jl,x,hx,m⟩
    · exact ⟨_,m,l (out j)⟩
    exact ⟨_,m,outer j jl ⟨_,⟨_,hx,rfl⟩,rfl⟩⟩
  rcases last with ⟨_,⟨j,rfl⟩,m⟩|⟨j,jl,x,hx,m⟩
  · exact ⟨_,m,r (inn j)⟩
  exact ⟨_,m,inner j jl ⟨_,⟨_,hx,rfl⟩,rfl⟩⟩

lemma Survey.fence [Fintype E] {q : Gleams (sizes m n) → F}
    (h : Survey a b v u J (double U W) (together p y) l r q f A)
    (g : Separators a b v J U W R) (i) :
    Angular.fence a b l r (fun i ↦ q ⟨false,i⟩) (fun j ↦ q ⟨true,j⟩) (R i) := by
  obtain ⟨C,D,H,_,s,sub,_,left,right,_⟩ := g.layers i
  have inc := sub.trans (trace_ink a b v u J _)
  have eq : OnePoint.some '' finitePart C = C :=
    image_preimage_eq_of_subset (inc.trans (image_subset_range ..))
  have incl : finitePart C ⊆ A := fun _ m ↦ h.sub (OnePoint.coe_injective.mem_set_image.mp (inc m))
  rw [← eq] at s
  refine ⟨inside D ∘ f,funext fun j ↦ ?_,funext fun j ↦ ?_,?_⟩
  · obtain ⟨y,m,v,x,k⟩ := h.gap ⟨false,j⟩
    exact inside.yes s.region incl k v (left (subset_closure m))
  · obtain ⟨y,m,v,_⟩ := h.gap ⟨true,j⟩
    exact inside.no s.apart v (right (subset_closure m))
  intro e ne
  by_contra off
  have no : u e ∉ finitePart C := fun m ↦ off (h.caps.atMidpoint (sub m))
  exact ne (inside.off s incl no (h.edge e))

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
