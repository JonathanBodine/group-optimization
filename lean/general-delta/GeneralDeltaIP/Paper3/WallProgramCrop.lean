import GeneralDeltaIP.Paper3.WallProgramRoute

/-! # Cutting down a displayed grid and retaining original edge indices -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot

open Grid Interior

variable {G : Host} {k d : ℕ}

namespace Node
variable (u : Node G (k+1))

def cut (S : Set (Fin u.n)) (R : Vertex (Search.stage G.t k) → Set (Fin G.v))
    (h : Model (G.a ∘ u.f) (G.b ∘ u.f) S left right R) : Crop u := by
  let keep := S.toFinset.orderEmbOfFin rfl
  have ran : Set.range keep = S := by rw [Finset.range_orderEmbOfFin]; simp
  refine ⟨_,keep,keep.injective,R,?_⟩
  have lift {x y} (e : Adj (G.a ∘ u.f) (G.b ∘ u.f) S x y) :
      Adj (G.a ∘ u.f ∘ keep) (G.b ∘ u.f ∘ keep) Set.univ x y := by
    obtain ⟨j,hj,q⟩ := e
    obtain ⟨i,rfl⟩ := ran.ge hj
    exact ⟨i,Set.mem_univ _,q⟩
  refine ⟨h.live,h.apart,fun i q p ↦ h.tied i q (fun x a y b e ↦ p x a y b (lift e)),?_⟩
  intro e
  obtain ⟨x,hx,y,hy,q⟩ := h.crosses e
  exact ⟨x,hx,y,hy,lift q⟩

theorem cut_range (S : Set (Fin u.n)) (R : Vertex (Search.stage G.t k) → Set (Fin G.v))
    (h : Model (G.a ∘ u.f) (G.b ∘ u.f) S left right R) :
    Set.range (u.cut S R h).keep = S := by
  change Set.range (S.toFinset.orderEmbOfFin rfl) = S
  rw [Finset.range_orderEmbOfFin]
  simp

def shift (k t : ℕ) (rhs : Bool) := if rhs then Search.stage t k + 1 else 0

theorem fit (G : Host) (k : ℕ) (rhs : Bool) :
    shift k G.t rhs + Search.stage G.t k ≤ Search.stage G.t (k+1) := by
  have pos : 0 < Search.stage G.t k := by
    have := G.ht
    unfold Search.stage
    positivity
  have step : Search.stage G.t (k+1) = 18*Search.stage G.t k := by
    unfold Search.stage
    rw [pow_succ]
    ring
  unfold shift
  split <;> omega

def squareCrop (rhs : Bool) : Crop u :=
  u.cut _ _ (local_model u.grid.property (fit G k rhs))

theorem free : Independent u.space (Set.range (u.squareCrop false).keep)
    (Set.range (u.squareCrop true).keep) := by
  rw [squareCrop,squareCrop,cut_range,cut_range]
  apply independent
  apply Set.disjoint_left.mpr
  intro v first second
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp first
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp second
  have eq := congrArg (fun p ↦ p.1.val) (u.grid.property.apart _ _ v hx hy)
  simp [move,shift] at eq
  omega

end Node

namespace Crop
open Binary Saturation Cap

variable {u : Node G (k+1)} (C : Crop u)

theorem contained : Set.range C.child.f ⊆ Set.range u.f := by
  rintro _ ⟨i,rfl⟩
  exact ⟨C.keep i,rfl⟩

theorem level (L : Submodule ℚ (Fin G.N → ℚ)) :
    C.child.level L = cost (project (copies L u.f) (Set.range C.keep))
      (project u.space (Set.range C.keep)) := by
  let e := Equiv.ofInjective C.keep C.inj
  have re : copies L C.child.f = copies (project (copies L u.f) (Set.range C.keep)) e := by
    rw [Replication.copies,project,Replication.copies,Replication.copies,← Submodule.map_comp,← Submodule.map_comp]
    rfl
  have graph_eq : C.child.space = copies (project u.space (Set.range C.keep)) e := by
    rw [Node.space,Node.space,Diamond.graph_project]
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,⟨p,rfl⟩,rfl⟩
    rintro ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨p,rfl⟩
  rw [Node.level,re,graph_eq]
  unfold cost
  erw [rho_copies e.surjective,modTwo_copies e.surjective,codimSum_equiv]

end Crop

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
