import GeneralDeltaIP.AstraDisk.RoomPages
import GeneralDeltaIP.CarveConnected.Results

/-! # The nested polygonal disks supply the full stack of graph pages -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V F : Type} {m n k : ℕ} {a b : E → V}
    {H : Set E} {v : V → Plane} {u : H → Plane} {J : H × Bool → Set Plane}
    {U D W : Set Sphere} {p : Fin (m+1) → V} {y : Fin (n+1) → V}
    {e : Fin (n+1) → H} {X : Set V}
    {l r : E → F} {q : Fin (m+1) → F} {f : F → Set Plane} {A : Set Plane}

lemma Rooms.nest {D : ℕ → Set Sphere} {R : ℕ → Set V} (t : Rooms a b H J U D R n)
    {i j} (hi : 0 < i) (lt : i < j) (hj : j ≤ n+1) : closure (D j) ⊆ D i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have inc := t.2 j (by omega) (by omega)
    by_cases h : i = j
    · exact h.symm ▸ inc
    exact inc.trans (subset_closure.trans (ih (by omega) (by omega)))

variable [Fintype E]

lemma Layout.chain {D : ℕ → Set Sphere} {R : ℕ → Set V}
    (h : Layout a b H v u J U p l r q f A) (t : Rooms a b H J U D R n) :
    Tiers.Chain (range p) R (room v ∘ D) (n+1) := by
  constructor
  · intro i hi hj
    obtain ⟨_,y,e,eq,g⟩ := t.1 i hi hj
    rw [← eq]
    exact (h.page g).reg.dis.symm
  · intro i hi hj
    obtain ⟨_,y,e,eq,g⟩ := t.1 i hi hj
    rw [← eq]
    exact disjoint_union_right.mpr ⟨(h.page g).sep,(h.page g).base⟩
  intro i j hi lt hj
  obtain ⟨_,y,e,eq,g⟩ := t.1 j (by omega) hj
  obtain ⟨W,s,_⟩ := g.sides
  rw [← eq]
  intro x m
  apply t.nest hi lt hj
  rw [g.circle.closure s.region]
  exact m.elim (fun k ↦ .inr (mem_image_of_mem _ ((h.map.vertex g _).mpr k))) Or.inl

lemma Layout.stack {D : ℕ → Set Sphere} {R : ℕ → Set V}
    (h : Layout a b H v u J U p l r q f A) (t : Rooms a b H J U D R n)
    (conn : WallGraph.Tied a b H univ) : Tiers.Stack a b H p l r q R (room v ∘ D) n := by
  refine ⟨h.chain t,?_,?_⟩
  · intro i hi hj
    obtain ⟨_,y,e,eq,g⟩ := t.1 i hi hj
    exact ⟨_,y,_,_,eq,h.page g⟩
  intro i hi hj
  obtain ⟨_,y,e,eq,g⟩ := t.1 i hi hj
  rw [← eq]
  exact Carve.connected (h.page g) (subset_univ _) fun x _ ↦
    ⟨univ,Subset.rfl,conn,trivial,_,trivial,mem_range_self 0⟩

lemma EmbeddedDeep.finite {W : Relations.Space E} {S : Set E}
    (h : EmbeddedDeep n W S) : Paper.S3.Plane n W S := by
  obtain ⟨V,ft,m,G,p,v,u,J,U,D,R,rfl,sub,conn,b,t,rfl⟩ := h
  obtain ⟨F,ff,l,r,q,f,A,g⟩ := b.layout
  obtain ⟨k,y,e,eq,d⟩ := t.1 (n+1) (by omega) le_rfl
  have inj : Injective p := fun _ _ k ↦ b.rim.inj (congrArg v k)
  exact ⟨V,F,ft,ff,m,k,G,p,l,r,q,R,_,y,_,_,rfl,sub,inj,g.disk,g.stack t conn,
    eq,g.page d,g.shade d⟩

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
