import GeneralDeltaChallenges.AstraDiskApex
import GeneralDeltaIP.TerraceInduced.Results

/-! # Lifting the inside grid and ordinary paths before deletion and contraction -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Scenery WallGraph
open scoped Classical

namespace Levels

variable {E V K : Type} {m n k : ℕ} {G : Scene E V} {S : Set E} {O : Set V}
    {f : V → ℕ} {o : V} {π : V → K} {g : Option (Grid.Vertex n) → K}
    {P : Fin (n+1) → Set K} {x : V} {i : Fin (n+1)}

def branch (π : V → K) (g : Option (Grid.Vertex n) → K) (j : Option (Grid.Vertex n)) :=
  π ⁻¹' {g j}

lemma liftAdj {a b : E → V} {x y} (h : Adj (π ∘ a) (π ∘ b) S x y) :
    ∃ u v, π u = x ∧ π v = y ∧ Adj a b S u v := by
  obtain ⟨e,m,⟨k,d⟩|⟨k,d⟩⟩ := h
  · exact ⟨_,_,k,d,e,m,.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,_,d,k,e,m,.inr ⟨rfl,rfl⟩⟩

lemma liftTied {a b : E → V} {A : Set K} (h : Tied (π ∘ a) (π ∘ b) S A)
    (fibers : ∀ z, Tied a b S (π ⁻¹' {z})) :
    Tied a b S (π ⁻¹' A) := by
  intro w flat u hu v hv
  let z : Relations.Bits K := fun y ↦
    if m : y ∈ range π then w m.choose else 0
  have eq (x) (m : π x ∈ A) : z (π x) = w x := by
    have k : π x ∈ range π := mem_range_self _
    simp only [z,dite_eq_left k]
    have sub : π ⁻¹' {π x} ⊆ π ⁻¹' A := preimage_mono (singleton_subset_iff.mpr m)
    exact fibers (π x) w (fun s hs t ht ↦ flat s (sub hs) t (sub ht)) _ k.choose_spec _ rfl
  rw [← eq u hu,← eq v hv]
  apply h z _ _ hu _ hv
  intro i hi j hj e
  obtain ⟨x,y,rfl,rfl,k⟩ := liftAdj e
  exact (eq x hi).trans ((flat x hi y hj k).trans (eq y hj).symm)

lemma extendTied {a b : E → V} {A : Set V} {x y}
    (h : Tied a b S A) (m : x ∈ A) (k : Adj a b S x y) : Tied a b S (insert y A) := by
  intro w flat
  have same (z) (hz : z ∈ insert y A) : w z = w x := by
    rcases hz with rfl|p
    · exact (flat _ (.inr m) _ (.inl rfl) k).symm
    exact h w (fun s hs t ht ↦ flat s (.inr hs) t (.inr ht)) _ p _ m
  exact fun u hu v hv ↦ (same u hu).trans (same v hv).symm

lemma Contracted.model (h : Contracted G S O f o π g P) (d : Outside G S O f o n) :
    Model G.a G.b G.graph Cylinder.src Cylinder.dst (branch π g) := by
  refine ⟨?_,fun j k x a b ↦ h.grid ((mem_singleton_iff.mp a).symm.trans b),?_,?_⟩
  · intro j
    obtain ⟨v,m⟩ := h.live j
    exact ⟨v,m⟩
  · intro j w flat
    apply h.fibers (g j) w
    rintro x hx y hy ⟨e,he,t⟩
    exact flat x hx y hy ⟨e,d.edges he,t⟩
  intro e
  obtain ⟨u,v,a,b,i,m,k⟩ := liftAdj (h.join e)
  exact ⟨u,a,v,b,i,d.edges m,k⟩

lemma Contracted.arms (h : Contracted G S O f o π g P) (d : Outside G S O f o n) :
    ∃ t : Fin (n+1) → V, ∀ i, π (t i) = g (Terrace.top i) ∧
      Tied G.a G.b G.graph (insert (t i) (π ⁻¹' P i)) := by
  have fiber (z) : Tied G.a G.b G.graph (π ⁻¹' {z}) := by
    intro w flat
    apply h.fibers z w
    rintro x hx y hy ⟨e,he,k⟩
    exact flat x hx y hy ⟨e,d.edges he,k⟩
  have ex (i) : ∃ t, π t = g (Terrace.top i) ∧
      Tied G.a G.b G.graph (insert t (π ⁻¹' P i)) := by
    obtain ⟨z,m,e⟩ := h.last i
    obtain ⟨x,y,rfl,b,k⟩ := liftAdj e
    exact ⟨y,b,extendTied (liftTied (h.tied i) fiber) m k⟩
  choose t r using ex
  exact ⟨t,r⟩

end Levels

end GroupOptimization.GeneralDeltaIP.Astra.Disk
