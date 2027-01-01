import GeneralDeltaIP.Paper3.KpToggleBase
import GeneralDeltaIP.LinkagePaths.Results

/-!
# Disjoint arms from an interior vertex to the exterior of its territory
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Toggle

open Signed Routing Function
open Module (finrank)
open scoped Classical


variable {V : Type} {G : Net V} {S R D K : Set V} {z : V}

/-- The edge set of the induced subgraph, for the existing vertex linkage theorem. -/
def arcs (G : Net V) (S : Set V) :=
  {p : V × V // p.1 ∈ S ∧ p.2 ∈ S ∧ ∃ b, G.adj p.1 p.2 b}

def src (p : arcs G S) := p.val.1
def dst (p : arcs G S) := p.val.2

theorem adj_iff (x y : V) :
    WallGraph.Adj (src (G := G) (S := S)) dst Set.univ x y ↔
      x ∈ S ∧ y ∈ S ∧ ∃ b, G.adj x y b := by
  constructor
  · rintro ⟨p,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact p.property
    obtain ⟨hx,hy,b,e⟩ := p.property
    exact ⟨hy,hx,b,G.symm e⟩
  intro h
  exact ⟨⟨(x,y),h⟩,Set.mem_univ _,Or.inl ⟨rfl,rfl⟩⟩

theorem conn_of_tied
    (h : Traversal.whole (src (G := G) (S := S)) dst D) {x : V} (hx : x ∈ D) (inS : x ∈ S) :
    D ⊆ S ∧ Connected G D := by
  let w : V → ZMod 2 := fun y ↦ if Signed.Joined G (D ∩ S) x y then 1 else 0
  have step : ∀ a ∈ D, ∀ b ∈ D,
      WallGraph.Adj (src (G := G) (S := S)) dst Set.univ a b → w a = w b := by
    intro a ha b hb edge
    obtain ⟨sa,sb,k,e⟩ := (adj_iff a b).mp edge
    have iff : Signed.Joined G (D ∩ S) x a ↔ Signed.Joined G (D ∩ S) x b :=
      ⟨fun p ↦ p.extend e ⟨hb,sb⟩,fun p ↦ p.extend (G.symm e) ⟨ha,sa⟩⟩
    simp only [w,iff]
  have reach (y) (hy : y ∈ D) : Signed.Joined G (D ∩ S) x y := by
    have eq := h w step x hx y hy
    by_contra bad
    have refl : Signed.Joined G (D ∩ S) x x := Signed.Joined.refl ⟨hx,inS⟩
    simp [w,refl,bad] at eq
  exact ⟨fun _ hy ↦ (reach _ hy).right.2,fun a ha b hb ↦
    ((reach _ ha).symm.trans (reach _ hb)).mono Set.inter_subset_left⟩

/-- A connected seed joining the root to the exterior. -/
def Arm (G : Net V) (R : Set V) (z : V) (T : Set V) :=
  T ⊆ R \ {z} ∧ Connected G T ∧ touch G {z} T ∧ touch G T Rᶜ

def starts (G : Net V) (R : Set V) (z : V) :=
  {u ∈ R \ {z} | ∃ b, G.adj z u b}

def ends (G : Net V) (R : Set V) (z : V) :=
  {u ∈ R \ {z} | ∃ v ∈ Rᶜ, ∃ b, G.adj u v b}

theorem arm_of_crosses
    (p : Linkage.crosses (src (G := G) (S := R \ {z})) dst (starts G R z) (ends G R z) D) :
    Arm G R z D := by
  obtain ⟨t,⟨x,⟨hx,b,e⟩,dx⟩,y,⟨_,v,hv,a,f⟩,dy⟩ := p
  obtain ⟨sub,c⟩ := conn_of_tied t dx hx
  exact ⟨sub,c,⟨b,z,rfl,x,dx,e⟩,⟨a,y,dy,v,hv,f⟩⟩

theorem punctured [Fintype V] (c : Connected G Set.univ) (cut : ∀ v, Connected G {v}ᶜ)
    (small : K.ncard ≤ 1) : Connected G Kᶜ := by
  rcases K.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  · simpa using c
  have eq : K = {v} := Set.Subset.antisymm
    (fun x hx ↦ (Set.ncard_le_one (Set.toFinite K)).mp small x hx v hv) (Set.singleton_subset_iff.mpr hv)
  rw [eq]
  exact cut v

theorem no_barrier [Fintype V] (c : Connected G Set.univ) (cut : ∀ v, Connected G {v}ᶜ)
    (hz : z ∈ R) (outside : Rᶜ.Nonempty) (inside : ¬touch G {z} Rᶜ)
    (bar : Linkage.Barrier (src (G := G) (S := R \ {z})) dst (starts G R z) (ends G R z) D K)
    (small : K.ncard < 2) : False := by
  let S := R \ {z}
  have con := punctured c cut
    (show (K ∩ S).ncard ≤ 1 from (Set.ncard_le_ncard Set.inter_subset_left).trans
      (Nat.le_of_lt_succ small))
  obtain ⟨y,hy⟩ := outside
  have zz : z ∈ (K ∩ S)ᶜ := fun h ↦ h.2.2 rfl
  have yy : y ∈ (K ∩ S)ᶜ := fun h ↦ hy h.2.1
  let U := insert z (D ∩ S)
  suffices h : y ∈ U by
    rcases h with eq|d
    · exact hy (eq.symm ▸ hz)
    exact hy d.2.1
  apply traverse (con z zz y yy) (Set.mem_insert _ _)
  intro u hu v hv b e
  by_cases eq : v = z
  · exact eq.symm ▸ Set.mem_insert _ _
  have vr : v ∈ R := by
    by_contra out
    rcases hu with rfl|d
    · exact inside ⟨b,u,rfl,v,out,e⟩
    exact Set.disjoint_left.mp bar.far d.1 ⟨d.2,v,out,b,e⟩
  have vs : v ∈ S := ⟨vr,eq⟩
  have near : v ∈ D ∪ K := by
    rcases hu with rfl|d
    · exact bar.side ⟨vs,b,e⟩
    exact bar.stop u d.1 v ((adj_iff _ _).mpr ⟨d.2,vs,b,e⟩)
  exact Or.inr ⟨near.resolve_right (fun h ↦ hv ⟨h,vs⟩),vs⟩

theorem arms [Fintype V] (c : Connected G Set.univ) (cut : ∀ v, Connected G {v}ᶜ)
    (hz : z ∈ R) (outside : Rᶜ.Nonempty) (inside : ¬touch G {z} Rᶜ) :
    ∃ X Y, Arm G R z X ∧ Arm G R z Y ∧ Disjoint X Y := by
  rcases Linkage.alternatives (src (G := G) (S := R \ {z})) dst (starts G R z) (ends G R z) 2
      with ⟨P,⟨apart,cross⟩,n⟩|⟨D,K,bar,small⟩
  · obtain ⟨A,B,ne,rfl⟩ := Set.ncard_eq_two.mp n
    have a : A ∈ ({A,B} : Set (Set V)) := by simp
    have b : B ∈ ({A,B} : Set (Set V)) := by simp
    exact ⟨A,B,arm_of_crosses (cross A a),arm_of_crosses (cross B b),apart a b ne⟩
  exact (no_barrier c cut hz outside inside bar small).elim

end Kp.Toggle

end GroupOptimization.GeneralDeltaIP.Paper.S3
