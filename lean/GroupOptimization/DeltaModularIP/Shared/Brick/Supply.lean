import GroupOptimization.DeltaModularIP.Shared.BlockWidth.Lift
import GroupOptimization.DeltaModularIP.Shared.Brick.Width
import GroupOptimization.DeltaModularIP.Shared.DeviceClique.LimitAndDeviceCliqueUndo

/-! # Connected quotient blocks small for the wall tangle -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Block

theorem quotientModel :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    open Subdivision Tracks Wall in
    open PartialDevice Device in
    ∀ {E : Type} [Fintype E] (R : Space E) (r : ℕ) (d : Link r → ℕ) (j : Steps d → E),
      height 10 ≤ r → Regular R → Injective j →
      copies R j = paths (ZMod 2) (lo r) (hi r) d →
      ∃ (M : Type) (_ : Fintype M) (L : Space E) (t : E → E) (s : M → E)
        (f : Bits E →ₗ[ZMod 2] Bits M), Model R L d j t s f := by
  intro E _ R r d j high reg inj eq
  have orient := (wallTangle R r 10 d j (by decide) high inj eq).1
  obtain ⟨L,C,M,_,inst,t,p,s,f,pol,part,refines,_,clean,order,shows,_,graphic⟩ :=
    QuotientDevice.connectedGraph R _ reg orient
  refine ⟨M,inst,L,p,s,f,pol,fun c ↦ ⟨order c,?_⟩,clean,shows,graphic⟩
  rcases (fiber p c).eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · rw [empty]
    exact orient.empty
  have sub : fiber p c ⊆ fiber t (t x) :=
    fun y hy ↦ refines y x ((show p y = c from hy).trans (show p x = c from hx).symm)
  refine le_trans (Set.ncard_le_ncard ?_) (part (t x)).2
  rintro i ⟨y,hi,hy⟩
  exact ⟨y,hi,sub hy⟩

end GroupOptimization.DeltaModularIP.Shared.Brick

/-! # The graph on marked coordinates of a protected rectangle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision Tracks Wall

variable {r : ℕ}

open PartialDevice Device DeviceClique Compass

theorem produce :
    ∀ p h, 3 ≤ p → ∃ n, ∀ {I E : Type} [Fintype I] [Fintype E]
      (U : Space I) (R : Space E) (i : E → I) (B : Set E)
      (r : ℕ) (d : Link r → ℕ) (j : Steps d → E) (g : ℕ → ℕ),
      Covered U R i B h → Lacks p U → Monotone g → Minimum.Controlled U g →
      height 10 ≤ r → allowance 10 + size g h < (r-1)*(r-1) → Regular R → Injective j →
      copies R j = paths (ZMod 2) (lo r) (hi r) d → Supply R d j B (size g h) n := by
  intro p h large
  obtain ⟨n,bound⟩ := graphLimit p h large
  refine ⟨n,?_⟩
  intro I E _ _ U R i B r d j g cover lack mono control high many' reg inj exact'
  obtain ⟨M,mi,L,t,s,f,model⟩ := quotientModel R r d j high reg inj exact'
  obtain ⟨W,dist,minor⟩ := cover.minor
  have small := sizes U R L i B h r d j t s f g cover model inj mono control many'
  refine ⟨M,mi,L,t,s,f,model,
    bound U W R L _ lack dist minor model.polarity model.shows.realized,small,?_⟩
  intro X sub
  exact BlockWidth.onPieces _ _ _ _ model.clean model.shows X _ fun c hc ↦ small c (sub hc)

theorem takeRegion :
    ∀ Q : Geometry, ∀ {I E M : Type} [Fintype I] [Fintype E] [Fintype M]
      (U : Space I) (R L : Space E) (i : E → I) (B : Set E) (h b w : ℕ)
      (r : ℕ) (d : Link r → ℕ) (j : Steps d → E)
      (t : E → E) (s : M → E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Covered U R i B h → Model R L d j t s f →
      ∀ X ⊆ free t B, Selected (@Q) (L.map f) (s ⁻¹' X) b w →
        Found (@Q) U (max h b) w := by
  intro Q I E M _ _ _ U R L i B h b w r d j t s f cover model X sub select
  have off : Disjoint (t ⁻¹' X) B := Set.disjoint_left.mpr fun a ha hb ↦
    Set.disjoint_left.mp (sub (show t a ∈ X from ha)) (show a ∈ fiber t (t a) from rfl) hb
  obtain ⟨W,Z,pol,cost,agr⟩ := cover.inside _ off
  refine ⟨E,M,E,inferInstance,inferInstance,inferInstance,R,L,i,t,s,f,X,cover.embedding,
    ⟨W,Z,pol,cost.trans (le_max_left _ _),agr⟩,model.polarity,model.clean,model.shows,?_⟩
  obtain ⟨J,V,ji,vi,a,z,l,A,P,D,eq,region,small,geometry⟩ := select
  exact ⟨J,V,ji,vi,a,z,l,A,P,D,eq,region,small.trans (le_max_right _ _),geometry⟩

end GroupOptimization.DeltaModularIP.Shared.Brick

end
