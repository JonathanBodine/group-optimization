import GeneralDeltaIP.Paper3.KpFirst
import GeneralDeltaIP.Paper3.KpThrough
import GeneralDeltaIP.CliqueEliminate.Assembly

/-! # Second gain quotient on the folded graph, adapting `CliqueEliminate.Assembly` -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open Signed Clique.Elimination

theorem second_region (k j : ℕ) :
    ∃ z : ℕ, ∀ s : ℕ, 5 ≤ s → ∃ n ≥ s,
    ∀ {E M : Type} [Fintype E] [Fintype M] [Nonempty E] [Nonempty M] {l : ℕ}
      (U V A R : Space E) (Q P : Set E) (t : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin j))
      (e : Edge n → E) (π : M → M) (r : Fin n → M) (Y : Set M) (B : Set (M ⊕ E)),
      nonregularity U ≤ k → SplitDisplay V Q l t A R f g →
      Region A P t f e π r Y B → Cleared A t f g (publicPart B) → U ⊔ R = V → distance U V ≤ j →
      ∃ (U' V' : Space E) (g' : Bits E →ₗ[ZMod 2] Bits (Fin j))
        (Z : Set M) (B' : Set (M ⊕ E)) (a : Fin s ↪o Fin n) (v : Fin s → M),
        Z.ncard ≤ z ∧ distance U U' ≤ cliqueBound k ∧ U' ⊔ R = V' ∧ distance U' V' ≤ j ∧
        Region A P t f (e ∘ onEdges a) π v (Y ∪ Z) B' ∧
        SplitDisplay V' Q l t A R f g' ∧ Cleared A t f g' (publicPart B') ∧
        NoThroughGain A t f g' (publicPart B') (Y ∪ Z) := by
  obtain ⟨z,pick⟩ := Gain.chooseRegion j (modelSize j)
  refine ⟨z,?_⟩
  intro s hs
  obtain ⟨n,hn,run⟩ := pick s hs
  refine ⟨n,hn,?_⟩
  intro E M _ _ _ _ l U V A W Q P tag f g q p r Y B flag disp reg clear join near
  let R := publicPart B
  let O := (R ∪ Y)ᶜ
  let T := boundary A tag f
  let J := inners T R
  have dis : Disjoint R O := Set.disjoint_left.mpr fun _ hx off ↦ off (.inl hx)
  have unique := outsideUnique T Y B reg.inside reg.closed
  obtain ⟨proj,ker⟩ := projections j
  obtain ⟨good,supply,release⟩ := through_supply disp clear dis unique proj ker
  have dr : dual W = fold A f O ⊓ LinearMap.ker f := by
    rw [FoldList.kernels,disp.visible]
  have dv := disp.extra.trans (congrArg (· ⊓ LinearMap.ker g) dr)
  have small (i) : (J i).ncard ≤ 3 :=
    (Set.ncard_le_ncard ((inner_sub T R i).trans Set.inter_subset_left)).trans
      (disp.boundary_small i)
  obtain ⟨L,full,sub,align⟩ := reg.model
  let K := fun i ↦ L i ∩ trimPart T B
  have model : Full (stars J) K := innerModel T Y B L reg.inside reg.closed full sub
    (fun i ↦ ⟨r i,(align i _).mpr ⟨reg.reps i,rfl⟩⟩)
  obtain ⟨Γ,Z,D,a,rank,zr,size,inside,closed,bal,safe,cut⟩ := run (cliqueBound k)
    J R good proj _ K small (fun i ↦ (inner_sub T R i).trans Set.inter_subset_right)
    supply model (exclude flag small dv dr join near release)
  obtain ⟨V',le,shown,cost⟩ := project_display disp (proj Γ)
  rw [ker] at cost
  obtain ⟨join',near',price⟩ := restrict_join join near le shown.le
  have clear' : Cleared A tag f ((proj Γ).comp g) R := by
    constructor
    · intro i u hu v hv ne x elem eq
      rw [LinearMap.comp_apply,clear.through i u hu v hv ne x elem eq,map_zero]
    intro i ne sub x hx
    rw [LinearMap.comp_apply,clear.whole i ne sub x hx,map_zero]
  let B' := trimPart T B ∩ D
  have back : B' ⊆ B := fun _ hit ↦ hit.1.1
  have kept : B' ⊆ retained (Y ∪ Z) := by
    rintro v hv ⟨x,hy|hz,rfl⟩
    · exact reg.inside (back hv) ⟨x,hy,rfl⟩
    exact inside hv.2 ⟨x,hz,rfl⟩
  have cl := nestedClosure T Y Z B D reg.inside reg.closed closed
  have away (i : Fin s) (x : M) (eq : p x = p (r (a i))) : x ∉ Y ∪ Z := by
    rintro (hy|hz)
    · exact reg.away _ _ eq hy
    have old := (align (a i) x).mpr ⟨zr hz,eq⟩
    exact safe i ⟨old,zr hz,trivial⟩ ⟨x,hz,rfl⟩
  have ordinary (i : Fin s) (x : M) :
      Sum.inl x ∈ K (a i) ∩ D ↔ x ∈ publicPart B' ∧ p x = p (r (a i)) := by
    constructor
    · rintro ⟨⟨hx,trim⟩,mem⟩
      exact ⟨⟨trim,mem⟩,((align _ _).mp hx).2⟩
    rintro ⟨⟨trim,mem⟩,eq⟩
    exact ⟨⟨(align _ _).mpr ⟨trim.1,eq⟩,trim⟩,mem⟩
  obtain ⟨v,region⟩ := region_of_model (reg.classes.reselect a (r ∘ a) (fun _ ↦ rfl))
    disp.boundary_small hs kept cl away (old_full cut) (fun _ _ h ↦ ⟨h.1.2,h.2⟩) ordinary
  have shrink : publicPart B' ⊆ R := fun _ h ↦ back h
  refine ⟨_,_,_,Z,B',a,v,size,price.trans (cost.trans rank),join',near',region,
    shown,clear'.mono shrink,?_⟩
  apply stableThrough A tag f _ R Y _ _ disp.boundary_small clear' shrink Set.subset_union_left
  intro i u hu w hw ne x elem eq
  exact vanish inside closed bal (shrink hu) (shrink hw) hu.2 hw.2 ne elem eq

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
