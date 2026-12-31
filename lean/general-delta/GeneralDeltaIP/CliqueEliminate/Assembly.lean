import GeneralDeltaIP.CliqueEliminate.Basic
import GeneralDeltaIP.CliqueBalanced.Select
import GeneralDeltaIP.CliqueChooseRegion.Results

/-! # Selecting a subregion in which all folded through gains vanish -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Signed Elimination
open scoped Classical

theorem eliminateThrough_of_exclusion (no : ThroughExclusion) (stable : StableThrough) :
    EliminateThrough := by
  intro d k hd hk
  obtain ⟨t,_,exclude⟩ := no d k hd
  refine ⟨3*(k*(8*t)),?_⟩
  intro s hs
  obtain ⟨n,hn,select⟩ := chooseRegion k t s hk
  refine ⟨n,hn,?_⟩
  intro E M _ _ _ _ l U A W Q P tag f g q p r Y B cap disp reg clear
  let R := publicPart B
  let O := (R ∪ Y)ᶜ
  let T := boundary A tag f
  let J := inners T R
  let H (β : Fin k) := arms J (ThroughBit A tag f g R O β)
  have dis : Disjoint R O := Set.disjoint_left.mpr fun _ hx off ↦ off (.inl hx)
  have unique := outsideUnique T Y B reg.inside reg.closed
  have none (β) : ¬ Extra (H β) t :=
    exclude U A W Q tag f g R O β cap disp clear dis unique
  have parallel (β) : Parallel (stars J) (H β) :=
    stars_parallel (fun _ _ _ ↦ ⟨0,.inl rfl⟩)
  have small (i) : (J i).ncard ≤ 3 :=
    (Set.ncard_le_ncard ((inner_sub T R i).trans Set.inter_subset_left)).trans
      (disp.boundary_small i)
  obtain ⟨L,full,sub,align⟩ := reg.model
  let K := fun i ↦ L i ∩ trimPart T B
  have model : Full (stars J) K := innerModel T Y B L reg.inside reg.closed full sub
    (fun i ↦ ⟨r i,(align i _).mpr ⟨reg.reps i,rfl⟩⟩)
  obtain ⟨Z,D,a,zr,size,inside,closed,bal,safe,cut⟩ := select J R H K small
    (fun i ↦ (inner_sub T R i).trans Set.inter_subset_right) parallel model none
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
  refine ⟨Z,B',a,v,zr,size,back,region,?_⟩
  have shrink : publicPart B' ⊆ R := fun _ h ↦ back h
  apply stable A tag f g R Y _ _ disp.boundary_small clear shrink Set.subset_union_left
  intro i u hu w hw ne x elem eq
  exact vanish inside closed bal (shrink hu) (shrink hw) hu.2 hw.2 ne elem eq

end GroupOptimization.GeneralDeltaIP.Clique
