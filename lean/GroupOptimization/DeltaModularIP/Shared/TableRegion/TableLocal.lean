import GroupOptimization.DeltaModularIP.Shared.PotentialTable.TableRecovery
import GroupOptimization.DeltaModularIP.Shared.TableCluster.TableEnlarge
import GroupOptimization.DeltaModularIP.Shared.TableRegion.TableParts

/-! # A single local chart for every pair of colors -/

namespace GroupOptimization.DeltaModularIP.Shared.TableRegion

open TableCluster TableEdit PotentialTable
open scoped Classical

/-- A surviving deep site receives a named tag. Any site with the same
tag in the test for their two colors must have the same representative. -/
private theorem close_of_tags {W C : Type} {ok deep : Set W} {near : W → W → Prop}
    {col : W → C} (color : Coloring near col) (j : C × C) (u v : W)
    (hu : u ∈ used ok col j) (hv : v ∈ used ok col j) (hd : u ∈ deep)
    (same : desired (flexible ok deep near col j) (rep ok near col j u) =
      desired (flexible ok deep near col j) (rep ok near col j v)) : near u v := by
  have name : rep ok near col j u ∈ flexible ok deep near col j := ⟨u,⟨hu,hd⟩,rfl⟩
  apply (sameCluster ok near col color j u v hu hv).mp
  unfold desired at same
  rw [ite_eq_left name] at same
  split at same
  · exact Option.some.inj same
  contradiction

theorem localEdit :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations TableCut in
    ∀ {F V W C : Type} [Fintype F] [Fintype V] [Fintype W] [Fintype C]
      (T : Relations.Rel F V) (own : V → W) (ok deep : Set W)
      (near : W → W → Prop) (col : W → C) (k : ℕ) (o : V),
      Faithful T → Coloring near col → own o ∉ ok → Test T own ok deep near k →
        ∃ (I H : Type) (_ : Fintype I) (_ : Fintype H)
          (p : I → F) (g : Chart I (F ⊕ V)) (t : F → H) (B : Set W),
          Identity (Sum.inl ∘ p) g ∧ EvenMarks (LinearMap.range g) ∧
          B.ncard ≤ Fintype.card (C × C) * (4*k) ∧
          distance T (LinearMap.range g) ≤ localCost k (Fintype.card (C × C)) ∧
          Local own ok deep near B p g t := by
  intro F V W C _ _ _ _ T own ok deep near col k o faithful color outside test
  obtain ⟨I,inst,p,f,_,id,eq⟩ := pivots T faithful
  have sub : Set.range (Sum.inl ∘ p) ⊆ physical F V := by
    rintro _ ⟨i,rfl⟩
    exact ⟨p i,rfl⟩
  obtain ⟨D,t,g,fixed,cost,physicalTag,few,markTag⟩ :=
    allTests (Sum.inl ∘ p) f (physical F V) (cluster F own ok near col)
      (flexible ok deep near col) k id sub (clusterLayout own ok near col)
      (by rw [eq]; exact testBound T own ok deep near col k color test)
  obtain ⟨h,pivot,even,one,agree⟩ := parityFix o p g fixed
  refine ⟨I,C × C → Option W,inst,inferInstance,p,h,t ∘ Sum.inl,skipped ok near col D,
    pivot,even,fewSkipped ok near col D k color few,?_,?_,?_⟩
  · rw [← eq]
    exact (spaceCost f h).trans ((loss_triangle f g h).trans (Nat.add_le_add cost one))
  · intro i e hit
    apply physicalTag i (.inl e) ⟨e,rfl⟩
    exact (agree _ _ Sum.inl_ne_inr).symm.trans_ne hit
  intro i l u v same hu su hv sv readU readV
  let j := (col (own u),col (own v))
  have activeU : own u ∈ used ok col j := ⟨hu.1,.inl rfl⟩
  have activeV : own v ∈ used ok col j := ⟨hv,.inr rfl⟩
  have named (w : V) (r : I) (active : own w ∈ used ok col j)
      (live : own w ∉ skipped ok near col D) (hit : entry h r (.inr w) ≠ 0) :
      t (.inl (p r)) j = desired (flexible ok deep near col j) (rep ok near col j (own w)) := by
    have fresh : rep ok near col j (own w) ∉ D j :=
      fun bad ↦ live (Set.mem_iUnion.mpr ⟨j,active,bad⟩)
    have ne : (Sum.inr w : F ⊕ V) ≠ .inr o :=
      fun e ↦ outside (Sum.inr.inj e ▸ active.1)
    apply markTag j _ fresh (.inr w) ⟨w,⟨active,rfl⟩,rfl⟩ r
    exact (agree _ _ ne).symm.trans_ne hit
  exact close_of_tags color j _ _ activeU activeV hu.2
    ((named u i activeU su readU).symm.trans
      ((congrFun same j).trans (named v l activeV sv readV)))

end GroupOptimization.DeltaModularIP.Shared.TableRegion

/-! # The first localization conclusion under a separated basis test -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut TableCluster PotentialTable

variable {F V W I C : Type} {T : Relations.Rel F V} {k m n : ℕ}
    {own : V → W} {ok deep : Set W} {near : W → W → Prop}
    {col : W → C} {j : C × C} {x y z : W} {u v : V} {B : Set W}

theorem displayEdit :
    ∀ {F V W C I : Type} [Fintype F] [Fintype V] [Fintype W] [Fintype C] [Fintype I]
      (U : Relations.Rel F I) (a z : I → V)
      (own : V → W) (ok deep : Set W) (near : W → W → Prop) (col : W → C) (k : ℕ) (o : V),
      U.map (marks F I) = Subdivision.tension (ZMod 2) a z →
      Coloring near col → own o ∉ ok → Test (canonical a z U) own ok deep near k →
        ∃ (H : Type) (_ : Fintype H) (T : Relations.Rel F V) (t : F → H) (B : Set W),
          Faithful T ∧ EvenMarks T ∧ B.ncard ≤ Fintype.card (C × C) * (4*k) ∧
          distance U (display a z T) ≤ localCost k (Fintype.card (C × C)) ∧
          Localized T t own ok deep near B := by
  intro F V W C I _ _ _ _ _ U a z own ok deep near col k o exactProjection colors outside small
  obtain ⟨injective,_,_,eq⟩ := recovery a z U exactProjection
  obtain ⟨M,H,instM,instH,p,g,t,B,id,even,few,cost,locality⟩ :=
    localEdit _ own ok deep near col k o injective colors outside small
  refine ⟨H,instH,_,t,B,full p g id,even,few,?_,toParts _ _ _ _ _ p g t id locality⟩
  have bound := (stability a z _ _).trans cost
  rwa [eq] at bound

end GroupOptimization.DeltaModularIP.Shared.TableRegion

end
