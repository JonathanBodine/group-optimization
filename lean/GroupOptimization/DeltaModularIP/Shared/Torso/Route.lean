import GroupOptimization.DeltaModularIP.Shared.Flaps.Extend
import GroupOptimization.DeltaModularIP.Shared.Rings.Joins
import GroupOptimization.DeltaModularIP.Shared.Torso.Agree

/-! # Enumerating node pairs and compressing the chosen components -/

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open Scenery
open scoped Classical

theorem enumerate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations WallGraph in
    ∀ {V C : Type} [Fintype V] [Fintype C] (N : C → Set V),
      ∃ (M : Type) (_ : Fintype M) (s : M → C) (l r : M → V), Flaps.Complete N s l r := by
  intro V C _ _ N
  let f := Fintype.equivFin V
  let M := {t : C × V × V // t.2.1 ∈ N t.1 ∧ t.2.2 ∈ N t.1 ∧ f t.2.1 < f t.2.2}
  let s (i : M) := i.val.1
  let l (i : M) := i.val.2.1
  let r (i : M) := i.val.2.2
  have lt (i) : f (l i) < f (r i) := i.property.2.2
  refine ⟨M,inferInstance,s,l,r,?_,?_,?_⟩
  · exact fun i ↦ ⟨i.property.1,i.property.2.1,fun eq ↦ (lt i).ne (congrArg f eq)⟩
  · intro c x hx y hy ne
    rcases lt_or_gt_of_ne (f.injective.ne ne) with h | h
    · exact ⟨⟨(c,x,y),hx,hy,h⟩,rfl,rfl⟩
    exact ⟨⟨(c,y,x),hy,hx,h⟩,rfl,Set.pair_comm _ _⟩
  intro i j same eq
  have first (k : M) (x : V) (hx : x ∈ ({l k,r k} : Set V)) : f (l k) ≤ f x ∧ f x ≤ f (r k) := by
    rcases hx with rfl | rfl
    · exact ⟨le_rfl,(lt k).le⟩
    exact ⟨(lt k).le,le_rfl⟩
  have ll := first j (l i) (by rw [← eq]; simp)
  have lr := first j (r i) (by rw [← eq]; simp)
  have rl := first i (l j) (by rw [eq]; simp)
  have rr := first i (r j) (by rw [eq]; simp)
  exact Subtype.ext (Prod.ext same (Prod.ext (f.injective (le_antisymm rl.1 ll.1))
    (f.injective (le_antisymm lr.2 rr.2))))

theorem patch :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations WallGraph in
    ∀ {E V : Type} [Fintype E] [Fintype V] [Nontrivial V] (G : Scene E V) (H : Set E)
      (A Z U : Set V),
      H ⊆ G.graph → vertices G.a G.b H ⊆ A → U ⊆ Z → Small G.a G.b H A Z →
      Clean G H A Z U →
      ∃ (I : Type) (_ : Fintype I) (F : Scene I V), Device.Compression (total G) (total F) ∧
        F.rim = G.rim ∧ Agrees F.a F.b F.graph U Prod.fst Prod.snd (roads G.a G.b H A Z) := by
  intro E V _ _ _ G H A Z U sub inside uz small clean
  let S := chosen G.a G.b H A Z U
  obtain ⟨D,nodes,placed,joined⟩ := install G H A Z U sub inside small clean
  obtain ⟨M,inst,s,l,r,comp⟩ := enumerate (boundary G.a G.b H A Z U)
  have complete : Flaps.Complete D.nodes s l r := by rwa [nodes]
  obtain ⟨F,replaced,compression⟩ :=
    Flaps.compress G S D Subtype.val s l r placed joined complete
  exact ⟨Flaps.Out S M,inferInstance,F,compression,replaced.rim,
    agree G H A Z U sub inside uz clean s l r F comp replaced⟩

end GroupOptimization.DeltaModularIP.Shared.Torso

/-! # From either configuration in the retained graph to a wide cut -/

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open Scenery WallGraph

theorem deliver :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} [Fintype E] [Fintype V] [Nontrivial V]
      (G : Scene E V) (o : V) (p : Fin 4 → V) (Z : Set V) (N k : ℕ), Core G o p Z →
      Either G o Z N k →
      ∃ (I : Type) (_ : Fintype I) (F : Scene I V) (S : Set I),
        Device.Compression (total G) (total F) ∧ WideCut F S k ∧
        (Rings.Placed (total F) S N ∨ ∃ n ≥ N, Terrace.Placed (total F) S n) := by
  intro E V finE _ _ G o p Z N k core config
  rcases config with ⟨S,wide,levels⟩ | ⟨U,sub,clean,disk⟩
  · exact ⟨E,finE,G,S,Device.ordinary (total G),wide,Or.inr levels⟩
  have inside : vertices G.a G.b (ordinary G o) ⊆ {o}ᶜ := by
    rintro _ (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact he.2.1
    exact he.2.2
  obtain ⟨I,finI,F,comp,rim,agrees⟩ := patch G (ordinary G o) {o}ᶜ Z U
    Set.inter_subset_left inside sub core.small clean
  have dis : Disjoint U F.rim := by
    rw [rim]
    exact clean.1.mono_right Set.subset_union_left
  obtain ⟨S,wide,placed⟩ := disk F dis agrees
  exact ⟨I,finI,F,S,comp,wide,Or.inl placed⟩

theorem place :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    Config → Rings.Configurations := by
  intro config N h _
  obtain ⟨r,find⟩ := config N (6 * h + 1)
  refine ⟨r,?_⟩
  intro E _ U display
  obtain ⟨V,finV,nontriv,G,o,d,W,p,rfl,tall,data⟩ := obtainCompass U r display
  obtain ⟨Z,core⟩ := extract data
  obtain ⟨I,finI,F,S,comp,⟨⟨L,left⟩,⟨R,right⟩⟩,placed⟩ :=
    deliver G o p Z N (6 * h + 1) core (find tall data Z core)
  refine ⟨I,finI,total F,S,comp,?_,?_,placed⟩
  · have := gridWide F S L left
    omega
  have := gridWide F Sᶜ R right
  omega

end GroupOptimization.DeltaModularIP.Shared.Torso
