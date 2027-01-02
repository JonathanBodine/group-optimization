import GroupOptimization.DeltaModularIP.Shared.Mark.Shrink
import GroupOptimization.DeltaModularIP.Shared.Mark.Spine

/-! # Hitting all connected strict majorities by a single line -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset BrambleWall DirectedPaths
open scoped Classical

namespace Spines

variable {ι V C : Type} [Fintype C] {e : C → Fin 3 → ι} {p : C → V} {D : Set ι}
  {G : Ends ι V}

theorem common {K L : Set V} (a : Big e p D K) (b : Big e p D L) :
    ∃ x, x ∈ K ∧ x ∈ L := by
  let A := (side e univ Dᶜ).filter fun c ↦ p c ∈ K
  let B := (side e univ Dᶜ).filter fun c ↦ p c ∈ L
  change Fintype.card C < 2 * A.card at a
  change Fintype.card C < 2 * B.card at b
  have hi := card_le_univ (A ∪ B)
  have eq := card_union_add_card_inter A B
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨ha,hb⟩ := mem_inter.mp hc
  exact ⟨p c, (mem_filter.mp ha).2, (mem_filter.mp hb).2⟩

def graph (G : Ends ι V) (D : Set ι) : Digraph V :=
  ⟨fun x y ↦ Near G Dᶜ x y ∧ x ∉ border G D ∧ y ∉ border G D⟩

theorem safe {l : List V} (chain : l.IsChain (graph G D).Adj)
    {x : V} (visit : x ∈ l) (hx : x ∉ border G D) :
    ∀ v ∈ l, v ∉ border G D := by
  match l with
  | [] => simp
  | [y] =>
    obtain rfl := List.mem_singleton.mp visit
    simpa using hx
  | y :: z :: t =>
    exact chain.induction (fun v ↦ v ∉ border G D) _ (fun {_ _} edge _ ↦ edge.2.2)
      (fun _ ↦ (List.isChain_cons_cons.mp chain).1.2.1)

theorem lineOfPath (P : DirPath (graph G D)) : Line G Dᶜ P.verts.get := by
  refine ⟨List.nodup_iff_injective_get.mp P.nodup, ?_⟩
  intro i j eq
  obtain ⟨j,hj⟩ := j
  change i.val + 1 = j at eq
  subst j
  exact (List.isChain_iff_getElem.mp P.chain i.val hj).1

end Spines

open Spines

theorem findSpine :
    open Matrix Module Binary Function Block Wing in
    ∀ {ι C V : Type} [Fintype V] [Fintype C] (G : Ends ι V)
      (e : C → Fin 3 → ι) (p : C → V) (D : Set ι),
      (∃ K, Disjoint K (border G D) ∧ Joined G Dᶜ K ∧ Big e p D K) →
        ∃ (m : ℕ) (l : Fin m → V), Spine G e p D l := by
  rintro ι C V _ _ G e p D ⟨K,off,conn,big⟩
  let good (U : Finset V) := Disjoint (U : Set V) (border G D) ∧
    Joined G Dᶜ (U : Set V) ∧ Big e p D (U : Set V)
  let ℬ := univ.filter good
  have mem (U : Finset V) : U ∈ ℬ ↔ good U := by simp [ℬ]
  have enter (L : Set V) (a : Disjoint L (border G D)) (b : Joined G Dᶜ L)
      (c : Big e p D L) : L.toFinset ∈ ℬ := by
    rw [mem]
    simpa only [good, Set.coe_toFinset] using And.intro a (And.intro b c)
  have br : SimpleIsIntersectingBramble (graph G D) ℬ := by
    constructor
    · intro U hU
      obtain ⟨ha,hb,hc⟩ := (mem U).mp hU
      obtain ⟨x,hx,_⟩ := common hc hc
      refine strong ⟨x,hx⟩ fun P step ↦ hb P ?_
      exact fun u hu v hv edge ↦ step u hu v hv
        ⟨edge,Set.disjoint_left.mp ha hu,Set.disjoint_left.mp ha hv⟩
    · intro U hU W hW
      obtain ⟨x,hx,hy⟩ := common ((mem U).mp hU).2.2 ((mem W).mp hW).2.2
      exact ⟨x, mem_inter.mpr ⟨hx,hy⟩⟩
  have hK := enter K off conn big
  obtain ⟨P,hp⟩ := hit br ⟨_,hK⟩
  refine ⟨_,P.verts.get,lineOfPath P,Set.disjoint_left.mpr ?_,?_⟩
  · obtain ⟨v,hv⟩ := hp _ hK
    obtain ⟨hk,hl⟩ := mem_inter.mp hv
    have hv' := Set.disjoint_left.mp off (Set.mem_toFinset.mp hk)
    rintro _ ⟨i,rfl⟩
    exact safe P.chain (List.mem_toFinset.mp hl) hv' _ (List.get_mem _ i)
  · intro L a b c
    obtain ⟨x,hx⟩ := hp _ (enter L a b c)
    obtain ⟨hl,hv⟩ := mem_inter.mp hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv)
    exact ⟨i, Set.mem_toFinset.mp hl⟩

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Disjoint routes from the sample to a common exterior line -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset ExitSelection
open scoped Classical

theorem outerArms :
    open Matrix Module Binary Function Block Wing in
    ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
      (s d : ℕ) (Y : Set ι) (F T A : Finset C) (L : C → Set ι),
      3 ≤ s → plenty s ≤ Fintype.card C → Network G cog e a →
      Pool G e s d Y F L → Exits G s d Y T L → T ⊆ F → A ⊆ T → A.card = s →
      ∃ (m : ℕ) (l : Fin m → V), ∃ f J, Routes G Y (sample Y L A) l f J := by
  intro ι C V _ _ _ G cog e a s d Y F T A L hs plentiful net pool ex sub sel size
  obtain ⟨p,anc⟩ := assign G cog e a net
  have large : 2 * (allowance s + s) ≤ Fintype.card C := by unfold plenty at plentiful; omega
  have card := Outer.count pool large ex sub sel size
  let D := sample Y L A
  have enough : 8 * ((border G D).ncard + (side e univ D).card + 1) ≤ Fintype.card C := by
    have marks := sample_card pool (sel.trans sub)
    have bound := sample_upper (A := A) (L := L) (fun _ h ↦ ex.count _ (sel h))
    rw [size] at marks bound
    have degree : d * s ≤ 3 * s := Nat.mul_le_mul_right _ (by rcases pool.degree with h|h <;> omega)
    have := pool.width_le
    unfold plenty at plentiful
    unfold D
    unfold width at bound this
    omega
  have big := largeSet G cog e a p D (border G D) net anc
    (sample_votes pool (sel.trans sub)).1 Set.Subset.rfl enough
  obtain ⟨m,l,line⟩ := findSpine G e p D big
  have esc := outerTest G cog e a s d Y F T A L p m l hs plentiful net anc pool ex sub sel size line
  refine ⟨m,l,Outer.routes line.line line.avoid ?_ ?_⟩
  · rw [card]
    rcases pool.degree with rfl|rfl <;> omega
  rw [← card] at esc
  exact esc

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Constructing the fan

Index a sampled family by Fin s. Each piece exposes its exits on the
sample boundary, and all remaining arms meet a common hub. Sort each
piece by the line positions of its routes, with the hub last.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Function
open scoped Classical

theorem findFan :
    open Matrix Module Binary Block Wing in
    ∀ s : ℕ, 3 ≤ s → ∃ N : ℕ, ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V),
      N ≤ Fintype.card C → Network G cog e a →
      ∃ (d m : ℕ) (q : Fin s → C) (π : Fin s → Equiv.Perm (Fin 3))
        (l : Fin m → V) (W : Set V) (K : Fin s → Fin 3 → Set V) (f : Fin s → Fin 3 → ℕ),
          Fan G e a s d m q π l W K f := by
  intro s hs
  obtain ⟨N,select⟩ := choosePool s hs
  refine ⟨max N (plenty s),?_⟩
  intro ι C V _ _ _ G cog e a big net
  obtain ⟨large,ample⟩ := max_le_iff.mp big
  have many : 2 * (allowance s + s) ≤ Fintype.card C := by unfold plenty at ample; omega
  obtain ⟨d,Y,F,L,pool⟩ := select G cog e a large net
  obtain ⟨T,sub,ex⟩ := selectExits G e s d Y F L hs many pool
  obtain ⟨A,sel,size,W,y,P,hub⟩ := chooseHub G cog e a s d Y F T L hs many net pool ex sub
  obtain ⟨m,l,f,J,paths⟩ := outerArms G cog e a s d Y F T A L hs ample net pool ex sub sel size
  let D := sample Y L A
  let r := (Fintype.equivFinOfCardEq (show Fintype.card ↥A = s by simpa)).symm
  let q : Fin s → C := fun i ↦ (r i).val
  have inj : Injective q := Subtype.val_injective.comp r.injective
  have mem (i) : q i ∈ A := (r i).property
  have chosen (i) : q i ∈ F := sub (sel (mem i))
  have inc (i) : L (q i) ⊆ D :=
    fun _ h ↦ .inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨mem i,h⟩⟩)
  have marked (i j) : e (q i) j ∈ L (q i) := by
    obtain ⟨clean,single,_⟩ := pool.pieces _ (chosen i)
    have h : q i ∈ side e univ (L (q i)) := by rw [single]; simp
    exact (clean _ (mem_univ _) j).mpr (mem_filter.mp h).2
  have ext : Dᶜ ⊆ off e q := fun _ h i j eq ↦ h (eq.symm ▸ inc i (marked i j))
  have inside (i) : interior (L (q i)) (e (q i)) ⊆ off e q := by
    rintro _ ⟨hx,off⟩ k j rfl
    by_cases eq : i = k
    · subst k
      exact off (Set.mem_range_self _)
    exact Set.disjoint_left.mp (pool.separate _ (chosen i) _ (chosen k)
      (fun h ↦ eq (inj h))) hx (marked k j)
  have emit (i) : exits G Y (L (q i)) ⊆ doors G Y D :=
    fun _ h ↦ ⟨ex.free A sel size.le _ (mem i) h,h.2⟩
  have old : border G Y ⊆ touches G D :=
    fun _ h ↦ RoundingEdges.touches_mono G (ExitSelection.subset_sample Y L A) h.1
  have avoid : Disjoint W (doors G Y D) :=
    Set.disjoint_left.mpr fun _ h z ↦ z.2 (hub.old h)
  have order (i) := Fans.arrange paths.inj (hub.arms _ (mem i)).inj (hub.ends _ (mem i))
    (ex.count _ (sel (mem i))) (emit i) hub.small avoid pool.degree
  choose π ord live using order
  exact ⟨d,m,q,π,l,W,Fans.build hub paths inj mem pool.degree old inc ext inside emit π ord live⟩

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Independent exteriors in a graphic or cographic network -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

theorem makeRooms :
    ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V] {s d m n : ℕ}
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
      (q : Fin s → C) (π : Fin s → Equiv.Perm (Fin 3)) (l : Fin m → V)
      (W : Set V) (K : Fin s → Fin 3 → Set V) (f : Fin s → Fin 3 → ℕ)
      (r : Fin n → Fin 3 → Fin s) (Z : Fin n → Fin 3 → Set ℕ),
      Network G cog e a → Fan G e a s d m q π l W K f → Zones f d m n r Z →
        ∃ R, Rooms G e a (fun i ↦ q (r i 1)) W R := assemble tripodStep parallelStep flankedStep

theorem graphStep : GraphStep := by
  intro n hn
  obtain ⟨s,hs,plan⟩ := findZones n hn
  obtain ⟨N,find⟩ := findFan s hs
  refine ⟨N,?_⟩
  intro ι C V _ _ _ G cog e a large net
  obtain ⟨d,m,q,π,l,W,K,f,fan⟩ := find G cog e a large net
  obtain ⟨r,Z,zones⟩ := plan d m f fan.pos
  obtain ⟨R,rooms⟩ := makeRooms G cog e a q π l W K f r Z net fan zones
  exact realizeRooms G cog e a _ W R net rooms

theorem exteriors : Exteriors := viaGraphs graphStep

end GroupOptimization.DeltaModularIP.Shared.Mark

end
