import GroupOptimization.DeltaModularIP.Shared.Torso.Chosen

/-! # A path exposing one face between consecutive rim vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def Joins (a b : E → V) (H : Set E) (A : Set V) (s t : V) :=
  ∃ P ⊆ A, Tied a b H P ∧ s ∈ P ∧ t ∈ P

def Feeds (a b : E → V) (H : Set E) (D W : Set V) :=
  ∀ x ∈ D, ∃ S ⊆ D, Tied a b H S ∧ x ∈ S ∧ (S ∩ W).Nonempty

structure Available (a b : E → V) (H : Set E) (A W : Set V) (s t : V)
    (D : Set V) : Prop where
  inside : D ⊆ A
  contains : W ⊆ D
  feeds : Feeds a b H D W
  joins : Joins a b H (A \ D) s t

def necessary (a b : E → V) (H : Set E) (A : Set V) (s t : V) :=
  {x ∈ A | ¬ Joins a b H (A \ {x}) s t}

def Induced (a b : E → V) (H : Set E) (p : Fin (n+1) → V) :=
  Walk a b H p ∧
    ∀ i j, i < j → Adj a b H (p i) (p j) → i.val+1 = j.val

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Keeping three named starting points when adding a fourth exit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

open DirectedPaths

def Exits (a b : E → V) (H : Set E) (A Z X : Set V) (q : I → V) :=
  ∃ R : I → Set V, Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧
    ∀ i, R i ⊆ A ∧ Tied a b H (R i) ∧ R i ∩ X = {q i} ∧ (R i ∩ Z).Nonempty

def exitGraph (a b : E → V) (H : Set E) (A X : Set V) (q : Fin 3 → V) :
    Digraph (Option V) :=
  ⟨fun x y ↦ match x,y with
    | _, none => False
    | none, some v => v ∈ X \ Set.range q
    | some u, some v => v ∈ A \ X ∧ Adj a b H u v⟩

def starts (q : Fin 3 → V) := insert none (some '' Set.range q)

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Reading the four exits from a directed linkage -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open DirectedPaths WallGraph Finset
open scoped Classical

variable {E V : Type} {a b : E → V} {H : Set E} {A X Z : Set V} {q : Fin 3 → V}

private def sites (l : List (Option V)) : Set V := {v | some v ∈ l}

private theorem physical (u : V) (l : List (Option V))
    (chain : (some u :: l).IsChain (exitGraph a b H A X q).Adj) (hu : u ∈ A) :
    let R := sites (some u :: l)
    R ⊆ A ∧ Tied a b H R ∧ R ∩ X ⊆ {u} := by
  induction l generalizing u with
  | nil =>
    have eq : sites [some u] = {u} := by ext; simp [sites]
    dsimp only
    rw [eq]
    refine ⟨Set.singleton_subset_iff.mpr hu,?_,Set.inter_subset_left⟩
    rintro _ _ _ rfl _ rfl
    rfl
  | cons z l ih =>
    obtain ⟨step,rest⟩ := List.isChain_cons_cons.mp chain
    cases z with
    | none => exact False.elim step
    | some v =>
      change v ∈ A \ X ∧ Adj a b H u v at step
      obtain ⟨sub,tied,only⟩ := ih v rest step.1.1
      have eq : sites (some u :: some v :: l) = insert u (sites (some v :: l)) := by
        ext; simp [sites]
      dsimp only
      rw [eq]
      refine ⟨Set.insert_subset hu sub,tied.adjoin
        (show v ∈ sites (some v :: l) from List.mem_cons_self) step.2.flip,?_⟩
      rintro w ⟨rfl | hw,wx⟩
      · rfl
      have same : w = v := only ⟨hw,wx⟩
      exact (step.1.2 (same ▸ wx)).elim

private theorem fromSource (P : DirPath (exitGraph a b H A X q))
    (first : P.start = none) (last : P.finish ∈ some '' Z) :
    ∃ u ∈ X \ Set.range q, ∃ l, P.verts = none :: some u :: l := by
  rcases P with ⟨⟨_ | ⟨z,l⟩, ne, chain⟩, _⟩
  · exact (ne rfl).elim
  change z = none at first
  subst z
  cases l with
  | nil =>
    change none ∈ some '' Z at last
    simp at last
  | cons z l =>
    have step := (List.isChain_cons_cons.mp chain).1
    cases z with
    | none => exact False.elim step
    | some u => exact ⟨u,step,l,rfl⟩

private theorem readPath (P : DirPath (exitGraph a b H A X q))
    (u : V) (inside : X ⊆ A) (hu : u ∈ X) (last : P.finish ∈ some '' Z)
    (first : P.start = some u ∨ ∃ l, P.verts = none :: some u :: l) :
    let R := sites P.verts
    R ⊆ A ∧ Tied a b H R ∧ R ∩ X = {u} ∧ (R ∩ Z).Nonempty := by
  obtain ⟨y,hy,eq⟩ := last
  have hit : some y ∈ P.verts := eq.symm ▸ (show P.finish ∈ P.verts from List.getLast_mem _)
  have dest : (sites P.verts ∩ Z).Nonempty := ⟨y,hit,hy⟩
  obtain ⟨l,vertices,chain⟩ : ∃ l, sites P.verts = sites (some u :: l) ∧
      (some u :: l).IsChain (exitGraph a b H A X q).Adj := by
    rcases first with head | ⟨l,hl⟩
    · rcases P with ⟨⟨_ | ⟨z,l⟩, ne, chain⟩, _⟩
      · exact (ne rfl).elim
      change z = some u at head
      subst z
      exact ⟨l,rfl,chain⟩
    have chain := P.chain
    rw [hl] at chain ⊢
    exact ⟨l,by ext; simp [sites],(List.isChain_cons_cons.mp chain).2⟩
  dsimp only
  rw [vertices] at dest ⊢
  obtain ⟨sub,tied,only⟩ := physical u l chain (inside hu)
  exact ⟨sub,tied,Set.Subset.antisymm only
    (Set.singleton_subset_iff.mpr ⟨List.mem_cons_self,hu⟩),dest⟩

theorem readExits :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Torso in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z X : Set V) (q : Fin 3 → V),
      X ⊆ A → Set.range q ⊆ X → Injective q →
      ∀ L : DirectedPaths.Linkage (exitGraph a b H A X q) 4,
        (L.starts : Set (Option V)) = starts q → (L.ends : Set (Option V)) ⊆ some '' Z →
        ∃ x ∈ X \ Set.range q, Exits a b H A Z X (Fin.cons x q) := by
  intro E V _ a b H A Z X q inside sub inj L left right
  let p : Fin 4 → Option V := Fin.cons none (some ∘ q)
  have pinj : Function.Injective p := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [p,inj.eq_iff]
  have pick (i) : ∃ j, (L.paths j).start = p i := by
    have mem : p i ∈ L.starts := by
      change p i ∈ (L.starts : Set (Option V))
      rw [left]
      cases i using Fin.cases with
      | zero => exact Set.mem_insert _ _
      | succ j => exact Or.inr ⟨q j,Set.mem_range_self j,by simp [p]⟩
    obtain ⟨j,_,eq⟩ := mem_image.mp mem
    exact ⟨j,eq⟩
  choose f hf using pick
  have finj : Function.Injective f := by
    intro i j eq
    apply pinj
    rw [← hf,← hf,eq]
  have dest (i) : (L.paths (f i)).finish ∈ some '' Z :=
    right (mem_image_of_mem _ (mem_univ _))
  obtain ⟨x,hx,l,verts⟩ := fromSource _ (hf 0) (dest 0)
  refine ⟨x,hx,fun i ↦ sites (L.paths (f i)).verts,?_,?_⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun v hv hw ↦ L.disjoint (finj.ne ne) hv hw
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    exact readPath _ x inside hx.1 (dest 0) (.inr ⟨l,verts⟩)
  | succ i =>
    rw [Fin.cons_succ]
    exact readPath _ (q i) inside (sub (Set.mem_range_self i)) (dest i.succ)
      (.inl (by simpa [p] using hf i.succ))

theorem augmentOf (noCut : (
    open Matrix Module Binary Function Cap Saturation in
    open Relations Torso in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z X : Set V)
      (q : Fin 3 → V), Four a b H A Z → X ⊆ A → 4 ≤ X.ncard →
      Exits a b H A Z X q →
      ∀ P C : Finset (Option V), starts q ⊆ C → Disjoint (P : Set (Option V)) (some '' Z) →
      (∀ u ∈ P, ∀ v, (exitGraph a b H A X q).Adj u v → v ∈ C) →
      4 ≤ (C \ P).card)) :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Torso in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z X : Set V)
      (q : Fin 3 → V), Four a b H A Z → X ⊆ A → 4 ≤ X.ncard →
      Exits a b H A Z X q → ∃ x ∈ X \ Set.range q, Exits a b H A Z X (Fin.cons x q) := by
  intro E V _ a b H A Z X q four inside big exits
  rcases linkage_or_barrier (exitGraph a b H A X q) (starts q).toFinset (some '' Z).toFinset 4 with
    ⟨L,start,stop⟩ | ⟨P,C,start,stop,_,step,small⟩
  · obtain ⟨R,dis,paths⟩ := exits
    have mem (i) : q i ∈ R i ∩ X := (paths i).2.2.1.symm ▸ Set.mem_singleton _
    have inj : Function.Injective q := by
      intro i j eq
      exact by_contra fun ne ↦ Set.disjoint_left.mp (dis ne) (mem i).1 (eq.symm ▸ (mem j).1)
    have size : (starts q).toFinset.card ≤ 4 := by
      rw [← Set.ncard_coe_finset,Set.coe_toFinset,starts]
      have h := Set.ncard_image_le (s := Set.range q) (f := some)
      rw [Set.ncard_range_of_injective inj,Nat.card_fin] at h
      exact (Set.ncard_insert_le _ _).trans (by omega)
    have all := eq_of_subset_of_card_le start (size.trans L.card_starts.ge)
    have sub : Set.range q ⊆ X := by
      rintro _ ⟨i,rfl⟩
      exact (mem i).2
    exact readExits a b H A Z X q inside sub inj L (by rw [all,Set.coe_toFinset])
      (fun _ hz ↦ Set.mem_toFinset.mp (stop hz))
  apply False.elim
  apply small.not_ge
  exact noCut a b H A Z X q four inside big exits P C
    (fun _ h ↦ start (Set.mem_toFinset.mpr h))
    (Set.disjoint_left.mpr fun _ h g ↦ disjoint_left.mp stop h (Set.mem_toFinset.mpr g)) step

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # A three-branch obstruction with three prescribed exits -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def Choices (a b : E → V) (H : Set E) (X : Set V) (q : Fin 3 → V) :=
  ∀ x ∈ X \ Set.range q, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ∃ S ⊆ X, ∃ T ⊆ X, Tied a b H S ∧ Tied a b H T ∧ Disjoint S T ∧
      x ∈ S ∧ q i ∈ S ∧ q j ∈ T ∧ q k ∈ T

def body (q : Fin 3 → V) (R : Fin 3 → Bool → Set V) :=
  Set.range q ∪ {x | ∃ i j, x ∈ R i j}

structure Theta (a b : E → V) (H : Set E) (q : Fin 3 → V)
    (R : Fin 3 → Bool → Set V) : Prop where
  inj : Injective q
  avoid : ∀ i j k, q k ∉ R i j
  dis : ∀ i k, Disjoint (R i false) (R k true)
  meet : ∀ i k j, (R i j ∩ R k j).Nonempty
  connected : ∀ i j, Tied a b H (R i j) ∧ Tied a b H (insert (q i) (R i j))

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Pairing the three marked branches of a theta with one additional vertex -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open WallGraph

theorem three :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Torso in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (q : Fin 3 → V)
      (R : Fin 3 → Bool → Set V), Theta a b H q R →
        4 ≤ (body q R).ncard ∧ Choices a b H (body q R) q := by
  intro E V _ a b H q R th
  have inBody (i side) : R i side ⊆ body q R :=
    fun _ h ↦ .inr ⟨i,side,h⟩
  have incl (i side) : insert (q i) (R i side) ⊆ body q R :=
    Set.insert_subset (.inl (Set.mem_range_self i)) (inBody i side)
  constructor
  · obtain ⟨x,hx,_⟩ := th.meet 0 0 false
    have out : x ∉ Set.range q := by
      rintro ⟨j,rfl⟩
      exact th.avoid _ _ j hx
    have le := Set.ncard_le_ncard (show insert x (Set.range q) ⊆ body q R from
      Set.insert_subset (inBody _ _ hx) Set.subset_union_left)
    rw [Set.ncard_insert_of_notMem out,Set.ncard_range_of_injective th.inj,Nat.card_fin] at le
    exact le
  rintro x ⟨hit,off⟩ i j k ij ik _
  obtain ⟨l,side,hl⟩ := hit.resolve_left off
  have apart (u v) : Disjoint (R u side) (R v (!side)) := by
    cases side
    · exact th.dis u v
    exact (th.dis v u).symm
  have sep (v) (ne : i ≠ v) :
      Disjoint (R l side ∪ insert (q i) (R i side)) (insert (q v) (R v (!side))) := by
    apply Set.disjoint_left.mpr
    rintro z (hz|rfl|hz) (eq|h)
    · exact th.avoid _ _ v (eq ▸ hz)
    · exact Set.disjoint_left.mp (apart _ _) hz h
    · exact ne (th.inj eq)
    · exact th.avoid _ _ _ h
    · exact th.avoid _ _ v (eq ▸ hz)
    exact Set.disjoint_left.mp (apart _ _) hz h
  obtain ⟨s,sl,si⟩ := th.meet l i side
  obtain ⟨t,tj,tk⟩ := th.meet j k (!side)
  refine ⟨_,Set.union_subset (inBody l side) (incl i side),
    _,Set.union_subset (incl j (!side)) (incl k (!side)),
    (th.connected l side).1.merge (th.connected i side).2 ⟨s,sl,.inr si⟩,
    (th.connected j (!side)).2.merge (th.connected k (!side)).2 ⟨t,.inr tj,.inr tk⟩,
    Set.disjoint_union_right.mpr ⟨sep j ij,sep k ik⟩,.inl hl,.inr (.inl rfl),
    .inl (.inl rfl),.inr (.inl rfl)⟩

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # Four exits from a theta force alternating connections on the rim -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open WallGraph Function
open scoped Classical

variable {E V : Type} {a b : E → V} {H : Set E} {X : Set V}

private def pairing (a b : E → V) (H : Set E) (X : Set V) (z : Fin 4 → V)
    (i j k l : Fin 4) : Prop :=
  ∃ S ⊆ X, ∃ T ⊆ X, Tied a b H S ∧ Tied a b H T ∧ Disjoint S T ∧
    z i ∈ S ∧ z j ∈ S ∧ z k ∈ T ∧ z l ∈ T

private theorem pairFour {x : V} {q : Fin 3 → V} (hx : x ∈ X \ Set.range q)
    (choices : Choices a b H X q) (i j k l : Fin 4)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    pairing a b H X (Fin.cons x q) i j k l := by
  have first (u v w : Fin 4) (u0 : u ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0)
      (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
      pairing a b H X (Fin.cons x q) 0 u v w := by
    obtain ⟨s,rfl⟩ := Fin.exists_succ_eq_of_ne_zero u0
    obtain ⟨t,rfl⟩ := Fin.exists_succ_eq_of_ne_zero v0
    obtain ⟨r,rfl⟩ := Fin.exists_succ_eq_of_ne_zero w0
    simpa only [pairing,Fin.cons_zero,Fin.cons_succ] using
      choices x hx s t r (mt (congrArg Fin.succ) uv) (mt (congrArg Fin.succ) uw)
        (mt (congrArg Fin.succ) vw)
  have zero : i = 0 ∨ j = 0 ∨ k = 0 ∨ l = 0 := by omega
  rcases zero with rfl|rfl|rfl|rfl
  · exact first j k l ij.symm ik.symm il.symm jk jl kl
  · obtain ⟨S,s,T,t,u,v,d,z,y,h,g⟩ := first i k l ij jk.symm jl.symm ik il kl
    exact ⟨S,s,T,t,u,v,d,y,z,h,g⟩
  · obtain ⟨S,s,T,t,u,v,d,z,y,h,g⟩ := first l i j kl.symm ik jk il.symm jl.symm ij
    exact ⟨T,t,S,s,v,u,d.symm,h,g,z,y⟩
  obtain ⟨S,s,T,t,u,v,d,z,y,h,g⟩ := first k i j kl il jl ik.symm jk.symm ij
  exact ⟨T,t,S,s,v,u,d.symm,h,g,y,z⟩

theorem obstructionOf (augment : (
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Torso in
    open DirectedPaths in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z X : Set V)
      (q : Fin 3 → V), Four a b H A Z → X ⊆ A → 4 ≤ X.ncard →
      Exits a b H A Z X q → ∃ x ∈ X \ Set.range q, Exits a b H A Z X (Fin.cons x q))) :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Torso in
    ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E) (A X : Set V)
      (p : Fin n → V) (q : Fin 3 → V),
      Four a b H A (Set.range p) → Uncrossed a b H A p →
      X ⊆ A → 4 ≤ X.ncard → Exits a b H A (Set.range p) X q → ¬ Choices a b H X q := by
  intro E V _ n a b H A X p q four flat inside size exits choices
  obtain ⟨x,hx,R,apart,arms⟩ := augment a b H A _ X q four inside size exits
  let z : Fin 4 → V := Fin.cons x q
  have core (i) : z i ∈ R i ∩ X := by rw [(arms i).2.2.1]; rfl
  have ends (i) : ∃ k, p k ∈ R i := by
    obtain ⟨v,hv,k,rfl⟩ := (arms i).2.2.2
    exact ⟨k,hv⟩
  choose r hr using ends
  have inj : Injective r := by
    intro i j eq
    exact by_contra fun ne ↦ Set.disjoint_left.mp (apart ne) (hr i) (eq.symm ▸ hr j)
  let D := (Set.range r).toFinset
  have card : D.card = 4 := by
    rw [← Set.ncard_coe_finset,show (D : Set (Fin n)) = Set.range r by simp [D],
      Set.ncard_range_of_injective inj,Nat.card_fin]
  let t := D.orderEmbOfFin card
  have pick (i) : ∃ j, r j = t i := Set.mem_toFinset.mp (D.orderEmbOfFin_mem card i)
  choose f hf using pick
  have fi : Injective f := by
    intro i j eq
    exact t.injective ((hf i).symm.trans ((congrArg r eq).trans (hf j)))
  have hit (i) : p (t i) ∈ R (f i) := by rw [← hf]; exact hr _
  obtain ⟨S,s,T,u,st,tt,dis,sa,sb,ta,tb⟩ :=
    pairFour hx choices (f 0) (f 2) (f 1) (f 3)
      (fi.ne (by decide)) (fi.ne (by decide)) (fi.ne (by decide))
      (fi.ne (by decide)) (fi.ne (by decide)) (fi.ne (by decide))
  have grow {Y : Set V} (tied : Tied a b H Y) {i j} (h : z i ∈ Y) (g : z j ∈ Y) :
      Tied a b H (Y ∪ R i ∪ R j) :=
    (tied.merge (arms i).2.1 ⟨_,h,(core i).1⟩).merge (arms j).2.1
      ⟨_,.inl g,(core j).1⟩
  have stay {Y : Set V} (sub : Y ⊆ X) (i j) : Y ∪ R i ∪ R j ⊆ A :=
    Set.union_subset (Set.union_subset (sub.trans inside) (arms i).1) (arms j).1
  have miss {Y : Set V} (sub : Y ⊆ X) {i} (out : z i ∉ Y) : Disjoint (R i) Y := by
    apply Set.disjoint_left.mpr
    intro v hv hy
    have eq : v = z i := Set.mem_singleton_iff.mp
      ((arms i).2.2.1 ▸ (show v ∈ R i ∩ X from ⟨hv,sub hy⟩))
    exact out (eq ▸ hy)
  have sep : Disjoint (S ∪ R (f 0) ∪ R (f 2)) (T ∪ R (f 1) ∪ R (f 3)) := by
    have left := Set.disjoint_left.mp dis
    have right := Set.disjoint_left.mp dis.symm
    simp only [Set.disjoint_union_left]
    simp only [Set.disjoint_union_right]
    exact ⟨⟨⟨⟨dis,(miss s (right ta)).symm⟩,(miss s (right tb)).symm⟩,
      ⟨⟨miss u (left sa),apart (fi.ne (by decide))⟩,apart (fi.ne (by decide))⟩⟩,
      ⟨⟨miss u (left sb),apart (fi.ne (by decide))⟩,apart (fi.ne (by decide))⟩⟩
  exact flat _ (stay s _ _) _ (stay u _ _) (grow st sa sb) (grow tt ta tb) sep
    (t 0) (t 1) (t 2) (t 3) (t.strictMono (by decide)) (t.strictMono (by decide))
    (t.strictMono (by decide)) (.inl (.inr (hit 0))) (.inl (.inr (hit 1)))
    (.inr (hit 2)) (.inr (hit 3))

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # The open side of an exposed path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def hits (a b : E → V) (H : Set E) (S : Set V) (x : V) :=
  ∃ y ∈ S, Adj a b H y x

def reaches (a b : E → V) (H : Set E) (A B W : Set V) :=
  ∃ R, B ⊆ R ∧ R ⊆ A ∧ Tied a b H R ∧ (R ∩ W).Nonempty

structure Fork (a b : E → V) (H : Set E) (D W : Set V) (x y z : V)
    (S T : Set V) : Prop where
  first : S ⊆ D
  second : T ⊆ D
  apart : Disjoint S T
  tied : Tied a b H S
  connected : Tied a b H T
  left : hits a b H S x
  right : hits a b H S z
  middle : hits a b H T y
  exits : (T ∩ W).Nonempty

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # First contacts and separable exit paths -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open WallGraph

theorem firstHit :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Torso in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (D W S T : Set V),
      Feeds a b H D W → S ⊆ D → S.Nonempty → Tied a b H S → Disjoint S T →
      ¬ reaches a b H (D \ T) S W →
      ∃ R, S ⊆ R ∧ R ⊆ D \ T ∧ Tied a b H R ∧ ∃ y ∈ T, hits a b H R y := by
  rintro E V a b H D W S T feeds sub ⟨x,hx⟩ tied dis no
  have comp := makeComponent a b H (D \ T) S
    (fun v hv ↦ ⟨sub hv,Set.disjoint_left.mp dis hv⟩) tied
  refine ⟨_,comp.contains,comp.within,comp.tied,?_⟩
  by_contra miss
  obtain ⟨R,small,conn,start,y,hy,hw⟩ := feeds x (sub hx)
  have cover : R ⊆ sector a b H (D \ T) S := by
    apply conn.closed _ start (comp.contains hx)
    intro u _ hu v hv edge
    exact comp.extend u hu v ⟨small hv,fun hit ↦ miss ⟨v,hit,u,hu,edge⟩⟩ edge
  exact no ⟨_,comp.contains,comp.within,comp.tied,y,cover hy,hw⟩

theorem oneExit :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Torso in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (D W S T : Set V),
      Feeds a b H D W → S ⊆ D → T ⊆ D → S.Nonempty → T.Nonempty →
      Tied a b H S → Tied a b H T → Disjoint S T →
      reaches a b H (D \ T) S W ∨ reaches a b H (D \ S) T W := by
  rintro E V a b H D W S T feeds left right ⟨x,hx⟩ _ s t dis
  have cs := makeComponent a b H (D \ T) S
    (fun v hv ↦ ⟨left hv,Set.disjoint_left.mp dis hv⟩) s
  have ct := makeComponent a b H (D \ S) T
    (fun v hv ↦ ⟨right hv,Set.disjoint_right.mp dis hv⟩) t
  obtain ⟨R,small,conn,start,y,hy,hw⟩ := feeds x (left hx)
  have cover : R ⊆ sector a b H (D \ T) S ∪ sector a b H (D \ S) T := by
    apply conn.closed _ start (Or.inl (cs.contains hx))
    rintro u _ (hu | hu) v hv edge
    · by_cases hit : v ∈ T
      · exact Or.inr (ct.contains hit)
      exact Or.inl (cs.extend u hu v ⟨small hv,hit⟩ edge)
    by_cases hit : v ∈ S
    · exact Or.inl (cs.contains hit)
    exact Or.inr (ct.extend u hu v ⟨small hv,hit⟩ edge)
  rcases cover hy with hs | ht
  · exact Or.inl ⟨_,cs.contains,cs.within,cs.tied,y,hs,hw⟩
  exact Or.inr ⟨_,ct.contains,ct.within,ct.tied,y,ht,hw⟩

theorem splitExit :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Torso in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (W T : Set V) (x : V),
      Tied a b H T → x ∉ T → hits a b H T x → (T ∩ W).Nonempty →
      ∃ B ⊆ T, Tied a b H B ∧ hits a b H B x ∧ (B ∩ W).Nonempty ∧
        ∀ y ∈ B, ∃ L ⊆ B, ∃ R ⊆ B, Disjoint L R ∧ y ∈ R ∧ (R ∩ W).Nonempty ∧
          Tied a b H R ∧ Tied a b H (insert x L) ∧ Tied a b H (insert y (insert x L)) := by
  rintro E V a b H W T x tied _ ⟨u,hu,edge⟩ ⟨v,hv,exit⟩
  obtain ⟨n,p,walk,rfl,rfl,sub⟩ := travel a b H T tied u hu v hv
  have left (k : Fin (n+1)) : Tied a b H (insert x (p '' Set.Icc 0 k)) :=
    (traceWalk a b H n p walk 0 k (Fin.zero_le _)).adjoin
      ⟨0,⟨le_rfl,Fin.zero_le _⟩,rfl⟩ edge
  have all : Tied a b H (Set.range p) := by
    have eq : Set.Icc (0 : Fin (n+1)) (Fin.last n) = Set.univ :=
      Set.eq_univ_of_forall fun i ↦ ⟨Fin.zero_le _,Fin.le_last _⟩
    simpa only [eq,Set.image_univ] using traceWalk a b H n p walk 0 (Fin.last n) (Fin.zero_le _)
  refine ⟨_,sub,all,⟨_,Set.mem_range_self 0,edge⟩,⟨_,Set.mem_range_self _,exit⟩,?_⟩
  rintro _ ⟨k,rfl⟩
  refine ⟨p '' Set.Iio k,Set.image_subset_range _ _,p '' Set.Icc k (Fin.last n),
    Set.image_subset_range _ _,?_,⟨k,⟨le_rfl,Fin.le_last k⟩,rfl⟩,
    ⟨_,⟨_,⟨Fin.le_last k,le_rfl⟩,rfl⟩,exit⟩,traceWalk a b H n p walk _ _ (Fin.le_last k),?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
    exact (not_le_of_gt hi) (walk.1 eq ▸ hj.1)
  · cases k using Fin.cases with
    | zero =>
      have eq : Set.Iio (0 : Fin (n+1)) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun i ↦ not_lt_of_ge (Fin.zero_le i)
      rw [eq,Set.image_empty]
      rw [show insert x (∅ : Set V) = {x} by ext; simp]
      rintro _ _ _ rfl _ rfl
      rfl
    | succ i =>
      have eq : Set.Iio i.succ = Set.Icc 0 i.castSucc := by
        ext j
        simp only [Set.mem_Iio,Set.mem_Icc,Fin.zero_le,true_and]
        exact Nat.lt_succ_iff
      rw [eq]
      exact left i.castSucc
  have eq : Set.Icc 0 k = insert k (Set.Iio k) := by
    ext j
    simp only [Set.mem_Icc,Fin.zero_le,true_and,Set.mem_insert_iff,Set.mem_Iio]
    exact le_iff_eq_or_lt
  simpa only [eq,Set.image_insert_eq,Set.insert_comm (p k) x] using left k

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # Joining consecutive vertices of a rim -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def Arc (a b : E → V) (H : Set E) (A Z : Set V) (x y : V) (T : Set V) :=
  T ⊆ A \ Z ∧ Tied a b H T ∧
    ((T = ∅ ∧ Adj a b H x y) ∨
      ((∃ u ∈ T, Adj a b H u x) ∧ ∃ v ∈ T, Adj a b H v y))

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Arcs through the interior and edges of the retained graph -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open WallGraph Torso

variable {E V : Type} {a b : E → V} {H : Set E} {A Z : Set V} {x y : V}

private theorem direct (adj : Adj a b H x y) : Arc a b H A Z x y ∅ := by
  refine ⟨Set.empty_subset _,?_,.inl ⟨rfl,adj⟩⟩
  intro _ _ _ h
  exact h.elim

private theorem single (x : V) : Tied a b H {x} := by
  rintro _ _ _ rfl _ rfl
  rfl

theorem extend :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z : Set V)
      (x y : V) (T : Set V), Arc a b H A Z x y T →
      Arc a b H A Z y x T ∧ Tied a b H (insert x (insert y T)) := by
  rintro E V a b H A Z x y T ⟨sub,tied,⟨rfl,adj⟩|⟨⟨u,hu,ux⟩,v,hv,vy⟩⟩
  · rw [show insert y (∅ : Set V) = {y} by simp]
    exact ⟨direct adj.flip,(single y).adjoin (Set.mem_singleton y) adj.flip⟩
  exact ⟨⟨sub,tied,.inr ⟨⟨v,hv,vy⟩,u,hu,ux⟩⟩,
    (tied.adjoin hv vy).adjoin (Set.mem_insert_of_mem y hu) ux⟩

private theorem roadArc (road : (x,y) ∈ roads a b H A Z) :
    x ∈ Z ∧ y ∈ Z ∧ x ≠ y ∧ ∃ T, Arc a b H A Z x y T := by
  obtain ⟨hx,hy,ne,adj|⟨T,reg,tx,ty⟩⟩ := road
  · exact ⟨hx,hy,ne,∅,direct adj⟩
  exact ⟨hx,hy,ne,T,reg.inside,reg.tied,.inr ⟨tx.2,ty.2⟩⟩

theorem boundary :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z : Set V) (x y : V),
      Adj Prod.fst Prod.snd (roads a b H A Z) x y ↔
      x ∈ Z ∧ y ∈ Z ∧ x ≠ y ∧ ∃ T, Arc a b H A Z x y T := by
  intro E V a b H A Z x y
  constructor
  · rintro ⟨⟨s,t⟩,road,join⟩
    change (s = x ∧ t = y) ∨ (s = y ∧ t = x) at join
    rcases join with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact roadArc road
    obtain ⟨hs,ht,ne,T,arc⟩ := roadArc road
    exact ⟨ht,hs,ne.symm,T,(extend _ _ _ _ _ _ _ _ arc).1⟩
  rintro ⟨hx,hy,ne,T,sub,tied,link⟩
  refine ⟨(x,y),⟨hx,hy,ne,?_⟩,.inl ⟨rfl,rfl⟩⟩
  rcases link with ⟨_,adj⟩|⟨⟨u,hu,ux⟩,v,hv,vy⟩
  · exact .inl adj
  obtain ⟨U,reg,inc⟩ := (maximal a b H A Z).1 T sub ⟨u,hu⟩ tied
  exact .inr ⟨U,reg,⟨hx,u,inc hu,ux⟩,hy,v,inc hv,vy⟩

theorem usable :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z : Set V),
      Z ⊆ A → Four a b H A Z → ∀ x ∈ Z, (∃ v ∈ A, v ≠ x ∧ Adj a b H x v) →
      ∃ y ∈ Z, y ≠ x ∧ ∃ T, Arc a b H A Z x y T := by
  rintro E V _ a b H A Z _ four x _ ⟨v,hv,ne,adj⟩
  by_cases vz : v ∈ Z
  · exact ⟨v,vz,ne,∅,direct adj⟩
  obtain ⟨T,reg,inc⟩ := (maximal a b H A Z).1 {v}
    (Set.singleton_subset_iff.mpr ⟨hv,vz⟩) (Set.singleton_nonempty v) (single v)
  have many := four T reg.inside reg.live
  have hit : ∃ y ∈ fringe a b H (A \ T) T, y ≠ x := by
    by_contra! miss
    have sub : fringe a b H (A \ T) T ⊆ {x} := fun y hy ↦ miss y hy
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at le
    omega
  obtain ⟨y,⟨⟨hy,out⟩,u,hu,edge⟩,diff⟩ := hit
  have yz : y ∈ Z := by_contra fun h ↦ out (reg.full u hu y ⟨hy,h⟩ edge)
  exact ⟨y,yz,diff,T,reg.inside,reg.tied,
    .inr ⟨⟨v,inc (Set.mem_singleton v),adj.flip⟩,u,hu,edge⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # Three ordered contacts on one exposed path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

structure Rails (a b : E → V) (H : Set E) (A D : Set V) (s t x y z : V)
    (P M Q : Set V) : Prop where
  one : P ⊆ A \ D
  two : M ⊆ A \ D
  three : Q ⊆ A \ D
  pm : Disjoint P M
  mq : Disjoint M Q
  pq : Disjoint P Q
  start : s ∈ P
  last : t ∈ Q
  first : x ∈ P
  middle : y ∈ M
  third : z ∈ Q
  left : Tied a b H P
  center : Tied a b H M
  right : Tied a b H Q
  before : Tied a b H (insert x M)
  after : Tied a b H (insert z M)

def ring (s t : V) (w : Fin n → V) : Fin (n+2) → V := Fin.cons s (Fin.cons t w)

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Cutting an exposed path at three contacts and comparing exit orders -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open WallGraph Torso

variable {E V : Type} {a b : E → V} {H : Set E} {U B : Set V} {x : V}

theorem sections :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (n+1) → V), Walk a b H p → Set.range p ⊆ A →
      ∀ i j k, i < j → j < k →
      ∃ P M Q, Rails a b H A (A \ Set.range p) (p 0) (p (Fin.last n))
        (p i) (p j) (p k) P M Q := by
  intro E V n a b H A p walk inside i j k ij jk
  let l : Fin (n+1) := ⟨i.val+1,by omega⟩
  let r : Fin (n+1) := ⟨k.val-1,by omega⟩
  have il : i < l := Nat.lt_succ_self _
  have lj : l ≤ j := ij
  have jr : j ≤ r := by change j.val ≤ k.val-1; omega
  have rk : r < k := by change k.val-1 < k.val; omega
  let part (u v : Fin (n+1)) := p '' Set.Icc u v
  have sub (u v) : part u v ⊆ A \ (A \ Set.range p) := by
    rintro _ ⟨q,_,rfl⟩
    exact ⟨inside ⟨q,rfl⟩,fun h ↦ h.2 ⟨q,rfl⟩⟩
  have apart (u v w z) (lt : v < w) : Disjoint (part u v) (part w z) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,hq,rfl⟩ ⟨d,hd,eq⟩
    exact lt.not_ge ((hd.1.trans (walk.1 eq).le).trans hq.2)
  have center := traceWalk a b H n p walk l r (lj.trans jr)
  have before : Adj a b H (p l) (p i) :=
    (walk.2 ⟨i.val,by omega⟩).flip
  have after : Adj a b H (p r) (p k) := by
    let u : Fin n := ⟨k.val-1,by omega⟩
    have eq : u.succ = k := Fin.ext (by rw [Fin.val_succ]; change k.val-1+1 = _; omega)
    exact eq ▸ walk.2 u
  exact ⟨part 0 i,part l r,part k (Fin.last n),sub _ _,sub _ _,sub _ _,
    apart _ _ _ _ il,apart _ _ _ _ rk,apart _ _ _ _ (ij.trans jk),
    ⟨0,⟨le_rfl,Fin.zero_le _⟩,rfl⟩,⟨_,⟨Fin.le_last _,le_rfl⟩,rfl⟩,
    ⟨i,⟨Fin.zero_le _,le_rfl⟩,rfl⟩,⟨j,⟨lj,jr⟩,rfl⟩,⟨k,⟨le_rfl,Fin.le_last _⟩,rfl⟩,
    traceWalk a b H n p walk 0 i (Fin.zero_le _),center,
    traceWalk a b H n p walk k _ (Fin.le_last _),
    center.adjoin ⟨l,⟨le_rfl,lj.trans jr⟩,rfl⟩ before,
    center.adjoin ⟨r,⟨lj.trans jr,le_rfl⟩,rfl⟩ after⟩

private theorem attach (tu : Tied a b H U) (hx : x ∈ U) (tb : Tied a b H (insert x B)) :
    Tied a b H (U ∪ B) := by
  have eq : U ∪ insert x B = U ∪ B := by
    ext i
    simp only [Set.mem_union,Set.mem_insert_iff]
    exact ⟨fun h ↦ h.elim Or.inl (fun e ↦ e.elim (by rintro rfl; exact Or.inl hx) Or.inr),
      fun h ↦ h.imp_right Or.inr⟩
  rw [← eq]
  exact tu.merge tb ⟨x,hx,Or.inl rfl⟩

private theorem via (tu : Tied a b H U) (hx : x ∈ U) (tb : Tied a b H B)
    (hit : hits a b H B x) : Tied a b H (U ∪ B) := by
  obtain ⟨y,hy,edge⟩ := hit
  exact attach tu hx (tb.adjoin hy edge)

theorem both :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A D : Set V)
      (s t x y z : V) (w : Fin n → V) (P M Q S T : Set V),
      D ⊆ A → Rails a b H A D s t x y z P M Q →
      Fork a b H D (Set.range w) x y z S T → (S ∩ Set.range w).Nonempty →
      ¬ Uncrossed a b H A (ring s t w) := by
  rintro E V n a b H A D s t x y z w P M Q S T sub rail fork ⟨_,hs,i,rfl⟩ unc
  obtain ⟨_,ht,j,rfl⟩ := fork.exits
  have block (L R B C : Set V) (u v : Fin n) (lt : u < v)
      (left : L ⊆ A \ D) (right : R ⊆ A \ D) (base : B ⊆ D) (top : C ⊆ D)
      (sep : Disjoint L R) (diff : Disjoint B C)
      (first : s ∈ L) (last : t ∈ R) (hu : w u ∈ B) (hv : w v ∈ C)
      (conn : Tied a b H (L ∪ B)) (conn' : Tied a b H (R ∪ C)) : False := by
    have apart : Disjoint (L ∪ B) (R ∪ C) := by
      apply Set.disjoint_left.mpr
      rintro p (hl | hb) (hr | hc)
      · exact Set.disjoint_left.mp sep hl hr
      · exact (left hl).2 (top hc)
      · exact (right hr).2 (base hb)
      exact Set.disjoint_left.mp diff hb hc
    have hit := unc _ (Set.union_subset (left.trans Set.sdiff_subset) (base.trans sub))
      _ (Set.union_subset (right.trans Set.sdiff_subset) (top.trans sub)) conn conn' apart
      0 (Fin.succ 0) u.succ.succ v.succ.succ (Fin.succ_pos _)
      (Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _))
      (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr lt))
    simp only [ring,Fin.cons_zero,Fin.cons_succ] at hit
    exact hit (Or.inl first) (Or.inl last) (Or.inr hu) (Or.inr hv)
  rcases lt_trichotomy i j with lt | eq | gt
  · exact block P (Q ∪ M) S T i j lt rail.one (Set.union_subset rail.three rail.two)
      fork.first fork.second (rail.pq.sup_right rail.pm) fork.apart
      rail.start (Or.inl rail.last) hs ht
      (via rail.left rail.first fork.tied fork.left)
      (via (attach rail.right rail.third rail.after) (Or.inr rail.middle) fork.connected fork.middle)
  · exact Set.disjoint_left.mp fork.apart hs (eq.symm ▸ ht)
  exact block (P ∪ M) Q T S j i gt (Set.union_subset rail.one rail.two) rail.three
    fork.second fork.first (rail.pq.sup_left rail.mq) fork.apart.symm
    (Or.inl rail.start) rail.last ht hs
    (via (attach rail.left rail.first rail.before) (Or.inr rail.middle) fork.connected fork.middle)
    (via rail.right rail.third fork.tied fork.right)

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # Removing superfluous visits to the boundary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def alternating (i j k l : Fin n) :=
  (i < j ∧ j < k ∧ k < l) ∨ (j < i ∧ i < l ∧ l < k)

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Shortening alternating connections to arcs with no interior rim visits -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open WallGraph Torso

private theorem outgoing {E V : Type} {a b : E → V} {H : Set E} {S : Set V}
    (tied : Tied a b H S) (C : Set V) (hit : (S ∩ C).Nonempty) (miss : (S \ C).Nonempty) :
    ∃ x ∈ S ∩ C, ∃ y ∈ S \ C, Adj a b H x y := by
  obtain ⟨i,hi,ic⟩ := hit
  obtain ⟨j,hj,jc⟩ := miss
  by_contra no
  apply jc
  refine tied.closed C hi ic ?_ hj
  intro x hx xc y hy adj
  by_contra yc
  exact no ⟨x,⟨hx,xc⟩,y,⟨hy,yc⟩,adj⟩

theorem shorten :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V) (p : Fin n → V),
      Injective p → ∀ S ⊆ A, Tied a b H S →
      ∀ i j k l, alternating i j k l → p i ∈ S → p k ∈ S → p j ∉ S → p l ∉ S →
      ∃ u v T, alternating u j v l ∧ p u ∈ S ∧ p v ∈ S ∧ T ⊆ S ∧
        Arc a b H A (Set.range p) (p u) (p v) T := by
  intro E V n a b H A p inj S sub tied i j k l alt hi hk hj hl
  let C := p '' Set.Ioo j l
  have mem (u) : p u ∈ C ↔ j < u ∧ u < l := inj.mem_set_image
  have hit : ((S ∩ Set.range p) ∩ C).Nonempty ∧ ((S ∩ Set.range p) \ C).Nonempty := by
    rcases alt with ⟨ij,jk,kl⟩ | ⟨ji,il,lk⟩
    · exact ⟨⟨p k,⟨hk,Set.mem_range_self _⟩,(mem k).mpr ⟨jk,kl⟩⟩,
        p i,⟨hi,Set.mem_range_self _⟩,fun h ↦ ij.not_ge ((mem i).mp h).1.le⟩
    exact ⟨⟨p i,⟨hi,Set.mem_range_self _⟩,(mem i).mpr ⟨ji,il⟩⟩,
      p k,⟨hk,Set.mem_range_self _⟩,fun h ↦ lk.not_ge ((mem k).mp h).2.le⟩
  have connected := Torso.trace a b H S (Set.range p) S Set.Subset.rfl tied
  obtain ⟨_,⟨⟨hu,⟨u,rfl⟩⟩,uc⟩,_,⟨⟨hv,⟨v,rfl⟩⟩,vc⟩,edge⟩ :=
    outgoing connected C hit.1 hit.2
  obtain ⟨ju,ul⟩ := (mem u).mp uc
  have vj : v ≠ j := fun eq ↦ hj (eq ▸ hv)
  have vl : v ≠ l := fun eq ↦ hl (eq ▸ hv)
  rw [mem] at vc
  obtain ⟨_,_,_,T,within,link,ends⟩ := (boundary _ _ _ _ _ _ _).mp edge
  have arc : Arc a b H A (Set.range p) (p u) (p v) T :=
    ⟨fun _ h ↦ ⟨sub (within h).1,(within h).2⟩,link,ends⟩
  have ts : T ⊆ S := fun _ h ↦ (within h).1
  rcases lt_or_gt_of_ne vj with left | right
  · exact ⟨v,u,T,.inl ⟨left,ju,ul⟩,hv,hu,ts,(extend _ _ _ _ _ _ _ _ arc).1⟩
  exact ⟨u,v,T,.inr ⟨ju,ul,by omega⟩,hu,hv,ts,arc⟩

theorem normalize :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V) (p : Fin n → V),
      Injective p → ¬ Uncrossed a b H A p →
      ∃ i j k l S T, i < j ∧ j < k ∧ k < l ∧ Disjoint S T ∧
        Arc a b H A (Set.range p) (p i) (p k) S ∧
        Arc a b H A (Set.range p) (p j) (p l) T := by
  intro E V n a b H A p inj no
  unfold Uncrossed at no
  push Not at no
  obtain ⟨S,sub,T,sub',tied,tied',dis,i,j,k,l,ij,jk,kl,hi,hj,hk,hl⟩ := no
  obtain ⟨u,v,X,alt,hu,hv,xs,arc⟩ := shorten a b H A p inj S sub tied i j k l
    (.inl ⟨ij,jk,kl⟩) hi hk (fun h ↦ Set.disjoint_left.mp dis h hj)
    (fun h ↦ Set.disjoint_left.mp dis h hl)
  obtain ⟨r,s,Y,order,_,_,yt,arc'⟩ := shorten a b H A p inj T sub' tied' j u l v
    alt.symm hj hl (Set.disjoint_left.mp dis hu) (Set.disjoint_left.mp dis hv)
  rcases order with ⟨ru,us,sv⟩ | ⟨ur,rv,vs⟩
  · exact ⟨r,u,s,v,Y,X,ru,us,sv,(dis.mono xs yt).symm,arc',arc⟩
  exact ⟨u,r,v,s,X,Y,ur,rv,vs,dis.mono xs yt,arc,arc'⟩

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # Removing path edges without introducing a cross -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def shed (a b : E → V) (H : Set E) (p : I → V) :=
  {e ∈ H | a e ∉ Set.range p ∨ b e ∉ Set.range p}

def RimCross (a b : E → V) (H : Set E) (A : Set V) (p : Fin n → V)
    (u v x y : V) :=
  ∃ S T, Disjoint S T ∧ Arc a b H A (Set.range p) u x S ∧
    Arc a b H A (Set.range p) v y T

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Rim rotation and the labels of an exposed path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

def rot (p : Fin (n+1) → V) (i : Fin (n+1)) (j : Fin (n+1)) := p (j+i)

def simple (a b : E → V) (H : Set E) :=
  (∀ e ∈ H, a e ≠ b e) ∧ ∀ e ∈ H, ∀ d ∈ H, Interior.join a b d (a e) (b e) → e = d

structure Strip (a b : E → V) (H : Set E) (p : Fin (m+2) → V)
    (e : Fin (m+1) → E) : Prop where
  path : Injective p
  inj : Injective e
  edges : ∀ i, e i ∈ H
  across : ∀ i, Interior.join a b (e i) (p i.castSucc) (p i.succ)
  cover : H = shed a b H p ∪ Set.range e

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # The labels removed along an induced path -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

theorem labels :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Torso in
    ∀ {E V : Type} {m : ℕ} (a b : E → V) (H : Set E) (p : Fin (m+2) → V),
      simple a b H → Induced a b H p → ∃ e, Strip a b H p e := by
  intro E V m a b H p simple path
  choose e edges across using path.1.2
  have inj : Function.Injective e := by
    intro i j eq
    have first := across i
    rw [eq] at first
    rcases first with ⟨h,k⟩ | ⟨h,k⟩ <;>
      rcases across j with ⟨s,t⟩ | ⟨s,t⟩ <;>
      have one := congrArg Fin.val (path.1.1 (h.symm.trans s)) <;>
      have two := congrArg Fin.val (path.1.1 (k.symm.trans t)) <;>
      simp only [Fin.val_castSucc,Fin.val_succ] at one two <;>
      omega
  refine ⟨e,path.1.1,inj,edges,across,Set.Subset.antisymm ?_
    (Set.union_subset (fun _ h ↦ h.1) (Set.range_subset_iff.mpr edges))⟩
  intro d hd
  have removed (i j : Fin (m+2)) (lt : i < j) (join : Interior.join a b d (p i) (p j)) :
      d ∈ Set.range e := by
    have next := path.2 i j lt ⟨d,hd,join⟩
    let r : Fin (m+1) := ⟨i.val,by omega⟩
    have step := across r
    rw [show r.castSucc = i from Fin.ext rfl,show r.succ = j from Fin.ext next] at step
    refine ⟨r,(simple.2 d hd (e r) (edges r) ?_).symm⟩
    rcases join with ⟨u,v⟩ | ⟨u,v⟩
    · rw [u,v]
      exact step
    rw [u,v]
    exact Or.symm step
  by_cases out : a d ∉ Set.range p ∨ b d ∉ Set.range p
  · exact Or.inl ⟨hd,out⟩
  push Not at out
  obtain ⟨⟨i,hi⟩,j,hj⟩ := out
  have ne : i ≠ j := fun eq ↦ simple.1 d hd (hi.symm.trans ((congrArg p eq).trans hj))
  right
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact removed i j lt (Or.inl ⟨hi.symm,hj.symm⟩)
  exact removed j i lt (Or.inr ⟨hi.symm,hj.symm⟩)

theorem smaller :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Torso in
    ∀ {E V : Type} [Fintype E] {m n : ℕ} (a b : E → V) (H : Set E) (p : Fin (m+2) → V)
      (e : Fin (m+1) → E), Strip a b H p e →
      (shed a b H p).ncard + (m+2+n) < H.ncard + (n+2) := by
  intro E V _ m n a b H p e strip
  have dis : Disjoint (shed a b H p) (Set.range e) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,out⟩ ⟨i,rfl⟩
    rcases strip.across i with ⟨h,k⟩ | ⟨h,k⟩ <;>
      exact out.elim (fun miss ↦ miss ⟨_,h.symm⟩) (fun miss ↦ miss ⟨_,k.symm⟩)
  have count := congrArg Set.ncard strip.cover
  rw [Set.ncard_union_eq dis,Set.ncard_range_of_injective strip.inj,Nat.card_fin] at count
  omega

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # Induction on the sum of the edge and rim counts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

structure Fit (a b : E → V) (H : Set E) (A : Set V) (p : Fin n → V) : Prop where
  inside : vertices a b H ⊆ A
  inj : Injective p
  rim : Set.range p ⊆ A
  four : Four a b H A (Set.range p)
  flat : Uncrossed a b H A p

structure Rules (a b : E → V) (P : ∀ {n : ℕ}, Set E → (Fin n → V) → Prop) : Prop where
  blank : ∀ {n} (p : Fin n → V), Injective p → P ∅ p
  extra : ∀ {n} (p : Fin n → V) (H : Set E) (e : E), e ∉ H →
    (a e = b e ∨ Adj a b H (a e) (b e)) → P H p → P (insert e H) p
  rotate : ∀ {n} (p : Fin (n+1) → V) (H : Set E) (i : Fin (n+1)),
    P H (rot p i) → P H p
  isolated : ∀ {n} (p : Fin n → V) (H : Set E) (s : V),
    s ∉ vertices a b H → s ∉ Set.range p → P H p → P H (Fin.cons s p)
  stitch : ∀ {m n} (p : Fin (m+2) → V) (w : Fin n → V)
    (H : Set E) (e : Fin (m+1) → E), Strip a b H p e → Injective (Fin.append p w) →
    P (shed a b H p) (Fin.append p w) → P H (ring (p 0) (p (Fin.last (m+1))) w)

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Elimination in the reduced graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

theorem inductOf (rotate : (
    ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (n+1) → V) (i : Fin (n+1)),
      Injective p → Uncrossed a b H A p →
      Injective (rot p i) ∧ Set.range (rot p i) = Set.range p ∧ Uncrossed a b H A (rot p i))) (remove : (
    ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin n → V), Fit a b H A p → ¬ simple a b H →
      ∃ e ∈ H, (a e = b e ∨ Adj a b (H \ {e}) (a e) (b e)) ∧
        Fit a b (H \ {e}) A p)) (drop : (
    ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin n → V) (s : V), Fit a b H A (Fin.cons s p) → s ∉ vertices a b H →
        s ∉ Set.range p ∧ Fit a b H (A \ {s}) p))
    (choose : (
    ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (n+2) → V), Fit a b H A p → simple a b H → Set.range p ⊆ vertices a b H →
      ∃ (i : Fin (n+2)) (w : Fin n → V) (m : ℕ) (q : Fin (m+2) → V) (e : Fin (m+1) → E),
        rot p i = ring (q 0) (q (Fin.last (m+1))) w ∧ Strip a b H q e ∧
          Fit a b (shed a b H q) A (Fin.append q w))) (twoEnds : (
    ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin n → V), Fit a b H A p → simple a b H → H.Nonempty → 2 ≤ n)) (smaller : (
    ∀ {E V : Type} [Fintype E] {m n : ℕ} (a b : E → V) (H : Set E) (p : Fin (m+2) → V)
      (e : Fin (m+1) → E), Strip a b H p e →
      (shed a b H p).ncard + (m+2+n) < H.ncard + (n+2))) :
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V)
      (P : ∀ {n : ℕ}, Set E → (Fin n → V) → Prop), Rules a b @P →
      ∀ {n : ℕ} (H : Set E) (A : Set V) (p : Fin n → V), Fit a b H A p → P H p := by
  intro E V _ _ a b P rules
  suffices aux : ∀ d : ℕ, ∀ {n : ℕ} (H : Set E) (A : Set V) (p : Fin n → V),
      H.ncard + n = d → Fit a b H A p → P H p from
    fun {_} _ _ _ fit ↦ aux _ _ _ _ rfl fit
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro n H A p size fit
    rcases H.eq_empty_or_nonempty with rfl | live
    · exact rules.blank p fit.inj
    by_cases plain : simple a b H
    · have large := twoEnds a b H A p fit plain live
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' large
      by_cases all : Set.range p ⊆ vertices a b H
      · obtain ⟨i,w,m,q,e,eq,row,child⟩ := choose a b H A p fit plain all
        apply rules.rotate p H i
        rw [eq]
        exact rules.stitch q w H e row child.inj
          (ih _ ((smaller (n := n) a b H q e row).trans_eq size) _ _ _ rfl child)
      obtain ⟨_,⟨i,rfl⟩,off⟩ := Set.not_subset.mp all
      obtain ⟨inj,same,flat⟩ := rotate a b H A p i fit.inj fit.flat
      have now : Fit a b H A (rot p i) :=
        ⟨fit.inside,inj,same.symm ▸ fit.rim,same.symm ▸ fit.four,flat⟩
      have first : rot p i 0 = p i := by simp [rot]
      have eq : Fin.cons (p i) (Fin.tail (rot p i)) = rot p i := by
        rw [← first,Fin.cons_self_tail]
      rw [← eq] at now
      obtain ⟨miss,less⟩ := drop a b H A _ _ now off
      apply rules.rotate p H i
      rw [← eq]
      exact rules.isolated _ _ _ off miss (ih _ (by omega : H.ncard + (n+1) < d) _ _ _ rfl less)
    obtain ⟨e,he,same,child⟩ := remove a b H A p fit plain
    have lt : (H \ {e}).ncard < H.ncard := Set.ncard_lt_ncard
      ⟨Set.sdiff_subset,fun h ↦ (h he).2 rfl⟩
    have prev := ih _ (by omega : (H \ {e}).ncard+n < d) _ _ _ rfl child
    have restored := rules.extra p (H \ {e}) e (by simp) same prev
    rwa [Set.insert_sdiff_singleton,Set.insert_eq_of_mem he] at restored

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Reserving the vertices that can reach the rim away from an exposed path -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open WallGraph Torso

private theorem singleton_tied {E V : Type} (a b : E → V) (H : Set E) (x : V) :
    Tied a b H {x} := by
  rintro _ _ _ rfl _ rfl
  rfl

theorem reserve :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E)
      (A W : Set V) (s t : V), W ⊆ A → Joins a b H (A \ W) s t →
      ∃ D, Available a b H A W s t D ∧
        ∀ x ∈ A \ D, (∃ y ∈ D, Adj a b H x y) →
          ¬ Joins a b H ((A \ D) \ {x}) s t := by
  intro E V _ a b H A W s t inside joins
  let family := {D | Available a b H A W s t D}
  have initial : W ∈ family := by
    refine ⟨inside,Set.Subset.rfl,?_,joins⟩
    intro x hx
    exact ⟨{x},Set.singleton_subset_iff.mpr hx,singleton_tied a b H x,
      Set.mem_singleton _,x,Set.mem_singleton _,hx⟩
  obtain ⟨D,hD,best⟩ := Set.exists_max_image family Set.ncard family.toFinite ⟨W,initial⟩
  change Available a b H A W s t D at hD
  refine ⟨D,hD,?_⟩
  rintro x hx ⟨y,hy,adj⟩ path
  have more : insert x D ∈ family := by
    refine ⟨Set.insert_subset hx.1 hD.inside,fun _ hw ↦ Or.inr (hD.contains hw),?_,?_⟩
    · rintro z (rfl | hz)
      · obtain ⟨S,sub,tied,ys,w,ws,ww⟩ := hD.feeds y hy
        exact ⟨_,Set.insert_subset_insert sub,tied.adjoin ys adj.flip,Set.mem_insert _ _,
          w,Or.inr ws,ww⟩
      obtain ⟨S,sub,tied,zs,hit⟩ := hD.feeds z hz
      exact ⟨S,fun _ hi ↦ Or.inr (sub hi),tied,zs,hit⟩
    have eq : A \ insert x D = (A \ D) \ {x} := by ext; simp; tauto
    rwa [eq]
  have bound := best _ more
  rw [Set.ncard_insert_of_notMem hx.2] at bound
  omega

theorem exhaustOf (two : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A : Set V) (s t : V),
      Joins a b H A s t →
      ∀ T ⊆ A \ necessary a b H A s t, Tied a b H T →
        (fringe a b H (necessary a b H A s t) T).ncard ≤ 2)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E)
      (A W : Set V) (s t : V) (D : Set V), Four a b H A (insert s (insert t W)) →
      Available a b H A W s t D →
      (∀ x ∈ A \ D, (∃ y ∈ D, Adj a b H x y) →
        ¬ Joins a b H ((A \ D) \ {x}) s t) →
      A \ D ⊆ necessary a b H (A \ D) s t := by
  intro E V _ a b H A W s t D four avail closed x hx
  let K := necessary a b H (A \ D) s t
  by_contra notNeeded
  obtain ⟨T,reg,_⟩ := (maximal a b H (A \ D) K).1 {x}
    (Set.singleton_subset_iff.mpr ⟨hx,notNeeded⟩) (Set.singleton_nonempty x)
    (singleton_tied a b H x)
  have avoid : T ⊆ A \ insert s (insert t W) := by
    intro z hz
    obtain ⟨zd,out⟩ := reg.inside hz
    refine ⟨zd.1,?_⟩
    rintro (rfl | rfl | hw)
    · apply out
      refine ⟨zd,?_⟩
      rintro ⟨P,sub,_,hs,_⟩
      exact (sub hs).2 (Set.mem_singleton _)
    · apply out
      refine ⟨zd,?_⟩
      rintro ⟨P,sub,_,_,ht⟩
      exact (sub ht).2 (Set.mem_singleton _)
    exact zd.2 (avail.contains hw)
  have sub : fringe a b H (A \ T) T ⊆ fringe a b H K T := by
    rintro y ⟨⟨ya,yt⟩,z,hz,edge⟩
    refine ⟨?_,z,hz,edge⟩
    have yd : y ∉ D := fun hy ↦ (reg.inside hz).2
      ⟨(reg.inside hz).1,closed z (reg.inside hz).1 ⟨y,hy,edge⟩⟩
    by_contra outside
    exact yt (reg.full z hz y ⟨⟨ya,yd⟩,outside⟩ edge)
  have bound := (four T avoid reg.live).trans ((Set.ncard_le_ncard sub).trans
    (two a b H (A \ D) s t avail.joins T reg.inside reg.tied))
  exact (by decide : ¬ 4 ≤ (2 : ℕ)) bound

theorem exposeOf (two : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A : Set V) (s t : V),
      Joins a b H A s t →
      ∀ T ⊆ A \ necessary a b H A s t, Tied a b H T →
        (fringe a b H (necessary a b H A s t) T).ncard ≤ 2)) (straight : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A : Set V) (s t : V),
      s ≠ t → Joins a b H A s t → A ⊆ necessary a b H A s t →
      ∃ (n : ℕ) (p : Fin (n+2) → V), Induced a b H p ∧
        p 0 = s ∧ p (Fin.last (n+1)) = t ∧ Set.range p = A)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E)
      (A W : Set V) (s t : V), Four a b H A (insert s (insert t W)) →
      W ⊆ A → s ≠ t → Joins a b H (A \ W) s t →
      ∃ (n : ℕ) (p : Fin (n+2) → V), Induced a b H p ∧
        p 0 = s ∧ p (Fin.last (n+1)) = t ∧ Set.range p ⊆ A \ W ∧
        Feeds a b H (A \ Set.range p) W := by
  intro E V _ a b H A W s t four inside ne joins
  obtain ⟨D,avail,closed⟩ := reserve a b H A W s t inside joins
  have all := exhaustOf two a b H A W s t D four avail closed
  obtain ⟨n,p,path,start,finish,eq⟩ := straight a b H (A \ D) s t ne avail.joins all
  refine ⟨n,p,path,start,finish,?_⟩
  have restore : A \ (A \ D) = D := by
    exact Set.Subset.antisymm (fun _ hz ↦ Classical.byContradiction fun h ↦ hz.2 ⟨hz.1,h⟩)
      (fun _ hz ↦ ⟨avail.inside hz,fun h ↦ h.2 hz⟩)
  rw [eq,restore]
  exact ⟨fun _ hx ↦ ⟨hx.1,fun hw ↦ hx.2 (avail.contains hw)⟩,avail.feeds⟩

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # The order of unavoidable vertices on a simple path -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open WallGraph Torso

variable {E V : Type} {a b : E → V} {H : Set E} {A U : Set V} {s t : V}
    {n : ℕ} {p : Fin (n+1) → V}

private theorem must_visit (route : Joins a b H U s t) (sub : U ⊆ A) :
    necessary a b H A s t ⊆ U := by
  obtain ⟨S,inside,tied,start,stop⟩ := route
  intro x hx
  by_contra miss
  refine hx.2 ⟨S,?_,tied,start,stop⟩
  intro y hy
  exact ⟨sub (inside hy),fun eq ↦ miss ((show y = x from eq) ▸ inside hy)⟩

private theorem path_between (joins : Joins a b H A s t) :
    ∃ n, ∃ p : Fin (n+1) → V, Walk a b H p ∧ p 0 = s ∧ p (Fin.last n) = t ∧
      Set.range p ⊆ A ∧ necessary a b H A s t ⊆ Set.range p := by
  obtain ⟨S,sub,tied,start,stop⟩ := joins
  obtain ⟨n,p,walk,hs,ht,inside⟩ := travel a b H S tied s start t stop
  refine ⟨n,p,walk,hs,ht,inside.trans sub,must_visit ?_ (inside.trans sub)⟩
  exact ⟨_,Set.image_subset_range _ _,traceWalk a b H n p walk 0 (Fin.last n) (Fin.zero_le _),
    ⟨0,⟨le_rfl,Fin.zero_le _⟩,hs⟩,⟨_,⟨Fin.zero_le _,le_rfl⟩,ht⟩⟩

/-- Any connected shortcut must still contain the unavoidable intermediate vertices. -/
private theorem shortcut (walk : Walk a b H p) (hs : p 0 = s) (ht : p (Fin.last n) = t)
    (inside : Set.range p ⊆ A) (sub : U ⊆ A) (tied : Tied a b H U)
    {i j k : Fin (n+1)} (hi : p i ∈ U) (hj : p j ∈ U) (left : i < k) (right : k < j)
    (hk : p k ∈ necessary a b H A s t) : p k ∈ U := by
  let L := p '' Set.Icc 0 i
  let R := p '' Set.Icc j (Fin.last n)
  have ltied : Tied a b H L := traceWalk a b H n p walk 0 i (Fin.zero_le _)
  have rtied : Tied a b H R := traceWalk a b H n p walk j (Fin.last n) (Fin.le_last _)
  have all := (ltied.merge tied ⟨p i,⟨i,⟨Fin.zero_le _,le_rfl⟩,rfl⟩,hi⟩).merge rtied
    ⟨p j,Or.inr hj,⟨j,⟨le_rfl,Fin.le_last _⟩,rfl⟩⟩
  have route : Joins a b H (L ∪ U ∪ R) s t :=
    ⟨_,Set.Subset.rfl,all,Or.inl (Or.inl ⟨0,⟨le_rfl,Fin.zero_le _⟩,hs⟩),
      Or.inr ⟨Fin.last n,⟨Fin.le_last _,le_rfl⟩,ht⟩⟩
  have inc : L ∪ U ∪ R ⊆ A := Set.union_subset
    (Set.union_subset ((Set.image_subset_range _ _).trans inside) sub)
    ((Set.image_subset_range _ _).trans inside)
  rcases must_visit route inc hk with (⟨l,hl,eq⟩ | mem) | ⟨l,hl,eq⟩
  · exact (left.not_ge (walk.1 eq ▸ hl.2)).elim
  · exact mem
  exact (right.not_ge (walk.1 eq ▸ hl.1)).elim

theorem two :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A : Set V) (s t : V),
      Joins a b H A s t →
      ∀ T ⊆ A \ necessary a b H A s t, Tied a b H T →
        (fringe a b H (necessary a b H A s t) T).ncard ≤ 2 := by
  intro E V _ a b H A s t joins T sub tied
  obtain ⟨n,p,walk,hs,ht,inside,visit⟩ := path_between joins
  let B := fringe a b H (necessary a b H A s t) T
  let I := p ⁻¹' B
  by_cases live : I.Nonempty
  · obtain ⟨i,hi,least⟩ := Set.exists_min_image I id I.toFinite live
    obtain ⟨j,hj,most⟩ := Set.exists_max_image I id I.toFinite live
    obtain ⟨_,u,hu,left⟩ := (show p i ∈ B from hi)
    obtain ⟨_,v,hv,right⟩ := (show p j ∈ B from hj)
    let U := insert (p j) (insert (p i) T)
    have conn : Tied a b H U := (tied.adjoin hu left).adjoin (Or.inr hv) right
    have inc : U ⊆ A := Set.insert_subset (inside ⟨j,rfl⟩)
      (Set.insert_subset (inside ⟨i,rfl⟩) (sub.trans Set.sdiff_subset))
    have bound : B ⊆ {p j,p i} := by
      intro x hx
      obtain ⟨k,rfl⟩ := visit hx.1
      by_cases eq : k = j
      · exact Or.inl (congrArg p eq)
      by_cases same : i = k
      · exact Or.inr (congrArg p same.symm)
      have meet := shortcut walk hs ht inside inc conn (Or.inr (Or.inl rfl)) (Or.inl rfl)
        (lt_of_le_of_ne (least k hx) same) (lt_of_le_of_ne (most k hx) eq) hx.1
      rcases meet with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      exact ((sub h).2 hx.1).elim
    refine (Set.ncard_le_ncard bound).trans ?_
    by_cases eq : p j = p i
    · simp [eq]
    exact (Set.ncard_pair eq).le
  have empty : B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨k,rfl⟩ := visit hx.1
    exact live ⟨k,hx⟩
  change B.ncard ≤ 2
  simp [empty]

theorem straight :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A : Set V) (s t : V),
      s ≠ t → Joins a b H A s t → A ⊆ necessary a b H A s t →
      ∃ (n : ℕ) (p : Fin (n+2) → V), Induced a b H p ∧
        p 0 = s ∧ p (Fin.last (n+1)) = t ∧ Set.range p = A := by
  intro E V a b H A s t diff joins all
  obtain ⟨n,p,walk,hs,ht,inside,visit⟩ := path_between joins
  cases n with
  | zero => exact (diff (hs.symm.trans ht)).elim
  | succ n =>
    refine ⟨n,p,⟨walk,?_⟩,hs,ht,Set.Subset.antisymm inside (all.trans visit)⟩
    intro i j lt edge
    by_contra ne
    let k : Fin (n+2) := ⟨i.val+1,by omega⟩
    have left : i < k := Nat.lt_succ_self i.val
    have right : k < j := by change i.val+1 < j.val; omega
    have one : Tied a b H {p i} := by rintro _ _ _ rfl _ rfl; rfl
    have inc : ({p j,p i} : Set V) ⊆ A := Set.insert_subset (inside ⟨j,rfl⟩)
      (Set.singleton_subset_iff.mpr (inside ⟨i,rfl⟩))
    have hit := shortcut walk hs ht inside inc (one.adjoin (Set.mem_singleton _) edge)
      (Or.inr rfl) (Or.inl rfl) left right (all (inside ⟨k,rfl⟩))
    exact hit.elim (fun h ↦ right.ne (walk.1 h)) (fun h ↦ left.ne' (walk.1 h))

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # A shortest open interval cannot skip another active rim vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

theorem combine {u v : V} (l : Arc a b H A Z x y S) (r : Arc a b H A Z u v T)
    (meet : (S ∩ T).Nonempty) : Arc a b H A Z x u (S ∪ T) := by
  refine ⟨Set.union_subset l.1 r.1,l.2.1.merge r.2.1 meet,Or.inr ?_⟩
  obtain ⟨w,ws,wt⟩ := meet
  rcases l.2.2 with ⟨eq,_⟩ | ⟨⟨s,hs,ex⟩,_⟩
  · exact (Set.notMem_empty w (eq ▸ ws)).elim
  rcases r.2.2 with ⟨eq,_⟩ | ⟨⟨t,ht,eu⟩,_⟩
  · exact (Set.notMem_empty w (eq ▸ wt)).elim
  exact ⟨⟨s,Or.inl hs,ex⟩,⟨t,Or.inr ht,eu⟩⟩

def pathSet (x y : V) (S : Set V) := insert x (insert y S)

theorem pathInside (h : Arc a b H A Z x y S) (hx : x ∈ A) (hy : y ∈ A) :
    pathSet x y S ⊆ A :=
  Set.insert_subset hx (Set.insert_subset hy (h.1.trans Set.sdiff_subset))

theorem pathApart {u v : V} (l : Arc a b H A Z x y S) (r : Arc a b H A Z u v T)
    (xz : x ∈ Z) (yz : y ∈ Z) (uz : u ∈ Z) (vz : v ∈ Z)
    (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v)
    (dis : Disjoint S T) : Disjoint (pathSet x y S) (pathSet u v T) := by
  apply Set.disjoint_left.mpr
  rintro _ (rfl | rfl | hs) (rfl | rfl | ht)
  · exact xu rfl
  · exact xv rfl
  · exact (r.1 ht).2 xz
  · exact yu rfl
  · exact yv rfl
  · exact (r.1 ht).2 yz
  · exact (l.1 hs).2 uz
  · exact (l.1 hs).2 vz
  exact Set.disjoint_left.mp dis hs ht

theorem consecutiveOf (extend : (
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z : Set V)
      (x y : V) (T : Set V), Arc a b H A Z x y T →
      Arc a b H A Z y x T ∧ Tied a b H (insert x (insert y T)))) (usable : (
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z : Set V),
      Z ⊆ A → Four a b H A Z → ∀ x ∈ Z, (∃ v ∈ A, v ≠ x ∧ Adj a b H x v) →
      ∃ y ∈ Z, y ≠ x ∧ ∃ T, Arc a b H A Z x y T)) :
    ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (n+1) → V), Injective p → Set.range p ⊆ A →
      Four a b H A (Set.range p) → Uncrossed a b H A p →
      (∀ x ∈ Set.range p, ∃ v ∈ A, v ≠ x ∧ Adj a b H x v) →
      ∃ i : Fin n, ∃ T, Arc a b H A (Set.range p) (p i.castSucc) (p i.succ) T := by
  intro E V _ n a b H A p inj sub four flat live
  let arch := fun i j S ↦ Arc a b H A (Set.range p) (p i) (p j) S
  have start (i : Fin (n+1)) : ∃ j, i ≠ j ∧ ∃ S, arch i j S := by
    obtain ⟨_,⟨j,rfl⟩,ne,h⟩ := usable a b H A _ sub four _ (Set.mem_range_self i)
      (live _ (Set.mem_range_self i))
    exact ⟨j,fun eq ↦ ne (congrArg p eq.symm),h⟩
  let R (d : ℕ) := ∃ (i j : Fin (n+1)) (S : Set V), i < j ∧ arch i j S ∧ j.val - i.val = d
  have existsD : ∃ d, R d := by
    obtain ⟨j,ne,T,h⟩ := start 0
    exact ⟨_,0,j,T,lt_of_le_of_ne (Fin.zero_le j) ne,h,rfl⟩
  obtain ⟨i,j,S,ij,left,dist⟩ := Nat.find_spec existsD
  have shortest (u v : Fin (n+1)) (B : Set V) (lt : u < v) (hb : arch u v B) :
      j.val - i.val ≤ v.val - u.val := by
    rw [dist]
    exact Nat.find_min' existsD ⟨u,v,B,lt,hb,rfl⟩
  let t : Fin n := ⟨i.val,by omega⟩
  have ti : t.castSucc = i := rfl
  by_cases eq : t.succ = j
  · exact ⟨t,S,by rwa [ti,eq]⟩
  let k := t.succ
  have ik : i < k := by simp [k,t,Fin.lt_def]
  have kj : k < j := by
    have neq : i.val + 1 ≠ j.val := fun e ↦ eq (Fin.ext e)
    change i.val + 1 < j.val
    omega
  obtain ⟨l,ne,T,right⟩ := start k
  have side : l < i ∨ j < l := by
    rcases lt_or_gt_of_ne ne with kl | lk
    · have := shortest k l T kl right
      omega
    have := shortest l k T lk (extend _ _ _ _ _ _ _ T right).1
    omega
  have dis : Disjoint S T := by
    by_contra meet
    have := shortest i k _ ik (combine left right (Set.not_disjoint_iff.mp meet))
    omega
  have hit (j : Fin (n+1)) : p j ∈ Set.range p := Set.mem_range_self j
  have off := pathApart left right (hit i) (hit j) (hit k) (hit l)
    (inj.ne ik.ne) (inj.ne (by omega)) (inj.ne kj.ne') (inj.ne (by omega)) dis
  have lsub := pathInside left (sub (hit i)) (sub (hit j))
  have rsub := pathInside right (sub (hit k)) (sub (hit l))
  have lt := (extend _ _ _ _ _ _ _ _ left).2
  have rt := (extend _ _ _ _ _ _ _ _ right).2
  exfalso
  rcases side with before | after
  · exact flat _ rsub _ lsub rt lt off.symm l i k j before ik kj
      (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
  exact flat _ lsub _ rsub lt rt off i k j l ik kj after
    (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))

theorem consecutive :
    ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (n+1) → V), Injective p → Set.range p ⊆ A →
      Four a b H A (Set.range p) → Uncrossed a b H A p →
      (∀ x ∈ Set.range p, ∃ v ∈ A, v ≠ x ∧ Adj a b H x v) →
      ∃ i : Fin n, ∃ T, Arc a b H A (Set.range p) (p i.castSucc) (p i.succ) T := consecutiveOf extend usable

theorem expose :
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E)
      (A W : Set V) (s t : V), Four a b H A (insert s (insert t W)) →
      W ⊆ A → s ≠ t → Joins a b H (A \ W) s t →
      ∃ (n : ℕ) (p : Fin (n+2) → V), Induced a b H p ∧
        p 0 = s ∧ p (Fin.last (n+1)) = t ∧ Set.range p ⊆ A \ W ∧
        Feeds a b H (A \ Set.range p) W := exposeOf two straight

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Two connected sets with three disjoint exits meeting both -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural.Bridging

open WallGraph

variable {E V : Type} {a b : E → V} {H : Set E} {A Z U W : Set V}

theorem assemble (q : Fin 3 → V) (F : Fin 3 → Set V)
    (pair : Pairwise (fun i j ↦ Disjoint (F i) (F j)))
    (arms : ∀ i, q i ∈ F i ∧ F i ⊆ A ∧ (F i ∩ Z).Nonempty ∧
      Tied a b H (F i) ∧ Disjoint (F i) U ∧ Disjoint (F i) W)
    (dis : Disjoint U W)
    (start : U ⊆ A) (finish : W ⊆ A) (live : U.Nonempty) (last : W.Nonempty)
    (first : Tied a b H U) (second : Tied a b H W)
    (left : ∀ i, Tied a b H (insert (q i) U))
    (right : ∀ i, Tied a b H (insert (q i) W)) :
    ∃ (q : Fin 3 → V) (R : Fin 3 → Bool → Set V), Theta a b H q R ∧
      body q R ⊆ A ∧ Exits a b H A Z (body q R) q := by
  let R (_ : Fin 3) : Bool → Set V := fun j ↦ if j then W else U
  have unique (i j) (h : q j ∈ F i) : i = j :=
    by_contra fun ne ↦ Set.disjoint_left.mp (pair ne) h (arms j).1
  have away (i j : Fin 3) (u : Bool) : Disjoint (F i) (R j u) := by
    cases u
    · exact (arms i).2.2.2.2.1
    exact (arms i).2.2.2.2.2
  refine ⟨q,R,⟨?_,?_,fun _ _ ↦ dis,?_,?_⟩,?_,F,pair,?_⟩
  · intro i j eq
    exact unique i j (eq ▸ (arms i).1)
  · exact fun i j k ↦ Set.disjoint_left.mp (away k i j) (arms k).1
  · intro i k j
    cases j
    · exact live.mono (Set.subset_inter Set.Subset.rfl Set.Subset.rfl)
    exact last.mono (Set.subset_inter Set.Subset.rfl Set.Subset.rfl)
  · intro i j
    cases j
    · exact ⟨first,left i⟩
    exact ⟨second,right i⟩
  · rintro _ (⟨i,rfl⟩|⟨i,j,h⟩)
    · exact (arms i).2.1 (arms i).1
    cases j
    · exact start h
    exact finish h
  intro i
  refine ⟨(arms i).2.1,(arms i).2.2.2.1,?_,(arms i).2.2.1⟩
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨(arms i).1,.inl (Set.mem_range_self _)⟩)
  rintro _ ⟨h,(⟨j,rfl⟩|⟨k,u,h'⟩)⟩
  · exact congrArg q (unique i j h).symm
  exact (Set.disjoint_left.mp (away i k u) h h').elim

end GroupOptimization.DeltaModularIP.Shared.Rural.Bridging

/-! # A forced connection between the arms of a fork -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open WallGraph

theorem bridgeOf (both : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Torso in
    ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A D : Set V)
      (s t x y z : V) (w : Fin n → V) (P M Q S T : Set V),
      D ⊆ A → Rails a b H A D s t x y z P M Q →
      Fork a b H D (Set.range w) x y z S T → (S ∩ Set.range w).Nonempty →
      ¬ Uncrossed a b H A (ring s t w))) (splitExit : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Torso in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (W T : Set V) (x : V),
      Tied a b H T → x ∉ T → hits a b H T x → (T ∩ W).Nonempty →
      ∃ B ⊆ T, Tied a b H B ∧ hits a b H B x ∧ (B ∩ W).Nonempty ∧
        ∀ y ∈ B, ∃ L ⊆ B, ∃ R ⊆ B, Disjoint L R ∧ y ∈ R ∧ (R ∩ W).Nonempty ∧
          Tied a b H R ∧ Tied a b H (insert x L) ∧ Tied a b H (insert y (insert x L)))) (firstHit : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Torso in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (D W S T : Set V),
      Feeds a b H D W → S ⊆ D → S.Nonempty → Tied a b H S → Disjoint S T →
      ¬ reaches a b H (D \ T) S W →
      ∃ R, S ⊆ R ∧ R ⊆ D \ T ∧ Tied a b H R ∧ ∃ y ∈ T, hits a b H R y)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Torso in
    ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A D : Set V)
      (s t x y z : V) (w : Fin n → V) (P M Q S T : Set V),
      D ⊆ A → Rails a b H A D s t x y z P M Q →
      Fork a b H D (Set.range w) x y z S T → Feeds a b H D (Set.range w) →
      Uncrossed a b H A (ring s t w) →
      ∃ (q : Fin 3 → V) (R : Fin 3 → Bool → Set V), Theta a b H q R ∧
        body q R ⊆ A ∧ Exits a b H A (Set.range (ring s t w)) (body q R) q := by
  intro E V n a b H A D s t x y z w P M Q S T inside rail fork feeds flat
  have outside : y ∉ T := fun hy ↦ (rail.two rail.middle).2 (fork.second hy)
  obtain ⟨B,bt,tiedB,byEdge,bw,split⟩ := splitExit a b H (Set.range w) T y
    fork.connected outside fork.middle fork.exits
  obtain ⟨u,us,ux⟩ := fork.left
  obtain ⟨g,gs,gz⟩ := fork.right
  have bd := bt.trans fork.second
  have blocked : ¬ reaches a b H (D \ B) S (Set.range w) := by
    rintro ⟨R,sr,rd,tied,reach⟩
    apply both a b H A D s t x y z w P M Q R B inside rail _ reach flat
    exact ⟨fun _ h ↦ (rd h).1,bd,Set.disjoint_left.mpr (fun _ h ↦ (rd h).2),
      tied,tiedB,⟨u,sr us,ux⟩,⟨g,sr gs,gz⟩,byEdge,bw⟩
  obtain ⟨R,sr,rd,tiedR,v,vb,k,kr,kv⟩ := firstHit a b H D (Set.range w) S B
    feeds fork.first ⟨u,us⟩ fork.tied (fork.apart.mono_right bt) blocked
  obtain ⟨L,lb,N,nb,ln,vn,nw,tiedN,head,attach⟩ := split v vb
  have nd := nb.trans bd
  have ld := lb.trans bd
  have rsub : R ⊆ D := fun _ h ↦ (rd h).1
  have apart {Y Z : Set V} (out : Y ⊆ A \ D) (sub : Z ⊆ D) : Disjoint Y Z :=
    Set.disjoint_left.mpr fun _ h g ↦ (out h).2 (sub g)
  have rb : Disjoint R B := Set.disjoint_left.mpr fun _ h ↦ (rd h).2
  have pn := apart rail.one nd
  have qn := apart rail.three nd
  have pa : P ⊆ A := fun _ h ↦ (rail.one h).1
  have ma : M ⊆ A := fun _ h ↦ (rail.two h).1
  have qa : Q ⊆ A := fun _ h ↦ (rail.three h).1
  have meet : (M ∩ insert y L).Nonempty := ⟨y,rail.middle,.inl rfl⟩
  have tiedM : Tied a b H (M ∪ L) := by
    have h := rail.center.merge head meet
    rwa [Set.union_insert,Set.insert_eq_of_mem (Set.mem_union_left L rail.middle)] at h
  have addM (j) (join : Tied a b H (insert j M)) :
      Tied a b H (insert j (M ∪ L)) := by
    have h := join.merge head ⟨y,.inr rail.middle,.inl rfl⟩
    rwa [Set.insert_union,Set.union_insert,
      Set.insert_eq_of_mem (Set.mem_union_left L rail.middle)] at h
  have addV : Tied a b H (insert v (M ∪ L)) := by
    have h := rail.center.merge attach ⟨y,rail.middle,.inr (.inl rfl)⟩
    rwa [Set.union_insert,Set.union_insert,
      Set.insert_eq_of_mem (Set.mem_union_left L rail.middle)] at h
  have pair : Pairwise (fun i j : Fin 3 ↦ Disjoint (![P,Q,N] i) (![P,Q,N] j)) := by
    intro i j ne
    fin_cases i <;> fin_cases j <;>
      first | exact (ne rfl).elim | exact rail.pq | exact rail.pq.symm |
        exact pn | exact pn.symm | exact qn | exact qn.symm
  refine Bridging.assemble ![x,z,v] ![P,Q,N] pair ?_
    (Set.disjoint_union_right.mpr ⟨(apart rail.two rsub).symm,rb.mono_right lb⟩)
    (rsub.trans inside) (Set.union_subset ma (ld.trans inside))
    ⟨k,kr⟩ ⟨y,.inl rail.middle⟩ tiedR tiedM ?_ ?_
  · intro i
    fin_cases i
    · exact ⟨rail.first,pa,⟨s,rail.start,0,by simp [ring]⟩,rail.left,apart rail.one rsub,
        Set.disjoint_union_right.mpr ⟨rail.pm,apart rail.one ld⟩⟩
    · exact ⟨rail.third,qa,⟨t,rail.last,(0 : Fin (n+1)).succ,by simp [ring]⟩,rail.right,
        apart rail.three rsub,Set.disjoint_union_right.mpr ⟨rail.mq.symm,apart rail.three ld⟩⟩
    obtain ⟨_,inN,j,rfl⟩ := nw
    exact ⟨vn,nd.trans inside,⟨w j,inN,j.succ.succ,by simp [ring]⟩,tiedN,
      (rb.mono_right nb).symm,Set.disjoint_union_right.mpr ⟨(apart rail.two nd).symm,ln.symm⟩⟩
  · intro i
    fin_cases i
    · exact tiedR.adjoin (sr us) ux
    · exact tiedR.adjoin (sr gs) gz
    exact tiedR.adjoin kr kv
  intro i
  fin_cases i
  · exact addM x rail.before
  · exact addM z rail.after
  exact addV

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # Every cut of the directed exit graph pays for four vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset WallGraph Torso
open scoped Classical

theorem noCut :
    open Matrix Module Binary Function Cap Saturation in
    open Relations in
    open DirectedPaths in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z X : Set V)
      (q : Fin 3 → V), Four a b H A Z → X ⊆ A → 4 ≤ X.ncard →
      Exits a b H A Z X q →
      ∀ P C : Finset (Option V), starts q ⊆ C → Disjoint (P : Set (Option V)) (some '' Z) →
      (∀ u ∈ P, ∀ v, (exitGraph a b H A X q).Adj u v → v ∈ C) →
      4 ≤ (C \ P).card := by
  rintro E V _ a b H A Z X q four inside size ⟨R,dis,exits⟩ P C start stop step
  have initial (v) (hv : v ∈ Set.range q) : some v ∈ C :=
    start (Or.inr (Set.mem_image_of_mem some hv))
  have off (v) (hv : v ∈ Z) : some v ∉ P :=
    Set.disjoint_right.mp stop (Set.mem_image_of_mem some hv)
  by_cases hp : none ∈ P
  · have all (v) (hx : v ∈ X) : some v ∈ C := by
      by_cases hq : v ∈ Set.range q
      · exact initial _ hq
      exact step none hp (some v) ⟨hx,hq⟩
    have count (Y : Set V) (large : 4 ≤ Y.ncard) (maps : ∀ x ∈ Y, some x ∈ C \ P) :
        4 ≤ (C \ P).card := by
      have h : Y.ncard ≤ (↑(C \ P) : Set (Option V)).ncard :=
        Set.ncard_le_ncard_of_injOn some (fun x hx ↦ maps x hx)
          (fun _ _ _ _ eq ↦ Option.some.inj eq)
      rw [Set.ncard_coe_finset] at h
      exact large.trans h
    let D := {v ∈ A | some v ∈ P}
    by_cases live : D.Nonempty
    · have sub : D ⊆ A \ Z := fun v h ↦ ⟨h.1,fun hz ↦ off v hz h.2⟩
      apply count _ (four D sub live)
      rintro x ⟨⟨ha,hd⟩,v,hv,edge⟩
      apply mem_sdiff.mpr
      refine ⟨?_,fun h ↦ hd ⟨ha,h⟩⟩
      by_cases hx : x ∈ X
      · exact all x hx
      exact step (some v) hv.2 (some x) ⟨⟨ha,hx⟩,edge⟩
    exact count X size fun x hx ↦ mem_sdiff.mpr
      ⟨all x hx,fun h ↦ live ⟨x,inside hx,h⟩⟩
  have spare : none ∈ C \ P := mem_sdiff.mpr ⟨start (Or.inl rfl),hp⟩
  have hit (i : Fin 3) : ∃ x ∈ R i, some x ∈ C \ P := by
    obtain ⟨sub,tied,eq,y,hy,hz⟩ := exits i
    have first : q i ∈ R i :=
      (show q i ∈ R i ∩ X by rw [eq]; exact Set.mem_singleton _).1
    by_contra miss
    have push (x) (hx : x ∈ R i) (mem : some x ∈ C) : some x ∈ P :=
      by_contra fun hn ↦ miss ⟨x,hx,mem_sdiff.mpr ⟨mem,hn⟩⟩
    have cover : R i ⊆ {x | some x ∈ P} := by
      apply tied.closed _ first (push _ first (initial _ (Set.mem_range_self i)))
      intro u _ hu v hv edge
      apply push v hv
      by_cases hx : v ∈ X
      · have hvq : v ∈ R i ∩ X := ⟨hv,hx⟩
        rw [eq,Set.mem_singleton_iff] at hvq
        exact initial _ ⟨i,hvq.symm⟩
      exact step (some u) hu (some v) ⟨⟨sub hv,hx⟩,edge⟩
    exact off y hz (cover hy)
  choose x hx mem using hit
  let f (i : Fin 3) : ↥((C \ P).erase none) :=
    ⟨some (x i),mem_erase.mpr ⟨by simp,mem i⟩⟩
  have inj : Function.Injective f := by
    intro i j eq
    have same : x i = x j := Option.some.inj (congrArg Subtype.val eq)
    exact by_contra fun ne ↦ Set.disjoint_left.mp (dis ne) (hx i) (same.symm ▸ hx j)
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe,card_erase_of_mem spare] at le
  omega

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # A cross with three ends on the exposed path gives a fork -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open WallGraph

variable {E V I : Type} {a b : E → V} {H : Set E} {A Z S : Set V}
    {p : I → V} {x y : V}

private theorem unshed (edge : Adj a b (shed a b H p) x y) : Adj a b H x y := by
  obtain ⟨e,h,join⟩ := edge
  exact ⟨e,h.1,join⟩

private theorem internal (arc : Arc a b (shed a b H p) A Z x y S)
    (hx : x ∈ Set.range p) (hy : y ∈ Set.range p) :
    S.Nonempty ∧ hits a b H S x ∧ hits a b H S y := by
  rcases arc.2.2 with ⟨_,e,he,join⟩ | ⟨⟨u,hu,left⟩,v,hv,right⟩
  · apply False.elim
    rcases join with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact he.2.elim (fun h ↦ h hx) (fun h ↦ h hy)
    exact he.2.elim (fun h ↦ h hy) (fun h ↦ h hx)
  exact ⟨⟨u,hu⟩,⟨u,hu,unshed left⟩,v,hv,unshed right⟩

private theorem withEnd (arc : Arc a b (shed a b H p) A Z x y S) :
    Tied a b H (insert y S) ∧ hits a b H (insert y S) x := by
  rcases arc.2.2 with ⟨rfl,edge⟩ | ⟨⟨u,hu,left⟩,v,hv,right⟩
  · refine ⟨?_,y,Set.mem_insert _ _,(unshed edge).flip⟩
    rw [show insert y (∅ : Set V) = {y} by ext; simp]
    rintro _ _ _ rfl _ rfl
    rfl
  exact ⟨(arc.2.1.more (fun _ h ↦ h.1)).adjoin hv (unshed right),u,Or.inr hu,unshed left⟩

theorem inner :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Torso in
    ∀ {E V : Type} {m n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (m+2) → V) (w : Fin n → V),
      Injective (Fin.append p w) → Set.range w ⊆ A →
      Feeds a b H (A \ Set.range p) (Set.range w) →
      ∀ i j k l : Fin ((m+2)+n), i < j → j < k → k < l → k.val < m+2 →
        let f := Fin.append p w
        RimCross a b (shed a b H p) A f (f i) (f j) (f k) (f l) →
        ∃ u v z S T, u < v ∧ v < z ∧ Fork a b H (A \ Set.range p) (Set.range w)
          (p u) (p v) (p z) S T := by
  intro E V m n a b H A p w inj inside feeds i j k l ij jk kl small f cross
  let u : Fin (m+2) := ⟨i.val,by omega⟩
  let v : Fin (m+2) := ⟨j.val,by omega⟩
  let z : Fin (m+2) := ⟨k.val,small⟩
  have uv : u < v := ij
  have vz : v < z := jk
  have left (r : Fin (m+2)) : f (r.castAdd n) = p r := Fin.append_left ..
  have pr : Set.range p ⊆ Set.range f := by
    rintro _ ⟨r,rfl⟩
    exact ⟨_,left r⟩
  change RimCross a b (shed a b H p) A f (f (u.castAdd n)) (f (v.castAdd n))
    (f (z.castAdd n)) (f l) at cross
  rw [left,left,left] at cross
  obtain ⟨S,T,dis,first,second⟩ := cross
  have ds : S ⊆ A \ Set.range p := fun _ h ↦ ⟨(first.1 h).1,fun e ↦ (first.1 h).2 (pr e)⟩
  have dt : T ⊆ A \ Set.range p := fun _ h ↦ ⟨(second.1 h).1,fun e ↦ (second.1 h).2 (pr e)⟩
  have ts : Tied a b H S := first.2.1.more (fun _ h ↦ h.1)
  obtain ⟨liveS,hu,hz⟩ := internal first (Set.mem_range_self u) (Set.mem_range_self z)
  cases l using Fin.addCases with
  | left r =>
    rw [left] at second
    have tt : Tied a b H T := second.2.1.more (fun _ h ↦ h.1)
    obtain ⟨liveT,hv,hr⟩ := internal second (Set.mem_range_self v) (Set.mem_range_self r)
    rcases oneExit a b H _ _ S T feeds ds dt liveS liveT ts tt dis with
      ⟨R,sub,small,conn,exit⟩ | ⟨R,sub,small,conn,exit⟩
    · obtain ⟨c,hc,adj⟩ := hz
      exact ⟨v,z,r,T,R,vz,kl,dt,fun _ h ↦ (small h).1,
        Set.disjoint_right.mpr (fun _ h ↦ (small h).2),tt,conn,hv,hr,⟨c,sub hc,adj⟩,exit⟩
    obtain ⟨c,hc,adj⟩ := hv
    exact ⟨u,v,z,S,R,uv,vz,ds,fun _ h ↦ (small h).1,
      Set.disjoint_right.mpr (fun _ h ↦ (small h).2),ts,conn,hu,hz,⟨c,sub hc,adj⟩,exit⟩
  | right r =>
    have last : f (r.natAdd (m+2)) = w r := Fin.append_right ..
    rw [last] at second
    have out : w r ∉ Set.range p := by
      rintro ⟨d,eq⟩
      have impossible : d.val = m+2+r.val :=
        congrArg Fin.val (inj ((left d).trans (eq.trans last.symm)))
      omega
    have off : w r ∉ S := fun h ↦ (first.1 h).2 ⟨_,last⟩
    obtain ⟨conn,hv⟩ := withEnd second
    refine ⟨u,v,z,S,insert (w r) T,uv,vz,ds,
      Set.insert_subset ⟨inside (Set.mem_range_self _),out⟩ dt,?_,ts,conn,hu,hz,hv,
      w r,Set.mem_insert _ _,Set.mem_range_self r⟩
    exact Set.disjoint_left.mpr fun _ h e ↦ e.elim (fun eq ↦ off (eq ▸ h))
      (Set.disjoint_left.mp dis h)

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # Moving at most two newly exposed ends back to the old rim -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

theorem prefixChoice (p : Fin (m+2) → V) (w : Fin n → V)
    (walk : Walk a b H p) (i j : Fin ((m+2)+n)) (ij : i < j)
    (k : Fin n) (jk : j < k.natAdd (m+2)) :
    let r := ring (p 0) (p (Fin.last (m+1))) w
    let f := Fin.append p w
    let L := f '' Set.Iio (k.natAdd (m+2))
    ∃ u v P Q, u < v ∧ v < k.succ.succ ∧ P ⊆ L ∧ Q ⊆ L ∧
      Tied a b H P ∧ Tied a b H Q ∧ r u ∈ P ∧ r v ∈ Q ∧ f i ∈ P ∧ f j ∈ Q ∧
      (Injective f → Disjoint P Q) := by
  intro r f L
  have hit (t) (lt : t < k.natAdd (m+2)) : f t ∈ L := ⟨t,lt,rfl⟩
  have inside (d e : Fin (m+2)) : p '' Set.Icc d e ⊆ L := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x.castAdd n,show x.castAdd n < k.natAdd (m+2) by
      change x.val < m + 2 + k.val
      omega,Fin.append_left _ _ _⟩
  have point (x : V) : Tied a b H {x} := by
    intro _ _ y hy z hz
    rw [Set.mem_singleton_iff.mp hy,Set.mem_singleton_iff.mp hz]
  have fst (i : Fin (m+2)) := traceWalk a b H _ p walk 0 i (Fin.zero_le _)
  have split (i j : Fin (m+2)) (lt : i < j) :
      Disjoint (p '' Set.Icc 0 i) (p '' Set.Icc j (Fin.last (m+1))) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact (not_le_of_gt lt) (hy.1.trans ((walk.1 eq).le.trans hx.2))
  have left (i : Fin (m+2)) : f (i.castAdd n) = p i := Fin.append_left _ _ _
  have right (i : Fin n) : f (i.natAdd (m+2)) = w i := Fin.append_right _ _ _
  have tail (j : Fin n) : r j.succ.succ = w j := by simp [r,ring]
  have first : r 0 = p 0 := by simp [r,ring]
  have head : r (0 : Fin (n+1)).succ = p (Fin.last (m+1)) := by simp [r,ring]
  have shift (u v : Fin n) (uv : u.natAdd (m+2) < v.natAdd (m+2)) :
      u.succ.succ < v.succ.succ := by
    change m+2+u.val < m+2+v.val at uv
    change u.val+1+1 < v.val+1+1
    omega
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      refine ⟨0,(0 : Fin (n+1)).succ,_,_,Fin.succ_pos _,
        Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _),inside 0 i,inside j (Fin.last (m+1)),
        fst i,traceWalk _ _ _ _ p walk j _ (Fin.le_last _),
        ⟨0,Set.left_mem_Icc.mpr (Fin.zero_le _),first.symm⟩,
        ⟨_,Set.right_mem_Icc.mpr (Fin.le_last _),head.symm⟩,
        ⟨_,Set.right_mem_Icc.mpr (Fin.zero_le _),(left i).symm⟩,
        ⟨_,Set.left_mem_Icc.mpr (Fin.le_last _),(left j).symm⟩,fun _ ↦ split i j ij⟩
    | right j =>
      refine ⟨0,j.succ.succ,_,_,Fin.succ_pos _,shift j k jk,inside 0 i,
        Set.singleton_subset_iff.mpr (hit _ jk),fst i,point _,
        ⟨0,Set.left_mem_Icc.mpr (Fin.zero_le _),first.symm⟩,
        (tail j).trans (right j).symm,
        ⟨_,Set.right_mem_Icc.mpr (Fin.zero_le _),(left i).symm⟩,rfl,?_⟩
      intro inj
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,_,rfl⟩ (eq : p x = _)
      have hh := congrArg Fin.val (inj ((left x).trans eq))
      change x.val = m + 2 + j.val at hh
      omega
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      change m + 2 + i.val < j.val at ij
      omega
    | right j =>
      refine ⟨i.succ.succ,j.succ.succ,_,_,shift i j ij,
        shift j k jk,
        Set.singleton_subset_iff.mpr (hit _ (ij.trans jk)),Set.singleton_subset_iff.mpr (hit _ jk),
        point _,point _,(tail i).trans (right i).symm,(tail j).trans (right j).symm,
        rfl,rfl,fun inj ↦ Set.disjoint_singleton.mpr (inj.ne ij.ne)⟩

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Two ends still on the old rim -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Torso

variable {E V F I J K M : Type} {d m n l k h i j : ℕ}
  {a b : E → V} {H L : Set E} {A U B C D S T X Y Z W : Set V} {x y s t : V}

theorem outer :
    ∀ {E V : Type} {m n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (m+2) → V) (w : Fin n → V),
      Walk a b H p → Set.range p ⊆ A → Set.range w ⊆ A →
      Injective (Fin.append p w) → Uncrossed a b H A (ring (p 0) (p (Fin.last (m+1))) w) →
      ∀ i j k l : Fin ((m+2)+n), i < j → j < k → k < l → m+2 ≤ k.val →
        let f := Fin.append p w
        ¬ RimCross a b (shed a b H p) A f (f i) (f j) (f k) (f l) := by
  intro E V m n a b H A p w walk ps ws inj flat i j k l ij jk kl low
  let f := Fin.append p w
  let r := ring (p 0) (p (Fin.last (m+1))) w
  have back (x : Fin ((m+2)+n)) (lo : m+2 ≤ x.val) :
      ∃ u : Fin n, u.natAdd (m+2) = x := by
    refine ⟨⟨x.val-(m+2),by omega⟩,Fin.ext ?_⟩
    change m+2+(x.val-(m+2)) = x.val
    omega
  obtain ⟨u,rfl⟩ := back k low
  obtain ⟨v,rfl⟩ := back l (by omega)
  have uv : u.succ.succ < v.succ.succ := by
    change m+2+u.val < m+2+v.val at kl
    change u.val+1+1 < v.val+1+1
    omega
  let k := u.natAdd (m+2)
  let l := v.natAdd (m+2)
  have full : Set.range f ⊆ A := by
    rintro _ ⟨d,rfl⟩
    induction d using Fin.addCases with
    | left d =>
      rw [show f (d.castAdd n) = p d from Fin.append_left _ _ _]
      exact ps ⟨d,rfl⟩
    | right d =>
      rw [show f (d.natAdd (m+2)) = w d from Fin.append_right _ _ _]
      exact ws ⟨d,rfl⟩
  obtain ⟨o,t,P,Q,ot,tu,pl,ql,tp,tq,po,qt,pi,qj,pq⟩ :=
    prefixChoice p w walk i j ij u jk
  change ¬ RimCross a b (shed a b H p) A f (f i) (f j) (f k) (f l)
  rintro ⟨S,T,apart,left,right⟩
  have hit (i) : f i ∈ Set.range f := Set.mem_range_self i
  have cut : shed a b H p ⊆ H := fun _ h ↦ h.1
  have ts := (extend _ _ _ _ _ _ _ _ left).2.more cut
  have tt := (extend _ _ _ _ _ _ _ _ right).2.more cut
  have hst := pathApart left right (hit i) (hit k) (hit j) (hit l)
    (inj.ne ij.ne) (inj.ne (ij.trans (jk.trans kl)).ne) (inj.ne jk.ne') (inj.ne kl.ne) apart
  have lp : f '' Set.Iio k ⊆ Set.range f := Set.image_subset_range _ _
  have sl := (pl.trans lp).trans full
  have sq := (ql.trans lp).trans full
  have ends (t : Fin n) : f (t.natAdd (m+2)) = r t.succ.succ := by
    simp [f,r,ring]
  have sep {U : Set V} (early : U ⊆ f '' Set.Iio k) {e : Fin ((m+2)+n)}
      (far : k ≤ e) : f e ∉ U := by
    intro h
    obtain ⟨d,hd,eq⟩ := early h
    exact (not_lt_of_ge far) ((inj eq) ▸ hd)
  have dis := pq inj
  have other : Disjoint P (pathSet (f j) (f l) T) := by
    apply Set.disjoint_left.mpr
    rintro _ hp (rfl | rfl | ht)
    · exact Set.disjoint_left.mp dis hp qj
    · exact sep pl kl.le hp
    exact (right.1 ht).2 (lp (pl hp))
  have one : Disjoint Q (pathSet (f i) (f k) S) := by
    apply Set.disjoint_left.mpr
    rintro _ hq (rfl | rfl | hs)
    · exact Set.disjoint_left.mp dis pi hq
    · exact sep ql le_rfl hq
    exact (left.1 hs).2 (lp (ql hq))
  exact flat _ (Set.union_subset sl (pathInside left (full (hit i)) (full (hit k))))
    _ (Set.union_subset sq (pathInside right (full (hit j)) (full (hit l))))
    (tp.merge ts ⟨_,pi,Or.inl rfl⟩) (tq.merge tt ⟨_,qj,Or.inl rfl⟩)
    (by rw [Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_union_right]
        exact ⟨⟨dis,other⟩,one.symm,hst⟩)
    o t u.succ.succ v.succ.succ ot tu uv (Or.inl po) (Or.inl qt)
    (Or.inr (Or.inr (Or.inl (ends u).symm))) (Or.inr (Or.inr (Or.inl (ends v).symm)))

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Four exits obstruct the uncrossed rim -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem augment :
    open Relations WallGraph Torso in
    open DirectedPaths in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z X : Set V)
      (q : Fin 3 → V), Four a b H A Z → X ⊆ A → 4 ≤ X.ncard →
      Exits a b H A Z X q → ∃ x ∈ X \ Set.range q, Exits a b H A Z X (Fin.cons x q) := augmentOf noCut

theorem obstruction :
    open Relations WallGraph Torso in
    ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E) (A X : Set V)
      (p : Fin n → V) (q : Fin 3 → V),
      Four a b H A (Set.range p) → Uncrossed a b H A p →
      X ⊆ A → 4 ≤ X.ncard → Exits a b H A (Set.range p) X q → ¬ Choices a b H X q := obstructionOf augment

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Excluding forks and peeling the exposed path -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Torso

theorem noFork :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph in
    ∀ {E V : Type} [Fintype V] {m n : ℕ} (a b : E → V) (H : Set E)
      (A : Set V) (p : Fin (m+1) → V) (w : Fin n → V),
      Walk a b H p → Set.range p ⊆ A →
      let r := ring (p 0) (p (Fin.last m)) w
      Four a b H A (Set.range r) → Uncrossed a b H A r →
      Feeds a b H (A \ Set.range p) (Set.range w) →
      ∀ i j k, i < j → j < k → ∀ S T, ¬ Fork a b H (A \ Set.range p) (Set.range w)
        (p i) (p j) (p k) S T := by
  intro E V _ m n a b H A p w walk sub r four unc feeds i j k ij jk S T fork
  obtain ⟨P,M,Q,rails⟩ := sections a b H A p walk sub i j k ij jk
  obtain ⟨q,R,theta,inside,exits⟩ := bridgeOf both splitExit firstHit
    a b H A (A \ Set.range p) _ _ _ _ _ w P M Q S T
    Set.sdiff_subset rails fork feeds unc
  obtain ⟨size,choices⟩ := three a b H q R theta
  exact obstruction a b H A (body q R) r q four unc inside size exits choices

theorem peelOf (outer : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph in
    ∀ {E V : Type} {m n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (m+2) → V) (w : Fin n → V),
      Walk a b H p → Set.range p ⊆ A → Set.range w ⊆ A →
      Injective (Fin.append p w) → Uncrossed a b H A (ring (p 0) (p (Fin.last (m+1))) w) →
      ∀ i j k l : Fin ((m+2)+n), i < j → j < k → k < l → m+2 ≤ k.val →
        let f := Fin.append p w
        ¬ RimCross a b (shed a b H p) A f (f i) (f j) (f k) (f l))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph in
    ∀ {E V : Type} [Fintype V] {m n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (m+2) → V) (w : Fin n → V),
      Walk a b H p → Set.range p ⊆ A → Set.range w ⊆ A →
      Injective (Fin.append p w) →
      let r := ring (p 0) (p (Fin.last (m+1))) w
      Four a b H A (Set.range r) → Uncrossed a b H A r →
      Feeds a b H (A \ Set.range p) (Set.range w) →
      Four a b (shed a b H p) A (Set.range (Fin.append p w)) ∧
        Uncrossed a b (shed a b H p) A (Fin.append p w) := by
  intro E V _ m n a b H A p w walk ps ws inj r four unc feeds
  let f := Fin.append p w
  have path : Set.range p ⊆ Set.range f := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castAdd n,Fin.append_left ..⟩
  have old : Set.range r ⊆ Set.range f := by
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero =>
      simp only [r,ring,Fin.cons_zero]
      exact path (Set.mem_range_self _)
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        simp only [r,ring,Fin.cons_succ,Fin.cons_zero]
        exact path (Set.mem_range_self _)
      | succ i =>
        simp only [r,ring,Fin.cons_succ]
        exact ⟨i.natAdd (m+2),Fin.append_right ..⟩
  constructor
  · intro U sub live
    have small : U ⊆ A \ Set.range r :=
      fun x hx ↦ ⟨(sub hx).1,fun h ↦ (sub hx).2 (old h)⟩
    refine (four U small live).trans (Set.ncard_le_ncard ?_)
    rintro x ⟨hx,y,hy,e,he,edge⟩
    have off : y ∉ Set.range p := fun h ↦ (sub hy).2 (path h)
    refine ⟨hx,y,hy,e,⟨he,?_⟩,edge⟩
    rcases edge with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact Or.inl off
    exact Or.inr off
  by_contra cross
  obtain ⟨i,j,k,l,S,T,ij,jk,kl,dis,left,right⟩ :=
    normalize a b (shed a b H p) A f inj cross
  have arcs : RimCross a b (shed a b H p) A f (f i) (f j) (f k) (f l) :=
    ⟨S,T,dis,left,right⟩
  rcases lt_or_ge k.val (m+2) with early | late
  · obtain ⟨u,v,z,B,C,uv,vz,fork⟩ :=
      inner a b H A p w inj ws feeds i j k l ij jk kl early arcs
    exact noFork a b H A p w walk ps four unc feeds u v z uv vz B C fork
  exact outer a b H A p w walk ps ws inj unc i j k l ij jk kl late arcs

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # The remaining graph with its longer rim -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem peel :
    open Relations WallGraph Torso in
    ∀ {E V : Type} [Fintype V] {m n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (m+2) → V) (w : Fin n → V),
      Walk a b H p → Set.range p ⊆ A → Set.range w ⊆ A →
      Injective (Fin.append p w) →
      let r := ring (p 0) (p (Fin.last (m+1))) w
      Four a b H A (Set.range r) → Uncrossed a b H A r →
      Feeds a b H (A \ Set.range p) (Set.range w) →
      Four a b (shed a b H p) A (Set.range (Fin.append p w)) ∧
        Uncrossed a b (shed a b H p) A (Fin.append p w) := peelOf outer

end GroupOptimization.DeltaModularIP.Shared.Rural

end

/-! # Dropping redundant edges and isolated rim vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open WallGraph Torso

theorem remove :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin n → V), Fit a b H A p → ¬ simple a b H →
      ∃ e ∈ H, (a e = b e ∨ Adj a b (H \ {e}) (a e) (b e)) ∧
        Fit a b (H \ {e}) A p := by
  intro E V n a b H A p fit bad
  obtain ⟨e,he,extra⟩ : ∃ e ∈ H, a e = b e ∨ Adj a b (H \ {e}) (a e) (b e) := by
    by_contra no
    apply bad
    refine ⟨fun e he eq ↦ no ⟨e,he,Or.inl eq⟩,?_⟩
    intro e he d hd join
    by_contra ne
    exact no ⟨e,he,Or.inr ⟨d,⟨hd,Ne.symm ne⟩,join⟩⟩
  have same (u v : V) (ne : u ≠ v) : Adj a b H u v → Adj a b (H \ {e}) u v := by
    rintro ⟨d,hd,join⟩
    by_cases eq : d = e
    · subst d
      rcases join with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact extra.resolve_left ne
      exact (extra.resolve_left (Ne.symm ne)).flip
    exact ⟨d,⟨hd,eq⟩,join⟩
  refine ⟨e,he,extra,?_,fit.inj,fit.rim,?_,?_⟩
  · rintro _ (⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩)
    · exact fit.inside (Or.inl ⟨d,hd.1,rfl⟩)
    exact fit.inside (Or.inr ⟨d,hd.1,rfl⟩)
  · intro U sub live
    have eq : fringe a b (H \ {e}) (A \ U) U = fringe a b H (A \ U) U := by
      ext x
      constructor
      · rintro ⟨hx,y,hy,d,hd,join⟩
        exact ⟨hx,y,hy,d,hd.1,join⟩
      rintro ⟨hx,y,hy,edge⟩
      exact ⟨hx,y,hy,same y x (fun eq ↦ hx.2 (eq ▸ hy)) edge⟩
    rw [eq]
    exact fit.four U sub live
  intro S hs T ht ts tt
  exact fit.flat S hs T ht (ts.more Set.sdiff_subset) (tt.more Set.sdiff_subset)

theorem drop :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin n → V) (s : V), Fit a b H A (Fin.cons s p) → s ∉ vertices a b H →
        s ∉ Set.range p ∧ Fit a b H (A \ {s}) p := by
  intro E V n a b H A p s fit iso
  have fresh : s ∉ Set.range p := by
    rintro ⟨i,eq⟩
    exact Fin.succ_ne_zero i (fit.inj (by simpa using eq))
  have old : Set.range p ⊆ Set.range (Fin.cons s p) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,Fin.cons_succ ..⟩
  refine ⟨fresh,?_,?_,?_,?_,?_⟩
  · exact fun x hx ↦ ⟨fit.inside hx,fun eq ↦ iso ((Set.mem_singleton_iff.mp eq) ▸ hx)⟩
  · intro i j eq
    exact Fin.succ_injective _ (fit.inj (by simpa using eq))
  · exact fun x hx ↦ ⟨fit.rim (old hx),fun eq ↦ fresh ((Set.mem_singleton_iff.mp eq) ▸ hx)⟩
  · intro U sub live
    have inc : U ⊆ A \ Set.range (Fin.cons s p) := by
      intro x hx
      refine ⟨(sub hx).1.1,?_⟩
      rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact (sub hx).1.2 (Set.mem_singleton s)
      | succ i => exact (sub hx).2 ⟨i,by simp⟩
    have eq : fringe a b H ((A \ {s}) \ U) U = fringe a b H (A \ U) U := by
      ext x
      constructor
      · exact fun h ↦ ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩
      rintro ⟨hx,y,hy,e,he,join⟩
      refine ⟨⟨⟨hx.1,?_⟩,hx.2⟩,y,hy,e,he,join⟩
      rintro rfl
      apply iso
      rcases join with ⟨_,h⟩ | ⟨h,_⟩
      · exact Or.inr ⟨e,he,h⟩
      exact Or.inl ⟨e,he,h⟩
    rw [eq]
    exact fit.four _ inc live
  intro S hs T ht ts tt dis i j k l ij jk kl
  simpa only [Fin.cons_succ] using fit.flat S (hs.trans Set.sdiff_subset) T
    (ht.trans Set.sdiff_subset) ts tt dis i.succ j.succ k.succ l.succ
    (Fin.succ_lt_succ_iff.mpr ij) (Fin.succ_lt_succ_iff.mpr jk) (Fin.succ_lt_succ_iff.mpr kl)

theorem twoEnds :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin n → V), Fit a b H A p → simple a b H → H.Nonempty → 2 ≤ n := by
  rintro E V _ n a b H A p fit simple ⟨e,he⟩
  have size := Set.ncard_range_of_injective fit.inj
  rw [Nat.card_fin] at size
  rw [← size]
  by_cases sub : A ⊆ Set.range p
  · have pair : ({a e,b e} : Set V) ⊆ Set.range p :=
      Set.insert_subset (sub (fit.inside (Or.inl ⟨e,he,rfl⟩)))
        (Set.singleton_subset_iff.mpr (sub (fit.inside (Or.inr ⟨e,he,rfl⟩))))
    exact (Set.ncard_pair (simple.1 e he)).symm.trans_le (Set.ncard_le_ncard pair)
  have live := Set.sdiff_nonempty.mpr sub
  have bound := fit.four _ Set.Subset.rfl live
  have rim : fringe a b H (A \ (A \ Set.range p)) (A \ Set.range p) ⊆ Set.range p := by
    intro x hx
    by_contra out
    exact hx.1.2 ⟨hx.1.1,out⟩
  exact (by decide : 2 ≤ (4 : ℕ)).trans (bound.trans (Set.ncard_le_ncard rim))

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # Rotating a consecutive arc to the front and exposing its face -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Function WallGraph Torso

private theorem rotateArc {V : Type} {n : ℕ} (p : Fin (n+2) → V) (i : Fin (n+1)) :
    ∃ w : Fin n → V, rot p i.castSucc = ring (p i.castSucc) (p i.succ) w := by
  refine ⟨fun j ↦ rot p i.castSucc j.succ.succ,?_⟩
  funext j
  cases j using Fin.cases with
  | zero => simp [rot,ring]
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      rw [ring,Fin.cons_succ,Fin.cons_zero,rot]
      apply congrArg p
      apply Fin.ext
      rw [Fin.val_add]
      change (1 + i.val) % (n+2) = i.val+1
      rw [Nat.mod_eq_of_lt (by omega),add_comm]
    | succ j => simp only [ring,Fin.cons_succ]

private theorem appendRim {V : Type} {m n : ℕ} {A : Set V} (p : Fin m → V)
    (w : Fin n → V) (ps : Set.range p ⊆ A \ Set.range w) (ws : Set.range w ⊆ A)
    (ip : Injective p) (iw : Injective w) :
    Injective (Fin.append p w) ∧ Set.range (Fin.append p w) ⊆ A := by
  have apart (i j) : p i ≠ w j := fun eq ↦ (ps (Set.mem_range_self i)).2 ⟨j,eq.symm⟩
  constructor
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right] <;> intro eq
    · rw [ip eq]
    · exact (apart _ _ eq).elim
    · exact (apart _ _ eq.symm).elim
    rw [iw eq]
  rintro _ ⟨i,rfl⟩
  cases i using Fin.addCases
  · rw [Fin.append_left]
    exact (ps (Set.mem_range_self _)).1
  rw [Fin.append_right]
  exact ws (Set.mem_range_self _)

theorem chooseFaceOf (rotate : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (n+1) → V) (i : Fin (n+1)),
      Injective p → Uncrossed a b H A p →
      Injective (rot p i) ∧ Set.range (rot p i) = Set.range p ∧ Uncrossed a b H A (rot p i))) (labels : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} {m : ℕ} (a b : E → V) (H : Set E) (p : Fin (m+2) → V),
      simple a b H → Induced a b H p → ∃ e, Strip a b H p e)) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (n+2) → V), Fit a b H A p → simple a b H → Set.range p ⊆ vertices a b H →
      ∃ (i : Fin (n+2)) (w : Fin n → V) (m : ℕ) (q : Fin (m+2) → V) (e : Fin (m+1) → E),
        rot p i = ring (q 0) (q (Fin.last (m+1))) w ∧ Strip a b H q e ∧
          Fit a b (shed a b H q) A (Fin.append q w) := by
  intro E V _ n a b H A p fit simpleH active
  have live : ∀ x ∈ Set.range p, ∃ v ∈ A, v ≠ x ∧ Adj a b H x v := by
    intro x hx
    rcases active hx with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
    · exact ⟨b e,fit.inside (.inr ⟨e,he,rfl⟩),(simpleH.1 e he).symm,e,he,.inl ⟨rfl,rfl⟩⟩
    exact ⟨a e,fit.inside (.inl ⟨e,he,rfl⟩),simpleH.1 e he,e,he,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨i,T,arc⟩ := consecutive a b H A p fit.inj fit.rim fit.four fit.flat live
  obtain ⟨w,eq⟩ := rotateArc p i
  obtain ⟨inj,same,flat⟩ := rotate a b H A p i.castSucc fit.inj fit.flat
  rw [eq] at inj same flat
  let x := p i.castSucc
  let y := p i.succ
  have range : insert x (insert y (Set.range w)) = Set.range p := by
    simpa only [ring,Fin.range_cons] using same
  have sub : Set.range w ⊆ Set.range p := fun v hv ↦ range ▸ (show
    v ∈ insert x (insert y (Set.range w)) from .inr (.inr hv))
  have ws := sub.trans fit.rim
  have iw : Injective w := by
    intro j k h
    have e := inj (show ring x y w j.succ.succ = ring x y w k.succ.succ by
      simpa only [ring,Fin.cons_succ] using h)
    exact Fin.succ_injective _ (Fin.succ_injective _ e)
  have xs : x ∉ Set.range w := by
    rintro ⟨j,h⟩
    have e := inj (show ring x y w j.succ.succ = ring x y w 0 by
      simpa only [ring,Fin.cons_succ,Fin.cons_zero] using h)
    exact Fin.succ_ne_zero _ e
  have ys : y ∉ Set.range w := by
    rintro ⟨j,h⟩
    have e := inj (show ring x y w j.succ.succ = ring x y w (0 : Fin (n+1)).succ by
      simpa only [ring,Fin.cons_succ,Fin.cons_zero] using h)
    exact Fin.succ_ne_zero _ (Fin.succ_injective _ e)
  have linked : Joins a b H (A \ Set.range w) x y := by
    refine ⟨_,?_,(extend _ _ _ _ _ _ _ _ arc).2,.inl rfl,.inr (.inl rfl)⟩
    refine Set.insert_subset ⟨fit.rim (Set.mem_range_self _),xs⟩
      (Set.insert_subset ⟨fit.rim (Set.mem_range_self _),ys⟩ ?_)
    exact fun _ h ↦ ⟨(arc.1 h).1,fun hw ↦ (arc.1 h).2 (sub hw)⟩
  have four : Four a b H A (insert x (insert y (Set.range w))) := range.symm ▸ fit.four
  obtain ⟨m,q,path,lo,hi,inside,feeds⟩ := expose a b H A (Set.range w) x y four ws
    (fit.inj.ne Fin.castSucc_lt_succ.ne) linked
  obtain ⟨e,strip⟩ := labels a b H q simpleH path
  obtain ⟨qi,qs⟩ := appendRim q w inside ws path.1.1 iw
  have old : ring (q 0) (q (Fin.last (m+1))) w = rot p i.castSucc := by rw [lo,hi,eq]
  have step := peel a b H A q w path.1 (inside.trans Set.sdiff_subset) ws qi
    (by rw [old,eq,same]; exact fit.four) (by rw [old,eq]; exact flat) feeds
  refine ⟨i.castSucc,w,m,q,e,old.symm,strip,⟨?_,qi,qs,step.1,step.2⟩⟩
  rintro _ (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
  · exact fit.inside (.inl ⟨j,hj.1,rfl⟩)
  exact fit.inside (.inr ⟨j,hj.1,rfl⟩)

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # Rotation preserves the absence of alternating disjoint connections -/

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Torso

private theorem wrap {n : ℕ} (x i : Fin (n+1)) :
    ((x+i).val = x.val+i.val ∧ x.val+i.val < n+1) ∨ (x+i).val + (n+1) = x.val+i.val := by
  rw [Fin.val_add]
  rcases lt_or_ge (x.val+i.val) (n+1) with small | big
  · exact Or.inl ⟨Nat.mod_eq_of_lt small,small⟩
  right
  rw [Nat.mod_eq_sub_mod big,Nat.mod_eq_of_lt (by omega)]
  omega

theorem rotate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph in
    ∀ {E V : Type} {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (n+1) → V) (i : Fin (n+1)),
      Injective p → Uncrossed a b H A p →
      Injective (rot p i) ∧ Set.range (rot p i) = Set.range p ∧ Uncrossed a b H A (rot p i) := by
  intro E V n a b H A p i inj unc
  refine ⟨fun _ _ eq ↦ add_right_cancel (inj eq),?_,?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨j,rfl⟩
      exact ⟨j+i,rfl⟩
    rintro _ ⟨j,rfl⟩
    exact ⟨j-i,congrArg p (sub_add_cancel j i)⟩
  intro S sub T sub' left right dis u v x y uv vx xy hu hv hx hy
  have low (j : Fin (n+1)) (h : j.val+i.val < n+1) : (j+i).val = j.val+i.val := by
    rw [Fin.val_add,Nat.mod_eq_of_lt h]
  rcases wrap y i with ⟨wy,top⟩ | wy
  · have wu := low u (by omega)
    have wv := low v (by omega)
    have wx := low x (by omega)
    exact unc S sub T sub' left right dis (u+i) (v+i) (x+i) (y+i)
      (by omega) (by omega) (by omega) hu hv hx hy
  rcases wrap x i with ⟨wx,third⟩ | wx
  · have wu := low u (by omega)
    have wv := low v (by omega)
    exact unc T sub' S sub right left dis.symm (y+i) (u+i) (v+i) (x+i)
      (by omega) (by omega) (by omega) hy hu hv hx
  rcases wrap v i with ⟨wv,second⟩ | wv
  · have wu := low u (by omega)
    exact unc S sub T sub' left right dis (x+i) (y+i) (u+i) (v+i)
      (by omega) (by omega) (by omega) hx hy hu hv
  rcases wrap u i with ⟨wu,_⟩ | wu
  · exact unc T sub' S sub right left dis.symm (v+i) (x+i) (y+i) (u+i)
      (by omega) (by omega) (by omega) hv hx hy hu
  exact unc S sub T sub' left right dis (u+i) (v+i) (x+i) (y+i)
    (by omega) (by omega) (by omega) hu hv hx hy

end GroupOptimization.DeltaModularIP.Shared.Rural

/-! # A finite induction principle for a rim with no crossing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rural

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem chooseFace :
    open Relations WallGraph Torso in
    ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E) (A : Set V)
      (p : Fin (n+2) → V), Fit a b H A p → simple a b H → Set.range p ⊆ vertices a b H →
      ∃ (i : Fin (n+2)) (w : Fin n → V) (m : ℕ) (q : Fin (m+2) → V) (e : Fin (m+1) → E),
        rot p i = ring (q 0) (q (Fin.last (m+1))) w ∧ Strip a b H q e ∧
          Fit a b (shed a b H q) A (Fin.append q w) := chooseFaceOf rotate labels

theorem inductionRule :
    open Relations WallGraph Torso in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V)
      (P : ∀ {n : ℕ}, Set E → (Fin n → V) → Prop), Rules a b @P →
      ∀ {n : ℕ} (H : Set E) (A : Set V) (p : Fin n → V), Fit a b H A p → P H p := inductOf rotate remove drop chooseFace twoEnds smaller

end GroupOptimization.DeltaModularIP.Shared.Rural

end
