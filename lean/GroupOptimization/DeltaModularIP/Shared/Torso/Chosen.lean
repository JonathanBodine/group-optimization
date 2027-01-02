import GroupOptimization.DeltaModularIP.Shared.Flaps.Detect

/-! # The graph on the retained vertices of a division -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

def fringe (a b : E → V) (H : Set E) (Z T : Set V) :=
  {x ∈ Z | ∃ y ∈ T, Adj a b H y x}

structure Region (a b : E → V) (H : Set E) (A Z T : Set V) : Prop where
  live : T.Nonempty
  inside : T ⊆ A \ Z
  tied : Tied a b H T
  full : ∀ x ∈ T, ∀ y ∈ A \ Z, Adj a b H x y → y ∈ T

def Small (a b : E → V) (H : Set E) (A Z : Set V) :=
  ∀ T ⊆ A \ Z, Tied a b H T → (fringe a b H Z T).ncard ≤ 3

def roads (a b : E → V) (H : Set E) (A Z : Set V) : Set (V × V) :=
  {p | p.1 ∈ Z ∧ p.2 ∈ Z ∧ p.1 ≠ p.2 ∧
    (Adj a b H p.1 p.2 ∨ ∃ T, Region a b H A Z T ∧
      p.1 ∈ fringe a b H Z T ∧ p.2 ∈ fringe a b H Z T)}

def Four (a b : E → V) (H : Set E) (A K : Set V) :=
  ∀ U ⊆ A \ K, U.Nonempty → 4 ≤ (fringe a b H (A \ U) U).ncard

end GroupOptimization.DeltaModularIP.Shared.Torso

end

/-! # Components outside the torso and traces of connected sets -/

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open WallGraph

theorem maximal :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z : Set V),
      (∀ T ⊆ A \ Z, T.Nonempty → Tied a b H T →
        ∃ U, Region a b H A Z U ∧ T ⊆ U) ∧
      (∀ T U, Region a b H A Z T → Region a b H A Z U → (T ∩ U).Nonempty → T = U) := by
  intro E V a b H A Z
  constructor
  · intro T sub live tied
    have comp := makeComponent a b H (A \ Z) T sub tied
    exact ⟨_,⟨live.mono comp.contains,comp.within,comp.tied,comp.extend⟩,comp.contains⟩
  rintro T U t u ⟨x,hx,hy⟩
  exact Set.Subset.antisymm
    (t.tied.closed U hx hy (fun i _ hi j hj ↦ u.full i hi j (t.inside hj)))
    (u.tied.closed T hy hx (fun i _ hi j hj ↦ t.full i hi j (u.inside hj)))

theorem trace :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z S : Set V),
      S ⊆ A → Tied a b H S → Tied Prod.fst Prod.snd (roads a b H A Z) (S ∩ Z) := by
  intro E V a b H A Z S sub tied w onRoad z hz v hv
  let K : Set V := {x | (x ∈ Z ∧ w z = w x) ∨
    ∃ T, Region a b H A Z T ∧ x ∈ T ∧
      ∃ p ∈ S, p ∈ fringe a b H Z T ∧ w z = w p}
  have move (p q : V) (hp : p ∈ S ∩ Z) (hq : q ∈ S ∩ Z)
      (via : Adj a b H p q ∨ ∃ T, Region a b H A Z T ∧
        p ∈ fringe a b H Z T ∧ q ∈ fringe a b H Z T) : w p = w q := by
    by_cases eq : p = q
    · exact congrArg w eq
    exact onRoad p hp q hq ⟨(p,q),⟨hp.2,hq.2,eq,via⟩,Or.inl ⟨rfl,rfl⟩⟩
  have reach : S ⊆ K := by
    apply tied.closed K hz.1 (Or.inl ⟨hz.2,rfl⟩)
    rintro x hx (⟨xz,eq⟩ | ⟨T,t,xt,p,hp,pf,eq⟩) y hy edge
    · by_cases yz : y ∈ Z
      · exact Or.inl ⟨yz,eq.trans (move x y ⟨hx,xz⟩ ⟨hy,yz⟩ (Or.inl edge))⟩
      have single : Tied a b H {y} := by
        rintro _ _ _ rfl _ rfl
        rfl
      obtain ⟨U,u,base⟩ := (maximal a b H A Z).1 {y}
        (Set.singleton_subset_iff.mpr ⟨sub hy,yz⟩) (Set.singleton_nonempty y) single
      have yu := base (Set.mem_singleton y)
      exact Or.inr ⟨U,u,yu,x,hx,⟨xz,y,yu,edge.flip⟩,eq⟩
    by_cases yz : y ∈ Z
    · have yf : y ∈ fringe a b H Z T := ⟨yz,x,xt,edge⟩
      exact Or.inl ⟨yz,eq.trans (move p y ⟨hp,pf.1⟩ ⟨hy,yz⟩ (Or.inr ⟨T,t,pf,yf⟩))⟩
    exact Or.inr ⟨T,t,t.full x xt y ⟨sub hy,yz⟩ edge,p,hp,pf,eq⟩
  rcases reach hv.1 with h | ⟨T,t,vt,_⟩
  · exact h.2
  exact ((t.inside vt).2 hv.2).elim

end GroupOptimization.DeltaModularIP.Shared.Torso

/-! # Simultaneously lifting disjoint connected sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

def uses (a b : E → V) (H : Set E) (Z S T : Set V) :=
  ∃ x ∈ S ∩ fringe a b H Z T, ∃ y ∈ S ∩ fringe a b H Z T, x ≠ y

def expand (a b : E → V) (H : Set E) (A Z S : Set V) :=
  S ∪ {v | ∃ T, Region a b H A Z T ∧ uses a b H Z S T ∧ v ∈ T}

end GroupOptimization.DeltaModularIP.Shared.Torso

end

/-! # Expanding connected sets from the torso -/

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open WallGraph

theorem lift :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z S : Set V),
      Z ⊆ A → S ⊆ Z → Tied Prod.fst Prod.snd (roads a b H A Z) S →
      let R := expand a b H A Z S
      R ⊆ A ∧ R ∩ Z = S ∧ Tied a b H R := by
  intro E V a b H A Z S inside sub connected R
  refine ⟨?_,?_,?_⟩
  · rintro x (hx | ⟨T,t,_,xt⟩)
    · exact inside (sub hx)
    exact (t.inside xt).1
  · refine Set.Subset.antisymm ?_ (fun x hx ↦ ⟨Or.inl hx,sub hx⟩)
    rintro x ⟨hx | ⟨T,t,_,xt⟩,hz⟩
    · exact hx
    exact ((t.inside xt).2 hz).elim
  intro w step
  have touch (T) (t : Region a b H A Z T) (used : uses a b H Z S T)
      (x) (hx : x ∈ T) (p) (hp : p ∈ S ∩ fringe a b H Z T) : w x = w p := by
    obtain ⟨ps,_,y,yt,edge⟩ := hp
    have tr : T ⊆ R := fun _ hy ↦ Or.inr ⟨T,t,used,hy⟩
    exact (t.tied w (fun i hi j hj ↦ step i (tr hi) j (tr hj)) x hx y yt).trans
      (step y (tr yt) p (Or.inl ps) edge)
  have road (p) (hp : p ∈ S) (q) (hq : q ∈ S) (edge : (p,q) ∈ roads a b H A Z) :
      w p = w q := by
    rcases edge.2.2.2 with adj | ⟨T,t,pf,qf⟩
    · exact step p (Or.inl hp) q (Or.inl hq) adj
    have used : uses a b H Z S T := ⟨p,⟨hp,pf⟩,q,⟨hq,qf⟩,edge.2.2.1⟩
    obtain ⟨x,hx⟩ := t.live
    exact (touch T t used x hx p ⟨hp,pf⟩).symm.trans (touch T t used x hx q ⟨hq,qf⟩)
  have same (p) (hp : p ∈ S) (q) (hq : q ∈ S) : w p = w q := by
    refine connected w ?_ p hp q hq
    rintro x hx y hy ⟨⟨i,j⟩,h,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact road i hx j hy h
    exact (road i hy j hx h).symm
  have link (x) (hx : x ∈ R) : ∃ p ∈ S, w x = w p := by
    rcases hx with hs | ⟨T,t,used,xt⟩
    · exact ⟨x,hs,rfl⟩
    have eq := touch T t used x xt
    obtain ⟨p,hp,_⟩ := used
    exact ⟨p,hp.1,eq p hp⟩
  intro x hx y hy
  obtain ⟨p,hp,xp⟩ := link x hx
  obtain ⟨q,hq,yq⟩ := link y hy
  exact xp.trans ((same p hp q hq).trans yq.symm)

theorem apart :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z S U : Set V),
      Small a b H A Z → S ⊆ Z → U ⊆ Z → Disjoint S U →
      Disjoint (expand a b H A Z S) (expand a b H A Z U) := by
  intro E V _ a b H A Z S U small sz uz dis
  apply Set.disjoint_left.mpr
  rintro x (xs | ⟨T,t,st,xt⟩) (xu | ⟨B,big,ub,xb⟩)
  · exact Set.disjoint_left.mp dis xs xu
  · exact (big.inside xb).2 (sz xs)
  · exact (t.inside xt).2 (uz xu)
  obtain rfl := (maximal a b H A Z).2 T B t big ⟨x,xt,xb⟩
  let F := fringe a b H Z T
  have two (W : Set V) (use : uses a b H Z W T) : 2 ≤ (W ∩ F).ncard := by
    obtain ⟨i,hi,j,hj,ne⟩ := use
    have sub : ({i,j} : Set V) ⊆ W ∩ F := Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)
    exact (Set.ncard_pair ne).symm.trans_le (Set.ncard_le_ncard sub)
  have bound : ((S ∩ F) ∪ (U ∩ F)).ncard ≤ 3 :=
    (Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right Set.inter_subset_right)).trans
      (small T t.inside t.tied)
  rw [Set.ncard_union_eq (dis.mono Set.inter_subset_left Set.inter_subset_left)] at bound
  have left := two S st
  have right := two U ub
  omega

end GroupOptimization.DeltaModularIP.Shared.Torso

/-! # Whole components incident with a chosen set of retained vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

open Scenery

abbrev Selected (a b : E → V) (H : Set E) (A Z U : Set V) :=
  {T // Region a b H A Z T ∧ (fringe a b H Z T ∩ U).Nonempty}

def chosen (a b : E → V) (H : Set E) (A Z U : Set V) :=
  {e ∈ H | ∃ T : Selected a b H A Z U, a e ∈ T.val ∨ b e ∈ T.val}

def boundary (a b : E → V) (H : Set E) (A Z U : Set V)
    (T : Selected a b H A Z U) := fringe a b H Z T.val

def mark (G : Scene E V) (H : Set E) :=
  G.rim ∪ vertices G.a G.b (G.graph \ H)

def Clean (G : Scene E V) (H : Set E) (A Z U : Set V) :=
  Disjoint U (mark G H) ∧
    ∀ T : Selected G.a G.b H A Z U, Disjoint T.val (mark G H)

structure Localized (a b : E → V) (H : Set E) (A Z U : Set V)
    (t : chosen a b H A Z U → Selected a b H A Z U) : Prop where
  exact : ∀ (e : chosen a b H A Z U) (T : Selected a b H A Z U),
    t e = T ↔ a e ∈ T.val ∨ b e ∈ T.val
  ends : ∀ e, let T := t e
              a e ∈ boundary a b H A Z U T ∪ T.val ∧ b e ∈ boundary a b H A Z U T ∪ T.val

end GroupOptimization.DeltaModularIP.Shared.Torso

end

/-! # Assigning edges to the selected components and installing their flaps -/

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open WallGraph Scenery

variable {E V : Type} {a b : E → V} {H : Set E} {A Z U : Set V}

private theorem beside (T : Selected a b H A Z U) {x y : V} (hx : x ∈ T.val)
    (hy : y ∈ A) (edge : Adj a b H x y) : y ∈ boundary a b H A Z U T ∪ T.val := by
  by_cases hz : y ∈ Z
  · exact Or.inl ⟨hz,x,hx,edge⟩
  exact Or.inr (T.property.1.full x hx y ⟨hy,hz⟩ edge)

private theorem agree {T R : Selected a b H A Z U} {x : V}
    (hx : x ∈ boundary a b H A Z U T ∪ T.val) (hr : x ∈ R.val) : T = R := by
  rcases hx with h | h
  · exact ((R.property.1.inside hr).2 h.1).elim
  exact Subtype.ext ((maximal a b H A Z).2 _ _ T.property.1 R.property.1 ⟨x,h,hr⟩)

theorem allocate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z U : Set V), vertices a b H ⊆ A →
      ∃ t, Localized a b H A Z U t := by
  intro E V a b H A Z U sub
  choose t ht using fun e : chosen a b H A Z U ↦ e.property.2
  have ends (e : chosen a b H A Z U) :
      a e ∈ boundary a b H A Z U (t e) ∪ (t e).val ∧
      b e ∈ boundary a b H A Z U (t e) ∪ (t e).val := by
    have edge : Adj a b H (a e) (b e) := ⟨e,e.property.1,Or.inl ⟨rfl,rfl⟩⟩
    rcases ht e with h | h
    · exact ⟨Or.inr h,beside _ h (sub (.inr ⟨e,e.property.1,rfl⟩)) edge⟩
    exact ⟨beside _ h (sub (.inl ⟨e,e.property.1,rfl⟩)) edge.flip,Or.inr h⟩
  refine ⟨t,?_,ends⟩
  intro e T
  exact ⟨by rintro rfl; exact ht e,
    fun h ↦ h.elim (agree (ends e).1) (agree (ends e).2)⟩

private theorem in_piece {t : chosen a b H A Z U → Selected a b H A Z U}
    (loc : Localized a b H A Z U t) {T : Selected a b H A Z U} {x y : V}
    (hx : x ∈ T.val) (edge : Adj a b H x y) :
    Adj (a ∘ Subtype.val) (b ∘ Subtype.val) (t ⁻¹' {T}) x y := by
  obtain ⟨e,he,ends⟩ := edge
  have hit : a e ∈ T.val ∨ b e ∈ T.val := by
    rcases ends with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact Or.inl hx
    exact Or.inr hx
  let k : chosen a b H A Z U := ⟨e,he,T,hit⟩
  exact ⟨k,(loc.exact k T).mpr hit,ends⟩

theorem join :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z U : Set V)
      (t : chosen a b H A Z U → Selected a b H A Z U), Localized a b H A Z U t →
      ∀ T, ∀ x ∈ boundary a b H A Z U T, ∀ y ∈ boundary a b H A Z U T,
        Tied (a ∘ Subtype.val) (b ∘ Subtype.val) (t ⁻¹' {T}) (insert x (insert y T.val)) := by
  rintro E V a b H A Z U t loc T x ⟨_,i,hi,ex⟩ y ⟨_,j,hj,ey⟩
  have tied : Tied (a ∘ Subtype.val) (b ∘ Subtype.val) (t ⁻¹' {T}) T.val :=
    fun w same ↦ T.property.1.tied w
      (fun u hu v hv e ↦ same u hu v hv (in_piece loc hu e))
  exact (tied.adjoin hj (in_piece loc hj ey)).adjoin
    (Set.mem_insert_of_mem y hi) (in_piece loc hi ex)

theorem install :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E V : Type} (G : Scene E V) (H : Set E) (A Z U : Set V),
      H ⊆ G.graph → vertices G.a G.b H ⊆ A → Small G.a G.b H A Z →
      Clean G H A Z U →
      let S := chosen G.a G.b H A Z U
      let C := Selected G.a G.b H A Z U
      ∃ D : Flaps.Pieces S C V, D.nodes = boundary G.a G.b H A Z U ∧
        Flaps.Installed G S D Subtype.val ∧ Flaps.Joined D := by
  intro E V G H A Z U graph sub small clean S C
  obtain ⟨t,loc⟩ := allocate G.a G.b H A Z U sub
  let D : Flaps.Pieces S C V := {
    tag := t
    a := G.a ∘ Subtype.val
    b := G.b ∘ Subtype.val
    nodes := boundary G.a G.b H A Z U
    root := fun T ↦ T.property.2.choose
    mem := fun T ↦ T.property.2.choose_spec.1
    small := fun T ↦ small T.val T.property.1.inside T.property.1.tied }
  refine ⟨D,rfl,⟨fun _ he ↦ graph he.1,rfl,rfl,loc.ends,?_,?_,?_,?_⟩,?_⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hi hj ↦ ne (agree (Or.inr hi) hj)
  · intro i j
    exact Set.disjoint_left.mpr fun _ hi hj ↦ (i.property.1.inside hi).2 hj.1
  · exact fun i ↦ (clean.2 i).mono_right Set.subset_union_left
  · intro i
    apply Set.disjoint_left.mpr
    rintro _ hi (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · have off : e ∉ H := fun hh ↦ he.2 ⟨hh,i,Or.inl hi⟩
      exact Set.disjoint_left.mp (clean.2 i) hi (.inr (.inl ⟨e,⟨he.1,off⟩,rfl⟩))
    have off : e ∉ H := fun hh ↦ he.2 ⟨hh,i,Or.inr hi⟩
    exact Set.disjoint_left.mp (clean.2 i) hi (.inr (.inr ⟨e,⟨he.1,off⟩,rfl⟩))
  intro i x hx y hy _
  refine ⟨_,join G.a G.b H A Z U t loc i x hx y hy,?_⟩
  ext z
  constructor
  · rintro ⟨(rfl | rfl | hz),mem⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    exact ((i.property.1.inside hz).2 mem.1).elim
  rintro (rfl | rfl)
  · exact ⟨Or.inl rfl,hx⟩
  exact ⟨Or.inr (Or.inl rfl),hy⟩

end GroupOptimization.DeltaModularIP.Shared.Torso

/-! # The four corner condition on the retained graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

open Scenery

def Uncrossed (a b : E → V) (H : Set E) (A : Set V) (p : Fin n → V) :=
  ∀ S ⊆ A, ∀ T ⊆ A, Tied a b H S → Tied a b H T → Disjoint S T →
    ∀ i j k l, i < j → j < k → k < l → p i ∈ S → p j ∈ T → p k ∈ S → p l ∉ T

def ordinary (G : Scene E V) (o : V) := G.graph ∩ insideEdges G.a G.b {o}ᶜ

structure CompassData (G : Scene E V) (o : V) (h : ℕ)
    (W : Drawing G.a G.b (ordinary G o) h) (p : Fin 4 → V) : Prop where
  large : 5 ≤ h
  parity : h%2 = 1
  inside : Set.range W.nodes ⊆ {o}ᶜ
  rim : G.rim = insert o (outline W)
  joint : Tied G.a G.b (ordinary G o) ({o}ᶜ \ outline W)
  corners : ∀ i, endPoint W i (p i)
  distinct : Injective p
  wall : Set.range p ⊆ outline W
  flat : Uncrossed G.a G.b (ordinary G o) {o}ᶜ p

structure Core (G : Scene E V) (o : V) (p : Fin 4 → V) (Z : Set V) : Prop where
  corners : Set.range p ⊆ Z
  inside : Z ⊆ {o}ᶜ
  small : Small G.a G.b (ordinary G o) {o}ᶜ Z
  four : Four Prod.fst Prod.snd (roads G.a G.b (ordinary G o) {o}ᶜ Z) Z (Set.range p)
  flat : Uncrossed Prod.fst Prod.snd (roads G.a G.b (ordinary G o) {o}ᶜ Z) Z p

end GroupOptimization.DeltaModularIP.Shared.Torso

end

/-! # Recovering all incidences inside the chosen part of the torso -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

open Scenery

def Agrees (a b : E → V) (H : Set E) (U : Set V)
    (l r : F → V) (L : Set F) :=
  ∀ x ∈ U, ∀ y, x ≠ y → (Adj a b H x y ↔ Adj l r L x y)

end GroupOptimization.DeltaModularIP.Shared.Torso

end

/-! # Reducing the retained vertex set along a small cut -/

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open WallGraph
open scoped Classical

theorem trimOfTrace (tr : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A Z S : Set V),
      S ⊆ A → Tied a b H S → Tied Prod.fst Prod.snd (roads a b H A Z) (S ∩ Z))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z U : Set V),
      Z ⊆ A → Small a b H A Z → U ⊆ Z →
      (fringe Prod.fst Prod.snd (roads a b H A Z) (Z \ U) U).ncard ≤ 3 →
      Small a b H A (Z \ U) := by
  intro E V _ a b H A Z U inside small sub few T off tied
  by_cases hit : (T ∩ U).Nonempty
  · obtain ⟨u,hu,mem⟩ := hit
    refine le_trans (Set.ncard_le_ncard ?_) few
    rintro x ⟨hx,y,hy,adj⟩
    have cover : insert x T ⊆ A := Set.insert_subset (inside hx.1) (fun _ h ↦ (off h).1)
    have path := tr a b H A Z _ cover (tied.adjoin hy adj)
    refine ⟨hx,?_⟩
    by_contra miss
    apply hx.2
    refine path.closed U (u := u) ⟨.inr hu,sub mem⟩ mem ?_ ⟨.inl rfl,hx.1⟩
    rintro v _ hv w ⟨rfl|hw,wz⟩ edge
    · exact (miss ⟨v,hv,edge⟩).elim
    exact by_contra fun h ↦ (off hw).2 ⟨wz,h⟩
  have dis : T ⊆ A \ Z := by
    intro v hv
    refine ⟨(off hv).1,fun hz ↦ (off hv).2 ⟨hz,fun h ↦ hit ⟨v,hv,h⟩⟩⟩
  refine le_trans (Set.ncard_le_ncard ?_) (small T dis tied)
  exact fun _ h ↦ ⟨h.1.1,h.2⟩

theorem reduceOfTrim (cut : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z U : Set V),
      Z ⊆ A → Small a b H A Z → U ⊆ Z →
      (fringe Prod.fst Prod.snd (roads a b H A Z) (Z \ U) U).ncard ≤ 3 →
      Small a b H A (Z \ U))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A K : Set V), K ⊆ A →
      ∃ Z, K ⊆ Z ∧ Z ⊆ A ∧ Small a b H A Z ∧ Four Prod.fst Prod.snd (roads a b H A Z) Z K := by
  intro E V _ a b H A K sub
  let good := {Z | K ⊆ Z ∧ Z ⊆ A ∧ Small a b H A Z}
  have init : A ∈ good := by
    refine ⟨sub,Set.Subset.rfl,?_⟩
    intro T off _
    have empty : fringe a b H A T = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨_,y,hy,_⟩
      exact (off hy).2 (off hy).1
    simp [empty]
  obtain ⟨Z,⟨keep,inside,small⟩,least⟩ := Set.exists_min_image good Set.ncard good.toFinite ⟨A,init⟩
  refine ⟨Z,keep,inside,small,?_⟩
  rintro U off ⟨u,hu⟩
  by_contra! low
  have sub' : U ⊆ Z := fun _ h ↦ (off h).1
  have smaller : Z \ U ⊂ Z := ⟨Set.sdiff_subset,fun h ↦ (h (sub' hu)).2 hu⟩
  apply (Set.ncard_lt_ncard smaller).not_ge
  exact least (Z \ U) ⟨fun _ h ↦ ⟨keep h,fun h' ↦ (off h').2 h⟩,
    smaller.1.trans inside,cut a b H A Z U inside small sub' (by omega)⟩

end GroupOptimization.DeltaModularIP.Shared.Torso

/-! # A torso with four external neighbors for every nonempty interior set -/

namespace GroupOptimization.DeltaModularIP.Shared.Torso

theorem trim :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A Z U : Set V),
      Z ⊆ A → Small a b H A Z → U ⊆ Z →
      (fringe Prod.fst Prod.snd (roads a b H A Z) (Z \ U) U).ncard ≤ 3 →
      Small a b H A (Z \ U) := trimOfTrace trace

theorem reduce :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (A K : Set V), K ⊆ A →
      ∃ Z, K ⊆ Z ∧ Z ⊆ A ∧ Small a b H A Z ∧ Four Prod.fst Prod.snd (roads a b H A Z) Z K := reduceOfTrim trim

end GroupOptimization.DeltaModularIP.Shared.Torso

/-! # The ordinary edges of a displayed compass -/

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open Scenery WallGraph

theorem obtainCompass :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {E : Type} [Fintype E] (U : Space E) (r : ℕ), Compass.Displayed (@Spokes) U r →
      ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : Scene E V) (o : V) (h : ℕ)
        (W : Drawing G.a G.b (ordinary G o) h) (p : Fin 4 → V),
        total G = U ∧ r < h ∧ CompassData G o h W p := by
  rintro E _ U r ⟨J,V,_,finV,i,a,b,o,P,inj,_,flat,reads⟩
  let : Nonempty V := ⟨o⟩
  obtain ⟨G,totalEq,rfl,rfl,graphEq,rimEq⟩ := fromDisplay U i a b _ inj reads
  obtain ⟨_,joint,h,large,tall,odd,W,rfl,no⟩ := flat
  have present : ∀ j, i j ∈ G.graph := by
    rw [graphEq]
    exact fun j ↦ Set.mem_range_self j
  let R : Drawing G.a G.b (ordinary G o) h :=
    ⟨W.d,W.nodes,i ∘ W.steps,W.vertices,inj.comp W.edges,
      fun j ↦ ⟨present _,W.sub j⟩,W.reads⟩
  obtain ⟨exist,onRim,unique⟩ := corners h large odd
  choose v hv using fun j ↦ (exist j).exists
  let p := fun j ↦ W.nodes (.inl (v j))
  have distinct : Function.Injective p := by
    intro j k eq
    have same := Sum.inl.inj (W.vertices eq)
    exact unique j k (v k) (same ▸ hv j) (hv k)
  have nontriv : Nontrivial V := ⟨p 0,p 1,distinct.ne (by decide)⟩
  have cornerAt (j) : endPoint W j (p j) := ⟨v j,hv j,rfl⟩
  have restrict (T : Set V) (tied : Tied G.a G.b (ordinary G o) T) :
      Tied (G.a ∘ i) (G.b ∘ i) Set.univ T := by
    intro x eq
    apply tied x
    rintro u hu w hw ⟨e,he,edge⟩
    obtain ⟨j,rfl⟩ := (show e ∈ Set.range i from graphEq ▸ he.1)
    exact eq u hu w hw ⟨j,Set.mem_univ _,edge⟩
  refine ⟨V,finV,nontriv,G,o,h,R,p,totalEq,tall,large,odd,?_,rimEq,?_,cornerAt,distinct,?_,?_⟩
  · intro x hx
    rcases endsInside _ _ _ h R (by omega) hx with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
    · exact he.2.1
    exact he.2.2
  · intro x eq
    apply joint x
    rintro u hu w hw ⟨j,_,edge⟩
    refine eq u hu w hw ⟨i j,⟨present _,?_⟩,edge⟩
    rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hu.1,hw.1⟩
    exact ⟨hw.1,hu.1⟩
  · rintro _ ⟨j,rfl⟩
    exact ⟨.inl (v j),onRim _ _ (hv j),rfl⟩
  intro S hs T ht ts tt dis j k l m jk kl lm sj tk sl tm
  have ej : j = 0 := by omega
  have ek : k = 1 := by omega
  have el : l = 2 := by omega
  have em : m = 3 := by omega
  subst j k l m
  exact no ⟨S,hs,T,ht,dis,⟨restrict S ts,⟨_,sj,cornerAt 0⟩,_,sl,cornerAt 2⟩,
    restrict T tt,⟨_,tk,cornerAt 1⟩,_,tm,cornerAt 3⟩

end GroupOptimization.DeltaModularIP.Shared.Torso

/-! # Passing the cross obstruction to the reduced graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

theorem preserve :
    open Scenery in
    ∀ {E V : Type} [Fintype V] {n : ℕ} (a b : E → V) (H : Set E)
      (A Z : Set V) (p : Fin n → V), Z ⊆ A → Small a b H A Z →
      Uncrossed a b H A p → Uncrossed Prod.fst Prod.snd (roads a b H A Z) Z p := by
  intro E V _ n a b H A Z p sub small no S s T t left right dis i j k l ij jk kl u v x y
  obtain ⟨asub,_,al⟩ := lift a b H A Z S sub s left
  obtain ⟨bsub,_,bl⟩ := lift a b H A Z T sub t right
  exact no _ asub _ bsub al bl (apart a b H A Z S T small s t dis) i j k l ij jk kl
    (Or.inl u) (Or.inl v) (Or.inl x) (Or.inl y)

theorem extract :
    open Scenery in
    ∀ {E V : Type} [Fintype V] {G : Scene E V} {o : V} {h : ℕ}
      {W : Drawing G.a G.b (ordinary G o) h} {p : Fin 4 → V}, CompassData G o h W p →
      ∃ Z, Core G o p Z := by
  intro E V _ G o h W p data
  have sub : outline W ⊆ {o}ᶜ := Set.image_subset_range _ _ |>.trans data.inside
  obtain ⟨Z,K,inside,small,four⟩ :=
    reduce G.a G.b (ordinary G o) {o}ᶜ (Set.range p) (data.wall.trans sub)
  exact ⟨Z,K,inside,small,four,preserve _ _ _ _ Z p inside small data.flat⟩

end GroupOptimization.DeltaModularIP.Shared.Torso

end
