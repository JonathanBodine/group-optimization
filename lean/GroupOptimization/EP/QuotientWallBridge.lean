module

public import GroupOptimization.Statements.RootedWall
import GroupOptimization.Digraph.Menger
import GroupOptimization.EP.MinimalLinkageWall
import GroupOptimization.EP.BrambleDichotomy
import Mathlib.Order.Atoms.Finite
import Mathlib.Data.List.Destutter
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-! # A cylindrical wall linked to terminal-majority components -/

namespace GroupOptimization.RootedWall

open GroupOptimization.DirectedPaths GroupOptimization.LinkageWall GroupOptimization.BrambleWall
open scoped Classical

universe u
variable {V : Type u} {D : Digraph V}

private def cut (D : Digraph V) (X : Finset V) : Digraph V :=
  ⟨fun x y ↦ D.Adj x y ∧ x ∉ X ∧ y ∉ X⟩

private abbrev Reach (G : Digraph V) := Relation.ReflTransGen G.Adj

private theorem avoid_iff {x y : V} {X : Finset V} :
    WalkAvoiding D x y X ↔ x ∉ X ∧ Reach (cut D X) x y := by
  constructor
  · rintro ⟨W,rfl,rfl,free⟩
    have ch : W.verts.IsChain (cut D X).Adj := by
      apply List.isChain_iff_getElem.mpr
      intro j hj
      exact ⟨List.isChain_iff_getElem.mp W.chain j hj,
        free _ (List.getElem_mem _), free _ (List.getElem_mem _)⟩
    exact ⟨free _ (List.head_mem _), ch.induction (Reach (cut D X) W.start) W.verts
      (fun _ _ e h ↦ h.tail e) (fun _ ↦ .refl) _ (List.getLast_mem _)⟩
  · rintro ⟨hx,h⟩
    obtain ⟨l,ne,ch,first,last⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen h
    exact ⟨⟨l,ne,ch.imp fun _ _ e ↦ e.1⟩, first,last,
      ch.induction (fun w ↦ w ∉ X) l (fun _ _ e _ ↦ e.2.2) (fun _ ↦ first ▸ hx)⟩

private theorem avoid_trans {x y z : V} {X : Finset V}
    (h : WalkAvoiding D x y X) (g : WalkAvoiding D y z X) : WalkAvoiding D x z X :=
  avoid_iff.mpr ⟨(avoid_iff.mp h).1,(avoid_iff.mp h).2.trans (avoid_iff.mp g).2⟩

private theorem scc_mem {X C : Finset V} (h : IsSCCAfter D X C) {v : V} (hv : v ∈ C) :
    v ∉ X ∧ ∀ w, w ∈ C ↔ WalkAvoiding D v w X ∧ WalkAvoiding D w v X := by
  obtain ⟨z,_,mem⟩ := h
  obtain ⟨toV,fromV⟩ := (mem v).mp hv
  refine ⟨(avoid_iff.mp fromV).1,fun w ↦ ?_⟩
  rw [mem w]
  exact ⟨fun ⟨a,b⟩ ↦ ⟨avoid_trans fromV a,avoid_trans b toV⟩,
    fun ⟨a,b⟩ ↦ ⟨avoid_trans toV a,avoid_trans b fromV⟩⟩

private theorem scc_nonempty {X C : Finset V} (h : IsSCCAfter D X C) : C.Nonempty := by
  obtain ⟨z,hz,mem⟩ := h
  have p : WalkAvoiding D z z X := avoid_iff.mpr ⟨hz,.refl⟩
  exact ⟨z,(mem z).mpr ⟨p,p⟩⟩

private theorem scc_strong [Fintype V] [DecidableEq V] {X C : Finset V}
    (h : IsSCCAfter D X C) : SimpleIsStronglyConnectedSet D C := by
  refine ⟨scc_nonempty h, ?_⟩
  intro x hx y hy
  obtain ⟨nx,mem⟩ := scc_mem h hx
  obtain ⟨xy,yx⟩ := (mem y).mp hy
  obtain ⟨l,ne,ch,first,last⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen
    (avoid_iff.mp xy).2
  have fw := ch.induction (Reach (cut D X) x) l (fun _ _ e p ↦ p.tail e)
    (fun _ ↦ first ▸ .refl)
  have bw := ch.backwards_induction (fun w ↦ Reach (cut D X) w y) l
    (fun _ _ e p ↦ Relation.ReflTransGen.head e p) (fun _ ↦ last ▸ .refl)
  have free := ch.induction (fun w ↦ w ∉ X) l (fun _ _ e _ ↦ e.2.2) (fun _ ↦ first ▸ nx)
  let W : DirWalk D := ⟨l,ne,ch.imp fun _ _ e ↦ e.1⟩
  have inC (w) (hw : w ∈ l) : w ∈ C := (mem w).mpr
    ⟨avoid_iff.mpr ⟨nx,fw w hw⟩, avoid_iff.mpr ⟨free w hw,(bw w hw).trans (avoid_iff.mp yx).2⟩⟩
  obtain ⟨p,hs,ht,keep⟩ := walkAvoiding_simple (D := D) (X := Cᶜ)
    ⟨W,first,last,fun w hw ↦ by simpa using inC w hw⟩
  exact ⟨p,hs,ht,fun w hw ↦ by simpa using keep w hw⟩

private noncomputable def component [Fintype V] (D : Digraph V) (X : Finset V) (v : V) :
    Finset V := Finset.univ.filter fun w ↦ WalkAvoiding D v w X ∧ WalkAvoiding D w v X

private theorem component_spec [Fintype V] {X : Finset V} {v : V} (hv : v ∉ X) :
    IsSCCAfter D X (component D X v) :=
  ⟨v,hv,fun _ ↦ by simp [component]⟩

private theorem majority_meet [DecidableEq V] {T A B : Finset V}
    (ha : T.card < 2*(T ∩ A).card) (hb : T.card < 2*(T ∩ B).card) :
    (A ∩ B).Nonempty := by
  by_contra h
  have dis : Disjoint (T ∩ A) (T ∩ B) := Finset.disjoint_left.mpr fun x hx hy ↦
    h ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hy).2⟩⟩
  have ub := Finset.card_le_card (Finset.union_subset
    (Finset.inter_subset_left : T ∩ A ⊆ T) (Finset.inter_subset_left : T ∩ B ⊆ T))
  rw [Finset.card_union_of_disjoint dis] at ub
  omega

private def Parts (P : Finset (Finset V)) : Prop :=
  ∀ v : V, ∃! B : P, v ∈ B.val

private noncomputable def owner {P : Finset (Finset V)} (part : Parts P) (v : V) : P :=
  (part v).choose

private theorem owner_mem {P : Finset (Finset V)} (part : Parts P) (v : V) :
    v ∈ (owner part v).val := (part v).choose_spec.1

private theorem owner_iff {P : Finset (Finset V)} (part : Parts P) (v : V) (B : P) :
    owner part v = B ↔ v ∈ B.val := by
  constructor
  · intro eq
    exact eq ▸ owner_mem part v
  · intro h
    exact ((part v).choose_spec.2 B h).symm

private theorem mem_union_parts [DecidableEq V] {P : Finset (Finset V)} {C : Finset P}
    {x : V} : x ∈ partUnion C ↔ ∃ B ∈ C, x ∈ B.val := Finset.mem_biUnion

private theorem in_part_union [DecidableEq V] {P : Finset (Finset V)} {C : Finset P}
    (part : Parts P) {x : V} : x ∈ partUnion C ↔ owner part x ∈ C := by
  constructor
  · rintro h
    obtain ⟨B,hB,hx⟩ := mem_union_parts.mp h
    rwa [(owner_iff part x B).2 hx]
  · intro h
    exact mem_union_parts.mpr ⟨_,h,owner_mem part x⟩

private theorem strong_walk [Fintype V] [DecidableEq V] {A : Finset V}
    (strong : SimpleIsStronglyConnectedSet D A) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    {X : Finset V} (free : Disjoint A X) : WalkAvoiding D x y X := by
  obtain ⟨P,hs,ht,hp⟩ := strong.2 x hx y hy
  exact ⟨P.toDirWalk,hs,ht,fun z hz ↦ Finset.disjoint_left.mp free (hp z hz)⟩

private theorem expand_strong [Fintype V] [DecidableEq V] {P : Finset (Finset V)}
    (parts : ∀ B : P, SimpleIsStronglyConnectedSet D B.val) {C : Finset P}
    (sc : SimpleIsStronglyConnectedSet (quotientDigraph D P).val C) :
    SimpleIsStronglyConnectedSet D (partUnion C) := by
  classical
  obtain ⟨B,hB⟩ := sc.1
  obtain ⟨u,hu⟩ := (parts B).1
  refine ⟨⟨u,mem_union_parts.mpr ⟨B,hB,hu⟩⟩,?_⟩
  intro x hx y hy
  obtain ⟨A,ha,hx⟩ := mem_union_parts.mp hx
  obtain ⟨E,he,hy⟩ := mem_union_parts.mp hy
  let U := partUnion C
  have dis {B : P} (hb : B ∈ C) : Disjoint B.val Uᶜ :=
    Finset.disjoint_left.mpr fun w hw ↦ by
      simpa [U] using (mem_union_parts.mpr ⟨B,hb,hw⟩ : w ∈ partUnion C)
  have p := (avoid_iff.mp (strong_walk sc ha he (X := Cᶜ) (Finset.disjoint_left.mpr fun _ h ↦ Finset.notMem_compl.mpr h))).2
  have lift {B : P} (p : Reach (cut (quotientDigraph D P).val Cᶜ) A B) :
      ∀ z ∈ B.val, WalkAvoiding D x z Uᶜ := by
    induction p with
    | refl => exact fun z hz ↦ strong_walk (parts A) hx hz (dis ha)
    | tail p e ih =>
      obtain ⟨⟨_,v,hv,w,hw,arc⟩,h1,h2⟩ := e
      have h2' := Finset.notMem_compl.mp h2
      intro z hz
      have vw : WalkAvoiding D v w Uᶜ := avoid_iff.mpr
        ⟨Finset.disjoint_left.mp (dis (Finset.notMem_compl.mp h1)) hv,
          Relation.ReflTransGen.single ⟨arc, Finset.disjoint_left.mp
            (dis (Finset.notMem_compl.mp h1)) hv, Finset.disjoint_left.mp (dis h2') hw⟩⟩
      exact avoid_trans (avoid_trans (ih v hv) vw) (strong_walk (parts _) hw hz (dis h2'))
  obtain ⟨path,hs,ht,inside⟩ := walkAvoiding_simple (lift p y hy)
  exact ⟨path,hs,ht,fun z hz ↦ by simpa [U] using inside z hz⟩

private def Witnessed [DecidableEq V] (D : Digraph V) (Q : Finset V → Finset V) (s : ℕ)
    (P : Finset (Finset V)) : Prop :=
  Parts P ∧ ∀ B : P, SimpleIsStronglyConnectedSet D B.val ∧
    (1 < B.val.card → ∃ X : Finset V, X.card < s ∧ Disjoint B.val X ∧ Disjoint B.val (Q X))

private theorem singleton_witnessed [Fintype V] [DecidableEq V] (D : Digraph V) (Q) (s) :
    Witnessed D Q s (Finset.univ.image fun v : V ↦ {v}) := by
  classical
  constructor
  · intro v
    refine ⟨⟨{v}, by simp⟩,by simp,?_⟩
    rintro ⟨B,hB⟩ hv
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    exact Subtype.ext (congrArg (fun t : V ↦ ({t} : Finset V)) (Finset.mem_singleton.mp hv).symm)
  · rintro ⟨B,hB⟩
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hB
    refine ⟨⟨⟨v,by simp⟩,?_⟩,by simp⟩
    intro x hx y hy
    obtain rfl := Finset.mem_singleton.mp hx
    obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨⟨⟨[y],by simp,by simp⟩,by simp⟩,rfl,rfl,by simp⟩

private theorem rebuild_parts [DecidableEq V] {P : Finset (Finset V)} (part : Parts P)
    (C : Finset P) : Parts (insert (partUnion C) (P \ C.image Subtype.val)) := by
  classical
  intro v
  let U := partUnion C
  let A := owner part v
  have av : v ∈ A.val := owner_mem part v
  let K := P \ C.image Subtype.val
  have kiff {B : Finset V} : B ∈ K ↔ ∃ E : P, E ∉ C ∧ E.val = B := by
    constructor
    · intro h
      obtain ⟨hP,hC⟩ := Finset.mem_sdiff.mp h
      exact ⟨⟨B,hP⟩,fun h ↦ hC (Finset.mem_image.mpr ⟨_,h,rfl⟩),rfl⟩
    · rintro ⟨E,hE,rfl⟩
      exact Finset.mem_sdiff.mpr ⟨E.property,fun h ↦ by
        obtain ⟨F,hF,eq⟩ := Finset.mem_image.mp h
        exact hE (Subtype.ext eq ▸ hF)⟩
  have fromK {B : Finset V} (hb : B ∈ K) (hv : v ∈ B) : A ∉ C ∧ B = A.val := by
    obtain ⟨E,hE,rfl⟩ := kiff.mp hb
    have eq : A = E := (owner_iff part ..).mpr hv
    exact ⟨eq ▸ hE,congrArg Subtype.val eq.symm⟩
  by_cases hA : A ∈ C
  · refine ⟨⟨U,Finset.mem_insert_self ..⟩,(in_part_union part).mpr hA,?_⟩
    rintro ⟨B,hb⟩ hv
    apply Subtype.ext
    rcases Finset.mem_insert.mp hb with eq | old
    · exact eq
    · exact ((fromK old hv).1 hA).elim
  · refine ⟨⟨A.val,Finset.mem_insert_of_mem (kiff.mpr ⟨A,hA,rfl⟩)⟩,av,?_⟩
    rintro ⟨B,hb⟩ hv
    apply Subtype.ext
    rcases Finset.mem_insert.mp hb with rfl | old
    · exact (hA ((in_part_union part).mp hv)).elim
    · exact (fromK old hv).2

private theorem project_walk [Fintype V] [DecidableEq V] {P : Finset (Finset V)}
    (part : Parts P) {C : Finset V} (sc : SimpleIsStronglyConnectedSet D C) {Y : Finset P}
    (free : ∀ w ∈ C, owner part w ∉ Y) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    WalkAvoiding (quotientDigraph D P).val (owner part x) (owner part y) Y := by
  obtain ⟨W,first,last,inc⟩ := sc.2 x hx y hy
  apply avoid_iff.mpr
  refine ⟨free x hx,?_⟩
  have ch : W.verts.IsChain (fun v w ↦ D.Adj v w ∧ v ∈ C ∧ w ∈ C) := by
    apply List.isChain_iff_getElem.mpr
    intro j hj
    exact ⟨List.isChain_iff_getElem.mp W.chain j hj,inc _ (List.getElem_mem _),
      inc _ (List.getElem_mem _)⟩
  have trace := ch.induction (fun w ↦ Reach (cut (quotientDigraph D P).val Y)
    (owner part x) (owner part w)) W.verts (fun v w ⟨arc,hv,hw⟩ p ↦ by
      by_cases eq : owner part v = owner part w
      · exact eq ▸ p
      · exact p.tail ⟨⟨eq,v,owner_mem part v,w,owner_mem part w,arc⟩,free v hv,free w hw⟩)
    (fun _ ↦ first ▸ Relation.ReflTransGen.refl)
  exact last ▸ trace W.finish (List.getLast_mem _)

private theorem path_frame (P : DirPath D) (len : 2 ≤ P.verts.length) :
    P.verts = P.start :: (P.verts.tail.dropLast ++ [P.finish]) := by
  generalize he : P.verts = l at len
  cases l with
  | nil => simp at len
  | cons x l =>
    cases l with
    | nil => simp at len
    | cons y l =>
      simp only [DirPath.start, DirPath.finish, DirWalk.start, DirWalk.finish, he,
        List.head_cons, List.tail_cons, List.getLast_cons (List.cons_ne_nil _ _),
        List.dropLast_append_getLast]

private theorem incident_cases {A : Type*} {G : Digraph A} (U : Subdivision G D)
    {a b : A} (e : G.Adj a b) {v} (h : v ∈ (U.arcPath e).verts) :
    v = U.branch a ∨ v = U.branch b ∨ v ∈ (U.arcPath e).verts.tail.dropLast := by
  rw [path_frame _ (U.positiveLength e)] at h
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,(U.endpoints e).1,
    (U.endpoints e).2] at h
  exact h.imp_right Or.symm

private theorem row_unique {q} (U : WallSubdivision D q) {i j} {v}
    (hi : v ∈ ringVertices U i) (hj : v ∈ ringVertices U j) : i = j := by
  obtain ⟨a,b,e,ai,bi,he⟩ := hi
  obtain ⟨c,d,f,cj,dj,hf⟩ := hj
  rcases incident_cases U e he with rfl|rfl|he
  · rcases incident_cases U f hf with eq|eq|inner
    · exact ai.symm.trans ((congrArg (fun x : WallVert q ↦ x.1.1) (U.branch.injective eq)).trans cj)
    · exact ai.symm.trans ((congrArg (fun x : WallVert q ↦ x.1.1) (U.branch.injective eq)).trans dj)
    · exact (U.avoidsBranch f a inner).elim
  · rcases incident_cases U f hf with eq|eq|inner
    · exact bi.symm.trans ((congrArg (fun x : WallVert q ↦ x.1.1) (U.branch.injective eq)).trans cj)
    · exact bi.symm.trans ((congrArg (fun x : WallVert q ↦ x.1.1) (U.branch.injective eq)).trans dj)
    · exact (U.avoidsBranch f b inner).elim
  · rcases incident_cases U f hf with rfl|rfl|hf
    · exact (U.avoidsBranch e c he).elim
    · exact (U.avoidsBranch e d he).elim
    · by_contra ne
      exact U.disjointInteriors e f (fun eq ↦ ne (ai.symm.trans
        ((congrArg (fun z : WallVert q × WallVert q ↦ z.1.1.1) eq).trans cj))) he hf

/-- Traverse every split and cyclic gap of an untouched ring. Its component contains at
least two different nails, even on a boundary row. -/
private theorem ring_component [Fintype V] [DecidableEq V] {q} (hq : 2 ≤ q)
    (U : WallSubdivision D q) (Y : Finset V) (i : Fin q)
    (free : ∀ v ∈ ringVertices U i, v ∉ Y) :
    ∃ C, IsSCCAfter D Y C ∧ 2 ≤ C.card ∧ ringVertices U i ⊆ (C : Set V) := by
  classical
  let G := cut D Y
  have segment {a b : WallVert q} (e : (CylindricalWall q).Adj a b)
      (ai : a.1.1 = i) (bi : b.1.1 = i) {v} (hv : v ∈ (U.arcPath e).verts) :
      Reach G (U.branch a) v ∧ Reach G v (U.branch b) := by
    let p := U.arcPath e
    have f (x : V) (hx : x ∈ p.verts) := free x ⟨a,b,e,ai,bi,hx⟩
    have ch : p.verts.IsChain G.Adj := by
      apply List.isChain_iff_getElem.mpr
      intro j hj
      exact ⟨List.isChain_iff_getElem.mp p.chain j hj,f _ (List.getElem_mem _),
        f _ (List.getElem_mem _)⟩
    exact ⟨ch.induction (Reach G (U.branch a)) p.verts (fun _ _ h r ↦ r.tail h)
      (fun _ ↦ (U.endpoints e).1 ▸ Relation.ReflTransGen.refl) _ hv,
      ch.backwards_induction (fun x ↦ Reach G x (U.branch b)) p.verts
        (fun _ _ h r ↦ Relation.ReflTransGen.head h r)
        (fun _ ↦ (U.endpoints e).2 ▸ Relation.ReflTransGen.refl) _ hv⟩
  have edge {a b : WallVert q} (e : (CylindricalWall q).Adj a b)
      (ai : a.1.1 = i) (bi : b.1.1 = i) : Reach G (U.branch a) (U.branch b) := by
    rw [← (U.endpoints e).2]
    exact (segment e ai bi (List.getLast_mem _)).1
  have half {a b : WallVert q} (eq : a.1 = b.1) (ai : a.1.1 = i) (le : a.2.val ≤ b.2.val) :
      Reach G (U.branch a) (U.branch b) := by
    have hb := b.2.isLt
    have hi : lastHalf b.1.1 ≤ 1 := by unfold lastHalf; split <;> omega
    by_cases same : a.2.val = b.2.val
    · have ab : a = b := by
        rcases a with ⟨x,k⟩; rcases b with ⟨y,l⟩
        cases eq
        exact congrArg _ (Fin.ext same)
      exact ab ▸ Relation.ReflTransGen.refl
    · exact edge (Or.inl ⟨eq,by omega⟩) ai (eq ▸ ai)
  have hin (a : WallVert q) (ai : a.1.1 = i) :
      Reach G (U.branch (inNail a.1)) (U.branch a) := half rfl ai (Nat.zero_le _)
  have hout (a : WallVert q) (ai : a.1.1 = i) :
      Reach G (U.branch a) (U.branch (outNail a.1)) := half rfl ai (by
        change a.2.val ≤ lastHalf a.1.1
        have := a.2.isLt; omega)
  let col (n : ℕ) : Fin (2*q) := ⟨n%(2*q),Nat.mod_lt _ (by omega)⟩
  let cross (n : ℕ) := (i,col n)
  let nail (n : ℕ) := U.branch (inNail (cross n))
  have gap (n : ℕ) : (CylindricalWall q).Adj (outNail (cross n)) (inNail (cross (n+1))) := by
    refine Or.inr ⟨Or.inl ⟨rfl,?_⟩,rfl,rfl⟩
    exact (Nat.mod_add_mod ..).symm
  have one (n : ℕ) : Reach G (nail n) (nail (n+1)) :=
    (hout (inNail (cross n)) rfl).trans (edge (gap n) rfl rfl)
  have along (n k : ℕ) : Reach G (nail n) (nail (n+k)) := by
    induction k with
    | zero => exact .refl
    | succ k ih => exact ih.trans (one (n+k))
  have startMem (n : ℕ) : nail n ∈ ringVertices U i := by
    let prev := n + (2*q-1)
    have eq : cross (prev+1) = cross n := by
      refine Prod.ext rfl (Fin.ext ?_)
      change (n+(2*q-1)+1)%(2*q) = n%(2*q)
      rw [show n+(2*q-1)+1 = n+2*q by omega,Nat.add_mod_right]
    have last := (U.endpoints (gap prev)).2
    have hlast : (U.arcPath (gap prev)).finish = nail n := last.trans
      (congrArg (fun c ↦ U.branch (inNail c)) eq)
    exact ⟨_,_,gap prev,rfl,rfl,hlast ▸ List.getLast_mem _⟩
  let C := component D Y (nail 0)
  have both (a : WallVert q) (ai : a.1.1 = i) :
      Reach G (nail 0) (U.branch a) ∧ Reach G (U.branch a) (nail 0) := by
    let n := a.1.2.val
    have eq : cross n = a.1 := Prod.ext ai.symm (Fin.ext (Nat.mod_eq_of_lt a.1.2.isLt))
    have loop : nail (2*q) = nail 0 := by simp [nail,cross,col]
    have ret := along (n+1) (2*q-(n+1))
    rw [show n+1+(2*q-(n+1)) = 2*q by have := a.1.2.isLt; dsimp [n]; omega,loop] at ret
    constructor
    · have enter := along 0 n
      rw [Nat.zero_add] at enter
      exact enter.trans (show Reach G (nail n) (U.branch a) by
        dsimp only [nail]; rw [eq]; exact hin a ai)
    · have exit := edge (gap n) rfl rfl
      rw [eq] at exit
      exact (hout a ai).trans (exit.trans ret)
  have incl (v) (hv : v ∈ ringVertices U i) : v ∈ C := by
    obtain ⟨a,b,e,ai,bi,mem⟩ := hv
    obtain ⟨av,vb⟩ := segment e ai bi mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      avoid_iff.mpr ⟨free _ (startMem 0),(both a ai).1.trans av⟩,
      avoid_iff.mpr ⟨free _ ⟨a,b,e,ai,bi,mem⟩,vb.trans (both b bi).2⟩⟩
  refine ⟨C,component_spec (free _ (startMem 0)),Finset.one_lt_card.mpr
    ⟨nail 0,incl _ (startMem _),nail 1,incl _ (startMem _),?_⟩,incl⟩
  intro eq
  have h := congrArg (fun x : WallVert q ↦ x.1.2.val) (U.branch.injective eq)
  change 0 % (2*q) = 1 % (2*q) at h
  rw [Nat.zero_mod,Nat.mod_eq_of_lt (by omega)] at h
  contradiction

private theorem mem_destutter {A : Type*} [DecidableEq A] (v : A) (l : List A) :
    v ∈ l.destutter (· ≠ ·) ↔ v ∈ l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      by_cases eq : a = b
      · subst a
        simpa [List.destutter_cons_cons,← List.destutter_cons',or_self_left] using ih
      · simpa only [List.destutter_cons_cons,eq,ne_eq,not_false_eq_true,ite_true,
          ← List.destutter_cons',List.mem_cons] using or_congr_right (a := v=a) ih

private theorem survives_lift [Fintype V] [DecidableEq V] {P : Finset (Finset V)}
    {Q : Finset V → Finset V} {q s : ℕ} (hq : 2 ≤ q) (fin : FinalQuotient D Q s P)
    {U : WallSubdivision (quotientDigraph D P).val q} {W : WallSubdivision D q}
    (lift : IsWallLift U W) : SurvivingRing W Q s := by
  classical
  obtain ⟨part,mem,_,trace,_⟩ := lift
  intro X small I many
  let Y := hitParts P X
  have hits : Y = X.image part := by
    ext B
    simp only [Y,hitParts,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact ⟨fun ⟨x,hb,hx⟩ ↦ ⟨x,hx,(mem x B).mpr hb⟩,
      fun ⟨x,hx,hb⟩ ↦ ⟨x,(mem x B).mp hb,hx⟩⟩
  have bound : Y.card < I.card := hits ▸ (Finset.card_image_le.trans_lt many)
  have clean : ∃ i ∈ I, ∀ B ∈ ringVertices U i, B ∉ Y := by
    by_contra! all
    choose pick hp hY using fun i : I ↦ all i.val i.property
    have inj : Function.Injective pick := fun i j eq ↦ Subtype.ext (row_unique U
      (hp i) (eq ▸ hp j))
    have count := Finset.card_le_card (show Finset.univ.image pick ⊆ Y by
      rintro B h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hY i)
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe] at count
    omega
  obtain ⟨i,hi,free⟩ := clean
  obtain ⟨C,comp,two,ring⟩ := ring_component hq U Y i free
  refine ⟨i,hi,?_⟩
  rintro v ⟨a,b,e,ai,bi,hv⟩
  apply fin.2.2.2 X C small comp two
  apply mem_union_parts.mpr
  refine ⟨part v,ring ⟨a,b,e,ai,bi,?_⟩,(mem ..).mp rfl⟩
  rw [← trace a b e]
  exact (mem_destutter ..).mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)

private inductive Steps (D : Digraph V) (r : V) : ℕ → V → Prop where
  | nil : Steps D r 0 r
  | snoc {n x y} : Steps D r n x → D.Adj x y → Steps D r (n+1) y

private theorem Steps.prepend {a b c : V} {n} (e : D.Adj a b) (p : Steps D b n c) :
    Steps D a (n+1) c := by
  induction p with
  | nil => exact .snoc .nil e
  | snoc _ f ih => exact .snoc ih f

private theorem chain_steps (a : V) (l : List V) (ch : (a :: l).IsChain D.Adj) :
    Steps D a l.length ((a :: l).getLast (by simp)) := by
  induction l generalizing a with
  | nil => exact .nil
  | cons b l ih =>
    exact (ih b ch.tail).prepend (List.rel_of_isChain_cons_cons ch)

private theorem steps_of_walk (p : DirWalk D) : Steps D p.start (p.verts.length-1) p.finish := by
  generalize hv : p.verts = vs at *
  cases vs with
  | nil => exact (p.nonempty hv).elim
  | cons a l =>
    simpa [DirWalk.start,DirWalk.finish,hv] using chain_steps a l (hv ▸ p.chain)

private def opp (D : Digraph V) : Digraph V := ⟨fun x y ↦ D.Adj y x⟩

private structure Routes (G : Digraph V) (root : V) where
  path : V → DirPath G
  source : ∀ v, (path v).start = root
  target : ∀ v, (path v).finish = v
  shortest : ∀ v (p : DirPath G), p.start = root → p.finish = v →
    (path v).verts.length ≤ p.verts.length
  consistent : ∀ v w, v ∈ (path w).verts → (path v).verts.IsPrefix (path w).verts
  edge : V → V → Prop
  follows : ∀ v, (path v).verts.IsChain edge
  uses : ∀ x y, edge x y → (path y).toDirWalk.HasArc x y

private def ReverseTrace (d : V → ℕ) (r : V) (pred : V → V)
    (dec : ∀ v, v ≠ r → d (pred v) < d v) [DecidableEq V] (v : V) : List V :=
  if _h : v = r then [v] else v :: ReverseTrace d r pred dec (pred v)
termination_by d v
decreasing_by exact dec _ _h

private theorem routes_exist [DecidableEq V] (r : V) (connected : ∀ v, Reach D r v) :
    Nonempty (Routes D r) := by
  classical
  have has (v : V) : ∃ n, Steps D r n v := by
    induction connected v with
    | refl => exact ⟨0,.nil⟩
    | tail _ e ih => obtain ⟨n,p⟩ := ih; exact ⟨n+1,.snoc p e⟩
  let d (v : V) := Nat.find (has v)
  have opt (v : V) : Steps D r (d v) v := Nat.find_spec (has v)
  have least {v : V} {n} (s : Steps D r n v) : d v ≤ n := Nat.find_min' (has v) s
  have zero : d r = 0 := Nat.eq_zero_of_le_zero (least Steps.nil)
  have lastStep {n : ℕ} {v : V} (trip : Steps D r n v) (ne : v ≠ r) :
      ∃ w k, Steps D r k w ∧ D.Adj w v ∧ k+1=n := by
    cases trip with
    | nil => exact (ne rfl).elim
    | snoc p e => exact ⟨_,_,p,e,rfl⟩
  have par (v : V) : ∃ w : V, v ≠ r → D.Adj w v ∧ d w + 1 = d v := by
    by_cases eq : v = r
    · exact ⟨r,fun ne ↦ (ne eq).elim⟩
    · obtain ⟨w,k,path,arc,len⟩ := lastStep (opt v) eq
      exact ⟨w,fun _ ↦ ⟨arc,by have := least path; have := least ((opt w).snoc arc); omega⟩⟩
  choose pred spec using par
  have dec (v : V) (ne : v ≠ r) : d (pred v) < d v := by have := (spec v ne).2; omega
  let L := ReverseTrace d r pred dec
  have rt : L r = [r] := by change ReverseTrace d r pred dec r = _; rw [ReverseTrace]; simp
  have step {v : V} (ne : v ≠ r) : L v = v :: L (pred v) := by
    change ReverseTrace d r pred dec v = _
    rw [ReverseTrace]; simp [ne,L]
  have self (v : V) : (L v).head? = some v := by
    by_cases eq : v = r
    · subst v; simp [rt]
    · simp [step eq]
  have nonempty (v : V) : L v ≠ [] := fun eq ↦ by simpa [eq] using self v
  let E (x y : V) := y ≠ r ∧ pred y = x
  have facts (v : V) : (L v).Nodup ∧ (L v).getLast? = some r ∧
      (L v).length = d v + 1 ∧ (L v).IsChain (fun x y ↦ E y x) ∧
      ∀ w ∈ L v, d w ≤ d v ∧ (L w).IsSuffix (L v) := by
    induction v using (measure d).wf.induction with
    | h v ih =>
      by_cases eq : v = r
      · subst v; simp [rt,zero]
      · obtain ⟨nd,last,len,ch,anc⟩ := ih (pred v) (dec v eq)
        have dist := (spec v eq).2
        rw [step eq]
        refine ⟨List.nodup_cons.mpr ⟨fun mem ↦ by have := (anc v mem).1; omega,nd⟩,?_,?_,?_,?_⟩
        · simp [List.getLast?_cons,last]
        · simp [len,dist]
        · exact List.isChain_cons.mpr ⟨fun y hy ↦ ⟨eq,by simpa [self] using hy⟩,ch⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | mem
          · exact ⟨le_rfl,by rw [← step eq]⟩
          · exact ⟨(anc w mem).1.trans (dec v eq).le,(anc w mem).2.trans (List.suffix_cons ..)⟩
  let paths (v : V) : DirPath D := {
    verts := (L v).reverse
    nonempty := by simpa using nonempty v
    chain := List.isChain_reverse.mpr ((facts v).2.2.2.1.imp fun x y (h : E y x) ↦
      h.2 ▸ (spec x h.1).1)
    nodup := List.nodup_reverse.mpr (facts v).1 }
  refine ⟨⟨paths,?_,?_,?_,?_,E,fun v ↦ List.isChain_reverse.mpr (facts v).2.2.2.1,?_⟩⟩
  · intro v
    apply Option.some.inj
    change some ((paths v).verts.head _) = _
    rw [← List.head?_eq_some_head (paths v).nonempty]
    simpa [paths] using (facts v).2.1
  · intro v
    apply Option.some.inj
    change some ((paths v).verts.getLast _) = _
    rw [← List.getLast?_eq_some_getLast (paths v).nonempty]
    simpa [paths] using self v
  · intro v p hs ht
    have trip := steps_of_walk p.toDirWalk
    change Steps D p.start (p.verts.length-1) p.finish at trip
    rw [hs,ht] at trip
    have lb := least trip
    change (L v).reverse.length ≤ p.verts.length
    rw [List.length_reverse,(facts v).2.2.1]
    have pos := List.length_pos_iff.mpr p.nonempty
    omega
  · intro v w mem
    have h := ((facts w).2.2.2.2 v (List.mem_reverse.mp mem)).2
    obtain ⟨l,hl⟩ := h
    exact ⟨l.reverse,by simp only [paths,← hl,List.reverse_append]⟩
  · rintro x y ⟨ne,rfl⟩
    have lx : (L (pred y)).reverse.getLast? = some (pred y) := by simp [self]
    obtain ⟨s,hs⟩ := List.getLast?_eq_some_iff.mp lx
    change (_,_) ∈ ((L y).reverse.zip (L y).reverse.tail)
    rw [step ne,List.reverse_cons,hs]
    clear hs
    generalize pred y = v
    induction s with
    | nil => simp
    | cons w s ih => cases s <;> exact List.mem_cons_of_mem _ ih

private theorem Routes.contains {r : V} (R : Routes D r) : ShortestTreeContains D R.edge :=
  ⟨r,R.path,fun v ↦ ⟨R.source v,R.target v,R.shortest v⟩,R.consistent,R.uses⟩

private theorem shortest_mono {E F : V → V → Prop} (h : ShortestTreeContains D E)
    (sub : ∀ x y, F x y → E x y) : ShortestTreeContains D F := by
  obtain ⟨r,p,ends,pref,used⟩ := h
  exact ⟨r,p,ends,pref,fun x y f ↦ used x y (sub x y f)⟩

private structure Fork {K : Type*} (G : Digraph V) (r : V) (port : K → V) where
  hub : V
  stem : DirPath G
  twig : K → DirPath G
  stemEnds : stem.start = r ∧ stem.finish = hub
  twigEnds : ∀ k, (twig k).start = hub ∧ (twig k).finish = port k
  stemMeet : ∀ k v, v ∈ stem.verts → v ∈ (twig k).verts → v = hub
  twigMeet : ∀ k j, k ≠ j → ∀ v, v ∈ (twig k).verts → v ∈ (twig j).verts → v = hub
  edge : V → V → Prop
  cert : ShortestTreeContains G edge
  stemChain : stem.verts.IsChain edge
  twigChain : ∀ k, (twig k).verts.IsChain edge

/-- The longest prefix shared by all tips ends at the fork. There are at most two tips, so
any later vertex shared by two distinct limbs would also extend the common prefix. -/
private theorem make_fork [Fintype V] [DecidableEq V] {K : Type*} (r : V) (port : K → V)
    (two : ∀ k j : K, k ≠ j → ∀ h, h = k ∨ h = j)
    (connected : ∀ v, Reach D r v) : Nonempty (Fork D r port) := by
  classical
  obtain ⟨R⟩ := routes_exist r connected
  let F := Finset.univ.filter fun v ↦ ∀ k, v ∈ (R.path (port k)).verts
  have mf (v : V) : v ∈ F ↔ ∀ k, v ∈ (R.path (port k)).verts := by simp [F]
  have hr : r ∈ F := (mf _).mpr fun k ↦ by
    have h : (R.path (port k)).start ∈ (R.path (port k)).verts := List.head_mem _
    rwa [R.source] at h
  obtain ⟨z,hz,deep⟩ := F.exists_max_image (fun v ↦ (R.path v).verts.length) ⟨r,hr⟩
  have pre (k : K) := R.consistent z _ ((mf z).mp hz k)
  choose tail ht using pre
  let S := R.path z
  have split (k : K) : (R.path (port k)).verts = S.verts ++ tail k := (ht k).symm
  have frame : S.verts.dropLast ++ [z] = S.verts := R.target z ▸ List.dropLast_append_getLast _
  have whole (k : K) : S.verts.dropLast ++ z :: tail k = (R.path (port k)).verts := by
    rw [split,← frame, List.append_assoc,List.singleton_append]
    simp
  have suf (k : K) : (z :: tail k).IsSuffix (R.path (port k)).verts := ⟨_,whole k⟩
  let twig (k : K) : DirPath D := {
    verts := z :: tail k
    nonempty := by simp
    chain := (R.path _).chain.suffix (suf k)
    nodup := (R.path _).nodup.sublist (suf k).sublist }
  have sep (k : K) {w} (hw : w ∈ S.verts) (h : w ∈ tail k) : False := by
    have nd := (R.path (port k)).nodup
    rw [split,List.nodup_append] at nd
    exact nd.2.2 w hw w h rfl
  refine ⟨⟨z,S,twig,⟨R.source z,R.target z⟩,?_,?_,?_,R.edge,R.contains,R.follows z,
    fun k ↦ (R.follows _).suffix (suf k)⟩⟩
  · intro k
    refine ⟨rfl,?_⟩
    have eq : (z :: tail k).getLast? = (R.path (port k)).verts.getLast? := by
      rw [← whole k,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z (tail k))]
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil z (tail k)),
      List.getLast?_eq_some_getLast (R.path (port k)).nonempty] at eq
    exact (Option.some.inj eq).trans (R.target _)
  · intro k w hw ht
    exact (List.mem_cons.mp ht).resolve_right (sep k hw)
  · intro k j ne w hk hj
    by_contra wz
    have htail := (List.mem_cons.mp hk).resolve_left wz
    have wmem (i : K) : w ∈ (R.path (port i)).verts := by
      rcases two k j ne i with rfl | rfl
      · exact (suf _).sublist.subset hk
      · exact (suf _).sublist.subset hj
    have shorter := deep w ((mf _).mpr wmem)
    have prior : (R.path w).verts.IsPrefix S.verts :=
      List.prefix_of_prefix_length_le (R.consistent _ _ (wmem k)) ⟨_,ht k⟩ shorter
    have hw : (R.path w).finish ∈ (R.path w).verts := List.getLast_mem _
    rw [R.target] at hw
    exact sep k (prior.sublist.subset hw) htail

private abbrev Two (I : Type*) := ∀ i j : I, i ≠ j → ∀ k, k = i ∨ k = j

private structure Hub {I O : Type*} (G : Digraph V) (enter : I → V) (exit : O → V) where
  center : V
  arrival : I → DirPath G
  departure : O → DirPath G
  incEnds : ∀ i, (arrival i).start = enter i ∧ (arrival i).finish = center
  outEnds : ∀ o, (departure o).start = center ∧ (departure o).finish = exit o
  incMeet : ∀ i j, i ≠ j → ∀ w, w ∈ (arrival i).verts → w ∈ (arrival j).verts → w = center
  outMeet : ∀ i j, i ≠ j → ∀ w, w ∈ (departure i).verts → w ∈ (departure j).verts → w = center
  crossMeet : ∀ i o w, w ∈ (arrival i).verts → w ∈ (departure o).verts → w = center
  edge : V → V → Prop
  cert : ShortestTreeContains G edge ∨ ShortestTreeContains (opp G) (fun x y ↦ edge y x)
  incChain : ∀ i, (arrival i).verts.IsChain edge
  outChain : ∀ o, (departure o).verts.IsChain edge

private theorem forward_hub [Fintype V] [DecidableEq V] {I O : Type*} [Nonempty V]
    (enter : I → V) (exit : O → V) (single : Subsingleton I) (two : Two O)
    (strong : ∀ x y, Reach D x y) : Nonempty (Hub D enter exit) := by
  classical
  let r := if h : Nonempty I then enter (Classical.choice h) else Classical.choice ‹Nonempty V›
  obtain ⟨f⟩ := make_fork r exit two (strong r)
  refine ⟨⟨f.hub,fun _ ↦ f.stem,f.twig,?_,f.twigEnds,?_,f.twigMeet,?_,f.edge,
    Or.inl f.cert,fun _ ↦ f.stemChain,f.twigChain⟩⟩
  · intro i
    refine ⟨f.stemEnds.1.trans ?_,f.stemEnds.2⟩
    simp only [r,dite_eq_left (show Nonempty I from ⟨i⟩)]
    exact congrArg enter (single.elim ..)
  · intro i j ne
    exact (ne (single.elim ..)).elim
  · exact fun _ ↦ f.stemMeet

private def reverse_path (p : DirPath D) : DirPath (opp D) where
  verts := p.verts.reverse
  nonempty := by simpa using p.nonempty
  chain := List.isChain_reverse.mpr p.chain
  nodup := List.nodup_reverse.mpr p.nodup

private theorem reverse_ends (p : DirPath D) :
    (reverse_path p).start = p.finish ∧ (reverse_path p).finish = p.start := by
  simp [reverse_path,DirWalk.start,DirWalk.finish]

private def flip_hub {I O : Type*} {enter : I → V} {exit : O → V}
    (h : Hub (opp D) exit enter) : Hub D enter exit where
  center := h.center
  arrival i := reverse_path (h.departure i)
  departure o := reverse_path (h.arrival o)
  incEnds i := ⟨(reverse_ends _).1.trans (h.outEnds i).2,(reverse_ends _).2.trans (h.outEnds i).1⟩
  outEnds o := ⟨(reverse_ends _).1.trans (h.incEnds o).2,(reverse_ends _).2.trans (h.incEnds o).1⟩
  incMeet i j ne w a b := h.outMeet i j ne w (List.mem_reverse.mp a) (List.mem_reverse.mp b)
  outMeet i j ne w a b := h.incMeet i j ne w (List.mem_reverse.mp a) (List.mem_reverse.mp b)
  crossMeet i o w a b := h.crossMeet o i w (List.mem_reverse.mp b) (List.mem_reverse.mp a)
  edge x y := h.edge y x
  cert := h.cert.symm
  incChain i := List.isChain_reverse.mpr (h.outChain i)
  outChain i := List.isChain_reverse.mpr (h.incChain i)

private abbrev Cross (q : ℕ) := Fin q × Fin (2*q)
variable {U : Type*}

private theorem ringCases {n a b : ℕ} (ha : a < n) (h : b = (a+1)%n) :
    (a+1 < n ∧ b = a+1) ∨ (a+1 = n ∧ b = 0) := by
  rcases lt_or_ge (a+1) n with lt | ge
  · exact Or.inl ⟨lt,h.trans (Nat.mod_eq_of_lt lt)⟩
  · have eq : a+1=n := by omega
    exact Or.inr ⟨eq, by simpa [eq] using h⟩
private structure InputBound (G : Digraph U) : Prop where
  two : ∀ {a b c d}, G.Adj a d → G.Adj b d → a ≠ b → G.Adj c d → c = a ∨ c = b
  fork : ∀ {a b c d f}, G.Adj a c → G.Adj b c → a ≠ b → G.Adj c d → G.Adj c f → d = f
private def Ring {q : ℕ} (x y : Cross q) : Prop :=
  x.1 = y.1 ∧ y.2.val = (x.2.val+1)%(2*q)

private def Spoke {q : ℕ} (x y : Cross q) : Prop :=
  x.2 = y.2 ∧ ((x.2.val%2=0 ∧ x.1.val+1=y.1.val) ∨ (x.2.val%2=1 ∧ y.1.val+1=x.1.val))

private def Split {q : ℕ} (x y : WallVert q) : Prop := x.1=y.1 ∧ x.2.val+1 = y.2.val

private def External {q : ℕ} (R : Cross q → Cross q → Prop) (x y : WallVert q) : Prop :=
  R x.1 y.1 ∧ x = outNail x.1 ∧ y = inNail y.1

private def ForwardUnique {T : Type*} (R : T → T → Prop) := ∀ {x y z}, R x y → R x z → y = z
private def BackUnique {T : Type*} (R : T → T → Prop) := ∀ {x y z}, R x z → R y z → x = y

private theorem ext_nails {q} {x y : WallVert q} (c : x.1=y.1) (h : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨a,i⟩; rcases y with ⟨b,j⟩
  cases c
  exact congrArg _ (Fin.ext h)

private theorem split_unique {q} : ForwardUnique (@Split q) ∧ BackUnique (@Split q) := by
  constructor
  · intro x y z h k
    exact ext_nails (h.1.symm.trans k.1) (h.2.symm.trans k.2)
  · intro x y z h k
    exact ext_nails (h.1.trans k.1.symm) (by have := h.2; have := k.2; omega)

private theorem ring_unique {q} : ForwardUnique (@Ring q) ∧ BackUnique (@Ring q) := by
  constructor
  · intro x y z h k
    exact Prod.ext (h.1.symm.trans k.1) (Fin.ext (h.2.trans k.2.symm))
  · intro x y z h k
    refine Prod.ext (h.1.trans k.1.symm) (Fin.ext ?_)
    rcases ringCases x.2.isLt h.2 with ⟨_,a⟩ | ⟨a,b⟩ <;>
      rcases ringCases y.2.isLt k.2 with ⟨_,a'⟩ | ⟨a',b'⟩ <;> omega

private theorem spoke_unique {q} : ForwardUnique (@Spoke q) ∧ BackUnique (@Spoke q) := by
  constructor
  · intro x y z h k
    refine Prod.ext (Fin.ext ?_) (h.1.symm.trans k.1)
    rcases h.2 with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases k.2 with ⟨c,d⟩ | ⟨c,d⟩ <;> omega
  · intro x y z h k
    refine Prod.ext (Fin.ext ?_) (h.1.trans k.1.symm)
    have eq := congrArg Fin.val (h.1.trans k.1.symm)
    rcases h.2 with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases k.2 with ⟨c,d⟩ | ⟨c,d⟩ <;> omega

private theorem external_unique {q} {R : Cross q → Cross q → Prop}
    (h : ForwardUnique R ∧ BackUnique R) : ForwardUnique (External R) ∧ BackUnique (External R) := by
  constructor
  · intro x y z e f
    exact e.2.2.trans ((congrArg inNail (h.1 e.1 f.1)).trans f.2.2.symm)
  · intro x y z e f
    exact e.2.1.trans ((congrArg outNail (h.2 e.1 f.1)).trans f.2.1.symm)

private theorem split_out {q} {R : Cross q → Cross q → Prop} {x y z} (s : Split x y)
    (e : External R x z) : False := by
  have high := congrArg (fun v : WallVert q ↦ v.2.val) e.2.1
  change x.2.val = lastHalf x.1.1 at high
  have eq := congrArg (fun c : Cross q ↦ lastHalf c.1) s.1
  have := y.2.isLt
  have := s.2
  omega

private theorem split_in {q} {R : Cross q → Cross q → Prop} {x y z} (s : Split x y)
    (e : External R z y) : False := by
  have low := congrArg (fun v : WallVert q ↦ v.2.val) e.2.2
  change y.2.val = 0 at low
  have := s.2
  omega

private abbrev Rim {q} (x y : WallVert q) := Split x y ∨ External Ring x y

private theorem rim_unique {q} : ForwardUnique (@Rim q) ∧ BackUnique (@Rim q) := by
  constructor
  · rintro x y z (h|h) (k|k)
    · exact split_unique.1 h k
    · exact (split_out h k).elim
    · exact (split_out k h).elim
    · exact (external_unique ring_unique).1 h k
  · rintro x y z (h|h) (k|k)
    · exact split_unique.2 h k
    · exact (split_in h k).elim
    · exact (split_in k h).elim
    · exact (external_unique ring_unique).2 h k

private theorem radial_ends {q} {x y z : WallVert q} (e : External Spoke x y)
    (f : External Spoke y z) : False := by
  have lo := congrArg (fun v : WallVert q ↦ v.2.val) e.2.2
  have hi := congrArg (fun v : WallVert q ↦ v.2.val) f.2.1
  change y.2.val = 0 at lo
  change y.2.val = lastHalf y.1.1 at hi
  have cy := congrArg Fin.val e.1.1
  have hz := z.1.1.isLt
  have hx := x.1.1.isLt
  unfold lastHalf at hi
  rcases e.1.2 with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases f.1.2 with ⟨c,d⟩ | ⟨c,d⟩ <;>
    split at hi <;> omega

private theorem rim_or_radial {q} {x y : WallVert q} (e : (CylindricalWall q).Adj x y) :
    Rim x y ∨ External Spoke x y := by
  rcases e with s | ⟨r|t,h,k⟩
  · exact Or.inl (Or.inl s)
  · exact Or.inl (Or.inr ⟨r,h,k⟩)
  · exact Or.inr ⟨t,h,k⟩

private theorem degree_of_matches {G : Digraph U} {R T : U → U → Prop}
    (split : ∀ {x y}, G.Adj x y → R x y ∨ T x y)
    (rin : BackUnique R) (tin : BackUnique T) (rout : ForwardUnique R)
    (stop : ∀ {x y z}, T x y → T y z → False) : InputBound G where
  two := by
    intro a b c d ea eb ne ec
    rcases split ea with ha|ha <;> rcases split eb with hb|hb
    · exact (ne (rin ha hb)).elim
    · exact (split ec).imp (fun h ↦ rin h ha) (fun h ↦ tin h hb)
    · exact (split ec).symm.imp (fun h ↦ tin h ha) (fun h ↦ rin h hb)
    · exact (ne (tin ha hb)).elim
  fork := by
    intro a b c d f ea eb ne ed ef
    have radial : ∃ x, T x c := by
      rcases split ea with ha|ha <;> rcases split eb with hb|hb
      · exact (ne (rin ha hb)).elim
      · exact ⟨_,hb⟩
      · exact ⟨_,ha⟩
      · exact ⟨_,ha⟩
    exact rout ((split ed).resolve_right (stop radial.choose_spec))
      ((split ef).resolve_right (stop radial.choose_spec))

private theorem wall_degree (q : ℕ) : InputBound (CylindricalWall q) ∧
    InputBound (opp (CylindricalWall q)) :=
  ⟨degree_of_matches (fun h ↦ rim_or_radial h) rim_unique.2 (external_unique spoke_unique).2
      rim_unique.1 (fun e f ↦ radial_ends e f),
   degree_of_matches (R := fun x y ↦ Rim y x) (T := fun x y ↦ External Spoke y x)
      (fun h ↦ rim_or_radial h) (fun h k ↦ rim_unique.1 h k)
      (fun h k ↦ (external_unique spoke_unique).1 h k) (fun h k ↦ rim_unique.2 h k)
      (fun e f ↦ radial_ends f e)⟩

private theorem at_arc (P : DirWalk D) (k : ℕ) (hk : k+1 < P.verts.length) :
    P.HasArc P.verts[k] P.verts[k+1] := by
  have h : k < (P.verts.zip P.verts.tail).length := by
    simp only [List.length_zip, List.length_tail, lt_min_iff]
    omega
  simpa only [DirWalk.HasArc, List.getElem_zip, List.getElem_tail] using List.getElem_mem h

private theorem arc_adj {P : DirWalk D} {x y : V} (h : P.HasArc x y) : D.Adj x y := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  change i < (P.verts.zip P.verts.tail).length at hi
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
  simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  exact List.isChain_iff_getElem.mp P.chain i (by omega)
private abbrev pos [DecidableEq V] (P : DirPath D) (v : V) := P.verts.idxOf v

private theorem pos_get [DecidableEq V] (P : DirPath D) (a : Fin P.verts.length) :
    pos P (P.verts.get a) = a := List.get_idxOf P.nodup a

private theorem start_pos [DecidableEq V] (P : DirPath D) : pos P P.start = 0 := by
  simpa [DirWalk.start, List.head_eq_getElem] using
    pos_get P ⟨0, List.length_pos_iff.mpr P.nonempty⟩

private theorem finish_pos [DecidableEq V] (P : DirPath D) :
    pos P P.finish = P.verts.length - 1 := by
  have hp := List.length_pos_iff.mpr P.nonempty
  simpa [DirWalk.finish, List.getLast_eq_getElem] using
    pos_get P ⟨P.verts.length-1, by omega⟩

private theorem arc_pos [DecidableEq V] {P : DirPath D} {x y : V}
    (h : P.toDirWalk.HasArc x y) :
    x ∈ P.verts ∧ y ∈ P.verts ∧ pos P y = pos P x + 1 := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  change i < (P.verts.zip P.verts.tail).length at hi
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
  have hnext : i + 1 < P.verts.length := by omega
  simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨List.getElem_mem hi.1, List.getElem_mem hnext,
    (pos_get P ⟨i+1, hnext⟩).trans (congrArg (·+1) (pos_get P ⟨i,hi.1⟩)).symm⟩

private theorem unique_ports [DecidableEq V] (p : DirPath D) {x y z : V} :
    (p.toDirWalk.HasArc x z → p.toDirWalk.HasArc y z → x = y) ∧
    (p.toDirWalk.HasArc z x → p.toDirWalk.HasArc z y → x = y) := by
  constructor <;> intro a b
  · obtain ⟨hx,_,s⟩ := arc_pos a
    obtain ⟨_,_,t⟩ := arc_pos b
    exact (List.idxOf_inj hx).mp (show pos p x = pos p y by omega)
  · obtain ⟨_,hx,s⟩ := arc_pos a
    obtain ⟨_,_,t⟩ := arc_pos b
    exact (List.idxOf_inj hx).mp (s.trans t.symm)

private abbrev WallArc (q : ℕ) :=
  {p : WallVert q × WallVert q // (CylindricalWall q).Adj p.1 p.2}
private abbrev Arrival {q} (a : WallVert q) := {e : WallArc q // e.val.2 = a}
private abbrev Departure {q} (a : WallVert q) := {e : WallArc q // e.val.1 = a}

private theorem incidence_bound {q} (t : WallVert q) :
    (Subsingleton (Arrival t) ∧ Two (Departure t)) ∨
    (Subsingleton (Departure t) ∧ Two (Arrival t)) := by
  let src (e : Arrival t) := e.val.val.1
  let dst (e : Departure t) := e.val.val.2
  have inc (e : Arrival t) : (CylindricalWall q).Adj (src e) t := e.property ▸ e.val.property
  have out (e : Departure t) : (CylindricalWall q).Adj t (dst e) := e.property ▸ e.val.property
  have injI : Function.Injective src := fun e f eq ↦
    Subtype.ext (Subtype.ext (Prod.ext eq (e.property.trans f.property.symm)))
  have injO : Function.Injective dst := fun e f eq ↦
    Subtype.ext (Subtype.ext (Prod.ext (e.property.trans f.property.symm) eq))
  have deg := wall_degree q
  by_cases single : Subsingleton (Arrival t)
  · exact Or.inl ⟨single,fun i j ne h ↦ ((deg.2.two (out i) (out j)
      (injO.ne ne) (out h))).imp (fun eq ↦ injO eq) (fun eq ↦ injO eq)⟩
  · obtain ⟨i,j,ne⟩ : ∃ i j : Arrival t, i ≠ j := by
      by_contra! same
      exact single ⟨same⟩
    exact Or.inr ⟨⟨fun e f ↦ injO (deg.1.fork (inc i) (inc j) (injI.ne ne) (out e) (out f))⟩,
      fun e f h k ↦ (deg.1.two (inc e) (inc f) (injI.ne h) (inc k)).imp (fun eq ↦ injI eq) (fun eq ↦ injI eq)⟩

private def induced (D : Digraph V) (B : Finset V) : Digraph B :=
  ⟨fun x y ↦ D.Adj x.val y.val⟩

private theorem induced_reach {B : Finset V} (strong : SimpleIsStronglyConnectedSet D B) (x y : B) :
    Reach (induced D B) x y := by
  obtain ⟨p,first,last,inside⟩ := strong.2 x x.property y y.property
  have ch : p.verts.IsChain (fun v w ↦ v ∈ B ∧ D.Adj v w) :=
    p.chain.imp_of_mem_imp fun v _ hv _ arc ↦ ⟨inside v hv,arc⟩
  have go := ch.induction (fun w ↦ ∀ hw : w ∈ B, Reach (induced D B) x ⟨w,hw⟩) p.verts
    (fun _ _ edge prev _ ↦ (prev edge.1).tail edge.2)
    (fun _ hw ↦ (show x = ⟨p.start,hw⟩ from Subtype.ext first.symm) ▸ Relation.ReflTransGen.refl)
  have hy := go p.finish (List.getLast_mem _) (inside _ (List.getLast_mem _))
  exact (show (⟨p.finish,_⟩ : B) = y from Subtype.ext last) ▸ hy

private theorem opp_reach {x y : V} (p : Reach D x y) : Reach (opp D) y x := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.head e

private abbrev arcP {A : Type*} {q} {G : Digraph A} (W : WallSubdivision G q) (e : WallArc q) :=
  W.arcPath e.property

private structure Ports {P : Finset (Finset V)} {q} (W : WallSubdivision (quotientDigraph D P).val q) where
  entry : WallArc q → (B : P) → B.val
  leave : WallArc q → (B : P) → B.val
  joins : ∀ e A B, (arcP W e).toDirWalk.HasArc A B → D.Adj (leave e A).val (entry e B).val

private noncomputable def selectOne {A : Type*} (R : A → Prop) (default : A) : A :=
  if h : ∃ a, R a then h.choose else default

private theorem select_eq {A : Type*} {R : A → Prop} {a default : A} (h : R a)
    (uniq : ∀ x, R x → x = a) : selectOne R default = a := by
  have ex : ∃ x, R x := ⟨a,h⟩
  simpa only [selectOne,dite_eq_left ex] using uniq ex.choose ex.choose_spec

private theorem build_ports {P : Finset (Finset V)} {q} (W : WallSubdivision (quotientDigraph D P).val q)
    (ne : ∀ B : P, B.val.Nonempty) : Nonempty (Ports W) := by
  classical
  have wires (A B : P) : ∃ x : A.val, ∃ y : B.val,
      (quotientDigraph D P).val.Adj A B → D.Adj x.val y.val := by
    by_cases arc : (quotientDigraph D P).val.Adj A B
    · obtain ⟨_,x,hx,y,hy,adj⟩ := arc
      exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun _ ↦ adj⟩
    · exact ⟨⟨(ne A).choose,(ne A).choose_spec⟩,⟨(ne B).choose,(ne B).choose_spec⟩,
        fun h ↦ (arc h).elim⟩
  choose tail tip wire using wires
  let before (e : WallArc q) (B : P) := selectOne (fun A ↦ (arcP W e).toDirWalk.HasArc A B) B
  let after (e : WallArc q) (A : P) := selectOne (fun B ↦ (arcP W e).toDirWalk.HasArc A B) A
  refine ⟨⟨fun e B ↦ tip (before e B) B,fun e A ↦ tail A (after e A),?_⟩⟩
  intro e A B arc
  have pre : before e B = A := select_eq arc fun _ h ↦ (unique_ports _).1 h arc
  have post : after e A = B := select_eq arc fun _ h ↦ (unique_ports _).2 h arc
  rw [pre,post]
  exact wire A B (arc_adj arc)

private def point (D : Digraph V) (x : V) : DirPath D := ⟨⟨[x],by simp,by simp⟩,by simp⟩

private theorem distinct_ends (p : DirPath D) (len : 2 ≤ p.verts.length) :
    p.start ≠ p.finish := by
  have nd := p.nodup
  rw [path_frame p len,List.nodup_cons] at nd
  exact fun eq ↦ nd.1 (List.mem_append_right _ (List.mem_singleton.mpr eq))

private theorem inner_ne (p : DirPath D) (len : 2 ≤ p.verts.length) {v : V}
    (inside : v ∈ p.verts.tail.dropLast) : v ≠ p.start ∧ v ≠ p.finish := by
  have nd := p.nodup
  rw [path_frame p len,List.nodup_cons,List.nodup_append] at nd
  exact ⟨fun eq ↦ nd.1 (List.mem_append_left _ (eq ▸ inside)),
    fun eq ↦ nd.2.2.2 v inside p.finish (by simp) eq⟩

private theorem arc_distinct {q} {A : Type*} {G : Digraph A} (W : WallSubdivision G q)
    (e : WallArc q) : e.val.1 ≠ e.val.2 := by
  have h := distinct_ends _ (W.positiveLength e.property)
  rw [(W.endpoints e.property).1,(W.endpoints e.property).2] at h
  exact fun eq ↦ h (congrArg W.branch eq)

private structure Chunk {P : Finset (Finset V)} {q}
    {W : WallSubdivision (quotientDigraph D P).val q} (ports : Ports W) (B : P) where
  root : B.val
  path : WallArc q → DirPath (induced D B.val)
  startAt : ∀ e, B ∈ (arcP W e).verts →
    (path e).start = if B = W.branch e.val.1 then root else ports.entry e B
  finishAt : ∀ e, B ∈ (arcP W e).verts →
    (path e).finish = if B = W.branch e.val.2 then root else ports.leave e B
  meet : ∀ e f, e ≠ f → B ∈ (arcP W e).verts → B ∈ (arcP W f).verts →
    ∀ v, v ∈ (path e).verts → v ∈ (path f).verts → v = root
  edge : B.val → B.val → Prop
  cert : ShortestTreeContains (induced D B.val) edge ∨
    ShortestTreeContains (opp (induced D B.val)) (fun x y ↦ edge y x)
  follows : ∀ e, (path e).verts.IsChain edge

/-- At a wall branch use the subcubic degree bound to choose the orientation of a fork.
An internal quotient part occurs on just one wall arc and needs a single shortest path. -/
private theorem chunks_exist {P : Finset (Finset V)} {q}
    {W : WallSubdivision (quotientDigraph D P).val q}
    (ports : Ports W) (B : P) (strong : SimpleIsStronglyConnectedSet D B.val) :
    Nonempty (Chunk ports B) := by
  classical
  let G := induced D B.val
  let base : B.val := ⟨strong.1.choose,strong.1.choose_spec⟩
  let : Nonempty B.val := ⟨base⟩
  have conn (x y : B.val) : Reach G x y := induced_reach strong x y
  by_cases nail : ∃ t, W.branch t = B
  · obtain ⟨t,bt⟩ := nail
    let incoming (e : Arrival t) := ports.entry e.val B
    let outgoing (e : Departure t) := ports.leave e.val B
    have hub : Nonempty (Hub G incoming outgoing) := by
      rcases incidence_bound t with ⟨a,b⟩ | ⟨a,b⟩
      · exact forward_hub incoming outgoing a b conn
      · obtain ⟨h⟩ := forward_hub outgoing incoming a b (fun x y ↦ opp_reach (conn y x))
        exact ⟨flip_hub h⟩
    obtain ⟨H⟩ := hub
    let block (e : WallArc q) := if o : e.val.1 = t then H.departure ⟨e,o⟩
      else if i : e.val.2 = t then H.arrival ⟨e,i⟩ else point G H.center
    have loc (e : WallArc q) (h : B ∈ (arcP W e).verts) : e.val.1 = t ∨ e.val.2 = t := by
      rcases incident_cases W e.property h with eq|eq|inner
      · exact Or.inl (W.branch.injective (bt.trans eq)).symm
      · exact Or.inr (W.branch.injective (bt.trans eq)).symm
      · exact (W.avoidsBranch e.property t (bt ▸ inner)).elim
    have eqn (x : WallVert q) : B = W.branch x ↔ x = t := by
      rw [← bt,W.branch.injective.eq_iff,eq_comm]
    refine ⟨⟨H.center,block,?_,?_,?_,H.edge,H.cert,?_⟩⟩
    · intro e h
      rcases loc e h with o|i
      · simpa only [block,dite_eq_left o,eqn,ite_eq_left o] using (H.outEnds ⟨e,o⟩).1
      · have n : e.val.1 ≠ t := fun o ↦ arc_distinct W e (o.trans i.symm)
        simpa only [block,dite_eq_right n,dite_eq_left i,eqn,ite_eq_right n,incoming] using
          (H.incEnds ⟨e,i⟩).1
    · intro e h
      rcases loc e h with o|i
      · have n : e.val.2 ≠ t := fun i ↦ arc_distinct W e (o.trans i.symm)
        simpa only [block,dite_eq_left o,eqn,ite_eq_right n,outgoing] using (H.outEnds ⟨e,o⟩).2
      · have n : e.val.1 ≠ t := fun o ↦ arc_distinct W e (o.trans i.symm)
        simpa only [block,dite_eq_right n,dite_eq_left i,eqn,ite_eq_left i] using (H.incEnds ⟨e,i⟩).2
    · intro e f ne he hf v ve vf
      by_cases eo : e.val.1 = t <;> by_cases fo : f.val.1 = t
      · exact H.outMeet ⟨e,eo⟩ ⟨f,fo⟩ (fun eq ↦ ne (congrArg Subtype.val eq)) v
          (by simpa [block,eo] using ve) (by simpa [block,fo] using vf)
      · have fi := (loc f hf).resolve_left fo
        exact H.crossMeet ⟨f,fi⟩ ⟨e,eo⟩ v (by simpa [block,fo,fi] using vf)
          (by simpa [block,eo] using ve)
      · have ei := (loc e he).resolve_left eo
        exact H.crossMeet ⟨e,ei⟩ ⟨f,fo⟩ v (by simpa [block,eo,ei] using ve)
          (by simpa [block,fo] using vf)
      · have ei := (loc e he).resolve_left eo
        have fi := (loc f hf).resolve_left fo
        exact H.incMeet ⟨e,ei⟩ ⟨f,fi⟩ (fun eq ↦ ne (congrArg Subtype.val eq)) v
          (by simpa [block,eo,ei] using ve) (by simpa [block,fo,fi] using vf)
    · intro e
      dsimp only [block]
      split
      · apply H.outChain
      · split
        · apply H.incChain
        · exact List.isChain_singleton _
  · have diff (t) : B ≠ W.branch t := fun eq ↦ nail ⟨t,eq.symm⟩
    have mid (e : WallArc q) (h : B ∈ (arcP W e).verts) :
        B ∈ (arcP W e).verts.tail.dropLast :=
      ((incident_cases W e.property h).resolve_left (diff _)).resolve_left (diff _)
    have uniq (e f : WallArc q) (h : B ∈ (arcP W e).verts) (k : B ∈ (arcP W f).verts) : e = f := by
      by_contra ne
      exact W.disjointInteriors e.property f.property (fun eq ↦ ne (Subtype.ext eq)) (mid e h) (mid f k)
    let root := if used : ∃ e : WallArc q, B ∈ (arcP W e).verts
      then ports.entry used.choose B else base
    have entry (e : WallArc q) (h : B ∈ (arcP W e).verts) : root = ports.entry e B := by
      have ex : ∃ e : WallArc q, B ∈ (arcP W e).verts := ⟨e,h⟩
      simp only [root,dite_eq_left ex,uniq _ _ ex.choose_spec h]
    obtain ⟨R⟩ := routes_exist root (conn root)
    exact ⟨⟨root,fun e ↦ R.path (ports.leave e B),
      fun e h ↦ by rw [R.source,ite_eq_right (diff _),entry e h],
      fun e _ ↦ by rw [R.target,ite_eq_right (diff _)],
      fun e f ne he hf ↦ (ne (uniq e f he hf)).elim,R.edge,Or.inl R.contains,
      fun e ↦ R.follows _⟩⟩

private theorem compress_blocks {A : Type*} [DecidableEq A] (f : A → List A)
    (ne : ∀ a, f a ≠ []) (constant : ∀ a x, x ∈ f a → x = a) (l : List A)
    (nd : l.Nodup) : (l.flatMap f).destutter (· ≠ ·) = l := by
  have run (a : A) (xs tail : List A) (same : ∀ x ∈ xs, x = a) :
      (a :: (xs ++ tail)).destutter (· ≠ ·) = (a :: tail).destutter (· ≠ ·) := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      have eq := same b (.head _)
      subst b
      simpa only [List.cons_append,List.destutter_cons_cons,ne_eq,not_true_eq_false,
        ite_false,← List.destutter_cons'] using ih (fun x hx ↦ same x (.tail _ hx))
  have shape (a : A) : ∃ xs, f a = a :: xs ∧ ∀ x ∈ xs, x = a := by
    obtain ⟨h,xs,eq⟩ := List.exists_cons_of_ne_nil (ne a)
    have ea := constant a h (eq ▸ List.mem_cons_self)
    subst h
    exact ⟨xs,eq,fun x hx ↦ constant a x (eq ▸ List.mem_cons_of_mem _ hx)⟩
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨xs,eq,hx⟩ := shape a
    rw [List.flatMap_cons,eq,List.cons_append,run _ _ _ hx]
    cases l with
    | nil => rfl
    | cons b l =>
      obtain ⟨ys,eb,_⟩ := shape b
      have diff : a ≠ b := fun eq ↦ (List.nodup_cons.mp nd).1 (eq ▸ List.mem_cons_self)
      have prev := ih (List.nodup_cons.mp nd).2
      rw [List.flatMap_cons,eb,List.cons_append] at prev ⊢
      simp only [List.destutter_cons_cons,ite_eq_left diff,← List.destutter_cons',prev]

private theorem stitch_blocks {A : Type*} {G : Digraph A} (p : DirPath G)
    (f : A → DirPath D)
    (between : ∀ x y, p.toDirWalk.HasArc x y → D.Adj (f x).finish (f y).start)
    (apart : ∀ x y, x ≠ y → (f x).verts.Disjoint (f y).verts) :
    ∃ path : DirPath D, path.verts = p.verts.flatMap (fun x ↦ (f x).verts) ∧
      path.start = (f p.start).start ∧ path.finish = (f p.finish).finish := by
  let g (x : A) := (f x).verts
  let L := p.verts.map g
  have good : [] ∉ L := by
    intro h
    obtain ⟨x,_,eq⟩ := List.mem_map.mp h
    exact (f x).nonempty eq
  have ne : L.flatten ≠ [] := List.flatten_ne_nil_iff.mpr
    ⟨_,List.mem_map.mpr ⟨p.start,List.head_mem _,rfl⟩,(f p.start).nonempty⟩
  have ch : L.flatten.IsChain D.Adj := by
    apply (List.isChain_flatten good).mpr
    constructor
    · intro z hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact (f a).chain
    · apply List.isChain_iff_getElem.mpr
      intro k hk
      have bound : k+1 < p.verts.length := by simpa only [L,List.length_map] using hk
      have arc := between _ _ (at_arc p.toDirWalk k bound)
      simp only [L,List.getElem_map,g,List.getLast?_eq_some_getLast (f _).nonempty,
        List.head?_eq_some_head (f _).nonempty,Option.mem_some_iff,forall_eq']
      exact arc
  have nd : L.flatten.Nodup := by
    apply List.nodup_flatMap.mpr
    exact ⟨fun x _ ↦ (f x).nodup,p.nodup.imp fun {_ _} h ↦ apart _ _ h⟩
  let path : DirPath D := ⟨⟨L.flatten,ne,ch⟩,nd⟩
  refine ⟨path,rfl,?_,?_⟩
  · change L.flatten.head _ = _
    obtain ⟨a,l,eq⟩ := List.exists_cons_of_ne_nil p.nonempty
    simp [L,eq,List.head_append_of_ne_nil (f a).nonempty,g,DirWalk.start]
  · change L.flatten.getLast _ = _
    have eq : p.verts.dropLast ++ [p.finish] = p.verts := List.dropLast_append_getLast _
    let z := p.finish
    have last : L = p.verts.dropLast.map g ++ [g z] := by
      change p.verts.map g = _
      conv => lhs; rw [← eq]
      simp [z]
    simp only [last,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
    exact List.getLast_append_of_ne_nil _ (f z).nonempty

private theorem port_not_endpoint [DecidableEq V] (p : DirPath D) {x y : V}
    (h : p.toDirWalk.HasArc x y) : x ≠ p.finish ∧ y ≠ p.start := by
  obtain ⟨_,hy,pair⟩ := arc_pos h
  have lt := List.idxOf_lt_length_of_mem hy
  change pos p y < p.verts.length at lt
  constructor
  · intro eq
    rw [eq,finish_pos] at pair
    omega
  · intro eq
    rw [eq,start_pos] at pair
    omega

private structure LiftedArc {P : Finset (Finset V)} {q}
    {W : WallSubdivision (quotientDigraph D P).val q} {ports : Ports W}
    (K : (B : P) → Chunk ports B) (e : WallArc q) where
  path : DirPath D
  verts : path.verts = (arcP W e).verts.flatMap fun B ↦ ((K B).path e).verts.map Subtype.val
  start_eq : path.start = ((K (W.branch e.val.1)).root : V)
  finish_eq : path.finish = ((K (W.branch e.val.2)).root : V)
  used : ∀ (B : P) (x y : B.val), path.toDirWalk.HasArc x.val y.val → (K B).edge x y

private theorem mapped_nonempty {A B : Type*} (f : A → B) {l : List A} (h : l ≠ []) :
    l.map f ≠ [] := by cases l <;> simp_all

/-- Flatten the paths inside successive parts. Interpart arcs join their attachments.
Recording the allowed internal tree edges in the adjacency relation preserves the routing
certificate when the resulting path is viewed in the original graph. -/
private theorem assemble_arc {P : Finset (Finset V)} {q}
    {W : WallSubdivision (quotientDigraph D P).val q} {ports : Ports W}
    (K : (B : P) → Chunk ports B) (part : Parts P) (e : WallArc q) :
    Nonempty (LiftedArc K e) := by
  classical
  let G : Digraph V := ⟨fun x y ↦ D.Adj x y ∧
    ∀ (B : P) (hx : x ∈ B.val) (hy : y ∈ B.val), (K B).edge ⟨x,hx⟩ ⟨y,hy⟩⟩
  have same {A B : P} {x : V} (ha : x ∈ A.val) (hb : x ∈ B.val) : A = B :=
    ((owner_iff part ..).mpr ha).symm.trans ((owner_iff part ..).mpr hb)
  let p (B : P) := (K B).path e
  have internal (B : P) : ((p B).verts.map Subtype.val).IsChain G.Adj := by
    apply (List.isChain_map _).mpr
    apply List.isChain_iff_getElem.mpr
    intro k hk
    have arc := List.isChain_iff_getElem.mp (p B).chain k hk
    have tree := List.isChain_iff_getElem.mp ((K B).follows e) k hk
    refine ⟨arc,?_⟩
    intro C hc _
    obtain rfl := same (p B).verts[k].property hc
    exact tree
  let f (B : P) : DirPath G := {
    verts := (p B).verts.map Subtype.val
    nonempty := mapped_nonempty _ (p B).nonempty
    chain := internal B
    nodup := (p B).nodup.map Subtype.val_injective }
  have hs (B : P) : (f B).start = ((p B).start : V) := by simp only [DirWalk.start,f,List.head_map]
  have ht (B : P) : (f B).finish = ((p B).finish : V) := by simp only [DirWalk.finish,f,List.getLast_map]
  have fromBlock {A : P} {v : V} (h : v ∈ (f A).verts) : v ∈ A.val := by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact w.property
  have apart (A B : P) (diff : A ≠ B) : (f A).verts.Disjoint (f B).verts :=
    fun _ ha hb ↦ diff (same (fromBlock ha) (fromBlock hb))
  have between (A B : P) (arc : (arcP W e).toDirWalk.HasArc A B) :
      G.Adj (f A).finish (f B).start := by
    obtain ⟨na,nb⟩ := port_not_endpoint _ arc
    rw [(W.endpoints e.property).2] at na
    rw [(W.endpoints e.property).1] at nb
    obtain ⟨ha,hb,_⟩ := arc_pos arc
    have ea := (K A).finishAt e ha
    have eb := (K B).startAt e hb
    rw [ite_eq_right na] at ea
    rw [ite_eq_right nb] at eb
    rw [ht,hs]
    dsimp only [p]
    rw [ea,eb]
    refine ⟨ports.joins e A B arc,?_⟩
    intro C hx hy
    exact ((arc_adj arc).1 ((same (ports.leave e A).property hx).trans
      (same hy (ports.entry e B).property))).elim
  obtain ⟨path,verts,first,last⟩ := stitch_blocks (arcP W e) f between apart
  let lifted : DirPath D := ⟨⟨path.verts,path.nonempty,path.chain.imp fun _ _ h ↦ h.1⟩,path.nodup⟩
  refine ⟨⟨lifted,verts,?_,?_,?_⟩⟩
  · have h := List.head_mem (arcP W e).nonempty
    change (arcP W e).start ∈ (arcP W e).verts at h
    rw [(W.endpoints e.property).1] at first h
    have he := (K _).startAt e h
    rw [ite_eq_left rfl] at he
    exact first.trans ((hs _).trans (congrArg Subtype.val he))
  · have h := List.getLast_mem (arcP W e).nonempty
    change (arcP W e).finish ∈ (arcP W e).verts at h
    rw [(W.endpoints e.property).2] at last h
    have he := (K _).finishAt e h
    rw [ite_eq_left rfl] at he
    exact last.trans ((ht _).trans (congrArg Subtype.val he))
  · intro B x y arc
    have good := arc_adj (P := path.toDirWalk) (x := x.val) (y := y.val) arc
    exact good.2 B x.property y.property

/-- Distinct lifted arcs can meet only above a common quotient part. The local fork forces
such an intersection to be the shared branch vertex, and compression recovers each trace. -/
private theorem lift_wall [Fintype V] [DecidableEq V] {P : Finset (Finset V)} {q}
    (U : WallSubdivision (quotientDigraph D P).val q)
    (part : Parts P) (strong : ∀ B : P, SimpleIsStronglyConnectedSet D B.val) :
    ∃ W : WallSubdivision D q, IsWallLift U W := by
  classical
  obtain ⟨ports⟩ := build_ports U (fun B ↦ (strong B).1)
  let K (B : P) := Classical.choice (chunks_exist ports B (strong B))
  let lifted (e : WallArc q) := Classical.choice (assemble_arc K part e)
  let p (e : WallArc q) := (lifted e).path
  let root (B : P) := ((K B).root : V)
  have loc (B : P) : owner part (root B) = B := (owner_iff part ..).mpr (K B).root.property
  have inj : Function.Injective root := fun A B eq ↦
    (loc A).symm.trans ((congrArg (owner part) eq).trans (loc B))
  let branch := U.branch.trans (⟨root,inj⟩ : P ↪ V)
  have start (e : WallArc q) : (p e).start = branch e.val.1 := (lifted e).start_eq
  have stop (e : WallArc q) : (p e).finish = branch e.val.2 := (lifted e).finish_eq
  have len (e : WallArc q) : 2 ≤ (p e).verts.length := by
    have diff := branch.injective.ne (arc_distinct U e)
    have d : (p e).start ≠ (p e).finish := (start e) ▸ (stop e) ▸ diff
    cases h : (p e).verts with
    | nil => exact ((p e).nonempty h).elim
    | cons x l =>
      cases l with
      | nil => exact (d (by simp [DirWalk.start,DirWalk.finish,h])).elim
      | cons => simp
  have origin (e : WallArc q) {v} (hv : v ∈ (p e).verts) :
      owner part v ∈ (arcP U e).verts ∧
        (⟨v,owner_mem part v⟩ : (owner part v).val) ∈ ((K (owner part v)).path e).verts := by
    rw [(lifted e).verts] at hv
    obtain ⟨B,hb,hw⟩ := List.mem_flatMap.mp hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    have eq := (owner_iff part ..).mpr z.property
    have transport (C : P) (eq : C = B) (hc : z.val ∈ C.val) : C ∈ (arcP U e).verts ∧
        (⟨z.val,hc⟩ : C.val) ∈ ((K C).path e).verts := by
      subst C
      exact ⟨hb,hz⟩
    exact transport _ eq _
  have interior_mem (e : WallArc q) {v} (hv : v ∈ (p e).verts.tail.dropLast) :
      v ∈ (p e).verts := List.mem_of_mem_tail ((p e).verts.tail.dropLast_sublist.subset hv)
  have avoids (e : WallArc q) (t : WallVert q) : branch t ∉ (p e).verts.tail.dropLast := by
    intro h
    have inside := (origin e (interior_mem e h)).1
    change owner part (root (U.branch t)) ∈ _ at inside
    rw [loc] at inside
    obtain ⟨ns,nt⟩ := inner_ne _ (len e) h
    rw [start] at ns
    rw [stop] at nt
    rcases incident_cases U e.property inside with eq|eq|mid
    · exact ns (congrArg root eq)
    · exact nt (congrArg root eq)
    · exact U.avoidsBranch e.property t mid
  have disjoint (e f : WallArc q) (diff : e ≠ f) :
      (p e).verts.tail.dropLast.Disjoint (p f).verts.tail.dropLast := by
    intro v he hf
    obtain ⟨be,ve⟩ := origin e (interior_mem e he)
    obtain ⟨bf,vf⟩ := origin f (interior_mem f hf)
    let B := owner part v
    have vr : v = root B := congrArg Subtype.val ((K B).meet e f diff be bf _ ve vf)
    have atNail {t : WallVert q} (eq : B = U.branch t) : False :=
      avoids e t (by have h : v = branch t := vr.trans (congrArg root eq); rwa [← h])
    rcases incident_cases U e.property be with eq|eq|mi
    · exact atNail eq
    · exact atNail eq
    rcases incident_cases U f.property bf with eq|eq|mj
    · exact atNail eq
    · exact atNail eq
    exact U.disjointInteriors e.property f.property (fun eq ↦ diff (Subtype.ext eq)) mi mj
  let W : WallSubdivision D q := {
    branch := branch
    arcPath := fun {a b} h ↦ p ⟨(a,b),h⟩
    endpoints := fun h ↦ ⟨start ⟨_,h⟩,stop ⟨_,h⟩⟩
    positiveLength := fun h ↦ len ⟨_,h⟩
    avoidsBranch := fun h ↦ avoids ⟨_,h⟩
    disjointInteriors := fun e f diff ↦ disjoint ⟨_,e⟩ ⟨_,f⟩ (fun eq ↦ diff (congrArg Subtype.val eq)) }
  refine ⟨W,owner part,owner_iff part,fun c ↦ loc _,?_,?_⟩
  · intro a b h
    let e : WallArc q := ⟨(a,b),h⟩
    let flat (B : P) := (((K B).path e).verts.map Subtype.val).map (owner part)
    have neverEmpty (B : P) : flat B ≠ [] :=
      mapped_nonempty _ (mapped_nonempty _ ((K B).path e).nonempty)
    have constant (B z : P) (hz : z ∈ flat B) : z = B := by
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
      exact (owner_iff part ..).mpr v.property
    change (((p e).verts.map (owner part)).destutter (· ≠ ·)) = (arcP U e).verts
    rw [(lifted e).verts,List.map_flatMap]
    exact compress_blocks flat neverEmpty constant _ (arcP U e).nodup
  · intro B _
    have used (x y : B.val) (u : ∃ (c d : WallVert q) (e : (CylindricalWall q).Adj c d),
        (W.arcPath e).toDirWalk.HasArc x.val y.val) : (K B).edge x y := by
      obtain ⟨c,d,e,h⟩ := u
      exact (lifted ⟨(c,d),e⟩).used B x y h
    exact (K B).cert.imp (fun f ↦ shortest_mono f used)
      (fun f ↦ shortest_mono f (fun x y ↦ used y x))

end GroupOptimization.RootedWall
