import GroupOptimization.DeltaModularIP.Shared.Flaps.Detect
import GroupOptimization.DeltaModularIP.Shared.Surface.Delete

/-! # Pinning in a single flap can only identify pairs of its nodes -/

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

open Relations Device
open scoped Classical

private theorem equal_forms {I : Type} (f g : Form I) (nonzero : f ≠ 0)
    (vanish : ∀ z, g z = 0 → f z = 0) : f = g := by
  have one (u : ZMod 2) (h : u ≠ 0) : u = 1 :=
    (by decide : ∀ v : ZMod 2, v ≠ 0 → v = 1) u h
  have witness : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact nonzero (LinearMap.ext h)
  obtain ⟨x,hx⟩ := witness
  have gx := one (g x) (fun eq ↦ hx (vanish x eq))
  apply LinearMap.ext
  intro z
  by_cases hz : g z = 0
  · exact (vanish z hz).trans hz.symm
  have eq := (one _ hz).trans gx.symm
  have same := vanish (z-x) (by rw [map_sub,eq,sub_self])
  rw [map_sub] at same
  exact (sub_eq_zero.mp same).trans ((one _ hx).trans (one _ hz).symm)

theorem onlyOf (rel : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Scenery in
    ∀ {E C V : Type} (D : Pieces E C V),
      (∀ z : Bits (Port D), input D (fun c x ↦ read D c x z) = z) ∧
      (∀ c, ∀ x ∈ D.nodes c, ∀ h : C → Bits V,
        read D c x (input D h) = h c x + h c (D.root c)) ∧
      (∀ c, ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, ∀ h : C → Bits V,
        pair D c x y (input D h) = h c x + h c y))) (att : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Scenery in
    ∀ {E C V : Type} (D : Pieces E C V) (P : Set E) (z : Bits (Port D)),
      z ∈ attainable (display D) P ↔
      ∃ h, input D h = z ∧ ∀ e ∈ P, h (D.tag e) (D.a e) = h (D.tag e) (D.b e))) (dist : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Scenery in
    ∀ {E C V : Type} (D : Pieces E C V) (c : C),
      ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, x ≠ y →
      pair D c x y ≠ 0 ∧
        ∀ u ∈ D.nodes c, ∀ v ∈ D.nodes c, u ≠ v →
          (pair D c x y = pair D c u v ↔ ({x,y} : Set V) = {u,v}))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Scenery in
    ∀ {E C V : Type} (D : Pieces E C V) (c : C) (g : Form (Port D)),
      Detected (display D) (D.tag ⁻¹' {c}) g →
      ∃ x ∈ D.nodes c, ∃ y ∈ D.nodes c, x ≠ y ∧ pair D c x y = g := by
  rintro E C V D c g ⟨nonzero,P,sub,ker⟩
  obtain ⟨r,rep⟩ := Surface.representatives D.a D.b P
  have collision : ∃ x ∈ D.nodes c, ∃ y ∈ D.nodes c, x ≠ y ∧ r x = r y := by
    by_contra miss
    let j (x : D.nodes c) := r x.val
    have inj : Function.Injective j := by
      intro x y eq
      apply Subtype.ext
      exact by_contra fun ne ↦ miss ⟨x,x.property,y,y.property,ne,eq⟩
    apply nonzero
    apply LinearMap.ext
    intro z
    let v := fun i x ↦ read D i x z
    let w := Function.extend j (fun x ↦ v c x.val) 0
    let h (i : C) (x : V) := if i = c then w (r x) else v i x
    have same (i) (x) (hx : x ∈ D.nodes i) : h i x = v i x := by
      by_cases eq : i = c
      · subst i
        simp only [h,ite_true]
        exact inj.extend_apply (fun x ↦ v c x.val) 0 ⟨x,hx⟩
      exact ite_eq_right eq
    change g z = 0
    rw [← LinearMap.mem_ker,← ker,att D P z]
    refine ⟨h,?_,?_⟩
    · refine Eq.trans ?_ ((rel D).1 z)
      funext i
      exact congrArg₂ (· + ·) (same _ _ i.property.1) (same _ _ (D.mem i.val.1))
    intro e he
    have tag : D.tag e = c := sub he
    simp only [h,ite_eq_left tag,rep.pin e he]
  obtain ⟨x,hx,y,hy,ne,eq⟩ := collision
  refine ⟨x,hx,y,hy,ne,equal_forms _ _ (dist D c x hx y hy ne).1 ?_⟩
  intro z zero
  have mem := LinearMap.mem_ker.mpr zero
  rw [← ker,att D P z] at mem
  obtain ⟨h,rfl,flat⟩ := mem
  have fixed : h c ∘ r = h c := by
    apply rep.preserve
    intro e he
    have tag : D.tag e = c := sub he
    simpa only [tag] using flat e he
  have same := (congrFun fixed x).symm.trans ((congrArg (h c) eq).trans (congrFun fixed y))
  rw [(rel D).2.2 c x hx y hy h,same,CharTwo.add_self_eq_zero]

end GroupOptimization.DeltaModularIP.Shared.Flaps

/-! # Every detected flap form is a node pair -/

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

theorem only :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Device Scenery in
    ∀ {E C V : Type} (D : Pieces E C V) (c : C) (g : Form (Port D)),
      Detected (display D) (D.tag ⁻¹' {c}) g →
      ∃ x ∈ D.nodes c, ∃ y ∈ D.nodes c, x ≠ y ∧ pair D c x y = g := onlyOf relatives attain distinct

end GroupOptimization.DeltaModularIP.Shared.Flaps

/-! # Exact clique lists and compatible products -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Device Scenery

variable {E V C M J I F : Type} {d m n l w t k : ℕ}

theorem allPairsOf (different : (
    ∀ {E C V : Type} (D : Pieces E C V) (c : C),
      ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, x ≠ y →
      pair D c x y ≠ 0 ∧
        ∀ u ∈ D.nodes c, ∀ v ∈ D.nodes c, u ≠ v →
          (pair D c x y = pair D c u v ↔ ({x,y} : Set V) = {u,v}))) (find : (
    ∀ {E C V : Type} (D : Pieces E C V), Joined D →
      ∀ c, ∀ x ∈ D.nodes c, ∀ y ∈ D.nodes c, x ≠ y →
        Detected (display D) (D.tag ⁻¹' {c}) (pair D c x y))) (necessary : (
    ∀ {E C V : Type} (D : Pieces E C V) (c : C) (g : Form (Port D)),
      Detected (display D) (D.tag ⁻¹' {c}) g →
      ∃ x ∈ D.nodes c, ∃ y ∈ D.nodes c, x ≠ y ∧ pair D c x y = g)) :
    ∀ {E C V M : Type} (D : Pieces E C V) (s : M → C) (l r : M → V),
      Joined D → Complete D.nodes s l r → Catalog D.tag (display D) s (links D s l r) := by
  intro E C V M D s l r joined comp
  constructor
  · intro c g
    constructor
    · intro hg
      obtain ⟨x,hx,y,hy,ne,rfl⟩ := necessary D c g hg
      obtain ⟨j,rfl,eq⟩ := comp.all c x hx y hy ne
      obtain ⟨a,b,h⟩ := comp.ends j
      exact ⟨j,rfl,((different D _ _ a _ b h).2 x hx y hy ne).mpr eq⟩
    rintro ⟨j,rfl,rfl⟩
    obtain ⟨a,b,h⟩ := comp.ends j
    exact find D joined _ _ a _ b h
  intro i j eq same
  obtain ⟨a,b,h⟩ := comp.ends i
  obtain ⟨x,y,k⟩ := comp.ends j
  unfold links at same
  rw [← eq] at x y same
  exact comp.unique i j eq (((different D _ _ a _ b h).2 _ x _ y k).mp same)

theorem compatibleRange :
    ∀ {E C V M : Type} (D : Pieces E C V) (s : M → C) (l r : M → V),
      Complete D.nodes s l r → ∀ (x : Bits E) (y : Bits M),
      Compatible D s l r x y ↔
        ∃ v ∈ display D, phys E (Port D) v = x ∧
          LinearMap.pi (links D s l r) (marks E (Port D) v) = y := by
  intro E C V M D s l r comp x y
  have cut (h : C → Bits V) :
      LinearMap.pi (links D s l r) (marks E (Port D) (both D h)) = projected s l r h := by
    funext i
    exact (relatives D).2.2 _ _ (comp.ends i).1 _ (comp.ends i).2.1 h
  constructor
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨_,⟨h,rfl⟩,rfl,cut h⟩
  rintro ⟨_,⟨h,rfl⟩,rfl,eq⟩
  exact ⟨h,rfl,(cut h).symm.trans eq⟩

theorem allPairs :
    ∀ {E C V M : Type} (D : Pieces E C V) (s : M → C) (l r : M → V),
      Joined D → Complete D.nodes s l r → Catalog D.tag (display D) s (links D s l r) := allPairsOf distinct detect only

theorem substitute :
    ∀ {E C V M : Type} [Fintype C] [Fintype V] (D : Pieces E C V)
      (s : M → C) (l r : M → V), Joined D → Complete D.nodes s l r →
      ∀ (U : Space E) (W : Space M),
      (∀ x, x ∈ U ↔ ∃ y ∈ W, Compatible D s l r x y) →
      (∀ y ∈ W, ∃ x, Compatible D s l r x y) → Compression U W := by
  intro E C V M _ _ D s l r joined comp U W source target
  have eq := compatibleRange D s l r comp
  refine ⟨Port D,C,inferInstance,inferInstance,D.tag,owner D,display D,s,links D s l r,
    product D,allPairs D s l r joined comp,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx⟩ := target y hy
    obtain ⟨v,_,_,hv⟩ := (eq x y).mp hx
    exact ⟨_,hv⟩
  ext x
  rw [source]
  constructor
  · rintro ⟨y,hy,ok⟩
    obtain ⟨v,hv,hx,hy'⟩ := (eq x y).mp ok
    exact ⟨v,⟨hv,show LinearMap.pi (links D s l r) (marks E (Port D) v) ∈ W by
      rwa [hy']⟩,hx⟩
  rintro ⟨v,⟨hv,hy⟩,hx⟩
  exact ⟨_,hy,(eq x _).mpr ⟨v,hv,hx,rfl⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Flaps

end

/-! # Adjoining singleton pieces without changing exterior coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

open Relations WallGraph
open scoped Classical

variable {E C V M : Type} {S : Set E} {D : Pieces S C V} {s : M → C} {l r : M → V}
  {u v : V}

private def addSingles (D : Pieces S C V) (u v : V) (ne : u ≠ v) :
    Pieces E (C ⊕ ↥Sᶜ) V where
  tag e := if h : e ∈ S then .inl (D.tag ⟨e,h⟩) else .inr ⟨e,h⟩
  a e := if h : e ∈ S then D.a ⟨e,h⟩ else u
  b e := if h : e ∈ S then D.b ⟨e,h⟩ else v
  nodes := Sum.elim D.nodes (fun _ ↦ {u,v})
  root := Sum.elim D.root (fun _ ↦ u)
  mem := by
    rintro (c|e)
    · exact D.mem c
    exact Set.mem_insert _ _
  small := by
    rintro (c|e)
    · exact D.small c
    change ({u,v} : Set V).ncard ≤ 3
    rw [Set.ncard_pair ne]
    decide

private theorem full_pair {x y : V} (hx : x ∈ ({u,v} : Set V)) (hy : y ∈ ({u,v} : Set V))
    (h : x ≠ y) : ({u,v} : Set V) = {x,y} := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (h rfl).elim
  · rfl
  · exact Set.pair_comm _ _
  exact (h rfl).elim

private theorem add_joined (ne : u ≠ v) (old : Joined D) :
    Joined (addSingles D u v ne) := by
  let B := addSingles D u v ne
  rintro (c|e) x hx y hy diff
  · obtain ⟨T,tied,eq⟩ := old c x hx y hy diff
    refine ⟨T,?_,eq⟩
    intro w onEdges
    apply tied w
    rintro i hi j hj ⟨k,hk,edge⟩
    have mem : k.val ∈ S := k.property
    have tag : D.tag k = c := hk
    refine onEdges i hi j hj ⟨k.val,?_,?_⟩
    · change B.tag k.val = .inl c
      simp [B,addSingles,mem,tag]
    simpa only [Interior.join,addSingles,dite_eq_left mem] using edge
  have pairEq := full_pair (u := u) (v := v) hx hy diff
  refine ⟨{u,v},?_,Set.inter_self _ |>.trans pairEq⟩
  intro w onEdges
  have miss : e.val ∉ S := e.property
  have val : w u = w v := by
    refine onEdges u (by simp) v (by simp) ⟨e.val,?_,Or.inl ?_⟩
    · change B.tag e.val = .inr e
      simp [B,addSingles,miss]
    simp [addSingles,miss]
  intro i hi j hj
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [val]

private theorem add_complete (ne : u ≠ v) (old : Complete D.nodes s l r) :
    Complete (addSingles D u v ne).nodes (Sum.map s (id : ↥Sᶜ → ↥Sᶜ))
      (Sum.elim l fun _ ↦ u) (Sum.elim r fun _ ↦ v) := by
  constructor
  · rintro (j|e)
    · exact old.ends j
    exact ⟨Set.mem_insert _ _,Set.mem_insert_of_mem _ (Set.mem_singleton _),ne⟩
  · rintro (c|e) x hx y hy diff
    · obtain ⟨j,hj,eq⟩ := old.all c x hx y hy diff
      exact ⟨.inl j,congrArg Sum.inl hj,eq⟩
    exact ⟨.inr e,rfl,full_pair hx hy diff⟩
  rintro (i|i) (j|j) eq pairs
  · exact congrArg Sum.inl (old.unique i j (Sum.inl.inj eq) pairs)
  · contradiction
  · contradiction
  exact congrArg Sum.inr (Sum.inr.inj eq : i = j)

theorem extend :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Device Scenery in
    ∀ {E C V M : Type} [Fintype E] [Fintype C] [Fintype V] [Nontrivial V]
      (S : Set E) (D : Pieces S C V) (s : M → C) (l r : M → V),
      Joined D → Complete D.nodes s l r →
      ∃ (B : Pieces E (C ⊕ ↥Sᶜ) V) (t : Out S M → C ⊕ ↥Sᶜ) (a b : Out S M → V),
      Joined B ∧ Complete B.nodes t a b ∧
      ∀ x y, Correspond S D s l r x y ↔ Compatible B t a b x y := by
  intro E C V M _ _ _ _ S D s l r joined comp
  obtain ⟨u,v,ne⟩ := exists_pair_ne V
  let B := addSingles D u v ne
  refine ⟨B,_,_,_,add_joined ne joined,add_complete ne comp,?_⟩
  intro x y
  constructor
  · rintro ⟨⟨h,phys,proj⟩,same⟩
    let k : C ⊕ ↥Sᶜ → Bits V := Sum.elim h (fun e ↦ Pi.single u (x e.val))
    refine ⟨k,?_,?_⟩
    · funext e
      by_cases he : e ∈ S
      · simpa [physical,B,addSingles,he,k] using congrFun phys ⟨e,he⟩
      simp [physical,B,addSingles,he,k,ne.symm]
    funext j
    cases j with
    | inl j => exact congrFun proj j
    | inr e => simpa [projected,k,ne.symm] using same e
  rintro ⟨k,phys,proj⟩
  refine ⟨⟨k ∘ Sum.inl,?_,funext fun j ↦ congrFun proj (.inl j)⟩,?_⟩
  · funext e
    simpa [physical,B,addSingles,e.property] using congrFun phys e.val
  intro e
  have miss : e.val ∉ S := e.property
  have eq : k (.inr e) u + k (.inr e) v = x e.val := by
    simpa [physical,B,addSingles,miss] using congrFun phys e.val
  exact eq.symm.trans (congrFun proj (.inr e))

theorem partialReplacement :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Device Scenery in
    ∀ {E C V M : Type} [Fintype E] [Fintype C] [Fintype V] [Nontrivial V]
      (S : Set E) (D : Pieces S C V) (s : M → C) (l r : M → V),
      Joined D → Complete D.nodes s l r →
      ∀ (U : Space E) (W : Space (Out S M)),
      (∀ x, x ∈ U ↔ ∃ y ∈ W, Correspond S D s l r x y) →
      (∀ y ∈ W, ∃ x, Correspond S D s l r x y) → Compression U W := by
  intro E C V M _ _ _ _ S D s l r joined comp U W source target
  obtain ⟨B,t,a,b,joinB,compB,iff⟩ := extend S D s l r joined comp
  apply substitute B t a b joinB compB U W
  · simpa only [iff] using source
  simpa only [iff] using target

end GroupOptimization.DeltaModularIP.Shared.Flaps

end

/-! # Simultaneous replacement with an arbitrary exterior -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flaps

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem compress :
    open Relations WallGraph Device Scenery in
    ∀ {E C V M : Type} [Fintype E] [Fintype C] [Fintype V] [Nontrivial V]
      (G : Scene E V) (S : Set E) (D : Pieces S C V)
      (A : C → Set V) (s : M → C) (l r : M → V),
      Installed G S D A → Joined D → Complete D.nodes s l r →
      ∃ F, Replaced G S l r F ∧ Compression (total G) (total F) := by
  intro E C V M _ _ _ _ G S D A s l r placed joined complete
  obtain ⟨F,f⟩ := realize G S l r
  obtain ⟨left,right⟩ := matchReadings G S D A s l r F placed complete f
  exact ⟨F,f,partialReplacement S D s l r joined complete _ _ left right⟩

end GroupOptimization.DeltaModularIP.Shared.Flaps

end
