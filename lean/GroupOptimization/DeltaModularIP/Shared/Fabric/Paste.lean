import GroupOptimization.DeltaModularIP.Shared.Fabric.Tied
import GroupOptimization.DeltaModularIP.Shared.Shore.Both

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

theorem even :
    open Matrix Module Function in
    ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid → ∀ p u j,
      ∀ y ∈ bag S p u, PortChart.even (sensor (S.slot u j) p y) := by
  intro n b k S v p u j y hy
  cases e : S.slot u j with
  | empty => simp [sensor,PortChart.even]
  | single i =>
    change 0 = y i + y i
    exact (by decide : ∀ b : Bin, 0 = b + b) _
  | triple f =>
    cases p
    · exact triangle v u j f e y hy
    change y (f 1) + y (f 2) = (y (f 0) + y (f 1)) + (y (f 0) + y (f 2))
    exact (by decide : ∀ a b c : Bin, b + c = (a + b) + (a + c)) _ _ _

theorem withPort :
    open Matrix Module Function in
    ∀ {n b k : ℕ} {S : SignedTree n b k} (v : S.Valid) (u : Fin b) (j : Fin k)
      (X : Finset (Fin n)), ∃ W : PortChart.Space (Fin X.card ⊕ Fin 3), Regular W ∧
      ∀ z t, Sum.elim z t ∈ W ↔ ∃ x ∈ joined S false,
        x ∘ location v.toPlacement ∘ X.orderEmbOfFin rfl = z ∧ port S false u j x = t := by
  intro n b k S v u j X
  let f := location v.toPlacement ∘ X.orderEmbOfFin rfl
  let g : Words S →ₗ[Bin] (Fin X.card ⊕ Fin 3 → Bin) :=
    LinearMap.pi (Sum.elim (fun i ↦ LinearMap.proj (f i))
      (fun r ↦ (LinearMap.proj r).comp (port S false u j)))
  refine ⟨(joined S false).map g,Device.copyBits _ _ (forest v univ) ?_,?_⟩
  · rintro (i|r)
    · exact .inr ⟨f i,fun _ _ ↦ rfl⟩
    change (∀ x ∈ joined S false, sensor (S.slot u j) false (atNode S u x) r = 0) ∨
      ∃ s, ∀ x ∈ joined S false, sensor (S.slot u j) false (atNode S u x) r = x s
    cases S.slot u j with
    | empty => exact .inl (fun _ _ ↦ rfl)
    | single i =>
      by_cases hr : r = 2
      · subst r
        exact .inl (fun _ _ ↦ rfl)
      exact .inr ⟨⟨u,i⟩,fun x _ ↦ by simp [sensor,hr,atNode]⟩
    | triple a => exact .inr ⟨⟨u,a r⟩,fun _ _ ↦ rfl⟩
  intro z t
  constructor
  · rintro ⟨x,hx,eq⟩
    exact ⟨x,hx,funext fun i ↦ congrFun eq (.inl i),funext fun r ↦ congrFun eq (.inr r)⟩
  rintro ⟨x,hx,rfl,rfl⟩
  exact ⟨x,hx,funext fun i ↦ by cases i <;> rfl⟩

theorem puncture :
    open Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U V : PortChart.Space E) (W : PortChart.Space (E ⊕ Fin 3)),
      U ≤ V → Regular W → (∀ w ∈ W, PortChart.even (w ∘ Sum.inr)) →
      (∀ z, z ∈ V ↔ ∃ t : Triple, Sum.elim z t ∈ W) →
      (∀ z, Sum.elim z (0 : Triple) ∈ W → z ∈ U) →
        PortChart.tagged U V := punctureOf shrink

theorem markedOf (separate : (
    open Matrix Module Function in
    ∀ {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}
      {p : Bool} {W : Space n} (v : S.Valid), Owns S home → S.incident u j → shows S p W →
      ∀ x ∈ joined S p, port S p u j x = 0 →
        (↑(shore S home u j) : Set (Fin n)).indicator (x ∘ location v.toPlacement) ∈ W)) :
    open Matrix Module Function in
    ∀ {n b k r : ℕ} {A : Matrix (Fin r) (Fin n) ℤ} {S : SignedTree n b k}
      {home : Fin n → Fin b}, Model A S → Owns S home →
      ∀ u, Shore.cleanNode (Binary.rowSpace A) S home u := by
  intro n b k r A S home model own u j inc
  let X := shore S home u j
  have words := (modelWords model).2
  obtain ⟨W,reg,spec⟩ := withPort model.1 u j X
  apply puncture _ _ W _ reg
  · intro w hw
    have eq : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
      funext i
      cases i <;> rfl
    obtain ⟨x,hx,_,ht⟩ := (spec _ _).mp (eq.symm ▸ hw)
    rw [← ht]
    exact even model.1 false u j _ ((mem_joined.mp hx).1 u)
  · intro z
    rw [Shore.segment_project,← words model.1.toPlacement,copies_comp]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,(spec _ _).mpr ⟨x,hx,rfl,rfl⟩⟩
    rintro ⟨t,ht⟩
    obtain ⟨x,hx,hz,_⟩ := (spec z t).mp ht
    exact ⟨x,hx,hz⟩
  · intro z hz
    obtain ⟨x,hx,rfl,zero⟩ := (spec z 0).mp hz
    apply (Shore.segment_word ..).mpr
    refine ⟨_,separate model.1 own inc words _ hx zero,?_,?_⟩
    · exact fun _ i hi ↦ Set.indicator_of_notMem hi _
    exact funext fun i ↦ Set.indicator_of_mem (X.orderEmbOfFin_mem rfl i) _
  intro z hz
  obtain ⟨x,hx,_,eq⟩ := (Shore.segment_word ..).mp hz
  exact (Shore.segment_word ..).mpr ⟨x,hx,by simp,eq⟩

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k : ℕ} {S : SignedTree n b k}

private theorem pasteHub (H : Hub S) (p : Bool) (y : Local S H.u)
    (hy : y ∈ bag S p H.u) (matchesAt : ∀ j, S.incident H.u j →
      ∃ x ∈ joined S p, endWord S H.u j x = raw (S.slot H.u j) y) :
    ∃ x ∈ joined S p, atNode S H.u x = y := by
  choose w hw matchAt using matchesAt
  let f (v : Fin b) : Local S v :=
    if h : v = H.u then h.symm ▸ y else atNode S v (w _ (H.edge_spec h).1)
  let x : Words S := fun s ↦ f s.1 s.2
  have center : atNode S H.u x = y := by
    change f H.u = y
    simp [f]
  have side {j v} (inc : S.incident H.u j) (mem : v ∈ wing S H.u j) :
      atNode S v x = atNode S v (w j inc) := by
    have ne : v ≠ H.u := fun eq ↦ H.no_center inc (eq ▸ mem)
    change f v = _
    unfold f
    rw [dite_eq_right ne]
    obtain rfl := H.edge_eq ne inc mem
    rfl
  refine ⟨x,mem_joined.mpr ⟨?_,?_⟩,center⟩
  · intro v
    by_cases eq : v = H.u
    · rw [eq,center]
      exact hy
    obtain ⟨inc,mem⟩ := H.edge_spec eq
    rw [side inc mem]
    exact (mem_joined.mp (hw _ inc)).1 v
  intro l
  by_cases inc : S.incident H.u l
  · have same (v) (h : S.incident v l) : endWord S v l x = endWord S v l (w l inc) := by
      by_cases eq : v = H.u
      · subst v
        rw [matchAt l inc]
        exact congrArg (raw _) center
      obtain ⟨z,hz,hz'⟩ := H.other inc
      have off : z ≠ H.u := fun e ↦ H.no_center inc (e ▸ hz)
      have vz : v = z := by
        rcases h with h|h <;> rcases hz' with g|g <;> rcases inc with e|e <;> grind
      subst v
      exact congrArg (raw _) (side inc hz)
    rw [same _ (.inl rfl),same _ (.inr rfl)]
    exact (mem_joined.mp (hw _ inc)).2 l
  have ne : S.tree.parent l ≠ H.u := fun e ↦ inc (.inl e)
  obtain ⟨j,⟨hj,par⟩,_⟩ := H.unique ne
  have child := (H.cut (show j ≠ l from fun e ↦ inc (e ▸ hj))).mp par
  simp only [endWord,LinearMap.comp_apply,side hj par,side hj child]
  exact (mem_joined.mp (hw _ hj)).2 l

theorem paste :
    open Matrix Module Function in
    ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid → ∀ p u,
      ∀ y ∈ bag S p u, (∀ j, S.incident u j →
        ∃ x ∈ joined S p, endWord S u j x = raw (S.slot u j) y) →
      ∃ x ∈ joined S p, atNode S u x = y := by
  intro n b k S valid p u
  obtain ⟨owner,own⟩ := exists_home valid
  exact pasteHub ⟨u,owner,∅,∅,valid,own,by simp⟩ p

private theorem raw_of_sensor {e : ℕ} (s : Slot e) (w y : Fin e → Bin)
    (eq : sensor s false w = sensor s false y) : raw s w = raw s y := by
  cases s with
  | empty => rfl
  | triple => exact eq
  | single i =>
    have h : w i = y i := congrFun eq 0
    funext r
    fin_cases r
    · exact h
    · rfl
    · rfl

theorem extendLocalOf (lift : (
    open Matrix Module Function in
    ∀ {n b k : ℕ} {S : SignedTree n b k}, BinaryTree S → ∀ u,
      ∀ y ∈ bag S true u, ∃ x ∈ joined S true, atNode S u x = y)) :
    open Matrix Module Function in
    ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid → BinaryTree S → ∀ p u,
      ∀ y ∈ bag S p u, (∀ j, S.incident u j → ∀ i, dead S p u j i →
        sensor (S.slot u j) p y i = 0) →
      ∃ x ∈ joined S p, atNode S u x = y := by
  intro n b k S valid tree p u y hy zero
  cases p
  · apply paste valid false u y hy
    intro j inc
    let T := (joined S false).map (port S false u j)
    have ev : ∀ t ∈ T, PortChart.even t := by
      rintro _ ⟨x,hx,rfl⟩
      exact even valid false u j _ ((mem_joined.mp hx).1 u)
    have hit : sensor (S.slot u j) false y ∈ T :=
      pin T ev _ (even valid false u j y hy)
        (fun i h ↦ zero j inc i fun x hx ↦ h _ ⟨x,hx,rfl⟩)
    obtain ⟨x,hx,eq⟩ := hit
    exact ⟨x,hx,raw_of_sensor _ (atNode S u x) _ eq⟩
  exact lift tree u y hy

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Binary DisplayTree
open GroupConstrainedIP Assembly
open PortChart (Bin Triple)
open scoped Classical

theorem contract :
    open Finset Matrix Module Function in
    open Replication in
    open StarRefinement Packing in
    ∀ {V E : Type} [Fintype V] [Nonempty V] (g : E → (V → Bin) → Bin),
      (∀ i, edge (g i)) →
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (q : V → Y),
        ∀ x, (∀ i, g i x = 0) ↔ ∃ y, x = y ∘ q := by
  intro V E _ _ g hg
  let D := {x : V → Bin // ∀ i, g i x = 0}
  let sig : V → D → Bin := fun v x ↦ x.val v
  let Y := Set.range sig
  let q : V → Y := Set.rangeFactorization sig
  refine ⟨Y,inferInstance,Nonempty.map q inferInstance,q,fun x ↦ ⟨?_,?_⟩⟩
  · intro hx
    exact ⟨fun y ↦ y.val ⟨x,hx⟩,rfl⟩
  rintro ⟨y,rfl⟩ i
  obtain ⟨a,z,h⟩ := hg i
  have eq : q z = q a := by
    apply Subtype.ext
    funext u
    exact sub_eq_zero.mp ((h u.val).symm.trans (u.property i))
  rw [h,Function.comp_apply,Function.comp_apply,eq,sub_self]

private theorem edge.pull {V Y : Type} {g : (V → Bin) → Bin}
    (h : edge g) (q : V → Y) : edge (fun y ↦ g (y ∘ q)) := by
  obtain ⟨a,z,h⟩ := h
  exact ⟨q a,q z,fun y ↦ h (y ∘ q)⟩

theorem visibleOf (lift : (
    open Finset Matrix Module Function in
    open Replication in
    open StarRefinement Packing in
    ∀ {n b k : ℕ} {S : SignedTree n b k}, BinaryTree S → ∀ u,
      ∀ y ∈ bag S true u, ∃ x ∈ joined S true, atNode S u x = y)) :
    open Finset Matrix Module Function in
    open Replication in
    open StarRefinement Packing in
    ∀ {n b k : ℕ} {S : SignedTree n b k} {p : Bool} {u : Fin b}, S.Valid → BinaryTree S →
      network S p u → visible S p u := by
  rintro n b k S p u valid tree ⟨V,_,_,g,net⟩
  let E := {e : Fin k × Fin 3 // S.incident u e.1 ∧ dead S p u e.1 e.2}
  let h (e : E) (x : V → Bin) := sensor (S.slot u e.val.1) p (g x) e.val.2
  obtain ⟨Y,_,_,q,hq⟩ := contract h (fun e ↦ net.port e.val.1 e.val.2)
  refine ⟨Y,inferInstance,inferInstance,fun y ↦ g (y ∘ q),?_,
    fun a ↦ (net.entry a).pull q,fun j i ↦ (net.port j i).pull q⟩
  intro y
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨x,eq⟩ := (net.covers _).mp ((mem_joined.mp hw).1 u)
    have zero : ∀ e, h e x = 0 := by
      intro e
      unfold h
      rw [eq]
      exact e.property.2 w hw
    obtain ⟨z,rfl⟩ := (hq x).mp zero
    exact ⟨z,eq⟩
  rintro ⟨z,rfl⟩
  apply extendLocalOf lift valid tree p u _ ((net.covers _).mpr ⟨_,rfl⟩)
  intro j hj i hi
  exact (hq (z ∘ q)).mpr ⟨z,rfl⟩ ⟨(j,i),hj,hi⟩

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

/-! # A graphic comparison in one of the two orientations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

open Saturation

theorem marked :
    ∀ {n b k r : ℕ} {A : Matrix (Fin r) (Fin n) ℤ} {S : SignedTree n b k}
      {home : Fin n → Fin b}, Model A S → Owns S home →
      ∀ u, Shore.cleanNode (Binary.rowSpace A) S home u := markedOf separate

theorem visibleAt :
    ∀ {n b k : ℕ} {S : SignedTree n b k} {p : Bool} {u : Fin b}, S.Valid → BinaryTree S →
      network S p u → visible S p u := visibleOf liftCycle

private theorem exact_dual {E : Type} [Fintype E] {L : Submodule ℚ (E → ℚ)}
    {W : Submodule Bin (E → Bin)} (h : exactSide L W) : exactSide (dual L) (dual W) :=
  ⟨(Cap.rho_dual _).trans h.1,by rw [modTwo_dual,h.2]⟩

private theorem clean_dual {n : ℕ} {L : Rational n} {W : Space n} {X : Set (Fin n)}
    (h : clean L W X) : clean (dual L) (dual W) X := by
  have a := exact_dual h.1
  have b := exact_dual h.2
  rw [dual_project,dual_project] at a
  rw [dual_sectionSpace,dual_sectionSpace] at b
  exact ⟨b,a⟩

theorem ready_dual {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}
    {u : Fin b} {L : Rational n} {W : Space n} (h : DisplayTree.ready L W S home u) :
    DisplayTree.ready (dual L) (dual W) S home u := by
  exact fun j inc ↦ clean_dual (h j inc)

theorem coverOf (cap : (
    ∀ {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b}
      {L : Rational n} {p : Bool} {W : Space n} (v : S.Valid), Owns S home → shows S p W →
      DisplayTree.ready L W S home u → captures L S p u v.toPlacement (Shore.district S home u))) (view : (
    ∀ {n b k : ℕ} {S : SignedTree n b k} {u : Fin b} {L : Rational n}
      {p : Bool} {W : Space n} {P : Shore.Family n} {h : S.Placement},
      shows S p W → captures L S p u h P → visible S p u → Shore.graphic L W P)) (lose : (
    ∀ {n b k : ℕ} {S : SignedTree n b k} {u : Fin b} {L : Rational n}
      {W : Space n} {P : Shore.Family n} {h : S.Placement},
      shows S false W → captures L S false u h P → low S u →
        ∃ R, distance W R ≤ 5 ∧ Shore.graphic L R P)) :
    ∀ {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b}
      {L : Rational n} {A : Matrix (Fin r) (Fin n) ℤ}, Model A S → Owns S home →
      DisplayTree.ready L (Binary.rowSpace A) S home u →
        Shore.twoSided L (Shore.district S home u)
          (distance (Saturation.modTwo L) (Binary.rowSpace A) + 5) := by
  intro n b k r S home u L A model own clean
  have val := model.1
  have bin := model.2.1
  obtain ⟨ker,row⟩ := modelWords model
  have taken := cap val own row clean
  have small : distance (modTwo L) (Binary.rowSpace A) ≤
      distance (modTwo L) (Binary.rowSpace A) + 5 := Nat.le_add_right _ _
  rcases casesOfNode val u with g|g|low'
  · exact .inl ⟨_,small,view row taken (visibleAt val bin g)⟩
  · have taken' := cap val own ker (ready_dual clean)
    exact .inr ⟨_,by rw [modTwo_dual,distance_dual]; exact small,
      view ker taken' (visibleAt val bin g)⟩
  obtain ⟨R,d,gr⟩ := lose row taken low'
  exact .inl ⟨R,(distance_triangle _ (Binary.rowSpace A) _).trans (Nat.add_le_add_left d _),gr⟩

end GroupOptimization.DeltaModularIP.Shared.Fabric

end

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Binary Replication DisplayTree Saturation
open GroupConstrainedIP Assembly Packing
open PortChart (Bin Triple)
open scoped Classical

open private exchange from GroupOptimization.DeltaModularIP.Shared.Shore.Both

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}
    {u : Fin b} {j : Fin k} {p : Bool} {W : Space n} {L : Rational n}

private theorem by_port (v : S.Valid) (own : Owns S home) (inc : S.incident u j)
    (shown : shows S p W) (fit : clean L W ↑(shore S home u j))
    (f : (Fin (shore S home u j).card → Bin) →ₗ[Bin] Bin)
    (zero : ∀ z ∈ modTwo (segment L (shore S home u j) true), f z = 0) :
    observed S p u (fun x ↦ f (x ∘ location v.toPlacement ∘
      (shore S home u j).orderEmbOfFin rfl)) := by
  let X := shore S home u j
  let g := (port S p u j).comp (joined S p).subtype
  let t := (f.comp (read Bin (location v.toPlacement ∘ X.orderEmbOfFin rfl))).comp
    (joined S p).subtype
  have par (x) : PortChart.even (g x) :=
    even v p u j _ ((mem_joined.mp x.property).1 u)
  have kill (x : joined S p) (hz : g x = 0) : t x = 0 := by
    apply zero
    rw [((segmentScore L W X true).2.mpr (exchange fit.2)).2]
    apply (Shore.segment_word ..).mpr
    refine ⟨_,separate v own inc shown _ x.property hz,?_,?_⟩
    · exact fun _ i hi ↦ Set.indicator_of_notMem hi _
    exact funext fun i ↦ Set.indicator_of_mem (X.orderEmbOfFin_mem rfl i) _
  rcases reading g t par kill with z|⟨i,eq⟩
  · exact .inl fun x hx ↦ z ⟨x,hx⟩
  exact .inr (.inr ⟨j,i,fun x hx ↦ eq ⟨x,hx⟩⟩)

private theorem native (h : S.Placement) (own : Owns S home) {i : Fin n} (hi : home i = u)
    (f : (Fin ({i} : Finset (Fin n)).card → Bin) →ₗ[Bin] Bin) :
    observed S p u (fun x ↦ f (x ∘ location h ∘ ({i} : Finset (Fin n)).orderEmbOfFin rfl)) := by
  have formula (x : Words S) :
      f (x ∘ location h ∘ ({i} : Finset (Fin n)).orderEmbOfFin rfl) = x (location h i) * f 1 := by
    have eq : x ∘ location h ∘ ({i} : Finset (Fin n)).orderEmbOfFin rfl =
        x (location h i) • (1 : Fin ({i} : Finset (Fin n)).card → Bin) := by
      funext j
      have e := mem_singleton.mp (({i} : Finset (Fin n)).orderEmbOfFin_mem rfl j)
      simp [e]
    rw [eq,map_smul,smul_eq_mul]
  rcases (by decide : ∀ a : Bin, a = 0 ∨ a = 1) (f 1) with zero|one
  · exact .inl fun x _ ↦ (formula x).trans (by rw [zero,mul_zero])
  subst u
  rw [home_location h own]
  exact .inr (.inl ⟨(location h i).2,fun x _ ↦
    (formula x).trans (by rw [one,mul_one]; rfl)⟩)

theorem capture :
    open Matrix Module Function in
    open StarRefinement in
    ∀ {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b}
      {L : Rational n} {p : Bool} {W : Space n} (v : S.Valid), Owns S home → shows S p W →
      DisplayTree.ready L W S home u → captures L S p u v.toPlacement (Shore.district S home u) := by
  intro n b k S home u L p W v own shown ready i
  let handles (X : Finset (Fin n)) := ∀ f : (Fin X.card → Bin) →ₗ[Bin] Bin,
    (∀ z ∈ modTwo (segment L X true), f z = 0) →
    observed S p u (fun x ↦ f (x ∘ location v.toPlacement ∘ X.orderEmbOfFin rfl))
  change handles (Shore.district S home u i)
  rcases (Shore.districts home u v).2 i with empty|⟨hi,single⟩|⟨j,inc,eq⟩
  · rw [empty]
    intro f _
    left
    intro x _
    refine (congrArg f ?_).trans (map_zero f)
    funext j
    have := j.isLt
    simp at this
  · rw [single]
    exact fun f _ ↦ native v.toPlacement own hi f
  rw [eq]
  exact by_port v own inc shown (ready j inc)

end GroupOptimization.DeltaModularIP.Shared.Fabric

/-! # Graphic comparison using a clean center -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

theorem cover :
    ∀ {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b}
      {L : Rational n} {A : Matrix (Fin r) (Fin n) ℤ}, Model A S → Owns S home →
      DisplayTree.ready L (Binary.rowSpace A) S home u →
        Shore.twoSided L (Shore.district S home u)
          (distance (Saturation.modTwo L) (Binary.rowSpace A) + 5) := coverOf capture graphic lowCost

end GroupOptimization.DeltaModularIP.Shared.Fabric

end
