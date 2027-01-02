import GroupOptimization.DeltaModularIP.Shared.Grid.Extract
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Gap
import GroupOptimization.DeltaModularIP.Shared.Mark.Bond
import GroupOptimization.DeltaModularIP.Shared.OddChart.Properties
import GroupOptimization.DeltaModularIP.Shared.Relations.SignalParity
import GroupOptimization.DeltaModularIP.Shared.Terminal.Assign

/-! # Partitioning coordinates into minimal closed sets -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations
open scoped Classical

variable {E : Type} {A : Space E} {S T : Set E}

private theorem closed_inter (hs : ClosedOn A S) (ht : ClosedOn A T) :
    ClosedOn A (S ∩ T) := by
  intro x hx
  have eq : (S ∩ T).indicator x = S.indicator (T.indicator x) := by
    funext i
    by_cases hi : i ∈ S <;> simp [Set.indicator, hi]
  rw [eq]
  exact hs _ (ht x hx)

private theorem closed_diff (hs : ClosedOn A S) (ht : ClosedOn A T) :
    ClosedOn A (S \ T) := by
  intro x hx
  have eq : (S \ T).indicator x = S.indicator x - (S ∩ T).indicator x := by
    funext i
    by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;> simp [Set.indicator, hi, hj]
  rw [eq]
  exact A.sub_mem (hs x hx) (closed_inter hs ht x hx)

private theorem component_at [Fintype E] (A : Space E) (e : E) :
    ∃ S, e ∈ S ∧ Component A S := by
  let family := {S : Set E | e ∈ S ∧ ClosedOn A S}
  have full : Set.univ ∈ family := ⟨Set.mem_univ _, fun x hx ↦ by simpa using hx⟩
  obtain ⟨S, ⟨he, hs⟩, least⟩ :=
    Set.exists_min_image family Set.ncard family.toFinite ⟨_, full⟩
  refine ⟨S, he, ⟨e, he⟩, hs, ?_⟩
  intro R sub ne hr
  by_cases her : e ∈ R
  · exact Set.eq_of_subset_of_ncard_le sub (least R ⟨her, hr⟩)
  obtain ⟨i, hi⟩ := ne
  have strict : S \ R ⊂ S := ⟨Set.sdiff_subset, fun h ↦ (h (sub hi)).2 hi⟩
  exact ((Set.ncard_lt_ncard strict).not_ge
    (least _ ⟨⟨he, her⟩, closed_diff hs hr⟩)).elim

private theorem same_component (hs : Component A S) (ht : Component A T)
    (meet : (S ∩ T).Nonempty) : S = T := by
  have cl := closed_inter hs.2.1 ht.2.1
  exact (hs.2.2 _ Set.inter_subset_left meet cl).symm.trans
    (ht.2.2 _ Set.inter_subset_right meet cl)

theorem splitComponents :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {E : Type} [Fintype E] (A : Space E),
      ∃ tag : E → E, Independent A tag ∧ ∀ e, Component A (tag ⁻¹' {tag e}) := by
  intro E _ A
  choose C mem comp using component_at A
  let rep : {S : Set E // S.Nonempty} → E := fun S ↦ S.property.choose
  let tag := fun i ↦ rep ⟨C i, (comp i).1⟩
  have hit (i) : tag i ∈ C i := (comp i).1.choose_spec
  have fiber (i) : tag ⁻¹' {tag i} = C i := by
    ext j
    change tag j = tag i ↔ j ∈ C i
    constructor
    · intro eq
      have he := same_component (comp j) (comp i) ⟨tag j, hit j, eq.symm ▸ hit i⟩
      exact he ▸ mem j
    intro hj
    exact congrArg rep (Subtype.ext (same_component (comp j) (comp i) ⟨j, mem j, hj⟩))
  refine ⟨tag, ?_, fun i ↦ by rw [fiber]; exact comp i⟩
  intro S x hx
  have eq : tag ⁻¹' S = Block.region tag S.toFinset := by
    simp [Block.region]
  rw [eq]
  apply Block.Table.on_union
  intro c
  by_cases h : c.val ∈ Set.range tag
  · obtain ⟨i, hi⟩ := h
    rw [Block.fiber, ← hi, fiber]
    exact (comp i).2.1 x hx
  have empty : Block.fiber tag c.val = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ h ⟨i, hi⟩
  rw [empty, Set.indicator_empty]
  exact A.zero_mem

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Two nonzero readings determine a prescribed nonzero trace in rank at most two -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Module

variable {M : Type} [Fintype M]

private theorem rank_drop {U : Space M} {z : Bits M} (hz : z ∈ U)
    (a : Bits M →ₗ[ZMod 2] ZMod 2) (ha : a z ≠ 0) :
    finrank (ZMod 2) ↥(U ⊓ LinearMap.ker a) < finrank (ZMod 2) U := by
  by_contra! h
  have eq := Submodule.eq_of_le_of_finrank_le
    (show U ⊓ LinearMap.ker a ≤ U from inf_le_left) h
  exact ha (LinearMap.mem_ker.mp (show z ∈ U ⊓ LinearMap.ker a from eq.symm ▸ hz).2)

private theorem separating_reading (K : Space M) (dim : finrank (ZMod 2) K ≤ 1) :
    ∃ b : Bits M →ₗ[ZMod 2] ZMod 2, ∀ x ∈ K, b x = 0 → x = 0 := by
  by_cases bot : K = ⊥
  · exact ⟨0, fun x hx _ ↦ by simpa [bot] using hx⟩
  obtain ⟨w, hw, nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nw
  let b : Bits M →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  have h := rank_drop hw b hi
  have zero : K ⊓ LinearMap.ker b = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  refine ⟨b, fun x hx hb ↦ ?_⟩
  have mem : x ∈ K ⊓ LinearMap.ker b := ⟨hx, LinearMap.mem_ker.mpr hb⟩
  rwa [zero, Submodule.mem_bot] at mem

private theorem two_readings (U : Space M) (dim : finrank (ZMod 2) U ≤ 2)
    (z : Bits M) (hz : z ∈ U) (nz : z ≠ 0) :
    ∃ a b : Bits M →ₗ[ZMod 2] ZMod 2, a z ≠ 0 ∧ b z ≠ 0 ∧
      ∀ x ∈ U, a x ≠ 0 → b x ≠ 0 → x = z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
  let a : Bits M →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  have one : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  have az : a z = 1 := one _ hi
  have h := rank_drop hz a hi
  obtain ⟨b, sep⟩ := separating_reading (U ⊓ LinearMap.ker a) (by omega)
  let g := b + (1 - b z) • a
  have gz : g z = 1 := by simp [g, az]
  refine ⟨a, g, hi, by rw [gz]; exact one_ne_zero, ?_⟩
  intro x hx ax gx
  have ea : a (x - z) = 0 := by rw [map_sub, one _ ax, az, sub_self]
  have eg : g (x - z) = 0 := by rw [map_sub, one _ gx, gz, sub_self]
  apply sub_eq_zero.mp
  apply sep _ ⟨U.sub_mem hx hz, LinearMap.mem_ker.mpr ea⟩
  simpa [g, ea] using eg

theorem exactTrace_of_together : (
    open Finset Matrix Binary Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E : Type} [Fintype E] (A : Space E) (S : Set E), Component A S →
      ∀ f g : Bits E →ₗ[ZMod 2] ZMod 2,
        (∃ x ∈ center A Sᶜ, f x ≠ 0) → (∃ y ∈ center A Sᶜ, g y ≠ 0) →
        ∃ z, Pair.Elementary (center A Sᶜ) z ∧ f z ≠ 0 ∧ g z ≠ 0) → (
    open Finset Matrix Binary Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      ∀ f : Bits E →ₗ[ZMod 2] Bits M, finrank (ZMod 2) ((center A Sᶜ).map f) ≤ 2 →
      ∀ z ∈ (center A Sᶜ).map f, z ≠ 0 →
        ∃ x, Pair.Elementary (center A Sᶜ) x ∧ f x = z) := by
  intro together E M _ _ A S comp f dim z hz nz
  obtain ⟨a, b, ha, hb, unique⟩ := two_readings _ dim z hz nz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨x, hx, ax, bx⟩ := together A S comp (a.comp f) (b.comp f)
    ⟨w, hw, ha⟩ ⟨w, hw, hb⟩
  exact ⟨x, hx, unique _ ⟨x, hx.1, rfl⟩ ax bx⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Finding a component with a nontrivial lift -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Grow

open Relations Function Block

variable {E : Type} {A Y : Space E} {S R : Set E} {w : Relations.Bits E}

theorem piece [Fintype E] {f : Relations.Bits E →ₗ[ZMod 2] ZMod 2}
    (hit : ∃ x ∈ Y, f x ≠ 0) :
    ∃ R, Component Y R ∧ ∃ x ∈ Pair.onSet Y R, f x ≠ 0 := by
  obtain ⟨tag,ind,comp⟩ := splitComponents Y
  obtain ⟨x,hx,nz⟩ := hit
  by_contra fail
  apply nz
  have all : (region tag Finset.univ).indicator x ∈ LinearMap.ker f := by
    apply Table.on_union
    intro c
    by_cases mem : c.val ∈ Set.range tag
    · obtain ⟨i,hi⟩ := mem
      rw [← hi]
      have sub : (fiber tag (tag i)).indicator x ∈ Pair.onSet Y (fiber tag (tag i)) :=
        Pair.mem_onSet.mpr ⟨ind {tag i} x hx,Set.support_indicator_subset ..⟩
      exact LinearMap.mem_ker.mpr (by_contra fun ne ↦ fail ⟨_,comp i,_,sub,ne⟩)
    have empty : fiber tag c.val = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun i h ↦ mem ⟨i,h⟩
    rw [empty,Set.indicator_empty]
    exact Submodule.zero_mem _
  simpa [Block.region] using LinearMap.mem_ker.mp all

/-- If a whole nonzero piece of the projection lifted unchanged, the
corresponding coordinates outside the erased support would split off. -/
theorem missing (comp : Component A S) (hw : Pair.Elementary (Pair.onSet A S) w)
    (closed : ClosedOn ((Pair.onSet A S).map (eraseWord w)) R)
    {x : Relations.Bits E} (hx : x ∈ Pair.onSet ((Pair.onSet A S).map (eraseWord w)) R)
    (nx : x ≠ 0) :
    ∃ y ∈ Pair.onSet ((Pair.onSet A S).map (eraseWord w)) R, y ∉ Pair.onSet A S := by
  let D := R ∩ (S \ support w)
  have ne : D.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
    have hr := (Pair.mem_onSet.mp hx).2 (show i ∈ support x from hi)
    obtain ⟨z,hz,rfl⟩ := (Pair.mem_onSet.mp hx).1
    have out : i ∈ (support w)ᶜ := by
      by_contra miss
      exact hi (Set.indicator_of_notMem miss z)
    have zi : i ∈ support z :=
      fun h ↦ hi ((Set.indicator_of_mem out z).trans h)
    exact ⟨i,hr,(Pair.mem_onSet.mp hz).2 zi,out⟩
  by_contra! lift
  have split : ClosedOn A D := by
    intro y hy
    have ys : S.indicator y ∈ Pair.onSet A S :=
      Pair.mem_onSet.mpr ⟨comp.2.1 _ hy,Set.support_indicator_subset ..⟩
    have localmem := closed _ ⟨_,ys,rfl⟩
    have mem := lift _ (Pair.mem_onSet.mpr ⟨localmem,Set.support_indicator_subset ..⟩)
    have eq : D.indicator y = R.indicator (eraseWord w (S.indicator y)) := by
      funext i
      change D.indicator y i = R.indicator ((support w)ᶜ.indicator (S.indicator y)) i
      by_cases r : i ∈ R <;> by_cases s : i ∈ S <;> by_cases a : i ∈ support w <;>
        simp [D,r,s,a]
    exact eq.symm ▸ (Pair.mem_onSet.mp mem).1
  have eq := comp.2.2 D (fun _ h ↦ h.2.1) ne split
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw.2.1
  have hit : i ∈ support w := hi
  exact (eq.symm.subset ((Pair.mem_onSet.mp hw.1).2 hit)).2.2 hit

end GroupOptimization.DeltaModularIP.Shared.Clique.Grow

/-! # Refinement by coordinate components

Intersecting a component with the old cell of one of its coordinates
gives a nonempty closed subset. Minimality keeps the whole component
inside that cell, preserving both the public support and mark bounds.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations
open scoped Classical

private theorem parent {E C : Type} {t : E → E} {tag : E → C}
    (refinement : Refines t tag) (i : E) :
    ∃ c, t ⁻¹' {i} ⊆ tag ⁻¹' {c} := by
  by_cases hit : i ∈ Set.range t
  · obtain ⟨j,rfl⟩ := hit
    exact ⟨tag j,fun e h ↦ refinement e j h⟩
  exact ⟨tag i,fun e h ↦ (hit ⟨e,h⟩).elim⟩

theorem refineComponents :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {E C M : Type} [Fintype E] [Fintype M] (A : Space E)
      (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M), Pair.Cells A tag f →
      ∃ t : E → E, Refines t tag ∧ Pair.Cells A t f ∧ ∀ i, Component A (t ⁻¹' {t i}) := by
  intro E C M _ _ A tag f cells
  obtain ⟨t,ind,comp⟩ := splitComponents A
  have refinement : Refines t tag := by
    intro i j same
    let S := t ⁻¹' {t j}
    let T := tag ⁻¹' {tag j}
    have closed : ClosedOn A (S ∩ T) := by
      intro x hx
      have eq : (S ∩ T).indicator x = S.indicator (T.indicator x) := by
        funext e
        by_cases h : e ∈ S <;> simp [Set.indicator,h]
      rw [eq]
      exact (comp j).2.1 _ (cells.1 {tag j} x hx)
    have eq := (comp j).2.2 _ Set.inter_subset_left ⟨j,rfl,rfl⟩ closed
    exact (eq.symm.subset (show i ∈ S from same)).2
  refine ⟨t,refinement,⟨ind,cells.2.1,?_⟩,comp⟩
  intro i
  obtain ⟨c,sub⟩ := parent refinement i
  obtain ⟨W,size,reads⟩ := cells.2.2 c
  exact ⟨W,size,fun x hx inside ↦ reads x hx (inside.trans sub)⟩

theorem splitCost :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (Q : Set E) (k l : ℕ), Display U Q k l →
      ∃ (M : Type) (_ : Fintype M) (t : E → E) (A W : Space E)
        (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k)),
        SplitDisplay U Q l t A W f g := by
  intro E _ U Q k l display
  obtain ⟨C,M,_,fm,tag,A,W,f,sub,dist,visible,cells,marked⟩ := display
  obtain ⟨g,extra⟩ := gainSplit U W k sub dist
  obtain ⟨t,refinement,localCells,comp⟩ := refineComponents A tag f cells
  refine ⟨M,fm,t,A,W,f,g,sub,dist,visible,extra,localCells,comp,?_⟩
  intro i
  obtain ⟨c,inc⟩ := parent refinement i
  have bound := marked c
  rw [Nat.card_coe_set_eq] at bound ⊢
  exact (Set.ncard_le_ncard (Set.inter_subset_inter_right Q inc)).trans bound

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Recording a linear reading as an extra coordinate

Append the reading at the coordinate `none`. An elementary word
using this new coordinate remains elementary on the old labels,
since a smaller support could only add the coordinate already in use.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Joint

open Function Relations Replication
open scoped Classical

variable {E : Type} {A : Space E} {f : Bits E →ₗ[ZMod 2] ZMod 2}

def attach (f : Bits E →ₗ[ZMod 2] ZMod 2) : Bits E →ₗ[ZMod 2] Bits (Option E) where
  toFun x i := i.elim (f x) x
  map_add' x y := by funext i; cases i <;> simp
  map_smul' c x := by funext i; cases i <;> simp

theorem detach {x : Bits (Option E)} (hx : x ∈ carrying (A.map (attach f)) {none}) :
    Pair.Elementary A (x ∘ some) ∧ f (x ∘ some) ≠ 0 := by
  obtain ⟨elem,i,hi,(rfl : i = none)⟩ := hx
  obtain ⟨y,hy,rfl⟩ := elem.1
  change f y ≠ 0 at hi
  change Pair.Elementary A y ∧ f y ≠ 0
  refine ⟨⟨hy,fun eq ↦ hi (by rw [eq,map_zero]),?_⟩,hi⟩
  intro z hz nz sub
  have lift : support (attach f z) ⊆ support (attach f y) := by
    rintro (_|a) h
    · exact hi
    exact sub h
  have pos : attach f z ≠ 0 := fun eq ↦ nz (funext fun a ↦ congrFun eq (some a))
  have le := elem.2.2 _ ⟨z,hz,rfl⟩ pos lift
  exact fun a ha ↦ @le (some a) ha

variable [Fintype E]

theorem covers {S : Set E} (h : Component A S) {x : Bits E}
    (hx : x ∈ Pair.onSet A S) (fx : f x ≠ 0) :
    ∀ y ∈ Pair.onSet A S, attach f y ∈
      Submodule.span (ZMod 2) (carrying ((Pair.onSet A S).map (attach f)) {none}) := by
  let B := (Pair.onSet A S).map (attach f)
  let R := region B {none}
  let H := some ⁻¹' R
  have live : none ∈ R := Splitting.covered (show attach f x ∈ B from ⟨x,hx,rfl⟩) ⟨fx,rfl⟩
  have sub : H ⊆ S := by
    intro i hi
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (show some i ∈ R from hi)
    obtain ⟨mem,hit⟩ := Set.mem_iUnion.mp hz
    exact (Pair.mem_onSet.mp (detach mem).1.1).2 hit
  have ne : H.Nonempty := by
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp live
    obtain ⟨mem,_⟩ := Set.mem_iUnion.mp hz
    obtain ⟨i,hit⟩ := Function.ne_iff.mp (detach mem).1.2.1
    exact ⟨i,Splitting.inside mem (show some i ∈ support z from hit)⟩
  have closed : ClosedOn A H := by
    intro y hy
    have ys : S.indicator y ∈ Pair.onSet A S :=
      Pair.mem_onSet.mpr ⟨h.2.1 _ hy,Set.support_indicator_subset ..⟩
    have inB : attach f (S.indicator y) ∈ B := ⟨_,ys,rfl⟩
    have le : Submodule.span (ZMod 2) (carrying B {none}) ≤ B :=
      Submodule.span_le.mpr fun _ h ↦ h.1.1
    obtain ⟨v,hv,eq⟩ := le (Splitting.project B {none} inB)
    have same : v = H.indicator y := by
      funext i
      have e : v i = R.indicator (attach f (S.indicator y)) (some i) := congrFun eq (some i)
      by_cases hi : i ∈ H
      · rw [e,Set.indicator_of_mem (show some i ∈ R from hi),Set.indicator_of_mem hi]
        exact Set.indicator_of_mem (sub hi) y
      rw [e,Set.indicator_of_notMem (show some i ∉ R from hi),Set.indicator_of_notMem hi]
    exact same ▸ (Pair.mem_onSet.mp hv).1
  have eq := h.2.2 H sub ne closed
  intro y hy
  have sy : support (attach f y) ⊆ R := by
    rintro (_|i) hi
    · exact live
    exact (show i ∈ H by rw [eq]; exact (Pair.mem_onSet.mp hy).2 hi)
  have mem : R.indicator (attach f y) ∈ Submodule.span (ZMod 2) (carrying B {none}) :=
    Splitting.project B {none} (show attach f y ∈ B from ⟨_,hy,rfl⟩)
  rwa [Splitting.keep sy] at mem

end GroupOptimization.DeltaModularIP.Shared.Clique.Joint

end

/-! # Simultaneous nonzero readings in a component

Elementary words using the first reading span the whole component.
Consequently the second reading must be nonzero on one of them.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Replication

theorem together :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E : Type} [Fintype E] (A : Space E) (S : Set E), Component A S →
      ∀ f g : Bits E →ₗ[ZMod 2] ZMod 2,
        (∃ x ∈ center A Sᶜ, f x ≠ 0) → (∃ y ∈ center A Sᶜ, g y ≠ 0) →
        ∃ z, Pair.Elementary (center A Sᶜ) z ∧ f z ≠ 0 ∧ g z ≠ 0 := by
  rintro E _ A S comp f g ⟨x,hx,nx⟩ ⟨y,hy,ny⟩
  by_contra fail
  let B := (Pair.onSet A S).map (Joint.attach f)
  have le : Submodule.span (ZMod 2) (carrying B {none}) ≤
      LinearMap.ker (g.comp (read (ZMod 2) some)) := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨elem,nz⟩ := Joint.detach hz
    exact LinearMap.mem_ker.mpr (by_contra fun ne ↦ fail ⟨_,elem,nz,ne⟩)
  exact ny (LinearMap.mem_ker.mp (le (Joint.covers comp hx nx y hy)))

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # The markers of a coordinate component span its whole piece -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

theorem exactTrace :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      ∀ f : Bits E →ₗ[ZMod 2] Bits M, finrank (ZMod 2) ((center A Sᶜ).map f) ≤ 2 →
      ∀ z ∈ (center A Sᶜ).map f, z ≠ 0 →
        ∃ x, Pair.Elementary (center A Sᶜ) x ∧ f x = z := exactTrace_of_together together

end GroupOptimization.DeltaModularIP.Shared.Clique

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {E C M V J R : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R} {f : Bits E →ₗ[ZMod 2] Bits M}

theorem mem_piece {j : J} {x : Bits E} :
    x ∈ piece X c j ↔ x ∈ X ∧ support x ⊆ c ⁻¹' {j} := Pair.mem_onSet

theorem sum_pieces [Fintype J] (c : E → J) (x : Bits E) :
    (∑ j : J, (c ⁻¹' {j}).indicator x) = x := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single (c i)]
  · exact Set.indicator_of_mem (show i ∈ c ⁻¹' {c i} from rfl) x
  · intro j _ h
    exact Set.indicator_of_notMem (fun eq ↦ h (Eq.symm eq)) x
  simp

variable [Fintype E] [Fintype J]

theorem load_apply (X : Space E) (c : E → J) (w : Bits (Marker X c)) :
    load X c w = ∑ a, w a • a.2.val := by
  simp only [load,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]

theorem load_single (X : Space E) (c : E → J) (a : Marker X c) :
    load X c (Pi.single a 1) = a.2.val := by
  rw [load_apply,Finset.sum_eq_single a]
  · rw [Pi.single_eq_same,one_smul]
  · exact fun _ _ h ↦ by rw [Pi.single_eq_of_ne h,zero_smul]
  simp

theorem load_range (split : Clique.Independent X c) : LinearMap.range (load X c) = X := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    rw [load_apply]
    exact X.sum_mem fun a _ ↦ X.smul_mem _ (mem_piece.mp a.2.property).1
  intro x hx
  rw [← sum_pieces c x]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  let a : Marker X c := ⟨j,_,mem_piece.mpr ⟨split {j} x hx,Set.support_indicator_subset ..⟩⟩
  exact ⟨_,load_single X c a⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Growing an elementary word in a connected binary space -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function

/-- A lift needing both bits on the support supplies a second nonzero reading
on the same piece. Apply simultaneous nonvanishing before lifting back. -/
theorem growWord :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E : Type} [Fintype E] (A : Space E) (S : Set E), Component A S →
      let X := center A Sᶜ
      ∀ w, Pair.Elementary X w → ∀ g : Bits E →ₗ[ZMod 2] ZMod 2,
        g w = 0 → (∃ z ∈ X, g z ≠ 0) → ∃ z, CrossesWord X w z ∧ g z ≠ 0 := by
  intro E _ A S comp X w hw g gw hit
  let Y := X.map (eraseWord w)
  obtain ⟨f,hf⟩ := Grow.descend hw gw
  obtain ⟨u,hu,nu⟩ := hit
  have active : ∃ x ∈ Y, f x ≠ 0 :=
    ⟨eraseWord w u,⟨u,hu,rfl⟩,by rwa [hf u hu]⟩
  obtain ⟨R,part,x,hx,nx⟩ := Grow.piece active
  obtain ⟨y,hy,out⟩ := Grow.missing comp hw part.2.1 hx (fun eq ↦ nx (by rw [eq,map_zero]))
  obtain ⟨z,hz,rfl⟩ := (Pair.mem_onSet.mp hy).1
  obtain ⟨⟨i,hi,zi⟩,⟨j,hj,zj⟩⟩ := Grow.mixed hw.1 hz out
  let ev : E → Bits E →ₗ[ZMod 2] ZMod 2 := fun i ↦ LinearMap.proj i
  let d := ev i - ev j
  have dw : d w = 0 := sub_eq_zero.mpr ((Grow.one hi).trans (Grow.one hj).symm)
  obtain ⟨q,hq⟩ := Grow.descend hw dw
  have qz : q (eraseWord w z) ≠ 0 := by
    rw [hq z hz]
    change z i - z j ≠ 0
    simp [zi,zj]
  obtain ⟨v,hv,fv,qv⟩ := together Y R part f q ⟨x,hx,nx⟩ ⟨_,hy,qz⟩
  have elem : Pair.Elementary Y v := Pair.elementary_of_onSet (S := R) hv
  obtain ⟨t,ht,rfl⟩ := elem.1
  rw [hf t ht] at fv
  rw [hq t ht] at qv
  change t i - t j ≠ 0 at qv
  refine ⟨t,⟨ht,elem,?_⟩,fv⟩
  have bits : (t i = 1 ∧ t j = 0) ∨ (t j = 1 ∧ t i = 0) :=
    (by decide : ∀ a b : ZMod 2, a - b ≠ 0 → (a = 1 ∧ b = 0) ∨ (b = 1 ∧ a = 0)) _ _ qv
  rcases bits with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨⟨i,hi,a⟩,⟨j,hj,b⟩⟩
  · exact ⟨⟨j,hj,a⟩,⟨i,hi,b⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Six nonzero elementary traces in rank three -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Module Block

/-- Project along the difference of the two targets. The common trace
remains nonzero and its fiber consists of just the two targets. -/
theorem sixImages :
    open Finset Matrix Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      ∀ f : Bits E →ₗ[ZMod 2] Bits M, finrank (ZMod 2) ((center A Sᶜ).map f) ≤ 3 →
      ∀ y ∈ (center A Sᶜ).map f, y ≠ 0 →
      ∀ z ∈ (center A Sᶜ).map f, z ≠ 0 → y ≠ z →
        ∃ x, Pair.Elementary (center A Sᶜ) x ∧ (f x = y ∨ f x = z) := by
  intro E M _ _ A S comp f dim y hy ny z hz nz ne
  let U := (center A Sᶜ).map f
  let d := z - y
  have hd : d ∈ U := U.sub_mem hz hy
  have nonzero : d ≠ 0 := sub_ne_zero.mpr ne.symm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nonzero
  have one : d i = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hi
  let g : Bits M →ₗ[ZMod 2] Bits M := LinearMap.id - (LinearMap.proj i).smulRight d
  have fiber (v : Bits M) (same : g v = g y) : v = y ∨ v = z := by
    have zero : g (v - y) = 0 := by rw [map_sub,same,sub_self]
    have eq : v - y = (v - y) i • d := sub_eq_zero.mp zero
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) ((v - y) i) with bit|bit
    · rw [bit,zero_smul] at eq
      exact .inl (sub_eq_zero.mp eq)
    rw [bit,one_smul] at eq
    exact .inr (sub_left_inj.mp (show v - y = z - y from eq))
  have live : g y ≠ 0 := by
    intro dead
    exact (fiber 0 ((map_zero g).trans dead.symm)).elim ny.symm nz.symm
  have low : finrank (ZMod 2) ((center A Sᶜ).map (g.comp f)) ≤ 2 := by
    have sub : (center A Sᶜ).map (g.comp f) ≤ U := by
      rintro _ ⟨x,hx,rfl⟩
      exact U.sub_mem (show f x ∈ U from ⟨x,hx,rfl⟩) (U.smul_mem (f x i) hd)
    by_contra! high
    change finrank (ZMod 2) U ≤ 3 at dim
    have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
    obtain ⟨x,_,same⟩ := eq.ge hd
    have vanish : (g (f x)) i = 0 := by
      change f x i - (f x i) • d i = 0
      simp [one]
    exact hi ((congrFun same i).symm.trans vanish)
  have mem : g y ∈ (center A Sᶜ).map (g.comp f) := by
    obtain ⟨x,hx,eq⟩ := hy
    exact ⟨x,hx,congrArg g eq⟩
  obtain ⟨x,elem,same⟩ := exactTrace_of_together together A S comp (g.comp f) low (g y) mem live
  exact ⟨x,elem,fiber (f x) same⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Even readings on at most three contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Function Relations Block
open scoped Classical

theorem contactPairs :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      ∀ f : Bits E →ₗ[ZMod 2] Bits M,
      let X := center A Sᶜ
      (∀ x ∈ X, ∑ i, f x i = 0) → (contacts X f).ncard ≤ 3 →
      finrank (ZMod 2) (X.map f) ≤ 2 ∧
      (∀ x ∈ X, f x ≠ 0 → ∃ i ∈ contacts X f, ∃ j ∈ contacts X f, i ≠ j ∧ f x = pair i j) ∧
      (∀ i ∈ contacts X f, ∀ j ∈ contacts X f, i ≠ j → ∃ x, Pair.Elementary X x ∧ f x = pair i j) := by
  intro E M _ _ A S comp f X even small
  have supp : Pair.Supported (X.map f) (contacts X f) :=
    fun y hy _ nz ↦ ⟨y,hy,nz⟩
  have light (x : Bits E) (hx : x ∈ X) : wt (f x) ≤ 2 := by
    have le := (Set.ncard_le_ncard (supp (f x) (Submodule.mem_map_of_mem hx))).trans small
    rw [wt,← Nat.card_coe_set_eq]
    exact Pair.support_le_two (even x hx) (by rwa [Nat.card_coe_set_eq])
  refine ⟨?_,?_,?_⟩
  · have parity : ∀ y ∈ X.map f, ∑ i, y i = 0 := by
      rintro _ ⟨x,hx,rfl⟩
      exact even x hx
    refine (supp.finrank_even_le parity).trans ?_
    rw [Nat.card_coe_set_eq]
    exact Nat.sub_le_iff_le_add.mpr small
  · intro x hx nz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    obtain ⟨i,ne,eq⟩ := light_pair (even x hx) (light x hx) hj
    have inside := supp (f x) (Submodule.mem_map_of_mem hx)
    rw [eq,support_pair ne] at inside
    exact ⟨i,inside (.inl rfl),j,inside (.inr rfl),ne,eq⟩
  rintro i ⟨_,⟨u,hu,rfl⟩,hi⟩ j ⟨_,⟨v,hv,rfl⟩,hj⟩ ne
  obtain ⟨x,hx,left,right⟩ := together A S comp ((LinearMap.proj i).comp f)
    ((LinearMap.proj j).comp f) ⟨u,hu,hi⟩ ⟨v,hv,hj⟩
  change f x j ≠ 0 at right
  obtain ⟨a,_,eq⟩ := light_pair (even x hx.1) (light x hx.1) right
  have hit : i ∈ support (f x) := left
  rw [eq,mem_pair] at hit
  have same : i = a := hit.elim And.left (fun h ↦ (ne h.1).elim)
  exact ⟨x,hx,by rw [same,eq]⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # A potential or at most one missing elementary trace with gain -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Module Block

/-- Either the gain comes from a potential on the contacts, or every
pair of contacts allows both bits except possibly one unordered pair. -/
theorem scalarDichotomy :
    open Finset Matrix Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      ∀ (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] ZMod 2),
      let X := center A Sᶜ
      finrank (ZMod 2) (X.map f) ≤ 2 →
      (∃ σ : Bits M, ∀ x ∈ X, g x = f x ⬝ᵥ σ) ∨
      (∀ y ∈ X.map f, y ≠ 0 → ∀ b : ZMod 2,
        (¬ ∃ x, Pair.Elementary X x ∧ f x = y ∧ g x = b) →
        ∀ z ∈ X.map f, z ≠ 0 → ∀ c : ZMod 2,
        (¬ ∃ x, Pair.Elementary X x ∧ f x = z ∧ g x = c) →
          y = z ∧ b = c ∧ ∃ w ∈ X.map f, w ≠ 0 ∧ w ≠ y) := by
  intro E M _ _ A S comp f g X dim
  by_cases kill : ∀ x ∈ X, f x = 0 → g x = 0
  · exact Or.inl (Scalar.potential kill)
  push Not at kill
  obtain ⟨u,hu,fu,gu⟩ := kill
  have bound := Scalar.rank X f g
  right
  intro y hy ny b miss z hz nz c absent
  have mem := Scalar.both hu fu gu hy b
  have other := Scalar.both hu fu gu hz c
  have eq : Scalar.tuple y b = Scalar.tuple z c := by
    by_contra ne
    obtain ⟨x,hx,ex|ex⟩ := sixImages A S comp (Scalar.record f g) (bound.trans (by omega))
      _ mem (Scalar.tuple_ne ny b) _ other (Scalar.tuple_ne nz c) ne
    · exact miss ⟨x,hx,Scalar.tuple_eq ex⟩
    exact absent ⟨x,hx,Scalar.tuple_eq ex⟩
  obtain ⟨yz,bc⟩ := Scalar.tuple_eq eq
  refine ⟨yz,bc,?_⟩
  by_contra! only
  have line : X.map f ≤ Submodule.span (ZMod 2) {y} := by
    intro w hw
    by_cases zero : w = 0
    · exact zero.symm ▸ Submodule.zero_mem _
    rw [only w hw zero]
    exact Submodule.subset_span rfl
  have small := (Submodule.finrank_mono line).trans_eq (finrank_span_singleton ny)
  obtain ⟨x,hx,val⟩ := exactTrace_of_together together A S comp (Scalar.record f g)
    (bound.trans (by omega)) _ mem (Scalar.tuple_ne ny b)
  exact miss ⟨x,hx,Scalar.tuple_eq val⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Normalized rational charts with bounded minors

The prescribed binary basis gives a rational identity block and odd
lifts for its rows. Complete a nonzero minor to a full minor using
this identity block, then compare it to the unit minor.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Cap Saturation

private theorem from_ratio {D : ℕ} {x : ℚ} (h : |x| ∈ Display.ratio D) :
    x ∈ palette D := by
  obtain ⟨a,b,_,ha,hb,hd,eq⟩ := h
  rcases le_total 0 x with pos|neg
  · rw [abs_of_nonneg pos] at eq
    refine mem_image.mpr ⟨((a : ℤ),b),mem_product.mpr
      ⟨mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,mem_Icc.mpr ⟨hb,hd⟩⟩,?_⟩
    simpa using eq.symm
  rw [abs_of_nonpos neg] at eq
  refine mem_image.mpr ⟨((-(a : ℤ)),b),mem_product.mpr
    ⟨mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,mem_Icc.mpr ⟨hb,hd⟩⟩,?_⟩
  simp [neg_div,← eq]

private theorem bounded {ι : Type} [Fintype ι] {D r : ℕ} {A : Matrix (Fin r) ι ℚ}
    {J : Fin r → ι} (pivot : A.submatrix id J = 1) (bound : AtMost (Display.space A) D) :
    InPalette (palette D) A := by
  intro γ _ _ i j
  by_cases hz : (A.submatrix i j).det = 0
  · rw [hz]
    exact mem_image.mpr ⟨(0,1),by simp; exact bound.pos,by simp⟩
  have inj : Function.Injective i := by
    intro x y he
    by_contra ne
    exact hz (det_zero_of_row_eq ne (by ext; simp [he]))
  let e := (Fintype.equivFin γ).symm
  obtain ⟨I,hI⟩ := exists_full_minor_eq_of_identity pivot (i ∘ e) (j ∘ e)
    (inj.comp e.injective)
  have one : 1 ∈ Schur.magnitudes A := ⟨one_ne_zero,J,by rw [pivot,det_one,abs_one]⟩
  refine from_ratio (Display.magnitudes_subset_ratio one bound
    ⟨abs_ne_zero.mpr hz,I,congrArg abs ?_⟩)
  exact hI.trans (det_submatrix_equiv_self e (A.submatrix i j))

theorem rationalChart :
    open Binary Function in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) {D r : ℕ},
      rho L ≤ D → (J : Fin r → ι) → finrank ℚ L = r →
      (modTwo L).map (Replication.read (ZMod 2) J) = ⊤ →
      ∃ A : Matrix (Fin r) ι ℚ, InPalette (palette D) A ∧
        ∀ i, ∃ x ∈ modTwo L, (∀ j, x (J j) = if i = j then 1 else 0) ∧
          ∀ e, digit (A i e) (x e) := by
  intro ι _ L D r cap J dim onto
  obtain ⟨A,pivot,space,rows,_⟩ := OddChart.atBasis L dim J onto
  refine ⟨A,bounded pivot (rho_le_iff.mp (by rwa [space])),?_⟩
  intro i
  obtain ⟨x,hx,⟨b,hb,z,eq,red⟩,unit⟩ := rows i
  exact ⟨x,hx,unit,fun e ↦ ⟨z e,b,hb,red e,eq e⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # The prescribed center and leaves form a basis on the star labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Star

open Module Binary Replication

variable {κ : Type} {m : ℕ} {U : Submodule (ZMod 2) (κ → ZMod 2)}
    {a x : κ} {r q : Fin m → κ}

def labels (a x : κ) (r q : Fin m → κ) : Set κ :=
  {j | j = a ∨ j = x ∨ j ∈ Set.range r ∨ j ∈ Set.range q}

def center (a x : κ) (r q : Fin m → κ) : labels a x r q := ⟨a,.inl rfl⟩
def long (a x : κ) (r q : Fin m → κ) : labels a x r q := ⟨x,.inr (.inl rfl)⟩
def leaves (a x : κ) (r q : Fin m → κ) (i : Fin m) : labels a x r q :=
  ⟨r i,.inr (.inr (.inl ⟨i,rfl⟩))⟩
def pairs (a x : κ) (r q : Fin m → κ) (i : Fin m) : labels a x r q :=
  ⟨q i,.inr (.inr (.inr ⟨i,rfl⟩))⟩

def basis (a x : κ) (r q : Fin m → κ) : Fin (m+1) → labels a x r q :=
  Fin.cons (center a x r q) (leaves a x r q)

theorem basis_succ (a x : κ) (r q : Fin m → κ) (i : Fin m) :
    basis a x r q i.succ = leaves a x r q i := Fin.cons_succ _ _ _

theorem read (h : StarChart U a x r q) :
    finrank (ZMod 2) (project U (labels a x r q)) = m + 1 ∧
      (project U (labels a x r q)).map (Replication.read (ZMod 2) (basis a x r q)) = ⊤ := by
  let W := project U (labels a x r q)
  let f := (Replication.read (ZMod 2) (basis a x r q)).comp W.subtype
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨z,hz,ha,hr⟩ := h.1 (y 0) (fun i ↦ y i.succ)
    refine ⟨⟨restrictCoords (ZMod 2) _ z,mem_project.mpr ⟨z,hz,rfl⟩⟩,?_⟩
    funext i
    change z (basis a x r q i) = _
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => rw [basis_succ]; exact hr i
  have ker : LinearMap.ker f = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨w,hw⟩ zero
    obtain ⟨z,hz,rfl⟩ := mem_project.mp hw
    have val (i) : z (basis a x r q i) = 0 := congrFun (LinearMap.mem_ker.mp zero) i
    have ha : z a = 0 := val 0
    have hr (i : Fin m) : z (r i) = 0 := by
      have eq := val i.succ
      rw [basis_succ] at eq
      exact eq
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext j
    change z j = 0
    obtain ⟨j,hj⟩ := j
    change z j = 0
    rcases hj with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · exact ha
    · obtain ⟨t,ht⟩ := h.2.2
      simp [ht z hz,ha,hr]
    · exact hr i
    simp [h.2.1 z hz,ha,hr]
  refine ⟨?_,top_unique ?_⟩
  · have dim := (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp ker,surj⟩).finrank_eq
    rwa [finrank_pi,Fintype.card_fin] at dim
  intro y _
  obtain ⟨z,eq⟩ := surj y
  exact ⟨z,z.property,eq⟩

end GroupOptimization.DeltaModularIP.Shared.Clique.Star

/-! # Lifting a binary projection at the original cap

Pin coordinates forming a basis for the words supported on the discarded
shore. This leaves every binary reading available and removes precisely
the excess dimension before passing to the rational projection.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Lifting

open Binary Block Cap Saturation Replication Module
open scoped Classical

variable {ι κ : Type} [Fintype ι]

theorem read_le [Fintype κ] (L : Submodule ℚ (ι → ℚ)) (f : κ → ι) :
    rho (copies L f) ≤ rho L := by
  let g : κ → Set.range f := fun j ↦ ⟨f j,j,rfl⟩
  have surj : Function.Surjective g := by
    rintro ⟨_,j,rfl⟩
    exact ⟨j,rfl⟩
  have eq : copies (project L (Set.range f)) g = copies L f := by
    rw [copies,project,← Submodule.map_comp]
    rfl
  rw [← eq,rho_copies surj]
  exact rho_project_le _ _

variable {U : Submodule (ZMod 2) (ι → ZMod 2)} {I S : Set ι}

omit [Fintype ι] in
theorem full (sub : I ⊆ Sᶜ) (priv : Private U Sᶜ I) : project U I = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,_,hx⟩ := exists_zero_extension I y
  obtain ⟨z,hz,_,eq⟩ := (priv x).exists
  exact mem_project.mpr ⟨z,hz,funext fun i ↦
    (eq i ⟨sub i.property,i.property⟩).trans (congrFun hx i)⟩

theorem rank (sub : I ⊆ Sᶜ) (priv : Private U Sᶜ I) :
    finrank (ZMod 2) (sectionSpace U Iᶜ) = finrank (ZMod 2) (project U S) := by
  have h := finrank_sectionSpace_add_finrank_project U Iᶜ
  have h' := finrank_sectionSpace_add_finrank_project U Sᶜ
  have card := priv.card
  rw [Set.inter_eq_self_of_subset_right sub,Nat.card_eq_fintype_card] at card
  rw [compl_compl,full sub priv,finrank_top,finrank_pi] at h
  rw [compl_compl] at h'
  omega

theorem projection (L : Submodule ℚ (ι → ℚ)) (S : Set ι) [Fintype S] :
    ∃ M : Submodule ℚ (S → ℚ), rho M ≤ rho L ∧ modTwo M = project (modTwo L) S := by
  obtain ⟨I,sub,priv⟩ := choose_eq (modTwo L) Sᶜ
  let f : S → ↥(Iᶜ : Set ι) := fun i ↦ ⟨i,fun hi ↦ sub hi i.property⟩
  have reduction : modTwo (sectionSpace L Iᶜ) = sectionSpace (modTwo L) Iᶜ := by
    rw [modTwo_sectionSpace_eq_iff,compl_compl]
    exact le_antisymm (project_modTwo_le L I) (by rw [full sub priv]; exact le_top)
  refine ⟨copies (sectionSpace L Iᶜ) f,(read_le _ _).trans (rho_section_le _ _),?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · refine le_trans ?_ (copies_modTwo_le f (sectionSpace L Iᶜ))
    rw [reduction]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,supp,eq⟩ := (priv x).exists
    have zero : restrictCoords (ZMod 2) (Iᶜ)ᶜ (x - z) = 0 := by
      rw [compl_compl]
      exact funext fun i ↦ sub_eq_zero.mpr (eq _ ⟨sub i.property,i.property⟩).symm
    refine mem_copies.mpr ⟨_,mem_sectionSpace.mpr
      ⟨x-z,(modTwo L).sub_mem hx hz,zero,rfl⟩,?_⟩
    funext i
    have zi : z i = 0 := by_contra fun ne ↦ supp ne i.property
    exact (congrArg (x i - ·) zi).trans (sub_zero _)
  rw [finrank_modTwo,← rank sub priv,← reduction,finrank_modTwo]
  exact Submodule.finrank_map_le _ _

end GroupOptimization.DeltaModularIP.Shared.Clique.Lifting

/-! # Lifting iterated binary minors and their relabellings -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Binary Cap Saturation Replication

namespace Lifting

variable {ι κ : Type} [e : Fintype ι]

theorem pin (L : Submodule ℚ (ι → ℚ)) (S : Set ι) [Fintype S] :
    ∃ M : Submodule ℚ (S → ℚ), rho M ≤ rho L ∧ modTwo M = sectionSpace (modTwo L) S := by
  obtain ⟨M,cap,eq⟩ := projection (dual L) S
  refine ⟨dual M,by rwa [rho_dual,← rho_dual L],?_⟩
  rw [modTwo_dual,eq,dual_project,modTwo_dual,dual_dual]

theorem minor [g : Fintype κ] (L : Submodule ℚ (ι → ℚ))
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (h : Minor (modTwo L) V) :
    ∃ M : Submodule ℚ (κ → ℚ), rho M ≤ rho L ∧ modTwo M = V := by
  revert g
  induction h with
  | refl =>
    intro g
    obtain rfl := Subsingleton.elim g e
    exact ⟨L,le_rfl,rfl⟩
  | @project κ V h S ih =>
    intro g
    have := h.finite
    let := Fintype.ofFinite κ
    obtain ⟨M,hm,rfl⟩ := ih
    obtain ⟨N,hn,eq⟩ := projection M S
    exact ⟨N,hn.trans hm,eq⟩
  | @sectionSpace κ V h S ih =>
    intro g
    have := h.finite
    let := Fintype.ofFinite κ
    obtain ⟨M,hm,rfl⟩ := ih
    obtain ⟨N,hn,eq⟩ := pin M S
    exact ⟨N,hn.trans hm,eq⟩

end Lifting

/-- The rational lift may alter the operations on labels that are discarded. -/
theorem liftMinor :
    open Finset Matrix Module Function in
    open scoped Classical in
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (L : Submodule ℚ (ι → ℚ))
      (V : Submodule (ZMod 2) (κ → ZMod 2)), HasMinor (modTwo L) V →
      ∃ M : Submodule ℚ (κ → ℚ), rho M ≤ rho L ∧ modTwo M = V := by
  rintro ι κ _ _ L _ ⟨η,W,h,e,rfl⟩
  let := Fintype.ofEquiv κ e
  obtain ⟨M,cap,rfl⟩ := Lifting.minor L W h
  exact ⟨copies M e,(rho_copies e.surjective M).trans_le cap,modTwo_copies e.surjective M⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Bounding the size of a pair of binary stars in a saturated minor

Lift the minor and then project to the indicated labels. In this projection
the prescribed rows form the entire chart. Each leaf row reads one on the
long column regardless of the coefficient of the center.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Cap Module Saturation Binary
open scoped Classical

namespace Star

variable {κ : Type} {m : ℕ} {U : Submodule (ZMod 2) (κ → ZMod 2)}
    {a x : κ} {r q : Fin m → κ}

theorem odd (h : StarChart U a x r q)
    (A : Matrix (Fin (m+1)) ↥(labels a x r q) ℚ)
    (rows : ∀ i, ∃ w ∈ project U (labels a x r q),
      (∀ j, w (basis a x r q j) = if i = j then 1 else 0) ∧ ∀ j, digit (A i j) (w j)) :
    OddStar A 0 (long a x r q) Fin.succ (pairs a x r q) := by
  have get (i) : ∃ z ∈ U, (∀ j, z (basis a x r q j) = if i = j then 1 else 0) ∧
      ∀ j : labels a x r q, digit (A i j) (z j) := by
    obtain ⟨w,hw,unit,ok⟩ := rows i
    obtain ⟨z,hz,rfl⟩ := mem_project.mp hw
    exact ⟨z,hz,unit,ok⟩
  obtain ⟨z,hz,unit,ok⟩ := get 0
  have mid : z a = 1 := unit 0
  have zero (j : Fin m) : z (r j) = 0 := by
    have eq := unit j.succ
    rw [basis_succ,ite_eq_right (Fin.succ_ne_zero j).symm] at eq
    exact eq
  have leaf (i : Fin m) : digit (A i.succ (long a x r q)) 1 ∧
      ∀ j, digit (A i.succ (pairs a x r q j)) (if i = j then 1 else 0) := by
    obtain ⟨y,hy,val,yes⟩ := get i.succ
    have off : y a = 0 := (val 0).trans (ite_eq_right (Fin.succ_ne_zero _))
    have one (j : Fin m) : y (r j) = if i = j then 1 else 0 := by
      have eq := val j.succ
      simp only [basis_succ,Fin.succ_inj] at eq
      exact eq
    obtain ⟨t,ht⟩ := h.2.2
    constructor
    · have eq : y x = 1 := by simp [ht y hy,off,one]
      exact eq ▸ (show digit (A i.succ (long a x r q)) (y x) from yes _)
    intro j
    have eq : y (q j) = if i = j then 1 else 0 := by rw [h.2.1 y hy,off,zero_add,one]
    exact eq ▸ (show digit (A i.succ (pairs a x r q j)) (y (q j)) from yes _)
  refine ⟨⟨_,ok _⟩,fun i ↦ ⟨?_,(leaf i).1⟩,fun i ↦ (leaf i).2⟩
  have eq : z (q i) = 1 := by rw [h.2.1 z hz,mid,zero,add_zero]
  exact eq ▸ (show digit (A 0 (pairs a x r q i)) (z (q i)) from ok _)

end Star

theorem twoStar_of_chart (limit : (
    open Finset Matrix Function in
    ∀ P : Finset ℚ, ∃ h : ℕ,
      ∀ {α β : Type} {m : ℕ} (A : Matrix α β ℚ) (a : α) (x : β)
        (r : Fin m → α) (q : Fin m → β), InPalette P A → OddStar A a x r q → m ≤ h)) :
    open Finset Matrix Function in
    ∀ D : ℕ, 2 ≤ D → ∃ h : ℕ, 4 ≤ h ∧
      ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), rho L ≤ D →
      ∀ {κ : Type} [Fintype κ] (U : Submodule (ZMod 2) (κ → ZMod 2)),
        HasMinor (modTwo L) U →
        ∀ {m : ℕ} (a x : κ) (r q : Fin m → κ), StarChart U a x r q → m ≤ h := by
  intro D _
  obtain ⟨h,bound⟩ := limit (palette D)
  refine ⟨max 4 h,le_max_left ..,?_⟩
  intro ι _ L cap κ _ U minor m a x r q star
  obtain ⟨M,le,eq⟩ := liftMinor L U minor
  obtain ⟨N,le',red⟩ := Lifting.projection M (Star.labels a x r q)
  rw [eq] at red
  obtain ⟨rank,onto⟩ := Star.read star
  have dim : finrank ℚ N = m+1 := by rw [← finrank_modTwo,red,rank]
  obtain ⟨A,pal,rows⟩ := rationalChart N (le'.trans (le.trans cap)) (Star.basis a x r q) dim
    (by rwa [red])
  rw [red] at rows
  exact (bound _ _ _ _ _ pal (Star.odd star A rows)).trans (le_max_right ..)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Bounded size of two stars with a common long column -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem finitePattern :
    ∀ (P : Finset ℚ), ¬ Uniform P (2 * (P.card * P.card + P.card + 2)) := by
  rintro P ⟨s,u,v,w,d,f,⟨t,hs⟩,hu,hv,hw,hd,hf,h⟩
  by_cases same : d = f
  · subst f
    exact Limit.equal (P := P) borderDet hs hu hv hw hd fun _ _ ↦ Limit.border h (by omega)
  by_cases hd' : d = 0
  · have nz : f ≠ 0 := fun h0 ↦ same (hd'.trans h0.symm)
    exact Limit.unequal (P := P) stepDet hf hd (Ne.symm same) nz fun n _ ↦
      (Limit.steps h (k := n+1) (by omega)).2
  exact Limit.unequal (P := P) stepDet hd hf same hd' fun n _ ↦
    (Limit.steps h (k := n+1) (by omega)).1

theorem chartLimit :
    ∀ P : Finset ℚ, ∃ h : ℕ,
      ∀ {α β : Type} {m : ℕ} (A : Matrix α β ℚ) (a : α) (x : β)
        (r : Fin m → α) (q : Fin m → β), InPalette P A → OddStar A a x r q → m ≤ h := by
  intro P
  obtain ⟨h,hh⟩ := extract P (2 * (P.card * P.card + P.card + 2)) (by omega)
  exact ⟨h,fun A a x r q grid star ↦ le_of_not_gt fun large ↦
    finitePattern P (hh A a x r q grid star large)⟩

theorem twoStar :
    ∀ D : ℕ, 2 ≤ D → ∃ h : ℕ, 4 ≤ h ∧
      ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), rho L ≤ D →
      ∀ {κ : Type} [Fintype κ] (U : Submodule (ZMod 2) (κ → ZMod 2)),
        HasMinor (modTwo L) U →
        ∀ {m : ℕ} (a x : κ) (r q : Fin m → κ), StarChart U a x r q → m ≤ h := twoStar_of_chart chartLimit

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Pinning and releasing coordinates on the original label set -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Module Binary Cap Saturation Block
open scoped Classical

private theorem padded_reduction {E : Type} [Fintype E] (S : Set E) [Fintype S]
    (L : Submodule ℚ (S → ℚ)) :
    modTwo (padded S L) = cutSum S (modTwo L) ⊥ := by
  have le := modTwo_le_cutSum_project (padded S L) S
  have zero : modTwo (⊥ : Submodule ℚ (↥(Sᶜ) → ℚ)) = ⊥ := by
    rw [← Submodule.finrank_eq_zero,finrank_modTwo,finrank_bot]
  rw [project_padded,project_padded_compl,zero] at le
  apply Submodule.eq_of_le_of_finrank_eq le
  rw [finrank_modTwo,padded,finrank_cutSum,finrank_cutSum,finrank_modTwo,
    finrank_bot,finrank_bot]

theorem pinCap :
    open Finset Matrix Function in
    open Relations in
    ∀ {E : Type} [Fintype E] (U : Space E) (D : ℕ) (P : Set E),
      WithCap D U → WithCap D (center U P) := by
  rintro E _ _ D P ⟨L,cap,rfl⟩
  obtain ⟨M,bound,eq⟩ := Lifting.pin L Pᶜ
  refine ⟨padded Pᶜ M,(padded_eq Pᶜ M).1.trans_le (bound.trans cap),?_⟩
  rw [padded_reduction,eq,← Wing.Cost.center_eq,compl_compl]

theorem unpinCost :
    open Finset Matrix Function in
    open Relations in
    ∀ {E : Type} [Fintype E] (U : Space E) (Q : Set E) (e : E) (b l : ℕ),
      Display (center U {e}) Q b l → Display U Q (b+1) l := by
  rintro E _ U Q e b l ⟨C,M,ic,im,tag,A,W,f,le,cost,eq,cells,marked⟩
  have small : center U {e} ≤ U := inf_le_left
  refine ⟨C,M,ic,im,tag,A,W,f,le.trans small,?_,eq,cells,marked⟩
  have one : distance U (center U {e}) ≤ 1 := by
    rw [distance_comm,distance_of_le small,center,
      ← finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) {e}),Nat.add_sub_cancel]
    apply (Submodule.finrank_le _).trans
    simp
  exact (distance_triangle U (center U {e}) W).trans ((Nat.add_le_add one cost).trans_eq
    (Nat.add_comm _ _))

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # An even list with a common independent difference violates the two-star bound -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Wing

theorem cycleStar :
    ∀ {E : Type} [Fintype E] (U : Space E) (m : ℕ), DoubledCycle U (m+2) →
      ∃ P a x, ∃ (r q : Fin m → E), StarChart (center U P) a x r q := by
  rintro E _ U m ⟨r,s,upper,lower⟩
  refine ⟨{r 0},s 0,r (Fin.succ 0),fun i ↦ r i.succ.succ,fun i ↦ s i.succ.succ,?_,?_,0,?_⟩
  · intro u v
    let w : Bits (Fin (m+2)) := Fin.cons (α := fun _ ↦ ZMod 2) 0 (Fin.cons (α := fun _ ↦ ZMod 2) (∑ i, v i) v)
    have hw : ∑ i, w i = 0 := by
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
      simp [w,CharTwo.add_self_eq_zero]
    obtain ⟨x,hx,val⟩ := lower w hw u
    refine ⟨x,mem_center_iff.mpr ⟨hx,?_⟩,?_,?_⟩
    · rintro _ rfl
      simpa [w] using (val 0).1
    · simpa [w] using (val 0).2
    · intro i
      simpa [w] using (val i.succ.succ).1
  · intro x hx i
    obtain ⟨mem,pin⟩ := mem_center_iff.mp hx
    obtain ⟨t,val⟩ := (upper _ mem).2
    rw [val,val,pin _ (Set.mem_singleton _),add_zero]
  intro x hx
  obtain ⟨mem,pin⟩ := mem_center_iff.mp hx
  have z := (upper _ mem).1
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,pin _ (Set.mem_singleton _),zero_add] at z
  rw [zero_mul,zero_add]
  exact (by decide : ∀ a b : ZMod 2, a+b = 0 → a = b) _ _ z

theorem noDoubles_of_cycle (cycle : (
    ∀ k m : ℕ, 1 ≤ m → Even m → ∃ n : ℕ, 3 ≤ n ∧
      ∀ {E : Type} [Fintype E] (U : Space E), Doubled U k n →
        ∃ P, DoubledCycle (center U P) m)) :
    ∀ D k : ℕ, 2 ≤ D → ∃ n : ℕ, 3 ≤ n ∧
      ∀ {E : Type} [Fintype E] (U : Space E), WithCap D U → Doubled U k n → False := by
  intro D k hD
  obtain ⟨h,_,limit⟩ := twoStar D hD
  obtain ⟨n,hne,extract⟩ := cycle k (2*(h+1)+2) (by omega) ⟨h+2,by omega⟩
  refine ⟨n,hne,fun {E} _ U cap large ↦ ?_⟩
  obtain ⟨P,hP⟩ := extract U large
  obtain ⟨J,a,x,r,q,chart⟩ := cycleStar _ (2*(h+1)) hP
  obtain ⟨L,bound,eq⟩ := pinCap _ D J (pinCap _ D P cap)
  rw [← eq] at chart
  have small := limit L bound (modTwo L)
    ⟨E,modTwo L,.refl,Equiv.refl _,Replication.copies_id _⟩ a x r q chart
  omega

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Seven readings that force the Fano obstruction -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Matrix Binary

theorem fano :
    open Finset Module Function Cap Saturation in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
      (a b c p q r x : ι),
      (∀ u v w : ZMod 2, ∃ z ∈ U, z a = u ∧ z b = v ∧ z c = w) →
      (∀ z ∈ U, z p = z a + z b ∧ z q = z b + z c ∧ z r = z a + z c ∧
        z x = z a + z b + z c) → ¬ Regular U := by
  intro ι _ U a b c p q r x surj sums reg
  let π : Fin 3 ⊕ Fin 4 → ι := Sum.elim ![a,b,c] ![p,q,r,x]
  let R := Replication.copies U π
  have spec (y : Fin 3 ⊕ Fin 4 → ZMod 2) (hy : y ∈ R) :
      y (.inr 0) = y (.inl 0) + y (.inl 1) ∧
      y (.inr 1) = y (.inl 1) + y (.inl 2) ∧
      y (.inr 2) = y (.inl 0) + y (.inl 2) ∧
      y (.inr 3) = y (.inl 0) + y (.inl 1) + y (.inl 2) := by
    obtain ⟨z,hz,rfl⟩ := Replication.mem_copies.mp hy
    exact sums z hz
  have basis : Function.Bijective (fun y : R ↦ y.val ∘ Sum.inl) := by
    constructor
    · intro y z h
      have eq (i : Fin 3) : y.val (.inl i) = z.val (.inl i) := congrFun h i
      obtain ⟨y1,y2,y3,y4⟩ := spec _ y.property
      obtain ⟨z1,z2,z3,z4⟩ := spec _ z.property
      apply Subtype.ext
      funext i
      rcases i with i|i
      · exact eq i
      fin_cases i <;> simp [y1,y2,y3,y4,z1,z2,z3,z4,eq]
    · intro y
      obtain ⟨z,hz,ha,hb,hc⟩ := surj (y 0) (y 1) (y 2)
      refine ⟨⟨_,Replication.mem_copies.mpr ⟨z,hz,rfl⟩⟩,?_⟩
      funext i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
  obtain ⟨T,tu,one,rows⟩ := RankError.regular_chart Sum.inl (Replication.regular π reg) basis
  refine no_fano_lift (T.submatrix id Sum.inr) (tu.submatrix _ _) ?_
  have pivot (i j : Fin 3) : (T i (.inl j) : ZMod 2) = if i = j then 1 else 0 := by
    have h : T i (.inl j) = if i = j then 1 else 0 := by
      simpa [Matrix.one_apply] using congrFun (congrFun one i) j
    simp [h]
  ext i j
  have mem : (fun t ↦ (T i t : ZMod 2)) ∈ R := by
    change _ ∈ Replication.copies U π
    rw [← rows]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨hp,hq,hr,hx⟩ := spec _ mem
  change (T i (.inr j) : ZMod 2) = _
  fin_cases j <;> simp only [Fin.zero_eta, Fin.reduceFinMk, hp,hq,hr,hx,pivot] <;>
    fin_cases i <;> decide

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # A Fano obstruction on three fresh support coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Function
open scoped Classical

namespace Fresh

variable {M ι : Type} [DecidableEq M] {A : Matrix M ι (ZMod 2)} {X B : Set M}

theorem unit (full : Complete A) {i : M} (hi : i ∈ B \ X) :
    ∃ a : ↥(labelsOn A B \ labelsOn A X), A.col a.val = Pi.single i 1 := by
  obtain ⟨a,ha⟩ := full.units i
  refine ⟨⟨a,?_,?_⟩,ha⟩
  · intro j hj
    by_cases h : j = i
    · exact h.symm ▸ hi.1
    simp [ha,h] at hj
  · intro h
    exact hi.2 (h (show i ∈ support (A.col a) by simp [ha]))

theorem pair (full : Complete A) {i j : M} (hi : i ∈ B \ X) (hj : j ∈ B \ X) (ne : i ≠ j) :
    ∃ p : ↥(labelsOn A B \ labelsOn A X), A.col p.val = Pi.single i 1 + Pi.single j 1 := by
  obtain ⟨p,hp⟩ := full.pairs i j ne
  refine ⟨⟨p,?_,?_⟩,hp⟩
  · intro l hl
    by_cases h : l = i
    · exact h.symm ▸ hi.1
    by_cases h' : l = j
    · exact h'.symm ▸ hj.1
    simp [mem_support,hp,h,h'] at hl
  · intro h
    exact hi.2 (h (show i ∈ support (A.col p) by simp [mem_support,hp,ne]))

end Fresh

theorem fanoGrade :
    open Module Binary Cap Saturation in
    ∀ {M ι : Type} [Fintype M] [DecidableEq M] [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
      (A : Matrix M ι (ZMod 2)), Shows U A → Complete A → ∀ (S : Set M) (e : ι),
      3 ≤ (support (A.col e) \ S).ncard →
      ¬ Regular (Flag.grade U (labelsOn A S) (labelsOn A (S ∪ support (A.col e)))) := by
  intro M ι _ _ _ U A showing full S e large
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := (Set.two_lt_ncard_iff).mp large
  let B := S ∪ support (A.col e)
  -- The inner grade contracts every unit in B except the three chosen ones.
  let X := B \ {i,j,k}
  have sub : S ⊆ X := by
    intro l hl
    refine ⟨Or.inl hl,?_⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl)
    · exact hi.2 hl
    · exact hj.2 hl
    · exact hk.2 hl
  have ii : i ∈ B \ X := ⟨Or.inr hi.1,fun h ↦ h.2 (by simp)⟩
  have jj : j ∈ B \ X := ⟨Or.inr hj.1,fun h ↦ h.2 (by simp)⟩
  have kk : k ∈ B \ X := ⟨Or.inr hk.1,fun h ↦ h.2 (by simp)⟩
  apply Flag.nonregular_superinterval U (X := labelsOn A X) (Y := labelsOn A B)
    (fun _ h ↦ Set.Subset.trans h sub) (fun _ h ↦ Set.Subset.trans h Set.sdiff_subset)
    (Set.Subset.refl _)
  obtain ⟨a,ha⟩ := Fresh.unit full ii
  obtain ⟨b,hb⟩ := Fresh.unit full jj
  obtain ⟨c,hc⟩ := Fresh.unit full kk
  obtain ⟨p,hp⟩ := Fresh.pair full ii jj hij
  obtain ⟨q,hq⟩ := Fresh.pair full jj kk hjk
  obtain ⟨r,hr⟩ := Fresh.pair full ii kk hik
  let x : ↥(labelsOn A B \ labelsOn A X) := ⟨e,fun _ h ↦ Or.inr h,fun h ↦ ii.2 (h hi.1)⟩
  apply fano _ a b c p q r x
  · intro u v w
    let t (l : M) := if l = i then u else if l = j then v else if l = k then w else 0
    let z := fun y ↦ t ⬝ᵥ A.col y
    refine ⟨fun y ↦ z y.val,Flag.mem_grade.mpr
      ⟨z,(showing _).mpr ⟨t,fun _ ↦ rfl⟩,?_,fun _ ↦ rfl⟩,?_,?_,?_⟩
    · intro y hy
      apply Finset.sum_eq_zero
      intro l _
      by_cases h : A.col y l = 0
      · exact mul_eq_zero_of_right _ h
      have hn : l ∉ ({i,j,k} : Set M) := (hy (show l ∈ support (A.col y) from h)).2
      simp at hn
      simp [t,hn]
    · simp [z,ha,t]
    · simp [z,hb,t,hij.symm]
    · simp [z,hc,t,hik.symm,hjk.symm]
  intro z hz
  obtain ⟨y,hy,zero,equal⟩ := Flag.mem_grade.mp hz
  obtain ⟨t,ht⟩ := (showing _).mp hy
  have vanish (l : M) (hl : l ∈ X) : t l = 0 := by
    obtain ⟨a',ha'⟩ := full.units l
    have h : a' ∈ labelsOn A X := by
      intro m hm
      by_cases he : m = l
      · exact he.symm ▸ hl
      simp [ha',he] at hm
    simpa [ht,ha'] using zero a' h
  have one (l : M) (hl : l ∈ support (A.col e)) : A.col e l = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hl
  have val : t ⬝ᵥ A.col e = t i + t j + t k := by
    unfold dotProduct
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j,k} : Finset M)) ?_]
    · rw [sum_insert (by simp [hij,hik]),sum_pair hjk,one i hi.1,one j hj.1,one k hk.1]
      simp [add_assoc]
    intro l _ hl
    by_cases h : A.col e l = 0
    · exact mul_eq_zero_of_right _ h
    rw [vanish l ⟨Or.inr h,by simpa using hl⟩,zero_mul]
  simp only [← equal,ht,ha,hb,hc,hp,hq,hr,dotProduct_add,dotProduct_single,mul_one,true_and]
  exact val

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Bounding the support sizes in a spanning clique

Single out a center in the support of a nonzero column. The clique
supplies unit and pair columns for all remaining support coordinates,
so the two-star bound applies to their number.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Function Cap Saturation
open scoped Classical

namespace Spanning

variable {M ι : Type} [Fintype M] [DecidableEq M] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {A : Matrix M ι (ZMod 2)}

theorem star (showing : Shows U A) (full : Complete A) (x : ι)
    (T : Finset M) (eq : (T : Set M) = support (A.col x)) {c : M} (hc : c ∈ T) :
    ∃ a r q, StarChart (m := (T.erase c).card) U a x r q := by
  let R := T.erase c
  let f := (Fintype.equivFinOfCardEq (show Fintype.card ↥R = R.card by simp)).symm
  let leaf (i) := (f i).val
  have ne (i) : c ≠ leaf i := (mem_erase.mp (f i).property).1.symm
  obtain ⟨a,ha⟩ := full.units c
  choose r hr using fun i ↦ full.units (leaf i)
  choose q hq using fun i ↦ full.pairs c (leaf i) (ne i)
  refine ⟨a,r,q,?_,?_,1,?_⟩
  · intro u v
    let w := fun j ↦ if h : j ∈ R then v (f.symm ⟨j,h⟩) else u
    refine ⟨fun j ↦ w ⬝ᵥ A.col j,(showing _).mpr ⟨w,fun _ ↦ rfl⟩,?_,?_⟩
    · simp [ha,w,R]
    intro i
    change w ⬝ᵥ A.col (r i) = v i
    rw [hr,dotProduct_single,mul_one]
    have h : leaf i ∈ R := (f i).property
    exact (dite_eq_left h).trans (congrArg v (f.symm_apply_apply i))
  · intro z hz i
    obtain ⟨w,hw⟩ := (showing z).mp hz
    rw [hw,hw,hw,hq,ha,hr,dotProduct_add]
  intro z hz
  obtain ⟨w,hw⟩ := (showing z).mp hz
  have sum : w ⬝ᵥ A.col x = ∑ j ∈ T, w j := by
    have ht : T = univ.filter (fun j ↦ A.col x j ≠ 0) := by
      ext j
      rw [← mem_coe,eq,mem_support,mem_filter]
      simp
    rw [ht,sum_filter,dotProduct]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : A.col x j = 0
    · rw [ite_eq_right (not_not.mpr hj),hj,mul_zero]
    have one : A.col x j = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hj
    rw [ite_eq_left hj,one,mul_one]
  have tail : (∑ i, z (r i)) = ∑ j ∈ R, w j := by
    simp only [hw,hr,dotProduct_single,mul_one]
    exact (f.sum_comp (fun j ↦ w j.val)).trans (sum_attach R w)
  rw [tail,hw,hw,sum,ha,dotProduct_single,mul_one,one_mul,← insert_erase hc,
    sum_insert (notMem_erase _ _)]
end Spanning

theorem spanning_of_greedy (two : (
    open Module Binary in
    ∀ D : ℕ, 2 ≤ D → ∃ h : ℕ, 4 ≤ h ∧
      ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), rho L ≤ D →
      ∀ {κ : Type} [Fintype κ] (U : Submodule (ZMod 2) (κ → ZMod 2)),
        HasMinor (modTwo L) U →
        ∀ {m : ℕ} (a x : κ) (r q : Fin m → κ), StarChart U a x r q → m ≤ h)) (greedy : (
    open Module Binary in
    ∀ {M ι : Type} [Fintype M] [DecidableEq M] [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
      (A : Matrix M ι (ZMod 2)) (k h : ℕ), Shows U A → Complete A →
      Flag.nonregularity U ≤ k → (∀ e, (support (A.col e)).ncard ≤ h) →
        ∃ S : Set M, S.ncard ≤ k*h ∧ ∀ e, (support (A.col e) \ S).ncard ≤ 2)) :
    open Module Binary in
    ∀ D : ℕ, 2 ≤ D → ∃ a : ℕ, ∀ {M ι : Type} [Fintype M] [DecidableEq M] [Fintype ι]
      (L : Submodule ℚ (ι → ℚ)) (A : Matrix M ι (ZMod 2)), rho L ≤ D →
      Shows (modTwo L) A → Complete A →
        ∃ S : Set M, S.ncard ≤ a ∧ ∀ e, (support (A.col e) \ S).ncard ≤ 2 := by
  intro D hd
  obtain ⟨h,_,bound⟩ := two D hd
  refine ⟨(2*D-2)*(h+1),?_⟩
  intro M ι _ _ _ L A cap showing full
  have flags := cappedFlags D L (rho_le_iff.mp cap)
  apply greedy _ _ _ _ showing full (flags.1.trans flags.2)
  intro x
  let T := (support (A.col x)).toFinset
  have eq : (T : Set M) = support (A.col x) := Set.coe_toFinset _
  rw [← eq,Set.ncard_coe_finset]
  rcases T.eq_empty_or_nonempty with empty|⟨c,hc⟩
  · simp [empty]
  have minor : HasMinor (modTwo L) (modTwo L) :=
    ⟨ι,modTwo L,.refl,Equiv.refl _,Replication.copies_id _⟩
  obtain ⟨a,r,q,star⟩ := Spanning.star showing full x T eq hc
  have := bound L cap _ minor a x r q star
  rw [← card_erase_add_one hc]
  omega

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Distinct potentials on surviving marks

The dual of the potential space pinned on the surviving physical labels
records exactly the dependencies in the chosen section. Cleanliness
therefore rules out equal readings at any two surviving marks.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Cleaning

open Binary Block Replication Relations Wing Function
open scoped Classical

variable {E M : Type} (B : Relations.Rel E M) (S : Set (E ⊕ M))

def remain := {i : M | Sum.inr i ∉ S}

def pins := {e : E | Sum.inl e ∉ S}

def label (i : remain S) : E ⊕ M := .inr i.val

def potentials := copies (center B (Sum.inl '' pins S)) (label S)

variable [Fintype E] [Fintype M]

theorem dual_potentials :
    dual (potentials B S) = copies (center (dual B) S) (label S) := by
  have inj : Injective (label S) := fun _ _ h ↦ Subtype.ext (Sum.inr.inj h)
  have off : ∀ i, label S i ∉ Sum.inl '' pins S := by simp [label]
  rw [potentials,Mark.PanelDuality.dual_copies inj off]
  have eq : ((Sum.inl '' pins S) ∪ Set.range (label S))ᶜ = S := by
    ext x
    cases x with
    | inl e => simp [pins,label]
    | inr i =>
      constructor
      · intro h
        by_contra hn
        exact h (.inr ⟨⟨i,hn⟩,rfl⟩)
      · rintro h (⟨e,_,eq⟩ | ⟨j,eq⟩)
        · cases eq
        · exact j.property ((Sum.inr.inj eq).symm ▸ h)
  rw [eq]

theorem separates (clean : Clean (center (dual B) S)) :
    Separates (potentials B S) := by
  intro i j ne
  by_contra! h
  let z : Bits (remain S) := Pi.single i 1 - Pi.single j 1
  have mem : z ∈ dual (potentials B S) := by
    apply mem_dual.mpr
    intro x hx
    rw [show z = _ - _ from rfl,dotProduct_sub,dotProduct_single,dotProduct_single,h x hx,sub_self]
  rw [dual_potentials] at mem
  obtain ⟨x,hx,eq⟩ := mem_copies.mp mem
  have nz : x ≠ 0 := by
    rintro rfl
    have := congrFun eq i
    simp [z,ne] at this
  have sub : support (marks E M x) ⊆ {i.val,j.val} := by
    intro a ha
    change x (.inr a) ≠ 0 at ha
    have k : a ∈ remain S := fun hs ↦ ha ((mem_center_iff.mp hx).2 _ hs)
    by_contra out
    let t : remain S := ⟨a,k⟩
    have ti : t ≠ i := fun he ↦ out (.inl (congrArg Subtype.val he))
    have tj : t ≠ j := fun he ↦ out (.inr (congrArg Subtype.val he))
    apply ha
    change read (ZMod 2) (label S) x t = 0
    rw [eq]
    simp [z,ti,tj]
  have bound := (clean x hx nz).trans ((Set.ncard_le_ncard sub).trans (Set.ncard_insert_le _ _))
  simp at bound

theorem active_le :
    (active (center (dual B) S)).ncard ≤ (involved (potentials B S)).ncard := by
  have sub : active (center (dual B) S) ⊆ Subtype.val '' involved (potentials B S) := by
    rintro i ⟨x,hx,hi⟩
    have k : i ∈ remain S := fun hs ↦ hi ((mem_center_iff.mp hx).2 _ hs)
    refine ⟨⟨i,k⟩,?_,rfl⟩
    intro hu
    have mem : read (ZMod 2) (label S) x ∈ dual (potentials B S) := by
      rw [dual_potentials]
      exact mem_copies.mpr ⟨x,hx,rfl⟩
    have zero := mem_dual.mp mem _ hu
    rw [single_dotProduct,one_mul] at zero
    exact hi zero
  exact (Set.ncard_le_ncard sub).trans Set.ncard_image_le

end GroupOptimization.DeltaModularIP.Shared.Clique.Cleaning

end

/-! # Physical readings of the surviving differences

Separating the two endpoints forces their difference coordinate to
survive the physical pinning. Conversely every physical section word
lifts to a pinned potential word by surjectivity on physical labels.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Cleaning

open Binary Block Replication Relations Wing
open scoped Classical

variable {E M : Type} {U : Space E} {B : Relations.Rel E M} {q : Arc M → E}
    (P : Potentials U B q) (S : Set (E ⊕ M))

def original (e : Arc (remain S)) : Arc M :=
  ⟨(e.val.1.val,e.val.2.val),fun h ↦ e.property (Subtype.ext h)⟩

include P

theorem one_mem : 1 ∈ potentials B S := by
  refine mem_copies.mpr ⟨_,mem_center_iff.mpr ⟨P.constant,?_⟩,rfl⟩
  rintro _ ⟨i,_,rfl⟩
  rfl

theorem edge_survives (sep : Separates (potentials B S)) (e : Arc (remain S)) :
    q (original S e) ∈ (pins S)ᶜ := by
  intro hit
  obtain ⟨y,hy,diff⟩ := sep _ _ e.property
  obtain ⟨x,hx,rfl⟩ := mem_copies.mp hy
  obtain ⟨mem,zero⟩ := mem_center_iff.mp hx
  have eq := zero _ ⟨_,hit,rfl⟩
  rw [P.edges x mem (original S e)] at eq
  apply diff
  exact add_right_cancel (eq.trans (CharTwo.add_self_eq_zero _).symm)

theorem differences (sep : Separates (potentials B S)) :
    ∃ p : Arc (remain S) → ↥((pins S)ᶜ),
      copies (sectionSpace U (pins S)ᶜ) p = (potentials B S).map (pairValues (remain S)) := by
  let p : Arc (remain S) → ↥((pins S)ᶜ) := fun e ↦
    ⟨_,edge_survives P S sep e⟩
  refine ⟨p,?_⟩
  have read_eq (x : Bits (E ⊕ M)) (hx : x ∈ B) :
      read (ZMod 2) p (restrictCoords (ZMod 2) (pins S)ᶜ (phys E M x)) =
        pairValues (remain S) (read (ZMod 2) (label S) x) :=
    funext fun e ↦ P.edges x hx (original S e)
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨w,hw,zero,rfl⟩ := mem_sectionSpace.mp hy
    rw [← P.columns] at hw
    obtain ⟨x,hx,rfl⟩ := hw
    refine ⟨_,mem_copies.mpr ⟨x,mem_center_iff.mpr ⟨hx,?_⟩,rfl⟩,(read_eq x hx).symm⟩
    rintro _ ⟨i,hi,rfl⟩
    exact congrFun zero ⟨i,fun h ↦ h hi⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨x,hx,rfl⟩ := mem_copies.mp hy
  obtain ⟨mem,zero⟩ := mem_center_iff.mp hx
  have hu : phys E M x ∈ U := P.columns ▸ (show phys E M x ∈ B.map (phys E M) from ⟨x,mem,rfl⟩)
  refine mem_copies.mpr ⟨_,mem_sectionSpace.mpr ⟨_,hu,?_,rfl⟩,read_eq x mem⟩
  funext i
  exact zero _ ⟨i.val,not_not.mp i.property,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Clique.Cleaning

end

/-! # Greedily absorbing columns with three or more uncovered rows

Each step adds at most h rows and gives a nonregular layer on the
labels supported by the rows so far. The flag bound limits these steps.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Function Binary

theorem greedy_of_grade (grade : (
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    ∀ {M ι : Type} [Fintype M] [DecidableEq M] [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
      (A : Matrix M ι (ZMod 2)), Shows U A → Complete A → ∀ (S : Set M) (e : ι),
      3 ≤ (support (A.col e) \ S).ncard →
      ¬ Regular (Flag.grade U (labelsOn A S) (labelsOn A (S ∪ support (A.col e)))))) :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    ∀ {M ι : Type} [Fintype M] [DecidableEq M] [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
      (A : Matrix M ι (ZMod 2)) (k h : ℕ), Shows U A → Complete A →
      Flag.nonregularity U ≤ k → (∀ e, (support (A.col e)).ncard ≤ h) →
        ∃ S : Set M, S.ncard ≤ k*h ∧ ∀ e, (support (A.col e) \ S).ncard ≤ 2 := by
  classical
  intro M ι _ _ _ U A k h shows complete budget width
  by_contra! fail
  have step (S : Set M) : ∃ T : Set M, S ⊆ T ∧ T.ncard ≤ S.ncard + h ∧
      (S.ncard ≤ k*h → ¬ Regular (Flag.grade U (labelsOn A S) (labelsOn A T))) := by
    by_cases small : S.ncard ≤ k*h
    · obtain ⟨e,large⟩ := fail S small
      refine ⟨S ∪ support (A.col e),Set.subset_union_left,?_,fun _ ↦ ?_⟩
      · exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (width e) _)
      exact grade U A shows complete S e large
    exact ⟨S,Set.Subset.rfl,Nat.le_add_right _ _,fun h ↦ (small h).elim⟩
  choose nextS sub size bad using step
  let F : ℕ → Set M := Nat.rec ∅ (fun _ S ↦ nextS S)
  have mono : Monotone F := monotone_nat_of_le_succ fun i ↦ sub (F i)
  have bound (i : ℕ) : (F i).ncard ≤ i*h := by
    induction i with
    | zero => simp [F]
    | succ i ih =>
      rw [Nat.succ_mul]
      exact (size (F i)).trans (Nat.add_le_add_right ih _)
  have labels : Monotone (fun i ↦ labelsOn A (F i)) :=
    fun _ _ le _ he ↦ Set.Subset.trans he (mono le)
  have many := Flag.chain_le U _ (k+1) labels fun i hi ↦
    bad (F i) ((bound i).trans (Nat.mul_le_mul_right h (Nat.le_of_lt_succ hi)))
  omega

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Spanning cliques and projections with repeated labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Replication

theorem greedy :
    ∀ {M ι : Type} [Fintype M] [DecidableEq M] [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
      (A : Matrix M ι (ZMod 2)) (k h : ℕ), Shows U A → Complete A →
      Flag.nonregularity U ≤ k → (∀ e, (support (A.col e)).ncard ≤ h) →
        ∃ S : Set M, S.ncard ≤ k*h ∧ ∀ e, (support (A.col e) \ S).ncard ≤ 2 := greedy_of_grade fanoGrade

theorem spanning :
    ∀ D : ℕ, 2 ≤ D → ∃ a : ℕ, ∀ {M ι : Type} [Fintype M] [DecidableEq M] [Fintype ι]
      (L : Submodule ℚ (ι → ℚ)) (A : Matrix M ι (ZMod 2)), rho L ≤ D →
      Shows (modTwo L) A → Complete A →
        ∃ S : Set M, S.ncard ≤ a ∧ ∀ e, (support (A.col e) \ S).ncard ≤ 2 := spanning_of_greedy twoStar greedy

theorem copyLift :
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (L : Submodule ℚ (ι → ℚ)) (q : κ → ι),
      ∃ M : Submodule ℚ (κ → ℚ), rho M ≤ rho L ∧ modTwo M = Replication.copies (modTwo L) q := by
  intro ι κ _ _ L q
  obtain ⟨M,le,red⟩ := Lifting.projection L (Set.range q)
  let r : κ → Set.range q := fun i ↦ ⟨q i,Set.mem_range_self i⟩
  have sur : Surjective r := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  refine ⟨copies M r,(rho_copies sur _).trans_le le,?_⟩
  rw [modTwo_copies sur,red]
  change copies (copies (modTwo L) (Subtype.val : Set.range q → ι)) r = _
  rw [copies_comp]
  rfl

theorem Points.complete {M ι T : Type} [DecidableEq M]
    {A : Matrix M ι (ZMod 2)} {p : T → M → ZMod 2} (pts : Points A p) :
    Complete A := by
  obtain ⟨o,ho⟩ := pts.origin
  constructor
  · intro i
    obtain ⟨j,hj⟩ := pts.units i
    have ne : j ≠ o := by
      rintro rfl
      have := congrFun (hj.symm.trans ho) i
      simp at this
    obtain ⟨e,he⟩ := pts.all j o ne
    exact ⟨e,by rw [he,hj,ho,add_zero]⟩
  intro i j ij
  obtain ⟨a,ha⟩ := pts.units i
  obtain ⟨b,hb⟩ := pts.units j
  have ne : a ≠ b := by
    rintro rfl
    have := congrFun (ha.symm.trans hb) i
    simp [ij] at this
  obtain ⟨e,he⟩ := pts.all a b ne
  exact ⟨e,by rw [he,ha,hb]⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # The two fibers of erasure on a binary word plane -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.WordPlane

open Relations Function Block
open scoped Classical

variable {E : Type} {X : Space E} {w z x : Bits E}

theorem erase_support (w x : Bits E) :
    support (eraseWord w x) = support x \ support w := by
  ext i
  change (support w)ᶜ.indicator x i ≠ 0 ↔ x i ≠ 0 ∧ i ∉ support w
  by_cases h : i ∈ support w <;> simp [h]

theorem erase_zero (w x : Bits E) : eraseWord w x = 0 ↔ support x ⊆ support w := by
  rw [← support_eq_empty_iff,erase_support,Set.sdiff_eq_empty]

theorem tiny (hw : Pair.Elementary X w) (hx : x ∈ X) (sub : support x ⊆ support w) :
    x = 0 ∨ x = w := by
  by_cases zero : x = 0
  · exact .inl zero
  exact .inr (bits_equal (Set.Subset.antisymm sub (hw.2.2 _ hx zero sub)))

theorem mem_section :
    x ∈ center X (support w ∪ support z)ᶜ ↔
      x ∈ X ∧ support x ⊆ support w ∪ support z := by
  rw [Wing.mem_center_iff]
  exact and_congr_right fun _ ↦ ⟨fun h i hi ↦ by
    by_contra bad
    exact hi (h i bad),fun h i hi ↦ by
    by_contra bad
    exact hi (h bad)⟩

theorem four (hw : Pair.Elementary X w) (hz : CrossesWord X w z)
    (hx : x ∈ center X (support w ∪ support z)ᶜ) :
    x = 0 ∨ x = w ∨ x = z ∨ x = z + w := by
  obtain ⟨mem,sub⟩ := mem_section.mp hx
  have le : support (eraseWord w x) ⊆ support (eraseWord w z) := by
    rw [erase_support,erase_support]
    exact fun _ h ↦ ⟨(sub h.1).resolve_left h.2,h.2⟩
  rcases tiny hz.2.1 (Submodule.mem_map_of_mem mem) le with zero|eq
  · exact (tiny hw mem ((erase_zero _ _).mp zero)).imp_right Or.inl
  have diff : support (x-z) ⊆ support w := by
    rw [← erase_zero,map_sub,eq,sub_self]
  rcases tiny hw (X.sub_mem mem hz.1) diff with a|a
  · exact .inr (.inr (.inl (sub_eq_zero.mp a)))
  exact .inr (.inr (.inr ((sub_eq_iff_eq_add.mp a).trans (add_comm _ _))))

theorem elementary (hw : Pair.Elementary X w) (hx : x ∈ X)
    (proj : Pair.Elementary (X.map (eraseWord w)) (eraseWord w x))
    (miss : ¬ support w ⊆ support x) : Pair.Elementary X x := by
  have zero {y : Bits E} (hy : y ∈ X) (sub : support y ⊆ support x)
      (eq : eraseWord w y = 0) : y = 0 :=
    (tiny hw hy ((erase_zero _ _).mp eq)).resolve_right (fun h ↦ miss (h ▸ sub))
  refine ⟨hx,fun e ↦ proj.2.1 (by rw [e,map_zero]),?_⟩
  intro y hy ny sub
  have le : support (eraseWord w y) ⊆ support (eraseWord w x) := by
    rw [erase_support,erase_support]
    exact fun _ h ↦ ⟨sub h.1,h.2⟩
  have eq := (tiny proj (Submodule.mem_map_of_mem hy) le).resolve_left
    (fun e ↦ ny (zero hy sub e))
  have same : y = x := by
    apply sub_eq_zero.mp
    apply zero (X.sub_mem hy hx)
    · intro i h
      by_contra no
      have a : x i = 0 := not_ne_iff.mp no
      have b : y i = 0 := not_ne_iff.mp (fun t ↦ no (sub t))
      exact h (by rw [Pi.sub_apply,a,b,sub_self])
    rw [map_sub,eq,sub_self]
  exact same ▸ Set.Subset.rfl

end GroupOptimization.DeltaModularIP.Shared.Clique.WordPlane

/-! # Dimension and elementary words in a crossing plane -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function Block Module
open scoped Classical

namespace WordPlane

variable {E : Type} {X : Space E} {w z : Bits E}

theorem rank [Fintype E] (hw : Pair.Elementary X w) (hz : CrossesWord X w z) :
    finrank (ZMod 2) (center X (support w ∪ support z)ᶜ) = 2 := by
  let Y := center X (support w ∪ support z)ᶜ
  have wm : w ∈ Y := mem_section.mpr ⟨hw.1,Set.subset_union_left⟩
  have zm : z ∈ Y := mem_section.mpr ⟨hz.1,Set.subset_union_right⟩
  have eq : (Y : Set (Bits E)) = {0,w,z,z+w} := by
    refine Set.Subset.antisymm (fun _ h ↦ four hw hz h) ?_
    rintro _ (rfl|rfl|rfl|rfl)
    · exact Y.zero_mem
    · exact wm
    · exact zm
    exact Y.add_mem zm wm
  have ew := (erase_zero w w).mpr Set.Subset.rfl
  have ez := hz.2.1.2.1
  have nz : 0 ≠ z := fun e ↦ ez (by rw [← e,map_zero])
  have ns : 0 ≠ z+w := by
    intro e
    have k := congrArg (eraseWord w) e
    rw [map_zero,map_add,ew,add_zero] at k
    exact ez k.symm
  have diff : w ≠ z := fun e ↦ ez (by rw [← e,ew])
  have three : ({w,z,z+w} : Set (Bits E)).ncard = 3 := by
    refine Set.ncard_eq_three.mpr ⟨_,_,_,diff,?_,?_,rfl⟩
    · intro e
      exact nz (add_right_cancel ((zero_add w).trans e))
    intro e
    exact hw.2.1 (add_left_cancel ((add_zero z).trans e)).symm
  have count : (Y : Set (Bits E)).ncard = 4 := by
    rw [eq,Set.ncard_insert_of_notMem (by simp [hw.2.1.symm,nz,ns]),three]
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at count
  change Fintype.card ↥Y = 4 at count
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at count
  exact Nat.pow_right_injective (by decide : 1 < 2) (show 2 ^ finrank (ZMod 2) Y = 2^2 from count)

end WordPlane

theorem wordPlane :
    open Finset Matrix Binary Cap Saturation in
    ∀ {E : Type} [Fintype E] (X : Space E) (w z : Bits E), Pair.Elementary X w →
      CrossesWord X w z →
      let Y := center X (support w ∪ support z)ᶜ
      finrank (ZMod 2) Y = 2 ∧ ∀ x ∈ Y, x ≠ 0 → Pair.Elementary X x := by
  intro E _ X w z hw hz
  refine ⟨WordPlane.rank hw hz,?_⟩
  intro x hx nx
  rcases (WordPlane.four hw hz hx).resolve_left nx with rfl|rfl|rfl
  · exact hw
  · apply WordPlane.elementary hw hz.1 hz.2.1
    obtain ⟨i,hi,zero⟩ := hz.2.2.2
    exact fun sub ↦ sub hi zero
  · apply WordPlane.elementary hw (X.add_mem hz.1 hw.1)
    · rw [map_add,(WordPlane.erase_zero w w).mpr Set.Subset.rfl,add_zero]
      exact hz.2.1
    obtain ⟨i,hi,one⟩ := hz.2.2.1
    have hit : w i = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hi
    exact fun sub ↦ sub hi (by rw [Pi.add_apply,one,hit,CharTwo.add_self_eq_zero])

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Affine coordinates for a separating space of vertex potentials -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Matrix
open scoped Classical

theorem presentPoints :
    open Finset Module Binary Function Cap Saturation in
    ∀ {T : Type} [Fintype T] [DecidableEq T] (V : Submodule (ZMod 2) (T → ZMod 2)),
      1 ∈ V → Separates V → Nonempty T →
      ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
        (A : Matrix M (Arc T) (ZMod 2)) (p : T → M → ZMod 2),
        Shows (V.map (pairValues T)) A ∧ Points A p ∧ involved V = Active p := by
  intro T _ _ V one sep nonempty
  obtain ⟨o⟩ := nonempty
  -- Choose the vertex o as origin, then take coordinate slots for the kernel.
  let W := V ⊓ LinearMap.ker (LinearMap.proj o)
  obtain ⟨P⟩ := Wing.chart_exists W Set.univ
  let p (i : T) (j : P.slots) := P.row j.val i
  have unit (j : P.slots) : p j.val = Pi.single j 1 := by
    funext k
    simp only [p,P.entry k.val k.property j.val j.property,Pi.single_apply,Subtype.ext_iff]
    split_ifs <;> rfl
  have eval_mem (u : P.slots → ZMod 2) : (fun i ↦ u ⬝ᵥ p i) ∈ W := by
    have h : (fun i ↦ u ⬝ᵥ p i) = ∑ j : P.slots, u j • P.row j.val := by
      funext i
      simp [dotProduct,p,Finset.sum_apply]
    rw [h]
    exact W.sum_mem fun j _ ↦ W.smul_mem _ (P.mem j.val j.property)
  have span (x : T → ZMod 2) (hx : x ∈ W) :
      ∃ u : P.slots → ZMod 2, x = fun i ↦ u ⬝ᵥ p i := by
    let u := fun j : P.slots ↦ x j.val
    refine ⟨u,(P.basis x).unique ⟨hx,Set.subset_univ _,fun _ _ ↦ rfl⟩
      ⟨eval_mem u,Set.subset_univ _,?_⟩⟩
    intro i hi
    let j : P.slots := ⟨i,hi.2⟩
    change u ⬝ᵥ p j.val = x i
    rw [unit,dotProduct_single,mul_one]
  -- The constant removed to normalize the potential is exactly its affine offset.
  have affine (x : T → ZMod 2) :
      x ∈ V ↔ ∃ (u : P.slots → ZMod 2) (a : ZMod 2), ∀ i, u ⬝ᵥ p i + a = x i := by
    constructor
    · intro hx
      have h : x - x o • (1 : T → ZMod 2) ∈ W := by
        refine ⟨V.sub_mem hx (V.smul_mem _ one),LinearMap.mem_ker.mpr ?_⟩
        change x o - x o * 1 = 0
        simp
      obtain ⟨u,hu⟩ := span _ h
      refine ⟨u,x o,fun i ↦ ?_⟩
      rw [← congrFun hu i]
      simp
    rintro ⟨u,a,ha⟩
    have he : x = (fun i ↦ u ⬝ᵥ p i) + a • (1 : T → ZMod 2) := by
      funext i
      simp [ha]
    rw [he]
    exact V.add_mem (eval_mem u).1 (V.smul_mem _ one)
  let A : Matrix P.slots (Arc T) (ZMod 2) :=
    of fun j e ↦ p e.val.1 j + p e.val.2 j
  have col (e : Arc T) : A.col e = p e.val.1 + p e.val.2 := rfl
  refine ⟨P.slots,inferInstance,inferInstance,A,p,?_,⟨?_,⟨o,?_⟩,?_,?_⟩,?_⟩
  · intro z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨u,a,ha⟩ := (affine x).mp hx
      refine ⟨u,fun e ↦ ?_⟩
      change x e.val.1 + x e.val.2 = _
      rw [← ha,← ha,col,dotProduct_add,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    rintro ⟨u,hu⟩
    refine ⟨_,(eval_mem u).1,?_⟩
    funext e
    rw [hu,col,dotProduct_add]
    rfl
  · intro i j he
    by_contra ne
    obtain ⟨x,hx,hn⟩ := sep i j ne
    obtain ⟨u,a,ha⟩ := (affine x).mp hx
    exact hn (by rw [← ha,← ha,he])
  · funext j
    exact LinearMap.mem_ker.mp (P.mem j.val j.property).2
  · exact fun j ↦ ⟨j.val,unit j⟩
  · exact fun i k ne ↦ ⟨⟨(i,k),ne⟩,rfl⟩
  · ext t
    simp only [involved,Active,Set.mem_ofPred_eq,affine,Pi.single_apply]

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # A uniform bound for points in even affine dependencies -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem pointBound :
    ∀ D : ℕ, 2 ≤ D → ∃ b : ℕ, ∀ {M T ι : Type}
      [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T] [Fintype ι]
      (L : Submodule ℚ (ι → ℚ)) (A : Matrix M ι (ZMod 2))
      (p : T → M → ZMod 2), rho L ≤ D → Shows (modTwo L) A → Points A p →
        (Active p).ncard ≤ b := by
  intro D hd
  obtain ⟨a,kill⟩ := spanning D hd
  obtain ⟨h,_,star⟩ := twoStar D hd
  obtain ⟨b,count⟩ := countPoints a h
  refine ⟨b,?_⟩
  intro M T ι _ _ _ _ _ L A p cap showing pts
  obtain ⟨S,size,pairs⟩ := kill L A cap showing pts.complete
  have minor : HasMinor (modTwo L) (modTwo L) :=
    ⟨ι,modTwo L,.refl,Equiv.refl _,Replication.copies_id _⟩
  exact count A p S pts size pairs (repeated _ _ _ h showing pts (star L cap _ minor))

theorem differenceBound :
    ∀ D : ℕ, 2 ≤ D → ∃ b : ℕ, ∀ {ι T : Type} [Fintype ι] [Fintype T] [DecidableEq T]
      (L : Submodule ℚ (ι → ℚ)) (V : Submodule (ZMod 2) (T → ZMod 2)) (q : Arc T → ι),
      rho L ≤ D → 1 ∈ V → Separates V →
      Replication.copies (modTwo L) q = V.map (pairValues T) → (involved V).ncard ≤ b := by
  intro D hd
  obtain ⟨b,bound⟩ := pointBound D hd
  refine ⟨b,?_⟩
  intro ι T _ _ _ L V q cap one sep eq
  cases isEmpty_or_nonempty T with
  | inl emp => exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)
  | inr ne =>
    obtain ⟨M,_,_,A,p,showing,pts,same⟩ := presentPoints V one sep ne
    obtain ⟨K,le,red⟩ := copyLift L q
    rw [same]
    exact bound K A p (le.trans cap) (by rwa [red,eq]) pts

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Bounding the active marks in a clean section -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Binary Cleaning
open scoped Classical

theorem cleanBound :
    open Finset Matrix Module Function Cap Saturation in
    open Relations in
    ∀ D : ℕ, 2 ≤ D → ∃ b : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M]
      (L : Submodule ℚ (E → ℚ)) (B : Relations.Rel E M) (q : Arc M → E),
      rho L ≤ D → Potentials (modTwo L) B q →
      ∀ X, Section (dual B) X → Clean X → (active X).ncard ≤ b := by
  intro D hd
  obtain ⟨b,bound⟩ := differenceBound D hd
  refine ⟨b,?_⟩
  rintro E M _ _ L B q cap P _ ⟨S,rfl⟩ clean
  have sep := separates B S clean
  obtain ⟨p,eq⟩ := differences P S sep
  obtain ⟨K,le,red⟩ := Lifting.pin L (pins S)ᶜ
  exact (active_le B S).trans (bound K (potentials B S) p (le.trans cap)
    (one_mem P S) sep (by rwa [red]))

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Reading a nonzero linear form by a coordinate of a private plane -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Section

open Module Binary Function Relations Block
open scoped Classical

variable {E M : Type} {X : Space E} {D : Set E} {w : Bits E}

theorem mem {x : Bits E} :
    x ∈ center X Dᶜ ↔ x ∈ X ∧ support x ⊆ D := by
  rw [center,Submodule.mem_inf,LinearMap.mem_ker]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_,fun h ↦ ?_⟩
  · exact by_contra fun hn ↦ hi (congrFun h ⟨i,hn⟩)
  · exact funext fun i ↦ show x i = 0 from by_contra fun hn ↦ i.property (h hn)

variable [Fintype E]

/-- On a space of dimension at most one, there is a single word whose
support contains all the other supports. -/
theorem largest (K : Space E) (low : finrank (ZMod 2) K ≤ 1) :
    ∃ v ∈ K, ∀ y ∈ K, support y ⊆ support v := by
  by_cases bot : K = ⊥
  · subst K
    refine ⟨0,Submodule.zero_mem _,fun y hy ↦ ?_⟩
    rw [Submodule.mem_bot] at hy
    rw [hy]
  obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  have eq : Submodule.span (ZMod 2) {v} = K :=
    Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
      (low.trans_eq (finrank_span_singleton nz).symm)
  refine ⟨v,hv,?_⟩
  intro y hy
  rw [← eq,Submodule.mem_span_singleton] at hy
  obtain ⟨a,rfl⟩ := hy
  intro i hi
  exact fun zero ↦ hi (by simp [zero])

theorem slot (small : finrank (ZMod 2) (center X Dᶜ) ≤ 2)
    (minimal : ∀ x ∈ center X Dᶜ, x ≠ 0 → Pair.Elementary X x)
    (g : Bits E →ₗ[ZMod 2] ZMod 2) (live : ∃ x ∈ center X Dᶜ, g x ≠ 0) :
    ∃ e ∈ D, ∀ x ∈ center X Dᶜ, x e = g x := by
  let Y := center X Dᶜ
  let K := Y ⊓ LinearMap.ker g
  obtain ⟨u,hu,nu⟩ := live
  have low : finrank (ZMod 2) K ≤ 1 := by
    by_contra! large
    have eq : K = Y := Submodule.eq_of_le_of_finrank_le inf_le_left
      (small.trans large)
    exact nu (LinearMap.mem_ker.mp (show u ∈ K from eq.symm ▸ hu).2)
  obtain ⟨v,hv,big⟩ := largest K low
  have diff : ¬ support u ⊆ support v := by
    intro le
    have un : u ≠ 0 := fun eq ↦ nu (eq ▸ map_zero g)
    have vn : v ≠ 0 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp un
      exact fun eq ↦ le (show i ∈ support u from hi) (congrFun eq i)
    have eq := bits_equal (Set.Subset.antisymm le
      ((minimal v hv.1 vn).2.2 u hu.1 un le))
    exact nu (eq.symm ▸ LinearMap.mem_ker.mp hv.2)
  obtain ⟨e,he,off⟩ := Set.not_subset.mp diff
  have one : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  have ue : u e = 1 := one _ he
  refine ⟨e,(mem.mp hu).2 he,?_⟩
  intro x hx
  have ker : x - g x • u ∈ K :=
    ⟨Y.sub_mem hx (Y.smul_mem _ hu),LinearMap.mem_ker.mpr (by simp [one _ nu])⟩
  have zero : (x - g x • u) e = 0 := by_contra fun ne ↦ off (big _ ker ne)
  simpa [ue,sub_eq_zero] using zero

theorem section_of_rank {f : Bits E →ₗ[ZMod 2] Bits M}
    (kept : w ∈ center X Dᶜ)
    (minimal : ∀ x ∈ center X Dᶜ, x ≠ 0 → Pair.Elementary X x)
    (small : finrank (ZMod 2) (center X Dᶜ) ≤ 2)
    (lower : finrank (ZMod 2) (center X Dᶜ) ≤ finrank (ZMod 2) ((center X Dᶜ).map f))
    (full : finrank (ZMod 2) (X.map f) ≤ finrank (ZMod 2) ((center X Dᶜ).map f)) :
    PublicSection X f w D := by
  let Y := center X Dᶜ
  have eq := Submodule.eq_of_le_of_finrank_le
    (Submodule.map_mono (show Y ≤ X from inf_le_left) (f := f)) full
  refine ⟨kept,eq,?_,?_⟩
  · intro x hx zero
    have rank := finrank_map_add_finrank_inf_ker Y f
    have bot : Y ⊓ LinearMap.ker f = ⊥ :=
      Submodule.finrank_eq_zero.mp (by dsimp [Y] at *; omega)
    have h : x ∈ Y ⊓ LinearMap.ker f := ⟨hx,LinearMap.mem_ker.mpr zero⟩
    rwa [bot,Submodule.mem_bot] at h
  · rintro i ⟨y,hy,nz⟩
    rw [← eq] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact slot small minimal ((LinearMap.proj i).comp f) ⟨x,hx,nz⟩

end GroupOptimization.DeltaModularIP.Shared.Clique.Section

/-! # Keeping a prescribed elementary word in a faithful public section -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Module Binary Function Relations Block
open scoped Classical

theorem findSection_of_growth (grow : (
    open Finset Matrix Cap Saturation in
    ∀ {E : Type} [Fintype E] (A : Space E) (S : Set E), Component A S →
      let X := center A Sᶜ
      ∀ w, Pair.Elementary X w → ∀ g : Bits E →ₗ[ZMod 2] ZMod 2,
        g w = 0 → (∃ z ∈ X, g z ≠ 0) → ∃ z, CrossesWord X w z ∧ g z ≠ 0)) (plane : (
    open Finset Matrix Cap Saturation in
    ∀ {E : Type} [Fintype E] (X : Space E) (w z : Bits E), Pair.Elementary X w →
      CrossesWord X w z →
      let Y := center X (support w ∪ support z)ᶜ
      finrank (ZMod 2) Y = 2 ∧ ∀ x ∈ Y, x ≠ 0 → Pair.Elementary X x)) :
    open Finset Matrix Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      let X := center A Sᶜ
      ∀ f : Bits E →ₗ[ZMod 2] Bits M, finrank (ZMod 2) (X.map f) ≤ 2 →
      ∀ w, Pair.Elementary X w → f w ≠ 0 → ∃ D ⊆ S, PublicSection X f w D := by
  intro E M _ _ A S comp X f dim w hw nz
  let L := Submodule.span (ZMod 2) {f w}
  have rank : finrank (ZMod 2) L = 1 := finrank_span_singleton nz
  have inside (Y : Space E) (keep : w ∈ Y) : L ≤ Y.map f :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨w,keep,rfl⟩)
  have ws := (Section.mem.mp (show w ∈ center A Sᶜ from hw.1)).2
  by_cases one : X.map f ≤ L
  · let Y := center X (support w)ᶜ
    have kept : w ∈ Y := Section.mem.mpr ⟨hw.1,Set.Subset.rfl⟩
    have unique (x) (hx : x ∈ Y) (ne : x ≠ 0) : x = w := by
      have sub := (Section.mem.mp hx).2
      exact bits_equal (Set.Subset.antisymm sub (hw.2.2 x hx.1 ne sub))
    have le : Y ≤ Submodule.span (ZMod 2) {w} := by
      intro x hx
      by_cases zero : x = 0
      · rw [zero]
        exact Submodule.zero_mem _
      rw [unique x hx zero]
      exact Submodule.subset_span (Set.mem_singleton w)
    have low := (Submodule.finrank_mono le).trans_eq (finrank_span_singleton hw.2.1)
    have lower := Submodule.finrank_mono (inside Y kept)
    refine ⟨support w,ws,Section.section_of_rank kept ?_ (low.trans (by decide))
      (low.trans (rank.symm.le.trans lower)) ((Submodule.finrank_mono one).trans lower)⟩
    exact fun x hx ne ↦ (unique x hx ne).symm ▸ hw
  -- A reading annihilating the first word forces a second independent image.
  obtain ⟨y,hy,out⟩ := Set.not_subset.mp
    (show ¬ (X.map f : Set (Bits M)) ⊆ (L : Set (Bits M)) from one)
  obtain ⟨g,live,ker⟩ := Submodule.exists_le_ker_of_notMem (show y ∉ L from out)
  obtain ⟨u,hu,rfl⟩ := hy
  have zero : (g.comp f) w = 0 :=
    LinearMap.mem_ker.mp (ker (Submodule.subset_span (Set.mem_singleton (f w))))
  obtain ⟨z,hz,away⟩ := grow A S comp w hw (g.comp f) zero ⟨u,hu,live⟩
  let D := support w ∪ support z
  let Y := center X Dᶜ
  have kept : w ∈ Y := Section.mem.mpr ⟨hw.1,Set.subset_union_left⟩
  have other : z ∈ Y := Section.mem.mpr ⟨hz.1,Set.subset_union_right⟩
  have lower : 2 ≤ finrank (ZMod 2) (Y.map f) := by
    by_contra! small
    have eq := Submodule.eq_of_le_of_finrank_le (inside Y kept) (by omega)
    have mem : f z ∈ L := eq.symm ▸ (show f z ∈ Y.map f from ⟨z,other,rfl⟩)
    exact away (LinearMap.mem_ker.mp (ker mem))
  obtain ⟨rankY,minimal⟩ := plane X w z hw hz
  have zs := (Section.mem.mp (show z ∈ center A Sᶜ from hz.1)).2
  exact ⟨D,Set.union_subset ws zs,Section.section_of_rank kept minimal rankY.le
    (rankY.le.trans lower) (dim.trans lower)⟩

theorem findSection :
    open Finset Matrix Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      let X := center A Sᶜ
      ∀ f : Bits E →ₗ[ZMod 2] Bits M, finrank (ZMod 2) (X.map f) ≤ 2 →
      ∀ w, Pair.Elementary X w → f w ≠ 0 → ∃ D ⊆ S, PublicSection X f w D := findSection_of_growth growWord wordPlane

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Releasing a private section at its non-root contact slots -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Function Relations Block
open scoped Classical

theorem release :
    open Matrix Module Binary Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] {k : ℕ} (X : Space E)
      (S D : Set E) (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
      (r : M) (h : Reading M k), LabelRule X f r → SectionGain X S D f g h →
        ∃ J slot, Released X S f g r h J slot := by
  intro E M _ _ _ k X S D f g r h rule gain
  choose! slot inside read using gain.slot
  let J := D \ slot '' {i ∈ contacts X f | i ≠ r}
  have off (i) (hi : i ∈ contacts X f) (ne : i ≠ r) : slot i ∉ J :=
    fun hx ↦ hx.2 ⟨i,⟨hi,ne⟩,rfl⟩
  refine ⟨J,slot,Set.sdiff_subset.trans gain.sub,?_,?_⟩
  · intro x hx sub
    have mem : x ∈ center X Dᶜ := Section.mem.mpr ⟨hx,sub.trans Set.sdiff_subset⟩
    have zero (i) (ne : i ≠ r) : f x i = 0 := by
      by_contra nz
      have hi : i ∈ contacts X f := ⟨f x,⟨x,hx,rfl⟩,nz⟩
      exact off i hi ne (sub (show x (slot i) ≠ 0 by rwa [read i hi x mem]))
    have root := rule.2.1 x hx
    rw [sum_eq_single_of_mem r (mem_univ _) (fun i _ ne ↦ zero i ne)] at root
    apply gain.faithful x mem
    funext i
    by_cases eq : i = r
    · exact eq.symm ▸ root
    exact zero i eq
  intro i hi ne
  have hit := rule.2.2 i hi ne
  rw [← gain.equal] at hit
  obtain ⟨x,hx,eq⟩ := hit
  refine ⟨gain.sub (inside i hi),off i hi ne,x,hx.1,?_,?_,eq,(gain.value x hx).trans
    (congrArg h eq)⟩
  · intro e he
    by_cases same : e = slot i
    · exact .inl same
    refine .inr ⟨(Section.mem.mp hx).2 he,?_⟩
    rintro ⟨j,⟨hj,jr⟩,rfl⟩
    have ji : j ≠ i := fun bad ↦ same (congrArg slot bad)
    apply he
    rw [read j hj x hx,eq]
    simp [pair,jr,ji]
  · rw [read i hi x hx,eq]
    simp [pair,ne]

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Contact and release data on each private space -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function

theorem threeSections :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E M : Type} {k : ℕ} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
      let X := center A Sᶜ
      ∀ (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
        (β : Fin k) (a : Bits M →ₗ[ZMod 2] ZMod 2),
      finrank (ZMod 2) (X.map f) ≤ 2 → LiftsBit X f g β a →
      ∃ (D : Fin 3 → Set E) (h : Fin 3 → Reading M k),
        (∀ i, SectionGain X S (D i) f g (h i)) ∧ ∀ y ∈ X.map f, ∑ i, h i y β = a y := threeSections_of_tests threeTests findSection

variable {E M : Type} [Fintype E] [Fintype M] {k l : ℕ} {U A W : Space E}
    {Q : Set E} {tag : E → E} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}

/-- A nonempty tag fiber is a component with at most three public contacts. -/
theorem SplitDisplay.local_data (disp : SplitDisplay U Q l tag A W f g) (i : E)
    (hit : (tag ⁻¹' {i}).Nonempty) :
    Component A (tag ⁻¹' {i}) ∧ (boundary A tag f i).ncard ≤ 3 ∧
    ∀ x ∈ privateSpace A tag i, ∑ v, f x v = 0 := by
  obtain ⟨e,(eq : tag e = i)⟩ := hit
  refine ⟨eq ▸ disp.indecomposable e,?_,fun x hx ↦ disp.cells.2.1 x hx.1⟩
  obtain ⟨D,small,sub⟩ := disp.cells.2.2 i
  rw [Nat.card_coe_set_eq] at small
  refine (Set.ncard_le_ncard ?_).trans small
  rintro v ⟨_,⟨x,hx,rfl⟩,live⟩
  exact sub x hx.1 (Pair.mem_onSet.mp hx).2 live

namespace WireTriple

/-- Each choice of scalar lifts gives three released readings at the selected root.
An empty tag has no links and needs no pins. -/
theorem local_release [Nonempty E] (disp : SplitDisplay U Q l tag A W f g)
    (i : E) (r : M) (root : (boundary A tag f i).Nonempty → r ∈ boundary A tag f i)
    (β : Fin k) (a : Bits M →ₗ[ZMod 2] ZMod 2)
    (lift : LiftsBit (privateSpace A tag i) f g β a) :
    ∃ h : Fin 3 → Reading M k,
      (∀ t, ∃ J slot, Released (privateSpace A tag i) (tag ⁻¹' {i}) f g r (h t) J slot) ∧
      ∀ y ∈ (privateSpace A tag i).map f, ∑ t, h t y β = a y := by
  let X := privateSpace A tag i
  rcases (tag ⁻¹' {i}).eq_empty_or_nonempty with empty | hit
  · have zero (x : Bits E) (hx : x ∈ X) : x = 0 := by
      have sub := (Pair.mem_onSet.mp (show x ∈ Pair.onSet A (tag ⁻¹' {i}) from hx)).2
      rw [empty] at sub
      exact funext fun j ↦ by_contra fun ne ↦ sub (show j ∈ support x from ne)
    refine ⟨fun _ ↦ 0,fun _ ↦ ⟨∅,fun _ ↦ i,Set.empty_subset _,
      fun x hx _ ↦ zero x hx,?_⟩,?_⟩
    · rintro j ⟨_,⟨x,hx,rfl⟩,nz⟩
      rw [zero x hx,map_zero] at nz
      exact (nz rfl).elim
    · rintro _ ⟨x,hx,rfl⟩
      simp [zero x hx]
  obtain ⟨comp,small,even⟩ := disp.local_data i hit
  obtain ⟨rank,_,pairs⟩ := contactPairs A _ comp f even small
  have rule : LabelRule X f r := by
    refine ⟨root,even,fun j hj ne ↦ ?_⟩
    obtain ⟨x,hx,eq⟩ := pairs r (root ⟨j,hj⟩) j hj ne.symm
    exact ⟨x,hx.1,eq⟩
  obtain ⟨D,h,gain,sum⟩ := threeSections A _ comp f g β a rank lift
  exact ⟨h,fun t ↦ release X _ (D t) f g r (h t) rule (gain t),sum⟩

end WireTriple

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Reading the physical coordinates as pairs of free potentials

Determination makes the physical projection of the dual surjective.
After pinning all physical positions except one, an elementary dual
word through that position reads a pair of marks. On the mark space
itself, pair equations identify exactly the coordinates with identical
evaluations.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Matrix Binary Relations Block Wing Function Replication
open scoped Classical

namespace Vertices

variable {E M : Type} [Fintype E] [Fintype M] {B : Relations.Rel E M}

theorem physical (det : Determined B) (u : Bits E) : u ∈ (dual B).map (phys E M) := by
  rw [← dual_dual ((dual B).map (phys E M))]
  refine mem_dual.mpr fun x hx ↦ ?_
  have mem : Sum.elim x (0 : Bits M) ∈ B := by
    rw [← dual_dual B]
    apply mem_dual.mpr
    intro y hy
    have eq := mem_dual.mp hx _ (show phys E M y ∈ (dual B).map (phys E M) from
      ⟨y,hy,rfl⟩)
    simpa [dotProduct,Fintype.sum_sum_type,phys] using eq
  have zero := det _ mem rfl
  have xz : x = 0 := funext fun i ↦ congrFun zero (.inl i)
  rw [xz,zero_dotProduct]

theorem through (det : Determined B) (e : E) :
    ∃ y, Pair.Elementary (dual B) y ∧ phys E M y = Pi.single e 1 := by
  let S : Set (E ⊕ M) := Sum.inl '' ({e}ᶜ : Set E)
  let U := center (dual B) S
  obtain ⟨z,hz,eq⟩ := physical det (Pi.single e 1)
  have mem : z ∈ U := by
    refine mem_center_iff.mpr ⟨hz,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact (congrFun eq i).trans (Pi.single_eq_of_ne hi _)
  have hit : ∃ y, Pair.Elementary U y ∧ y (.inl e) ≠ 0 := by
    by_contra! miss
    have sub : U ≤ LinearMap.ker
        (LinearMap.proj (.inl e) : Bits (E ⊕ M) →ₗ[ZMod 2] ZMod 2) :=
      (span_elementary U).trans (Submodule.span_le.mpr fun y hy ↦
        LinearMap.mem_ker.mpr (miss y hy))
    have zero : z (.inl e) = 0 := LinearMap.mem_ker.mp (sub mem)
    have h := (congrFun eq e).symm.trans zero
    simp at h
  obtain ⟨y,hy,nz⟩ := hit
  refine ⟨y,Generation.unpin hy,?_⟩
  funext i
  by_cases ie : i = e
  · subst i
    rw [Pi.single_eq_same]
    exact nz_one nz
  rw [Pi.single_eq_of_ne ie]
  exact (mem_center_iff.mp hy.1).2 _ ⟨i,ie,rfl⟩

theorem split (x y : Bits (E ⊕ M)) :
    x ⬝ᵥ y = phys E M x ⬝ᵥ phys E M y + marks E M x ⬝ᵥ marks E M y := by
  rw [dotProduct,Fintype.sum_sum_type]
  rfl

theorem as_pair [Nonempty M] {z : Bits M} (even : ∑ i, z i = 0) (small : wt z ≤ 2) :
    ∃ a b, z = pair a b := by
  by_cases zero : z = 0
  · obtain ⟨a⟩ := ‹Nonempty M›
    exact ⟨a,a,zero.trans (self_pair _).symm⟩
  obtain ⟨b,hb⟩ := ne_iff.mp zero
  obtain ⟨a,_,eq⟩ := light_pair even small hb
  exact ⟨a,b,eq⟩

end Vertices

theorem allPairs :
    open Finset Module Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] [Nonempty M] (B : Relations.Rel E M),
      Determined B → Sum.elim (0 : Bits E) (1 : Bits M) ∈ B → PairGen (dual B) →
      ∀ e, ∃ a b : M, ∀ x ∈ B, x (.inl e) = x (.inr a) + x (.inr b) := by
  intro E M _ _ _ B det const gen e
  obtain ⟨y,elem,hy⟩ := Vertices.through det e
  have even : ∑ i, marks E M y i = 0 := by
    have h := mem_dual.mp elem.1 _ const
    simpa [dotProduct,Fintype.sum_sum_type,marks] using h
  obtain ⟨a,b,ab⟩ := Vertices.as_pair even ((pairCriterion _).mp gen _ elem)
  refine ⟨a,b,fun x hx ↦ ?_⟩
  have eq := mem_dual.mp elem.1 x hx
  rw [Vertices.split,hy,ab,pair,dotProduct_add,dotProduct_single,dotProduct_single,
    dotProduct_single,mul_one,mul_one,mul_one] at eq
  exact sum_zero.mp eq

theorem freeVertices :
    open Finset Module Cap Saturation in
    ∀ {M : Type} [Fintype M] (V : Space M), 1 ∈ V → Generated (dual V) →
      ∃ p : M → M, V = Replication.copies ⊤ p := by
  intro M _ V const gen
  let eval (i : M) (x : V) := x.val i
  choose rep eq using fun f : Set.range eval ↦ f.property
  let p (i : M) := rep ⟨eval i,i,rfl⟩
  refine ⟨p,le_antisymm ?_ ?_⟩
  · intro x hx
    exact mem_copies.mpr ⟨x,Submodule.mem_top,funext fun i ↦
      congrFun (eq ⟨eval i,i,rfl⟩) ⟨x,hx⟩⟩
  rintro _ ⟨x,_,rfl⟩
  rw [← dual_dual V]
  have sub : dual V ≤ LinearMap.ker (dotProductBilin (ZMod 2) (ZMod 2)
      (read (ZMod 2) p x)) := by
    refine gen.trans (Submodule.span_le.mpr ?_)
    rintro y ⟨hy,small⟩
    apply LinearMap.mem_ker.mpr
    change read (ZMod 2) p x ⬝ᵥ y = 0
    by_cases zero : y = 0
    · rw [zero,dotProduct_zero]
    obtain ⟨b,hb⟩ := ne_iff.mp zero
    have even : ∑ i, y i = 0 := by simpa [dotProduct] using mem_dual.mp hy _ const
    obtain ⟨a,_,rfl⟩ := light_pair even small hb
    have same : eval a = eval b := by
      funext z
      have h := mem_dual.mp hy _ z.property
      rw [pair,dotProduct_add,dotProduct_single,dotProduct_single,mul_one,mul_one] at h
      exact sum_zero.mp h
    have ab : p a = p b := congrArg rep (Subtype.ext same)
    rw [pair,dotProduct_add,dotProduct_single,dotProduct_single,read_apply,read_apply,
      ab,double_zero]
  exact mem_dual.mpr fun y hy ↦ (dotProduct_comm _ _).trans (LinearMap.mem_ker.mp (sub hy))

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Elementary physical readings determined by terminal potentials -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Matrix Binary Relations Block Wing Function
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M]

theorem mem_insideWords (B : Relations.Rel E M) (w : Bits E) :
    w ∈ insideWords B ↔ Captured B w := by
  constructor
  · rintro ⟨y,hy,rfl⟩ z hz zero
    have eq := mem_dual.mp hy z hz
    rw [Vertices.split,zero,zero_dotProduct,add_zero,dotProduct_comm] at eq
    exact eq
  intro cap
  rw [← dual_dual (insideWords B)]
  refine mem_dual.mpr fun x hx ↦ ?_
  have mem : Sum.elim x (0 : Bits M) ∈ B := by
    rw [← dual_dual B]
    apply mem_dual.mpr
    intro y hy
    have eq := mem_dual.mp hx _ (show phys E M y ∈ insideWords B from ⟨y,hy,rfl⟩)
    simpa [dotProduct,Fintype.sum_sum_type,phys] using eq
  exact (dotProduct_comm x w).trans (cap _ mem rfl)

/-- Pin the physical zeros of the word and choose an elementary lift
meeting one of its nonzero positions. Minimality determines the projection. -/
theorem Vertices.through_word {B : Relations.Rel E M} {w : Bits E}
    (elem : Pair.Elementary (insideWords B) w) :
    ∃ y, Pair.Elementary (dual B) y ∧ phys E M y = w := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp elem.2.1
  let U := center (dual B) (Sum.inl '' (support w)ᶜ)
  obtain ⟨z,hz,eq⟩ := elem.1
  have mem : z ∈ U := by
    refine mem_center_iff.mpr ⟨hz,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact (congrFun eq i).trans (not_ne_iff.mp hi)
  have hit : ∃ y, Pair.Elementary U y ∧ y (.inl e) ≠ 0 := by
    by_contra! miss
    have sub : U ≤ LinearMap.ker
        (LinearMap.proj (.inl e) : Bits (E ⊕ M) →ₗ[ZMod 2] ZMod 2) :=
      (span_elementary U).trans (Submodule.span_le.mpr fun y hy ↦
        LinearMap.mem_ker.mpr (miss y hy))
    have zero : z (.inl e) = 0 := LinearMap.mem_ker.mp (sub mem)
    exact he ((congrFun eq e).symm.trans zero)
  obtain ⟨y,hy,nz⟩ := hit
  have sub : support (phys E M y) ⊆ support w := by
    intro i hi
    by_contra out
    exact hi ((mem_center_iff.mp hy.1).2 _ ⟨i,out,rfl⟩)
  have nonzero : phys E M y ≠ 0 := fun eq ↦ nz (congrFun eq e)
  have back := elem.2.2 _ (show phys E M y ∈ insideWords B from ⟨y,hy.1.1,rfl⟩) nonzero sub
  exact ⟨y,Generation.unpin hy,bits_equal (Set.Subset.antisymm sub back)⟩

theorem readPair :
    open Finset Module Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] [Nonempty M] (B : Relations.Rel E M),
      Sum.elim (0 : Bits E) (1 : Bits M) ∈ B → PairGen (dual B) →
        SimpleWords B ∧ ∀ w, w ∈ insideWords B ↔ Captured B w := by
  intro E M _ _ _ B const gen
  refine ⟨?_,mem_insideWords B⟩
  intro w elem
  obtain ⟨y,hy,eq⟩ := Vertices.through_word elem
  have even : ∑ i, marks E M y i = 0 := by
    simpa [dotProduct,Fintype.sum_sum_type,marks] using mem_dual.mp hy.1 _ const
  obtain ⟨a,b,pairEq⟩ := Vertices.as_pair even ((pairCriterion _).mp gen _ hy)
  refine ⟨a,b,fun x hx ↦ ?_⟩
  have val := mem_dual.mp hy.1 x hx
  rw [Vertices.split,eq,pairEq,pair,dotProduct_add,dotProduct_single,dotProduct_single,
    mul_one,mul_one,dotProduct_comm] at val
  exact sum_zero.mp val

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Sampling independent terminals while keeping all physical coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Sampling

open Relations Module Binary Replication
open scoped Classical

variable {E M : Type} {a : Set M} {B H : Relations.Rel E M} {q : Arc M → E}

def trim (E : Type) {M : Type} (a : Set M) : Bits (E ⊕ M) →ₗ[ZMod 2] Bits (E ⊕ a) :=
  read (ZMod 2) (Sum.map id Subtype.val)

theorem trim_constant (E : Type) (a : Set M) :
    trim E a (Sum.elim (0 : Bits E) (1 : Bits M)) = Sum.elim (0 : Bits E) (1 : Bits a) := by
  funext i
  cases i <;> rfl

theorem trimmed_marks (B : Relations.Rel E M) (a : Set M) :
    (B.map (trim E a)).map (marks E a) = B.map (sample E a) := by
  rw [← Submodule.map_comp]
  rfl

theorem potentials {U : Space E} (pot : Potentials U B q) (a : Set M) :
    ∃ q' : Arc a → E, Potentials U (B.map (trim E a)) q' := by
  let arc (e : Arc a) : Arc M :=
    ⟨(e.val.1.val,e.val.2.val),fun eq ↦ e.property (Subtype.ext eq)⟩
  refine ⟨q ∘ arc,?_,⟨_,pot.constant,trim_constant E a⟩,?_⟩
  · rw [← Submodule.map_comp]
    exact pot.columns
  rintro _ ⟨x,hx,rfl⟩ e
  exact pot.edges x hx (arc e)

theorem basis [Fintype M] (B : Relations.Rel E M) :
    ∃ a : Set M, B.map (sample E a) = ⊤ ∧
      finrank (ZMod 2) (B.map (marks E M)) = a.ncard ∧
      ∀ x ∈ B, sample E a x = 0 → marks E M x = 0 := by
  let V := B.map (marks E M)
  obtain ⟨a,_,rank,ind⟩ := Grid.Maximum.basis V ∅ Set.univ
  rw [Set.empty_union,Set.empty_union,Grid.rank_univ] at rank
  rw [Set.empty_union,Grid.rank_empty,zero_add] at ind
  refine ⟨a,?_,rank.symm.trans ind,?_⟩
  · rw [sample,Submodule.map_comp]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact ind
  have zero : V ⊓ LinearMap.ker (restrictCoords (ZMod 2) a) = ⊥ := by
    have eq := finrank_map_add_finrank_inf_ker V (restrictCoords (ZMod 2) a)
    change finrank (ZMod 2) (V.map (restrictCoords (ZMod 2) a)) = _ at rank
    rw [rank] at eq
    exact Submodule.finrank_eq_zero.mp (Nat.add_eq_left.mp eq)
  intro x hx eq
  exact zero.le ⟨⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr eq⟩

theorem pairs [Fintype E] [Fintype M]
    (det : ∀ x ∈ H, sample E a x = 0 → marks E M x = 0)
    (simple : SimpleWords (H.map (trim E a))) : SamplePairs H a := by
  have eq : insideWords H = insideWords (H.map (trim E a)) := by
    ext w
    rw [mem_insideWords,mem_insideWords]
    constructor
    · rintro cap _ ⟨x,hx,rfl⟩ zero
      exact cap x hx (det x hx zero)
    intro cap x hx zero
    have restrict : sample E a x = 0 := by rw [sample,LinearMap.comp_apply,zero,map_zero]
    exact cap _ ⟨x,hx,rfl⟩ restrict
  intro w elem
  rw [eq] at elem
  obtain ⟨i,j,val⟩ := simple w elem
  exact ⟨i,j,fun x hx ↦ val _ ⟨x,hx,rfl⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Clique.Sampling

end
