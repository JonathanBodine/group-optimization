module

public import GroupOptimization.EP.CharacterCut
public import GroupOptimization.EP.ExteriorAccess
public import GroupOptimization.EP.QuotientWallBridge
import all GroupOptimization.EP.QuotientWallBridge
import all GroupOptimization.EP.WallReturns
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Subgroup transversals for an incomplete packing spectrum

The induction bounds a deletion and also realizes every element of the
surviving subgroup by a packing before deletion. This extra conclusion lets
disjoint regions combine their witnesses by addition. The induction runs on
group order and then spectrum size.

For an optimal deletion, RootedWall supplies a wall with a surviving ring in the
majority strong component. A second induction, on subgroup order inside a
square crop, produces the homogeneous bands needed by WallAccess. GainGraphs's exterior
cut then contradicts the missing gain.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.PackingTransversals

open GainGraphs WallAccess
open scoped Classical Pointwise BigOperators

set_option linter.unusedSectionVars false

universe u v z

variable {V : Type u} {E : Type v} {G : Type z} [AddCommGroup G] {D : GainMultidigraph V E G}

/-- Packing sums supported on a specified vertex set. -/
def spectrumOn (D : GainMultidigraph V E G) (U : Finset V) : Set G :=
  {g | ∃ P : CyclePacking D, (∀ C ∈ P.cycles, C.verts ⊆ U) ∧ P.totalGain = g}

def Trapped (D : GainMultidigraph V E G) (U : Finset V) (H : AddSubgroup G) : Prop :=
  ∀ C : SimpleCycle D, C.verts ⊆ U → C.gain ∈ H

theorem spectrumOn_univ [Fintype V] : spectrumOn D .univ = gainSpectrum D := by
  ext g
  exact ⟨fun ⟨P,_,h⟩ ↦ ⟨P,h⟩,fun ⟨P,h⟩ ↦ ⟨P,fun _ _ ↦ Finset.subset_univ _,h⟩⟩

theorem spectrumOn_mono {A B : Finset V} (h : A ⊆ B) : spectrumOn D A ⊆ spectrumOn D B :=
  fun _ ⟨P,hP,he⟩ ↦ ⟨P,fun C hC ↦ (hP C hC).trans h,he⟩

theorem zero_mem_on (A : Finset V) : 0 ∈ spectrumOn D A :=
  ⟨⟨[],.nil⟩,by simp,rfl⟩

theorem cycle_mem_on {A : Finset V} (C : SimpleCycle D) (hC : C.verts ⊆ A) :
    C.gain ∈ spectrumOn D A := by
  exact ⟨⟨[C],by simp⟩,by simpa using hC,by simp [CyclePacking.totalGain]⟩

theorem add_mem_on {A B U : Finset V} (hd : Disjoint A B) (ha : A ⊆ U) (hb : B ⊆ U)
    {x y : G} (hx : x ∈ spectrumOn D A) (hy : y ∈ spectrumOn D B) : x+y ∈ spectrumOn D U := by
  obtain ⟨P,hP,rfl⟩ := hx
  obtain ⟨Q,hQ,rfl⟩ := hy
  refine ⟨⟨P.cycles ++ Q.cycles,List.pairwise_append.mpr
    ⟨P.disjoint,Q.disjoint,fun C hC Z hZ ↦ hd.mono (hP C hC) (hQ Z hZ)⟩⟩,?_,?_⟩
  · intro C hC
    exact (List.mem_append.mp hC).elim (fun h ↦ (hP C h).trans ha) (fun h ↦ (hQ C h).trans hb)
  · simp [CyclePacking.totalGain]

theorem trapped_iff {U : Finset V} {H : AddSubgroup G} :
    Trapped D U H ↔ spectrumOn D U ⊆ H := by
  constructor
  · rintro h _ ⟨P,hP,rfl⟩
    exact H.list_sum_mem (fun x hx ↦ by
      obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hx
      exact h C (hP C hC))
  · exact fun h C hc ↦ h (cycle_mem_on C hc)

theorem cycle_start_mem (C : SimpleCycle D) : C.start ∈ C.verts := by
  have hh := C.follows
  cases he : C.arcs with
  | nil => exact (C.nonempty he).elim
  | cons e es =>
    rw [he] at hh
    simp [SimpleCycle.verts,he,hh.1]

theorem cycle_visit (C : SimpleCycle D) {x : V} : x ∈ C.toWalk.verts ↔ x ∈ C.verts := by
  rw [walk_verts_eq,C.closed]
  simp only [List.mem_append,List.mem_singleton,SimpleCycle.verts,List.mem_toFinset]
  exact ⟨fun h ↦ h.elim id (fun e ↦ e ▸ List.mem_toFinset.mp (cycle_start_mem C)),Or.inl⟩

/-- Transport a supported packing, allowing both its gain group and its arc type to change. -/
theorem map_supported {G' E' : Type*} [AddCommGroup G'] {R : GainMultidigraph V E' G'}
    (μ : G →+ G') (A : Finset V)
    (hc : ∀ C : SimpleCycle D, C.verts ⊆ A → ∃ C' : SimpleCycle R,
      C'.verts = C.verts ∧ C'.gain = μ C.gain) :
    ∀ {g}, g ∈ spectrumOn D A → μ g ∈ spectrumOn R A := by
  rintro _ ⟨P,hP,rfl⟩
  choose f hv hg using fun C : {C // C ∈ P.cycles} ↦ hc C.val (hP _ C.property)
  let cs := P.cycles.attach.map f
  have pair : cs.Pairwise fun C C' ↦ Disjoint C.verts C'.verts := by
    apply List.pairwise_map.mpr
    simp only [hv]
    have hp : (P.cycles.attach.map Subtype.val).Pairwise (fun C C' ↦ Disjoint C.verts C'.verts) := by simpa using P.disjoint
    exact (List.pairwise_map (f := Subtype.val)).mp hp
  refine ⟨⟨cs,pair⟩,?_,?_⟩
  · intro C hC
    obtain ⟨Z,_,rfl⟩ := List.mem_map.mp hC
    rw [hv]
    exact hP _ Z.property
  · simp [CyclePacking.totalGain,cs,List.map_map,Function.comp_def,hg,map_list_sum]

/-- Restrict a graph to arcs entirely in a vertex region, leaving its vertex type fixed. -/
def inside [Fintype E] (D : GainMultidigraph V E G) (U : Finset V) :=
  Finset.univ.filter fun e ↦ D.tail e ∈ U ∧ D.head e ∈ U

theorem restrict_cycle (A : Finset E) (C : SimpleCycle D) (h : ∀ e ∈ C.arcs, e ∈ A) :
    ∃ Z : SimpleCycle (onArcs D A), Z.verts = C.verts ∧ Z.gain = C.gain := by
  obtain ⟨P,hs,ht,he,_⟩ := restrictWalk A C.toWalk h
  have hv : P.arcs.map (onArcs D A).tail = C.arcs.map D.tail := by rw [← he,List.map_map]; rfl
  let Z : SimpleCycle (onArcs D A) := ⟨P,ht.trans (C.closed.trans hs.symm),
    fun hz ↦ C.nonempty (he ▸ by simp [hz]),hv ▸ C.nodupVerts⟩
  refine ⟨Z,congrArg List.toFinset hv,?_⟩
  change (P.arcs.map (onArcs D A).gain).sum = (C.arcs.map D.gain).sum
  rw [← he,List.map_map]
  rfl

theorem restrict_spectrum [Fintype E] (U A : Finset V) :
    spectrumOn (onArcs D (inside D U)) A = spectrumOn D (U ∩ A) := by
  let S := inside D U
  let R := onArcs D S
  let f : ArcRelabel R D := ⟨Subtype.val,fun _ ↦ rfl,fun _ ↦ rfl⟩
  have within (C : SimpleCycle R) : C.verts ⊆ U := by
    intro v hv
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact (Finset.mem_filter.mp e.property).2.1
  have eq (C : SimpleCycle R) : (f.cycle C).gain = C.gain :=
    f.walk_gain (AddMonoidHom.id G) (fun _ ↦ rfl) _
  ext g
  constructor
  · rintro ⟨P,hP,he⟩
    apply map_supported (D := R) (AddMonoidHom.id G) (U ∩ A) (fun C _ ↦ ⟨_,f.cycle_verts C,eq C⟩)
    exact ⟨P,fun C h ↦ Finset.subset_inter (within C) (hP C h),he⟩
  · intro hg
    apply spectrumOn_mono (D := R) Finset.inter_subset_right
    apply map_supported (D := D) (AddMonoidHom.id G) (U ∩ A) _ hg
    intro C hC
    apply restrict_cycle
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_inter.mp (hC ((cycle_visit C).mp (tail_mem_verts _ he))) |>.1,
      Finset.mem_inter.mp (hC ((cycle_visit C).mp (head_mem_verts _ he))) |>.1⟩

theorem reach_of_walk (P : Walk D) : Relation.ReflTransGen D.digraph.Adj P.start P.finish := by
  have aux {a b : V} {es : List E} (hf : Follows D a es b) :
      Relation.ReflTransGen D.digraph.Adj a b := by
    induction es generalizing a with
    | nil => exact hf ▸ .refl
    | cons e es ih => exact (ih hf.2).head ⟨e,hf.1,rfl⟩
  exact aux P.follows

theorem reach_iff_avoiding {a b : V} {X : Finset V} :
    CanReach D X a b ↔ DirectedPaths.WalkAvoiding D.digraph a b X := by
  constructor
  · rintro ⟨P,rfl,rfl,hp⟩
    obtain ⟨Q,hs,ht,hv⟩ := dirWalk_of_walk P
    exact ⟨Q,hs,ht,fun x hx ↦ hp x (hv ▸ hx)⟩
  · rintro ⟨⟨l,hn,hc⟩,rfl,rfl,hfree⟩
    cases l with
    | nil => contradiction
    | cons a t =>
      have aux (a : V) (t : List V) (hc : (a::t).IsChain D.digraph.Adj) :
          ∃ es, Follows D a es ((a::t).getLast (by simp)) ∧ es.map D.head = t := by
        induction t generalizing a with
        | nil => exact ⟨[],rfl,rfl⟩
        | cons b t ih =>
          obtain ⟨⟨e,hs,ht⟩,hc⟩ := List.isChain_cons_cons.mp hc
          obtain ⟨es,hf,he⟩ := ih b hc
          exact ⟨e::es,⟨hs,ht ▸ hf⟩,by simp [ht,he]⟩
      obtain ⟨es,hf,he⟩ := aux a t hc
      exact ⟨⟨a,_,es,hf⟩,rfl,rfl,by simpa [Walk.Avoids,Walk.verts,DirectedPaths.DirWalk.Avoids,he] using hfree⟩

theorem cycle_reaches (C : SimpleCycle D) {X : Finset V} (hc : C.toWalk.Avoids X)
    {x y : V} (hx : x ∈ C.verts) (hy : y ∈ C.verts) : CanReach D X x y := by
  obtain ⟨_,P,_,_,hs,ht,_,hp⟩ := C.toWalk.split_avoiding hc ((cycle_visit C).mpr hx)
  obtain ⟨Q,_,hs',ht',_,_,hq,_⟩ := C.toWalk.split_avoiding hc ((cycle_visit C).mpr hy)
  exact ⟨joinWalks P Q (ht.trans (C.closed.trans hs'.symm)),hs,ht',joinWalks_avoids _ _ _ hp hq⟩

theorem cycle_arc_internal (C : SimpleCycle D) {e : E} (he : e ∈ C.arcs) :
    D.tail e ∈ DirectedPaths.scc D.digraph (D.head e) := by
  have aux {x y} (hx : x ∈ C.verts) (hy : y ∈ C.verts) : Relation.ReflTransGen D.digraph.Adj x y := by
    obtain ⟨P,rfl,rfl,_⟩ := cycle_reaches C (X := ∅) (by simp [Walk.Avoids]) hx hy
    exact reach_of_walk P
  have hs := (cycle_visit C).mp (tail_mem_verts _ he)
  have ht := (cycle_visit C).mp (head_mem_verts _ he)
  exact ⟨aux ht hs,aux hs ht⟩

def reweight {G' : Type*} (D : GainMultidigraph V E G) (f : E → G') : GainMultidigraph V E G' :=
  ⟨D.toArcEndpoints,f⟩

def toWeights {G' : Type*} (f : E → G') : ArcRelabel D (reweight D f) := ⟨id,fun _ ↦ rfl,fun _ ↦ rfl⟩

def fromWeights {G' : Type*} (f : E → G') : ArcRelabel (reweight D f) D := ⟨id,fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem weighted_image {G' : Type*} [AddCommGroup G'] (f : E → G') (μ : G →+ G')
    (h : ∀ C : SimpleCycle D, ((toWeights f).cycle C).gain = μ C.gain)
    (A : Finset V) : spectrumOn (reweight D f) A = μ '' spectrumOn D A := by
  have back (C : SimpleCycle (reweight D f)) : μ ((fromWeights f).cycle C).gain = C.gain := by
    rw [← h]
    simp [toWeights,fromWeights,ArcRelabel.cycle,ArcRelabel.walk,SimpleCycle.gain,Walk.gain]
  ext g
  constructor
  · rintro ⟨P,hP,rfl⟩
    let F := fromWeights (D := D) f
    let Q : CyclePacking D := ⟨P.cycles.map F.cycle,by simpa [List.pairwise_map,F.cycle_verts] using P.disjoint⟩
    refine ⟨Q.totalGain,⟨Q,?_,rfl⟩,?_⟩
    · intro C hc
      obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp hc
      rw [F.cycle_verts]
      exact hP _ hZ
    · simp [CyclePacking.totalGain,Q,F,map_list_sum,List.map_map,Function.comp_def,back]
  · rintro ⟨g,hg,rfl⟩
    exact map_supported μ A (fun C _ ↦ ⟨_,(toWeights f).cycle_verts C,h C⟩) hg

theorem hom_image {G' : Type*} [AddCommGroup G'] (μ : G →+ G') (A : Finset V) :
    spectrumOn (reweight D (μ ∘ D.gain)) A = μ '' spectrumOn D A :=
  weighted_image _ μ (fun C ↦ (toWeights _).walk_gain μ (fun _ ↦ rfl) C.toWalk) A

/-- If all cycle gains belong to a subgroup, switching makes a graph valued
in that subgroup with exactly the same packing sums in every vertex region. -/
theorem weights_in_subgroup [Fintype V] (H : AddSubgroup G)
    (hH : Trapped D Finset.univ H) :
    ∃ f : E → H, ∀ A : Finset V, H.subtype '' spectrumOn (reweight D f) A = spectrumOn D A := by
  obtain ⟨φ,hφ⟩ := switchingLaw (D := D) |>.2 H (fun C ↦ hH C (Finset.subset_univ _))
  let f (e : E) : H := if h : (switched D φ).gain e ∈ H then ⟨_,h⟩ else 0
  let R := reweight D f
  let back : R.gain = f := rfl
  have sum (C : SimpleCycle D) :
      (C.arcs.map (fun e ↦ (f e).val)).sum = C.gain := by
    have h1 : C.arcs.map (fun e ↦ (f e).val) = C.arcs.map (switched D φ).gain :=
      List.map_congr_left (fun e he ↦ by simp [f,hφ e (cycle_arc_internal C he)])
    rw [h1,switched_sum_follows φ C.follows,C.closed]
    simp [SimpleCycle.gain,Walk.gain]
  have he : ∀ C : SimpleCycle R, ((toWeights (D := R) D.gain).cycle C).gain = H.subtype C.gain := by
    intro C
    have hs := sum ((fromWeights f).cycle C)
    simpa [toWeights,fromWeights,ArcRelabel.cycle,ArcRelabel.walk,SimpleCycle.gain,Walk.gain,
      map_list_sum,List.map_map,Function.comp_def,R,reweight] using hs.symm
  exact ⟨f,fun A ↦ (weighted_image (D := R) D.gain H.subtype he A).symm⟩

section Reduction

variable [Fintype V] [Fintype E] [Fintype G]

theorem quotient_smaller {L : AddSubgroup G} (hL : L ≠ ⊥) :
    Fintype.card (G ⧸ L) < Fintype.card G := by
  apply Fintype.card_lt_of_surjective_not_injective _ (QuotientAddGroup.mk'_surjective L)
  intro hinj
  apply hL
  apply le_antisymm _ bot_le
  intro x hx
  exact hinj (a₁ := x) (a₂ := 0) (by simpa using (QuotientAddGroup.eq_zero_iff x).mpr hx)

theorem subgroup_smaller {H : AddSubgroup G} (hH : H ≠ ⊤) : Fintype.card H < Fintype.card G := by
  apply Fintype.card_lt_of_injective_not_surjective _ (Subtype.val_injective (p := fun x ↦ x ∈ H))
  intro sur
  exact hH (eq_top_iff.mpr fun x _ ↦ by obtain ⟨y,rfl⟩ := sur x; exact y.property)

end Reduction

section Wall

variable [Fintype V] [Fintype E] [Fintype G] {w : ℕ}

theorem cycleGroup_eq (R : GainMultidigraph V E G) :
    cycleGroup R = AddSubgroup.closure (gainSpectrum R) := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨C,rfl⟩
    apply AddSubgroup.subset_closure
    rw [← spectrumOn_univ]
    exact cycle_mem_on C (Finset.subset_univ _)
  · apply (AddSubgroup.closure_le _).mpr
    rw [← spectrumOn_univ,← trapped_iff]
    exact fun C _ ↦ AddSubgroup.subset_closure ⟨C,rfl⟩

theorem group_mono {E' : Type*} [Fintype E'] {R : GainMultidigraph V E' G} {A B : Finset E'}
    (sub : A ⊆ B) : cycleGroup (onArcs R A) ≤ cycleGroup (onArcs R B) := by
  rw [cycleGroup_eq,cycleGroup_eq]
  exact AddSubgroup.closure_mono (spectrum_subset_of_embedding id Function.injective_id
    (fun e ↦ ⟨e.val,sub e.property⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))

def changeWall (W : InteriorWall D w) (f : E → G) : InteriorWall (reweight D f) w where
  nail := W.nail
  path s := (toWeights f).path (W.path s)
  ends := W.ends
  positive s := by simpa [ArcRelabel.path,ArcRelabel.walk,toWeights] using W.positive s
  avoidsNails s n := by simpa [ArcRelabel.path,ArcRelabel.verts] using W.avoidsNails s n
  interiors := by
    intro s t h
    simpa [ArcRelabel.path,ArcRelabel.verts] using W.interiors h

theorem change_band (W : InteriorWall D w) (f : E → G) (b n : ℕ) :
    bandArcs (changeWall W f) b n = bandArcs W b n := by
  ext e
  simp [mem_bandArcs,changeWall,ArcRelabel.path,ArcRelabel.walk,toWeights]

theorem switched_cycle (φ : V → G) (C : SimpleCycle D) :
    ((toWeights (switched D φ).gain).cycle C).gain = C.gain := by
  simpa [toWeights,reweight,ArcRelabel.cycle,ArcRelabel.walk,SimpleCycle.gain,Walk.gain,C.closed] using
    switched_sum_follows φ C.follows

theorem switched_band (W : InteriorWall D w) (φ : V → G) (b n : ℕ) :
    cycleGroup (onArcs (switched D φ) (bandArcs (changeWall W (switched D φ).gain) b n)) =
    cycleGroup (onArcs D (bandArcs W b n)) := by
  rw [change_band,cycleGroup_eq,cycleGroup_eq]
  exact congrArg AddSubgroup.closure (((switchingLaw (D := onArcs D (bandArcs W b n))).1 φ).2)

theorem switch_access {W : InteriorWall D w} {M : AddSubgroup G} {N : ℕ} (φ : V → G)
    (h : NailCycleAccess W M N) : NailCycleAccess (changeWall W (switched D φ).gain) M N := by
  intro X hx
  obtain ⟨n,C,hc,hg,P,Q,hp,ht,ha,hq,hu,hb⟩ := h X hx
  let f := toWeights (D := D) (switched D φ).gain
  refine ⟨n,f.cycle C,?_,(switched_cycle φ C) ▸ hg,f.walk P,f.walk Q,hp,ht,?_,hq,hu,?_⟩
  all_goals simpa only [ArcRelabel.cycle,Walk.Avoids,ArcRelabel.verts] using ‹_›

private theorem segment_in_scc (W : InteriorWall D w) {s : Segment w} {e : E}
    (he : e ∈ (W.path s).arcs) :
    let R := onArcs D (wallArcs W)
    D.tail e ∈ DirectedPaths.scc R.digraph (D.head e) := by
  let R := onArcs D (wallArcs W)
  have arc (t : Segment w) : ∀ e ∈ (W.path t).arcs, e ∈ wallArcs W :=
    fun e h ↦ (mem_wallArcs W).mpr ⟨t,h⟩
  have seg (t : Segment w) : CanReach R ∅ (W.nail t.ends.1) (W.nail t.ends.2) := by
    obtain ⟨P,ha,hb,_,_⟩ := restrictWalk (wallArcs W) (W.path t).toWalk (arc t)
    exact ⟨P,ha.trans (W.ends t).1,hb.trans (W.ends t).2,by simp [Walk.Avoids]⟩
  have ring (r : Fin w) (j k : Col w) :
      CanReach R ∅ (W.nail ((r,j),false)) (W.nail ((r,k),false)) :=
    ring_reaches W r ⟨Nat.zero_le _,by simp⟩ (by simp [hitAtoms]) j k
  have row (r : Fin w) (j k : Col w) (a b : Bool) :
      CanReach R ∅ (W.nail ((r,j),a)) (W.nail ((r,k),b)) := by
    cases a <;> cases b
    · exact ring r j k
    · exact (ring r j k).trans (seg (.split r k))
    · exact (seg (.ring r j)).trans (ring r (nextCol j) k)
    · exact ((seg (.ring r j)).trans (ring r (nextCol j) k)).trans (seg (.split r k))
  have back (t : Segment w) : CanReach R ∅ (W.nail t.ends.2) (W.nail t.ends.1) := by
    cases t with
    | split r j | ring r j => apply row
    | spoke r j =>
      let col (i : Fin 2) : Col w := ⟨i.val,by have := r.val.isLt; omega⟩
      have down : downward (col 0) = true := rfl
      have up : downward (col 1) = false := rfl
      cases hd : downward j
      · simp only [Segment.ends,hd,Bool.false_eq_true,ite_false]
        exact ((row r.val j (col 0) false true).trans (by
          simpa [Segment.ends,down] using seg (.spoke r (col 0)))).trans
          (row (nextRow r) (col 0) j false true)
      · simp only [Segment.ends,hd,ite_true]
        exact ((row (nextRow r) j (col 1) false true).trans (by
          simpa [Segment.ends,up] using seg (.spoke r (col 1)))).trans
          (row r.val (col 1) j false true)
  obtain ⟨P,hs,ht,hes,hv⟩ := restrictWalk (wallArcs W) (W.path s).toWalk (arc s)
  have free : P.Avoids ∅ := by simp [Walk.Avoids]
  obtain ⟨_,Q,_,_,hq,hq',_,hqf⟩ := P.split_avoiding free (hv ▸ head_mem_verts _ he)
  obtain ⟨Z,_,hz,hz',_,_,hzf,_⟩ := P.split_avoiding free (hv ▸ tail_mem_verts _ he)
  have ret := (show CanReach R ∅ (D.head e) (W.nail s.ends.2) from
    ⟨Q,hq,hq'.trans (ht.trans (W.ends s).2),hqf⟩).trans ((back s).trans
    ⟨Z,hz.trans (hs.trans (W.ends s).1),hz',hzf⟩)
  obtain ⟨L,hl,hl',_⟩ := ret
  exact ⟨hl ▸ hl' ▸ reach_of_walk L,.single ⟨⟨e,arc s e he⟩,rfl,rfl⟩⟩

theorem wall_potential (W : InteriorWall D w) {K : AddSubgroup G}
    (hk : cycleGroup (onArcs D (wallArcs W)) ≤ K) :
    ∃ φ : V → G, ∀ e ∈ wallArcs W, (switched D φ).gain e ∈ K := by
  obtain ⟨φ,hφ⟩ := (switchingLaw (D := onArcs D (wallArcs W))).2 K
    (fun C ↦ hk (AddSubgroup.subset_closure ⟨C,rfl⟩))
  refine ⟨φ,fun e he ↦ ?_⟩
  obtain ⟨s,hs⟩ := (mem_wallArcs W).mp he
  exact hφ ⟨e,he⟩ (segment_in_scc W hs)

end Wall

theorem sum_mem_regions {ι : Type*} (U : ι → Finset V) (g : ι → G)
    (hg : ∀ i, g i ∈ spectrumOn D (U i)) (hd : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (I : Finset ι) : ∑ i ∈ I, g i ∈ spectrumOn D (I.biUnion U) := by
  induction I using Finset.induction_on with
  | empty => simpa using zero_mem_on (D := D) ∅
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.biUnion_insert]
    apply add_mem_on _ Finset.subset_union_left Finset.subset_union_right (hg i) ih
    exact (Finset.disjoint_biUnion_right ..).mpr (fun j hj ↦ hd (fun he ↦ hi (he ▸ hj)))

section Crops

variable [Fintype V] [Fintype E] [Fintype G]

private theorem edge_rows (C : CropWindow) (c h : ℕ) (s : Segment C.w) (i : Fin (C.steps s)) :
    s.inBand c h ↔ inRows (C.b+c) h (C.edge s i).val.1.1.1.val ∧
      inRows (C.b+c) h (C.edge s i).val.2.1.1.val := by
  cases s with
  | split r j | ring r j =>
    change inRows c h r.val ↔ inRows (C.b+c) h (C.b+r.val) ∧ inRows (C.b+c) h (C.b+r.val)
    unfold inRows
    omega
  | spoke r j =>
    have hi : i.val = 0 := by have hi := i.isLt; change i.val < 1 at hi; omega
    cases hd : downward j <;>
      simp [CropWindow.edge,CropWindow.vertex,CropWindow.node,CropWindow.label,CropWindow.row,
        Segment.ends,Segment.inBand,hi,hd,inRows,nextRow] <;> omega

end Crops

section Deletion

variable [Fintype V] [Fintype E]

theorem deletion_spectrum (S : Finset V) :
    gainSpectrum (D.deleteVerts S) ⊆ spectrumOn D (Finset.univ \ S) := by
  let U := Finset.univ \ S
  let g (e : {e : E // D.tail e ∉ S ∧ D.head e ∉ S}) : inside D U :=
    ⟨e.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [U] using e.property⟩⟩
  have sub := spectrum_subset_of_embedding (D := D.deleteVerts S) (D' := onArcs D (inside D U))
    Subtype.val Subtype.val_injective g (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rwa [← spectrumOn_univ (D := onArcs D (inside D U)),restrict_spectrum,Finset.inter_univ] at sub

theorem avoiding_cycle_gain (S : Finset V) (C : SimpleCycle D) (hc : Disjoint C.verts S) :
    C.gain ∈ gainSpectrum (D.deleteVerts S) := by
  let R := D.deleteVerts S
  let A := {e : E // D.tail e ∉ S ∧ D.head e ∉ S}
  let ar (e : {e // e ∈ C.arcs}) : A := ⟨e.val,
    Finset.disjoint_left.mp hc ((cycle_visit C).mp (tail_mem_verts _ e.property)),
    Finset.disjoint_left.mp hc ((cycle_visit C).mp (head_mem_verts _ e.property))⟩
  let es := C.arcs.attach.map ar
  have hes : es.map Subtype.val = C.arcs := by simp [es,List.map_map,ar,Function.comp_def]
  let a : {v : V // v ∉ S} := ⟨C.start,Finset.disjoint_left.mp hc (cycle_start_mem C)⟩
  have lift (l : List A) (x y : {v : V // v ∉ S}) :
      Follows D x.val (l.map Subtype.val) y.val → Follows R x l y := by
    induction l generalizing x with
    | nil => exact Subtype.ext
    | cons e es ih =>
      intro h
      exact ⟨Subtype.ext h.1,ih (R.head e) h.2⟩
  have htail : (es.map R.tail).map Subtype.val = C.arcs.map D.tail := by
    calc
      _ = (es.map Subtype.val).map D.tail := by simp only [List.map_map]; rfl
      _ = _ := congrArg (List.map D.tail) hes
  have follow : Follows R a es a := by
    apply lift
    rw [hes]
    change Follows D C.start C.arcs C.start
    simpa only [C.closed] using C.follows
  have nonempty : es ≠ [] := fun he ↦ C.nonempty (by simpa only [he,List.map_nil] using hes.symm)
  let Z : SimpleCycle R := ⟨⟨a,a,es,follow⟩,rfl,nonempty,
    List.Nodup.of_map Subtype.val (htail ▸ C.nodupVerts)⟩
  have hg : Z.gain = C.gain := by
    change (es.map R.gain).sum = (C.arcs.map D.gain).sum
    calc
      _ = ((es.map Subtype.val).map D.gain).sum := by
        have same (l : List A) : l.map R.gain = (l.map Subtype.val).map D.gain := by
          simp only [List.map_map]
          rfl
        exact congrArg List.sum (same es)
      _ = _ := congrArg (fun l ↦ (l.map D.gain).sum) hes
  rw [← hg,← spectrumOn_univ]
  exact cycle_mem_on Z (Finset.subset_univ _)

end Deletion

end GroupOptimization.PackingTransversals
end
