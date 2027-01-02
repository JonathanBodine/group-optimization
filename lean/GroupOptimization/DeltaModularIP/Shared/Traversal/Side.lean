import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Gap
import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairDrop

/-! # Decomposing vertex potentials at a cut of a graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Traversal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair WallGraph Clique

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E} {D D' A B C H K : Set V}
    {P L : Set (Set V)} {i j u v : V} {e : E} {m n k r w : ℕ} {x y z : Bits V}

def resting (a b : E → V) (X : Set E) :=
  {u : Bits V | ∀ e ∈ X, u (a e) = u (b e)}

def fixedSpace (a b : E → V) (X : Set E) :=
  LinearMap.ker ((restrictCoords (ZMod 2) X).comp (cuts a b))

def sumSpace (a b : E → V) (X Y : Set E) := fixedSpace a b X ⊔ fixedSpace a b Y

def resolves (a b : E → V) (X Y : Set E) (D : Set V) :=
  ∀ z : Bits V, ∃ x ∈ resting a b X, ∃ y ∈ resting a b Y, ∀ v ∉ D, x v + y v = z v

def orderCut (a b : E → V) [Fintype E] (X : Set E) := cutOrder (graph a b) X

end GroupOptimization.DeltaModularIP.Shared.Traversal

end

/-! # Choosing vertex exceptions for one cut or two consecutive cuts -/

namespace GroupOptimization.DeltaModularIP.Shared.Traversal

open Module Relations PairRepair
open scoped Classical

theorem chooseLoss :
    open Finset Matrix Binary Function Cap Saturation in
    open Block WallGraph Clique in
    ∀ {V : Type} [Fintype V] (U : Space V) (D : Set V),
      onto U Dᶜ → ∃ A ⊆ D, onto U Aᶜ ∧ A.ncard + finrank (ZMod 2) U = Fintype.card V := by
  intro V _ U D free
  have detect : sees U (Dᶜ ∪ Set.univ) :=
    fun x _ zero ↦ funext fun i ↦ zero i (.inr (Set.mem_univ i))
  obtain ⟨C, _, _, base⟩ := thinList U Dᶜ Set.univ free detect
  let B := Dᶜ ∪ C
  have dim : B.ncard = finrank (ZMod 2) U :=
    ((rankRules U B).2.1.mp base.2).symm.trans ((rankRules U B).1.mp base.1)
  refine ⟨Bᶜ, fun i hi ↦ by_contra fun h ↦ hi (.inl h), ?_, ?_⟩
  · rw [compl_compl]
    exact base.2
  rw [← dim, add_comm, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]

variable {E V : Type} [Fintype E] [Fintype V]

private theorem shrink (iff' : (
    open Finset Matrix Binary Function Cap Saturation in
    open Block WallGraph Clique in
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D : Set V),
      resolves a b X Y D ↔ onto (sumSpace a b X Y) Dᶜ)) (rank : (
    open Finset Matrix Binary Function Cap Saturation in
    open Block WallGraph Clique in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E),
      finrank (ZMod 2) (sumSpace a b X Xᶜ) + orderCut a b X = Fintype.card V))
    (a b : E → V) (X : Set E) (D : Set V) (w : ℕ) (small : orderCut a b X ≤ w)
    (h : resolves a b X Xᶜ D) :
    ∃ A ⊆ D, A.ncard ≤ w ∧ resolves a b X Xᶜ A := by
  obtain ⟨A, sub, free, dim⟩ := chooseLoss _ D ((iff' a b X Xᶜ D).mp h)
  have count := rank a b X
  exact ⟨A, sub, by omega, (iff' a b X Xᶜ A).mpr free⟩

theorem oneCut_of_rank (iff' : (
    open Finset Matrix Binary Function Cap Saturation in
    open Block WallGraph Clique in
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D : Set V),
      resolves a b X Y D ↔ onto (sumSpace a b X Y) Dᶜ)) (rank : (
    open Finset Matrix Binary Function Cap Saturation in
    open Block WallGraph Clique in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E),
      finrank (ZMod 2) (sumSpace a b X Xᶜ) + orderCut a b X = Fintype.card V)) :
    open Finset Matrix Binary Function Cap Saturation in
    open Block WallGraph Clique in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E) (w : ℕ),
      orderCut a b X ≤ w → ∃ D, D.ncard ≤ w ∧ resolves a b X Xᶜ D := by
  intro E V _ _ a b X w small
  have h : resolves a b X Xᶜ Set.univ :=
    (iff' a b X Xᶜ _).mpr (fun _ ↦ ⟨0, Submodule.zero_mem _, by simp⟩)
  obtain ⟨D, _, pair⟩ := shrink iff' rank a b X _ w small h
  exact ⟨D, pair⟩

theorem bothCuts_of_rank (iff' : (
    open Finset Matrix Binary Function Cap Saturation in
    open Block WallGraph Clique in
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D : Set V),
      resolves a b X Y D ↔ onto (sumSpace a b X Y) Dᶜ)) (rank : (
    open Finset Matrix Binary Function Cap Saturation in
    open Block WallGraph Clique in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E),
      finrank (ZMod 2) (sumSpace a b X Xᶜ) + orderCut a b X = Fintype.card V)) (next : (
    open Finset Matrix Binary Function Cap Saturation in
    open Block WallGraph Clique in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E) (e : E),
      Fintype.card V ≤ finrank (ZMod 2) (sumSpace a b (insert e X) Xᶜ) + orderCut a b X + 1)) :
    open Finset Matrix Binary Function Cap Saturation in
    open Block WallGraph Clique in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E) (e : E) (w : ℕ),
      orderCut a b X ≤ w → orderCut a b (insert e X) ≤ w →
      ∃ D, D.ncard ≤ w + 1 ∧ resolves a b (insert e X) Xᶜ D ∧
        (∃ A ⊆ D, A.ncard ≤ w ∧ resolves a b X Xᶜ A) ∧
        (∃ B ⊆ D, B.ncard ≤ w ∧ resolves a b (insert e X) (insert e X)ᶜ B) := by
  intro E V _ _ a b X e w first second
  obtain ⟨D, _, free, dim⟩ := chooseLoss (sumSpace a b (insert e X) Xᶜ) Set.univ
    (fun _ ↦ ⟨0, Submodule.zero_mem _, by simp⟩)
  have joint := (iff' a b (insert e X) Xᶜ D).mpr free
  have bound := next a b X e
  refine ⟨D, by omega, joint, shrink iff' rank a b X D w first ?_,
    shrink iff' rank a b (insert e X) D w second ?_⟩
  · intro z
    obtain ⟨x, hx, y, hy, eq⟩ := joint z
    exact ⟨x, fun i hi ↦ hx i (Set.mem_insert_of_mem e hi), y, hy, eq⟩
  intro z
  obtain ⟨x, hx, y, hy, eq⟩ := joint z
  exact ⟨x, hx, y, fun i hi ↦ hy i (fun h ↦ hi (Set.mem_insert_of_mem e h)), eq⟩

end GroupOptimization.DeltaModularIP.Shared.Traversal

/-! # Detecting a common component of one color -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Traversal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair WallGraph Clique

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E} {D D' A B C H K : Set V}
    {P L : Set (Set V)} {i j u v : V} {e : E} {m n k r w : ℕ} {x y z : Bits V}

def together (a b : E → V) (X : Set E) (u v : V) :=
  ∀ x ∈ resting a b X, x u = x v

def touch (a b : E → V) (X : Set E) (A B : Set V) :=
  ∃ u ∈ A, ∃ v ∈ B, together a b X u v

def whole (a b : E → V) (A : Set V) := Tied a b Set.univ A

def meets (A B : Set V) := (A ∩ B).Nonempty

def carrier (a b : E → V) (X : Set E) (L : Set (Set V)) (D : Set V) :=
  ∃ u, ∀ A ∈ L, Disjoint A D → ∃ v ∈ A, together a b X u v

structure Mesh (a b : E → V) (L P : Set (Set V)) : Prop where
  left : L.Pairwise Disjoint
  right : P.Pairwise Disjoint
  across : ∀ A ∈ L, whole a b A
  along : ∀ B ∈ P, whole a b B
  cross : ∀ A ∈ L, ∀ B ∈ P, meets A B

end GroupOptimization.DeltaModularIP.Shared.Traversal

end

/-! # Comparing the two potential summands on clean levels of a mesh -/

namespace GroupOptimization.DeltaModularIP.Shared.Traversal

open Relations
open scoped Classical

theorem cleanTwo :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair WallGraph Clique in
    ∀ {V : Type} [Fintype V] (L : Set (Set V)) (D : Set V), L.Pairwise Disjoint →
      D.ncard + 2 ≤ L.ncard →
      ∃ A ∈ L, ∃ B ∈ L, Disjoint A D ∧ Disjoint B D ∧ A ≠ B := by
  intro V _ L D apart large
  let bad := {A ∈ L | ¬ Disjoint A D}
  let good := {A ∈ L | Disjoint A D}
  have hit (A : bad) : ∃ x : D, x.val ∈ A.val := by
    obtain ⟨x, hx, hd⟩ := Set.not_disjoint_iff.mp A.property.2
    exact ⟨⟨x, hd⟩, hx⟩
  choose f mem using hit
  have inj : Function.Injective f := by
    intro A B same
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (apart A.property.1 B.property.1 ne) (mem A) (same.symm ▸ mem B)
  have few : bad.ncard ≤ D.ncard := by
    simpa only [Fintype.card_eq_nat_card, Nat.card_coe_set_eq] using Fintype.card_le_of_injective f inj
  have cover : L ⊆ bad ∪ good := by
    intro A ha
    by_cases h : Disjoint A D
    · exact .inr ⟨ha, h⟩
    exact .inl ⟨ha, h⟩
  have bound := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le bad good)
  by_contra none
  have small : good.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    intro A ha B hb
    by_contra ne
    exact none ⟨A, ha.1, B, hb.1, ha.2, hb.2, ne⟩
  omega

theorem compareOn :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair WallGraph Clique in
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (A : Set V), X ∪ Y = Set.univ →
      whole a b A → ∀ x ∈ resting a b X, ∀ y ∈ resting a b Y,
      ∀ h ∈ resting a b X, ∀ g ∈ resting a b Y, (∀ u ∈ A, x u + y u = h u + g u) →
      ∀ u ∈ A, ∀ v ∈ A, x u + h u = x v + h v := by
  intro E V a b X Y A cover tied x hx y hy h hh g hg eq
  have agree (u) (hu : u ∈ A) : x u + h u = y u + g u :=
    (by decide : ∀ x y h g : ZMod 2, x + y = h + g → x + h = y + g) _ _ _ _ (eq u hu)
  apply tied (fun u ↦ x u + h u)
  rintro u hu v hv ⟨e, _, join⟩
  have hit : e ∈ X ∪ Y := cover.symm ▸ Set.mem_univ e
  rcases hit with he | he
  · rcases join with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hx e he, hh e he]
  rw [agree u hu, agree v hv]
  rcases join with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hy e he, hg e he]

theorem opposite :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair WallGraph Clique in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (L : Set (Set V)) (X Y : Set E)
      (D : Set V), L.Pairwise Disjoint → (∀ A ∈ L, whole a b A) → X ∪ Y = Set.univ →
      resolves a b X Y D → D.ncard + 2 ≤ L.ncard →
      carrier a b X L D → ¬carrier a b Y L D := by
  rintro E V _ a b L X Y D apart tied cover solve many ⟨u, left⟩ ⟨v, right⟩
  obtain ⟨A, ha, B, hb, ad, bd, ne⟩ := cleanTwo L D apart many
  let z : Bits V := A.indicator 1
  obtain ⟨x, hx, y, hy, eq⟩ := solve z
  have value (C) (hc : C ∈ L) (cd : Disjoint C D) (c : ZMod 2)
      (fixed : ∀ w ∈ C, z w = c) : x u + y v = c := by
    obtain ⟨i, hi, ui⟩ := left C hc cd
    obtain ⟨j, hj, vj⟩ := right C hc cd
    have sum (w) (hw : w ∈ C) : x w + y w = c :=
      (eq w (Set.disjoint_left.mp cd hw)).trans (fixed w hw)
    have same := compareOn a b X Y C cover (tied C hc) x hx y hy 0
      (fun _ _ ↦ rfl) (fun _ ↦ c) (fun _ _ ↦ rfl)
      (fun w hw ↦ (sum w hw).trans (zero_add c).symm) i hi j hj
    have xi : x i = x j := by simpa using same
    rw [ui x hx, vj y hy, xi, sum j hj]
  have one := value A ha ad 1 (fun w hw ↦ Set.indicator_of_mem hw _)
  have zero := value B hb bd 0 (fun w hw ↦
    Set.indicator_of_notMem (Set.disjoint_right.mp (apart ha hb ne) hw) _)
  exact one_ne_zero (one.symm.trans zero)

end GroupOptimization.DeltaModularIP.Shared.Traversal

/-! # Crossing between consecutive prefixes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Traversal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair WallGraph Clique

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E} {D D' A B C H K : Set V}
    {P L : Set (Set V)} {i j u v : V} {e : E} {m n k r w : ℕ} {x y z : Bits V}

def hasSide (a b : E → V) (X : Set E) (L : Set (Set V)) (w : ℕ) :=
  ∃ D, D.ncard ≤ w ∧ carrier a b X L D

end GroupOptimization.DeltaModularIP.Shared.Traversal

end

/-! # Contact forced by potential decompositions -/

namespace GroupOptimization.DeltaModularIP.Shared.Traversal

open Relations
open scoped Classical

variable {E V : Type} {a b : E → V} {X Y : Set E} {A D : Set V} {x y z : Bits V}

/-- Give value one to every component of the specified edge set meeting
the target, and zero to every other component. -/
private theorem mark (a b : E → V) (X : Set E) (B : Set V) :
    ∃ h ∈ resting a b X, (∀ v ∈ B, h v = 1) ∧
      ∀ u, (∀ v ∈ B, ¬together a b X u v) → h u = 0 := by
  let T := {u | ∃ v ∈ B, together a b X u v}
  refine ⟨T.indicator 1,?_,?_,?_⟩
  · intro e he
    have eq : a e ∈ T ↔ b e ∈ T := by
      constructor
      · rintro ⟨v,hv,same⟩
        exact ⟨v,hv,fun w hw ↦ (hw e he).symm.trans (same w hw)⟩
      rintro ⟨v,hv,same⟩
      exact ⟨v,hv,fun w hw ↦ (hw e he).trans (same w hw)⟩
    simp [Set.indicator,eq]
  · intro v hv
    exact Set.indicator_of_mem (show v ∈ T from ⟨v,hv,fun _ _ ↦ rfl⟩) _
  intro u away
  exact Set.indicator_of_notMem (show u ∉ T by
    rintro ⟨v,hv,same⟩
    exact away v hv same) _

private theorem flat (cmp : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair WallGraph Clique in
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (A : Set V), X ∪ Y = Set.univ →
      whole a b A → ∀ x ∈ resting a b X, ∀ y ∈ resting a b Y,
      ∀ h ∈ resting a b X, ∀ g ∈ resting a b Y, (∀ u ∈ A, x u + y u = h u + g u) →
      ∀ u ∈ A, ∀ v ∈ A, x u + h u = x v + h v)) (cover : X ∪ Y = Set.univ)
    (hx : x ∈ resting a b X) (hy : y ∈ resting a b Y)
    (agree : ∀ u ∉ D, x u + y u = z u) (conn : whole a b A) (clean : Disjoint A D)
    (zero : ∀ u ∈ A, z u = 0) : ∀ u ∈ A, ∀ v ∈ A, x u = x v := by
  have eq := cmp a b X Y A cover conn x hx y hy 0 (fun _ _ ↦ rfl) 0 (fun _ _ ↦ rfl)
    (fun u hu ↦ by
      rw [agree u (Set.disjoint_left.mp clean hu),zero u hu]
      simp)
  simpa only [Pi.zero_apply,add_zero] using eq

/-- Without contact on either side, localize the two component indicators
to C. The other three sets force the same first potential at both ends
of C, while comparison on C forces different values. -/
theorem shared_of_compare (cmp : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair WallGraph Clique in
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (A : Set V), X ∪ Y = Set.univ →
      whole a b A → ∀ x ∈ resting a b X, ∀ y ∈ resting a b Y,
      ∀ h ∈ resting a b X, ∀ g ∈ resting a b Y, (∀ u ∈ A, x u + y u = h u + g u) →
      ∀ u ∈ A, ∀ v ∈ A, x u + h u = x v + h v)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair WallGraph Clique in
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D A B C H : Set V),
      X ∪ Y = Set.univ → resolves a b X Y D →
      whole a b A → whole a b B → whole a b C → whole a b H →
      Disjoint C H → Disjoint A D → Disjoint B D → Disjoint C D → Disjoint H D →
      meets A C → meets A H → meets B C → meets B H →
      touch a b X A B ∨ touch a b Y A B := by
  intro E V a b X Y D A B C H cover solve wa wb wc wh ch ad bd cd hd ac ah bc bh
  by_contra! none
  obtain ⟨h,hx,hb,off⟩ := mark a b X B
  obtain ⟨g,gy,gb,out⟩ := mark a b Y B
  have ha (u) (hu : u ∈ A) : h u = 0 :=
    off u fun v hv same ↦ none.1 ⟨u,hu,v,hv,same⟩
  have ga (u) (hu : u ∈ A) : g u = 0 :=
    out u fun v hv same ↦ none.2 ⟨u,hu,v,hv,same⟩
  obtain ⟨x,rx,y,ry,eq⟩ := solve (C.indicator (h+g))
  have fa := flat cmp cover rx ry eq wa ad (fun u hu ↦ by
    by_cases hit : u ∈ C <;> simp [hit,ha u hu,ga u hu])
  have fb := flat cmp cover rx ry eq wb bd (fun u hu ↦ by
    by_cases hit : u ∈ C <;> simp [hit,hb u hu,gb u hu,CharTwo.add_self_eq_zero])
  have fh := flat cmp cover rx ry eq wh hd
    (fun _ hu ↦ Set.indicator_of_notMem (Set.disjoint_right.mp ch hu) _)
  have fc := cmp a b X Y C cover wc x rx y ry h hx g gy (fun u hu ↦
    (eq u (Set.disjoint_left.mp cd hu)).trans (Set.indicator_of_mem hu _))
  obtain ⟨s,sa,sc⟩ := ac
  obtain ⟨t,ta,th⟩ := ah
  obtain ⟨u,ub,uc⟩ := bc
  obtain ⟨v,vb,vh⟩ := bh
  have same := (fa s sa t ta).trans ((fh t th v vh).trans (fb v vb u ub))
  have diff := fc s sc u uc
  rw [ha s sa,hb u ub,same] at diff
  exact zero_ne_one (add_left_cancel diff)

/-- If the component through u avoided C, marking just its portion in A
would force a jump between u and v, contrary to their shared component. -/
theorem pass_of_compare (cmp : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair WallGraph Clique in
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (A : Set V), X ∪ Y = Set.univ →
      whole a b A → ∀ x ∈ resting a b X, ∀ y ∈ resting a b Y,
      ∀ h ∈ resting a b X, ∀ g ∈ resting a b Y, (∀ u ∈ A, x u + y u = h u + g u) →
      ∀ u ∈ A, ∀ v ∈ A, x u + h u = x v + h v)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair WallGraph Clique in
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D A B C : Set V) (u v : V),
      X ∪ Y = Set.univ → resolves a b X Y D →
      whole a b A → whole a b B → whole a b C → Disjoint A B →
      Disjoint A D → Disjoint B D → Disjoint C D → meets A C → meets B C →
      u ∈ A → v ∈ B → together a b X u v → ∃ z ∈ C, together a b X u z := by
  intro E V a b X Y D A B C u v cover solve wa wb wc ab ad bd cd ac bc ua vb same
  by_contra! none
  obtain ⟨h,hx,one,off⟩ := mark a b X {u}
  have miss (w) (hw : w ∈ C) : h w = 0 := by
    apply off w
    rintro _ (rfl : _ = u) hit
    exact none w hw (fun x h ↦ (hit x h).symm)
  obtain ⟨x,rx,y,ry,eq⟩ := solve (A.indicator h)
  have fb := flat cmp cover rx ry eq wb bd
    (fun _ hw ↦ Set.indicator_of_notMem (Set.disjoint_right.mp ab hw) _)
  have fc := flat cmp cover rx ry eq wc cd (fun w hw ↦ by
    by_cases hit : w ∈ A <;> simp [hit,miss w hw])
  have fa := cmp a b X Y A cover wa x rx y ry h hx 0 (fun _ _ ↦ rfl) (fun w hw ↦ by
    rw [eq w (Set.disjoint_left.mp ad hw),Set.indicator_of_mem hw,Pi.zero_apply,add_zero])
  obtain ⟨s,sa,sc⟩ := ac
  obtain ⟨t,tb,tc⟩ := bc
  have diff := fa u ua s sa
  rw [one u rfl,miss s sc,same x rx,fb v vb t tb,fc t tc s sc] at diff
  exact one_ne_zero (add_left_cancel diff)

end GroupOptimization.DeltaModularIP.Shared.Traversal

/-! # Potential decompositions and cut ranks -/

namespace GroupOptimization.DeltaModularIP.Shared.Traversal

open Relations Binary Module WallGraph Clique
open scoped Classical

variable {E V : Type}

theorem fixed_mem (a b : E → V) (X : Set E) (x : Bits V) :
    x ∈ fixedSpace a b X ↔ x ∈ resting a b X := by
  rw [fixedSpace,LinearMap.mem_ker]
  have bit : ∀ i j : ZMod 2, i + j = 0 ↔ i = j := by decide
  constructor
  · intro h e he
    exact (bit ..).mp (congrFun h ⟨e,he⟩)
  intro h
  exact funext fun e ↦ (bit ..).mpr (h e e.property)

theorem resolveIff :
    open Finset Matrix Function Cap Saturation in
    open Block PairRepair in
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D : Set V),
      resolves a b X Y D ↔ onto (sumSpace a b X Y) Dᶜ := by
  intro E V a b X Y D
  constructor
  · intro h z
    obtain ⟨x,hx,y,hy,eq⟩ := h z
    exact ⟨x+y,Submodule.mem_sup.mpr
      ⟨x,(fixed_mem ..).mpr hx,y,(fixed_mem ..).mpr hy,rfl⟩,eq⟩
  intro h z
  obtain ⟨w,hw,eq⟩ := h z
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  exact ⟨x,(fixed_mem ..).mp hx,y,(fixed_mem ..).mp hy,eq⟩

variable [Fintype V]

private theorem rank_fixed (a b : E → V) (X : Set E) :
    finrank (ZMod 2) (project (graph a b) X) + finrank (ZMod 2) (fixedSpace a b X) =
      Fintype.card V := by
  rw [project,graph,← LinearMap.range_comp,fixedSpace,LinearMap.finrank_range_add_finrank_ker,
    finrank_pi]

/-- When the two sides cover the edges, the common fixed potentials
are precisely those with zero gradient on the entire graph. -/
private theorem rank_union (a b : E → V) (X Y : Set E) (cover : X ∪ Y = Set.univ) :
    finrank (ZMod 2) (sumSpace a b X Y) + finrank (ZMod 2) (LinearMap.ker (cuts a b)) =
      finrank (ZMod 2) (fixedSpace a b X) + finrank (ZMod 2) (fixedSpace a b Y) := by
  have eq : fixedSpace a b X ⊓ fixedSpace a b Y = LinearMap.ker (cuts a b) := by
    ext x
    simp only [Submodule.mem_inf,fixedSpace,LinearMap.mem_ker,LinearMap.comp_apply]
    constructor
    · rintro ⟨left,right⟩
      funext e
      have hit : e ∈ X ∪ Y := cover.symm ▸ Set.mem_univ e
      exact hit.elim (fun h ↦ congrFun left ⟨e,h⟩) (fun h ↦ congrFun right ⟨e,h⟩)
    intro h
    simp only [h,map_zero,and_self]
  rw [sumSpace,← eq,Submodule.finrank_sup_add_finrank_inf_eq]

theorem resolveRank :
    open Finset Matrix Function Cap Saturation in
    open Block PairRepair in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E),
      finrank (ZMod 2) (sumSpace a b X Xᶜ) + orderCut a b X = Fintype.card V := by
  intro E V _ _ a b X
  have total : finrank (ZMod 2) (graph a b) + finrank (ZMod 2) (LinearMap.ker (cuts a b)) =
      Fintype.card V := by
    rw [graph,LinearMap.finrank_range_add_finrank_ker,finrank_pi]
  unfold orderCut
  apply Nat.add_right_cancel (m := Fintype.card V)
  conv_lhs => rhs; rw [← total,add_comm]
  rw [add_add_add_comm,rank_union a b _ _ (Set.union_compl_self X),cutOrder_add_finrank,
    add_comm,add_add_add_comm,rank_fixed,rank_fixed]

/-- Also imposing the next edge on the first side costs at most one
dimension. The space of potentials fixed on both sides does not change. -/
theorem resolveNext :
    open Finset Matrix Function Cap Saturation in
    open Block PairRepair in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E) (e : E),
      Fintype.card V ≤ finrank (ZMod 2) (sumSpace a b (insert e X) Xᶜ) + orderCut a b X + 1 := by
  intro E V _ _ a b X e
  have cover : insert e X ∪ Xᶜ = Set.univ := by
    rw [Set.insert_union,Set.union_compl_self,Set.insert_eq_of_mem (Set.mem_univ _)]
  have := rank_union a b X Xᶜ (Set.union_compl_self X)
  have := rank_union a b (insert e X) Xᶜ cover
  have := rank_fixed a b X
  have := rank_fixed a b (insert e X)
  have := Saturation.finrank_project_insert_le (graph a b) X e
  have := resolveRank a b X
  omega

end GroupOptimization.DeltaModularIP.Shared.Traversal

/-! # Carrier components at a single cut -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Traversal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair WallGraph Clique

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E} {D D' A B C H K : Set V}
    {P L : Set (Set V)} {i j u v : V} {e : E} {m n k r w : ℕ} {x y z : Bits V}

theorem resolves.weaken (h : resolves a b X Y A) (sub : A ⊆ B) :
    resolves a b X Y B := by
  intro z
  obtain ⟨x,hx,y,hy,eq⟩ := h z
  exact ⟨x,hx,y,hy,fun i off ↦ eq i (mt (@sub i) off)⟩

theorem resolves.swap (h : resolves a b X Y D) : resolves a b Y X D := by
  intro z
  obtain ⟨x,hx,y,hy,eq⟩ := h z
  exact ⟨y,hy,x,hx,fun i off ↦ (add_comm _ _).trans (eq i off)⟩

theorem carrier.weaken (h : carrier a b X L D) (sub : D ⊆ D') : carrier a b X L D' := by
  obtain ⟨u,use⟩ := h
  exact ⟨u,fun A ha off ↦ use A ha (off.mono_right sub)⟩

private theorem gives_carrier (through : (
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D A B C : Set V) (u v : V),
      X ∪ Y = Set.univ → resolves a b X Y D →
      whole a b A → whole a b B → whole a b C → Disjoint A B →
      Disjoint A D → Disjoint B D → Disjoint C D → meets A C → meets B C →
      u ∈ A → v ∈ B → together a b X u v → ∃ z ∈ C, together a b X u z)) (mesh : Mesh a b L P) (union : X ∪ Y = Set.univ)
    (res : resolves a b X Y D) (ha : A ∈ P) (hb : B ∈ P) (ab : A ≠ B)
    (ad : Disjoint A D) (bd : Disjoint B D) (hit : touch a b X A B) :
    carrier a b X L D := by
  obtain ⟨u,hu,v,hv,linked⟩ := hit
  refine ⟨u,?_⟩
  intro C hc cd
  have ac := mesh.cross C hc A ha
  have bc := mesh.cross C hc B hb
  rw [meets,Set.inter_comm] at ac bc
  exact through a b X Y D A B C u v union res (mesh.along _ ha) (mesh.along _ hb)
    (mesh.across _ hc) (mesh.right ha hb ab) ad bd cd ac bc hu hv linked

theorem eitherSide_of_shared (pick : (
    ∀ {V : Type} [Fintype V] (L : Set (Set V)) (D : Set V), L.Pairwise Disjoint →
      D.ncard + 2 ≤ L.ncard →
      ∃ A ∈ L, ∃ B ∈ L, Disjoint A D ∧ Disjoint B D ∧ A ≠ B)) (share : (
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D A B C H : Set V),
      X ∪ Y = Set.univ → resolves a b X Y D →
      whole a b A → whole a b B → whole a b C → whole a b H →
      Disjoint C H → Disjoint A D → Disjoint B D → Disjoint C D → Disjoint H D →
      meets A C → meets A H → meets B C → meets B H →
      touch a b X A B ∨ touch a b Y A B)) (through : (
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D A B C : Set V) (u v : V),
      X ∪ Y = Set.univ → resolves a b X Y D →
      whole a b A → whole a b B → whole a b C → Disjoint A B →
      Disjoint A D → Disjoint B D → Disjoint C D → meets A C → meets B C →
      u ∈ A → v ∈ B → together a b X u v → ∃ z ∈ C, together a b X u z)) :
    ∀ {E V : Type} [Fintype V] (a b : E → V) (L P : Set (Set V)) (X Y : Set E)
      (D : Set V), Mesh a b L P → X ∪ Y = Set.univ → resolves a b X Y D →
      D.ncard + 2 ≤ L.ncard → D.ncard + 2 ≤ P.ncard →
      carrier a b X L D ∨ carrier a b Y L D := by
  intro E V _ a b L P X Y D mesh union res nl np
  obtain ⟨A,ha,B,hb,ad,bd,ab⟩ := pick P D mesh.right np
  obtain ⟨C,hc,H,hh,cd,hd,ch⟩ := pick L D mesh.left nl
  have rev {U W : Set V} (m : meets U W) : meets W U := by
    rwa [meets,Set.inter_comm]
  have hit := share a b X Y D A B C H union res (mesh.along _ ha) (mesh.along _ hb)
    (mesh.across _ hc) (mesh.across _ hh) (mesh.left hc hh ch) ad bd cd hd
    (rev (mesh.cross _ hc _ ha)) (rev (mesh.cross _ hh _ ha))
    (rev (mesh.cross _ hc _ hb)) (rev (mesh.cross _ hh _ hb))
  exact hit.imp (gives_carrier through mesh union res ha hb ab ad bd)
    (gives_carrier through mesh ((Set.union_comm ..).trans union) res.swap ha hb ab ad bd)

end GroupOptimization.DeltaModularIP.Shared.Traversal

end

/-! # The color of the common component persists at the next prefix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Traversal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair WallGraph Clique

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E} {D D' A B C H K : Set V}
    {P L : Set (Set V)} {i j u v : V} {e : E} {m n k r w : ℕ} {x y z : Bits V}

theorem shared :
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D A B C H : Set V),
      X ∪ Y = Set.univ → resolves a b X Y D →
      whole a b A → whole a b B → whole a b C → whole a b H →
      Disjoint C H → Disjoint A D → Disjoint B D → Disjoint C D → Disjoint H D →
      meets A C → meets A H → meets B C → meets B H →
      touch a b X A B ∨ touch a b Y A B := shared_of_compare compareOn

theorem pass :
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (D A B C : Set V) (u v : V),
      X ∪ Y = Set.univ → resolves a b X Y D →
      whole a b A → whole a b B → whole a b C → Disjoint A B →
      Disjoint A D → Disjoint B D → Disjoint C D → meets A C → meets B C →
      u ∈ A → v ∈ B → together a b X u v → ∃ z ∈ C, together a b X u z := pass_of_compare compareOn

theorem eitherSide :
    ∀ {E V : Type} [Fintype V] (a b : E → V) (L P : Set (Set V)) (X Y : Set E)
      (D : Set V), Mesh a b L P → X ∪ Y = Set.univ → resolves a b X Y D →
      D.ncard + 2 ≤ L.ncard → D.ncard + 2 ≤ P.ncard →
      carrier a b X L D ∨ carrier a b Y L D := eitherSide_of_shared cleanTwo shared pass

theorem oneCut :
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E) (w : ℕ),
      orderCut a b X ≤ w → ∃ D, D.ncard ≤ w ∧ resolves a b X Xᶜ D := oneCut_of_rank resolveIff resolveRank

theorem bothCuts :
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E) (e : E) (w : ℕ),
      orderCut a b X ≤ w → orderCut a b (insert e X) ≤ w →
      ∃ D, D.ncard ≤ w + 1 ∧ resolves a b (insert e X) Xᶜ D ∧
        (∃ A ⊆ D, A.ncard ≤ w ∧ resolves a b X Xᶜ A) ∧
        (∃ B ⊆ D, B.ncard ≤ w ∧ resolves a b (insert e X) (insert e X)ᶜ B) := bothCuts_of_rank resolveIff resolveRank resolveNext

theorem sideChange_of_zero (zero : (
    ∀ {E V : Type} [Fintype V] (a b : E → V) (L P : Set (Set V)) (X : Set E) (e : E),
      Mesh a b L P → 2 ≤ L.ncard → 2 ≤ P.ncard → e ∉ X →
      resolves a b X Xᶜ ∅ → resolves a b (insert e X) (insert e X)ᶜ ∅ →
      carrier a b Xᶜ L ∅ → ¬carrier a b (insert e X) L ∅)) :
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (L P : Set (Set V)) (X : Set E)
      (e : E) (w : ℕ), Mesh a b L P → 2*w+2 ≤ L.ncard → w+2 ≤ P.ncard → e ∉ X →
      orderCut a b X ≤ w → orderCut a b (insert e X) ≤ w →
      hasSide a b (insert e X) L w → hasSide a b X L w := by
  rintro E V _ _ a b L P X e w mesh nl np off left right ⟨K,nk,next⟩
  obtain ⟨D,nd,joint,⟨A,ad,na,old⟩,B,bd,nb,new⟩ := bothCuts a b X e w left right
  have now : carrier a b (insert e X) L B := by
    rcases eitherSide a b L P _ _ B mesh (Set.union_compl_self _) new
        (by omega) (by omega) with h|h
    · exact h
    have num := (Set.ncard_union_le K B).trans (Nat.add_le_add nk nb)
    exact (opposite a b L _ _ (K ∪ B) mesh.left mesh.across (Set.union_compl_self _)
      (new.weaken Set.subset_union_right) (by omega)
      (next.weaken Set.subset_union_left) (h.weaken Set.subset_union_right)).elim
  rcases eitherSide a b L P _ _ A mesh (Set.union_compl_self _) old (by omega) (by omega) with h|h
  · exact ⟨A,na,h⟩
  by_cases hz : w = 0
  · have ea : A = ∅ := (Set.ncard_eq_zero).mp (by omega)
    have eb : B = ∅ := (Set.ncard_eq_zero).mp (by omega)
    subst A B
    exact (zero a b L P X e mesh (by omega) (by omega) off old new h now).elim
  have union : insert e X ∪ Xᶜ = Set.univ := by
    ext i
    simp
    tauto
  exact (opposite a b L _ _ D mesh.left mesh.across union joint (by omega)
    (now.weaken bd) (h.weaken ad)).elim

end GroupOptimization.DeltaModularIP.Shared.Traversal

end

/-! # A carrier cannot cross an edge at two consecutive cuts of order zero -/

namespace GroupOptimization.DeltaModularIP.Shared.Traversal

open Relations
open scoped Classical

variable {E V : Type} {a b : E → V} {L P : Set (Set V)} {X : Set E} {e : E}
    {A B : Set V}

/-- A potential distinguishing two levels must change across the new edge. -/
private theorem changes (cmp : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair WallGraph Clique in
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (A : Set V), X ∪ Y = Set.univ →
      whole a b A → ∀ x ∈ resting a b X, ∀ y ∈ resting a b Y,
      ∀ h ∈ resting a b X, ∀ g ∈ resting a b Y, (∀ u ∈ A, x u + y u = h u + g u) →
      ∀ u ∈ A, ∀ v ∈ A, x u + h u = x v + h v)) (mesh : Mesh a b L P)
    (left : carrier a b (insert e X) L ∅) (right : carrier a b Xᶜ L ∅)
    (ha : A ∈ L) (hb : B ∈ L)
    (w : Bits V) (one : ∀ v ∈ A, w v = 1) (zero : ∀ v ∈ B, w v = 0)
    (old : resolves a b X Xᶜ ∅) (fresh : e ∉ X) : w (a e) ≠ w (b e) := by
  intro same
  obtain ⟨x,hx,y,hy,sum⟩ := old w
  have eq (v : V) : x v + y v = w v := sum v (Set.notMem_empty _)
  have xe : x (a e) = x (b e) := by
    rw [← eq,← eq,hy e fresh] at same
    exact add_right_cancel same
  have full : x ∈ resting a b (insert e X) := by
    rintro f (rfl | hf)
    · exact xe
    exact hx f hf
  obtain ⟨u,cu⟩ := left
  obtain ⟨v,cv⟩ := right
  have value (S : Set V) (hs : S ∈ L) (r : ZMod 2) (hr : ∀ i ∈ S, w i = r) :
      x u + y v = r := by
    obtain ⟨i,hi,ti⟩ := cu S hs (Set.disjoint_empty _)
    obtain ⟨j,hj,tj⟩ := cv S hs (Set.disjoint_empty _)
    have agree := cmp a b X Xᶜ S (Set.union_compl_self X) (mesh.across S hs)
      x hx y hy 0 (fun _ _ ↦ rfl) (fun _ ↦ r) (fun _ _ ↦ rfl)
      (fun k hk ↦ (eq k).trans ((hr k hk).trans (zero_add r).symm)) i hi j hj
    have ij : x i = x j := by simpa using agree
    rw [ti x full,tj y hy,ij,eq,hr j hj]
  exact one_ne_zero ((value A ha 1 one).symm.trans (value B hb 0 zero))

private theorem const_off (h : Bits V) (same : ∀ f, f ≠ e → h (a f) = h (b f))
    (tied : whole a b A) (off : a e ∈ A → b e ∈ A → False) :
    ∀ i ∈ A, ∀ j ∈ A, h i = h j := by
  apply tied h
  rintro i hi j hj ⟨f,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact same f (by rintro rfl; exact off hi hj)
  exact (same f (by rintro rfl; exact off hj hi)).symm

theorem zeroStep_of_compare (pick : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair WallGraph Clique in
    ∀ {V : Type} [Fintype V] (L : Set (Set V)) (D : Set V), L.Pairwise Disjoint →
      D.ncard + 2 ≤ L.ncard →
      ∃ A ∈ L, ∃ B ∈ L, Disjoint A D ∧ Disjoint B D ∧ A ≠ B)) (cmp : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair WallGraph Clique in
    ∀ {E V : Type} (a b : E → V) (X Y : Set E) (A : Set V), X ∪ Y = Set.univ →
      whole a b A → ∀ x ∈ resting a b X, ∀ y ∈ resting a b Y,
      ∀ h ∈ resting a b X, ∀ g ∈ resting a b Y, (∀ u ∈ A, x u + y u = h u + g u) →
      ∀ u ∈ A, ∀ v ∈ A, x u + h u = x v + h v)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair WallGraph Clique in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (L P : Set (Set V)) (X : Set E) (e : E),
      Mesh a b L P → 2 ≤ L.ncard → 2 ≤ P.ncard → e ∉ X →
      resolves a b X Xᶜ ∅ → resolves a b (insert e X) (insert e X)ᶜ ∅ →
      carrier a b Xᶜ L ∅ → ¬carrier a b (insert e X) L ∅ := by
  intro E V _ a b L P X e mesh nl np fresh old new right left
  obtain ⟨A,ha,B,hb,_,_,ab⟩ := pick L ∅ mesh.left (by simpa)
  have dis := mesh.left ha hb ab
  have crosses (S T : Set V) (hs : S ∈ L) (ht : T ∈ L) (apart : Disjoint S T) :
      (a e ∈ S ∧ b e ∉ S) ∨ (b e ∈ S ∧ a e ∉ S) := by
    have diff := changes cmp mesh left right hs ht (S.indicator 1)
      (fun i hi ↦ Set.indicator_of_mem hi _)
      (fun i hi ↦ Set.indicator_of_notMem (Set.disjoint_right.mp apart hi) _) old fresh
    by_cases l : a e ∈ S <;> by_cases r : b e ∈ S <;> simp [l,r] at diff ⊢
  have ca := crosses A B ha hb dis
  have cb := crosses B A hb ha dis.symm
  obtain ⟨C,hc,D,hd,_,_,cd⟩ := pick P ∅ mesh.right (by simpa)
  obtain ⟨K,hk,miss⟩ : ∃ K ∈ P, a e ∉ K := by
    by_cases h : a e ∈ C
    · exact ⟨D,hd,Set.disjoint_left.mp (mesh.right hc hd cd) h⟩
    exact ⟨C,hc,h⟩
  let w : Bits V := A.indicator 1
  have diff := changes cmp mesh left right ha hb w
    (fun i hi ↦ Set.indicator_of_mem hi _)
    (fun i hi ↦ Set.indicator_of_notMem (Set.disjoint_right.mp dis hi) _) old fresh
  obtain ⟨x,hx,y,hy,xy⟩ := old w
  obtain ⟨x',hx',y',hy',xy'⟩ := new w
  let h := x - x'
  have alt (i : V) : h i = y' i - y i := by
    exact sub_eq_sub_iff_add_eq_add.mpr ((xy i (Set.notMem_empty _)).trans
      ((xy' i (Set.notMem_empty _)).symm.trans (add_comm _ _)))
  have same (f : E) (ne : f ≠ e) : h (a f) = h (b f) := by
    by_cases hf : f ∈ X
    · exact congrArg₂ (· - ·) (hx f hf) (hx' f (Set.mem_insert_of_mem e hf))
    have out : f ∉ insert e X := by simp [ne,hf]
    rw [alt,alt,hy' f out,hy f hf]
  obtain ⟨i,ia,ik⟩ := mesh.cross A ha K hk
  obtain ⟨j,jb,jk⟩ := mesh.cross B hb K hk
  have meet := const_off h same (mesh.along K hk) (fun hit _ ↦ miss hit) i ik j jk
  have la := const_off h same (mesh.across A ha) (by tauto) i ia
  have lb := const_off h same (mesh.across B hb) (by tauto) j jb
  have together : h (a e) = h (b e) := by
    rcases ca with ⟨aA,bA⟩ | ⟨bA,aA⟩
    · have bB := cb.resolve_left fun t ↦ Set.disjoint_left.mp dis aA t.1
      exact (la _ aA).symm.trans (meet.trans (lb _ bB.1))
    have aB := cb.resolve_right fun t ↦ Set.disjoint_left.mp dis bA t.1
    exact (lb _ aB.1).symm.trans (meet.symm.trans (la _ bA))
  change x (a e) - x' (a e) = x (b e) - x' (b e) at together
  rw [hx' e (Set.mem_insert e X)] at together
  apply diff
  rw [← xy _ (Set.notMem_empty _),← xy _ (Set.notMem_empty _),
    sub_left_inj.mp together,hy e fresh]

end GroupOptimization.DeltaModularIP.Shared.Traversal

/-! # A carrier cannot pass from the full prefix to the empty prefix -/

namespace GroupOptimization.DeltaModularIP.Shared.Traversal

open Binary Function
open scoped Classical

private theorem empty_side {E V : Type} [Fintype V] {a b : E → V}
    {L : Set (Set V)} {w : ℕ} (apart : L.Pairwise Disjoint) (many : w + 2 ≤ L.ncard) :
    ¬ hasSide a b ∅ L w := by
  rintro ⟨D, few, u, carry⟩
  obtain ⟨A, ha, B, hb, ad, bd, ne⟩ := cleanTwo L D apart (by omega)
  have hit (C) (hc : C ∈ L) (cd : Disjoint C D) : u ∈ C := by
    obtain ⟨v, hv, same⟩ := carry C hc cd
    have eq := same (fun x ↦ if x = u then 1 else 0) (by intro e h; exact h.elim)
    by_contra miss
    have diff : v ≠ u := fun e ↦ miss (e ▸ hv)
    simp [diff] at eq
  exact Set.disjoint_left.mp (apart ha hb ne) (hit A ha ad) (hit B hb bd)

theorem wide_of_step (cut : (
    open Finset Matrix Module Cap Saturation in
    open Relations Block PairRepair WallGraph Clique in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (X : Set E) (w : ℕ),
      orderCut a b X ≤ w → ∃ D, D.ncard ≤ w ∧ resolves a b X Xᶜ D)) (choice : (
    open Finset Matrix Module Cap Saturation in
    open Relations Block PairRepair WallGraph Clique in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (L P : Set (Set V)) (X Y : Set E)
      (D : Set V), Mesh a b L P → X ∪ Y = Set.univ → resolves a b X Y D →
      D.ncard + 2 ≤ L.ncard → D.ncard + 2 ≤ P.ncard →
      carrier a b X L D ∨ carrier a b Y L D)) (step : (
    open Finset Matrix Module Cap Saturation in
    open Relations Block PairRepair WallGraph Clique in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (L P : Set (Set V)) (X : Set E)
      (e : E) (w : ℕ), Mesh a b L P → 2*w+2 ≤ L.ncard → w+2 ≤ P.ncard → e ∉ X →
      orderCut a b X ≤ w → orderCut a b (insert e X) ≤ w →
      hasSide a b (insert e X) L w → hasSide a b X L w)) :
    open Finset Matrix Module Cap Saturation in
    open Relations Block PairRepair WallGraph Clique in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V)
      (L P : Set (Set V)) (w : ℕ), Mesh a b L P →
      2*w+2 ≤ L.ncard → w+2 ≤ P.ncard → w < linearWidth (graph a b) := by
  intro E V _ _ a b L P w mesh many long
  by_contra! small
  obtain ⟨ord, low⟩ := (linearWidthProperties (WallGraph.graph a b)).1
  let X (k : ℕ) := {e | (ord e).val < k}
  have bound (k) : orderCut a b (X k) ≤ w := (low k).trans small
  have none : ¬ hasSide a b ∅ L w := empty_side mesh.left (by omega)
  have absent (k) (le : k ≤ Fintype.card E) : ¬ hasSide a b (X k) L w := by
    induction k with
    | zero => simpa [X] using none
    | succ k ih =>
      let e := ord.symm ⟨k, le⟩
      have pos : (ord e).val = k := by simp [e]
      have fresh : e ∉ X k := by simp [X, pos]
      have next : X (k+1) = insert e (X k) := by
        ext i
        change (ord i).val < k+1 ↔ i = e ∨ (ord i).val < k
        rw [← ord.injective.eq_iff, Fin.ext_iff, pos]
        omega
      have following := bound (k+1)
      rw [next] at following ⊢
      exact fun h ↦ ih (by omega) (step a b L P (X k) e w mesh many long fresh
        (bound k) following h)
  have all : X (Fintype.card E) = Set.univ :=
    Set.eq_univ_of_forall fun e ↦ (ord e).isLt
  have last := bound (Fintype.card E)
  have endSide := absent (Fintype.card E) le_rfl
  rw [all] at last endSide
  obtain ⟨D, few, solve⟩ := cut a b Set.univ w last
  rcases choice a b L P _ _ D mesh (Set.union_compl_self _) solve (by omega) (by omega)
      with left | right
  · exact endSide ⟨D, few, left⟩
  rw [Set.compl_univ] at right
  exact none ⟨D, few, right⟩

theorem traversals_of_wide (w : (
    open Finset Matrix Module Cap Saturation in
    open Relations Block PairRepair WallGraph Clique in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V)
      (L P : Set (Set V)) (w : ℕ), Mesh a b L P →
      2*w+2 ≤ L.ncard → w+2 ≤ P.ncard → w < linearWidth (graph a b))) :
    open Finset Matrix Module Cap Saturation in
    open Relations Block PairRepair WallGraph Clique in
    ∀ {E V I J : Type} [Fintype E] [Fintype V] [Fintype I] [Fintype J]
      (a b : E → V) (L : I → Set V) (P : J → Set V) (w : ℕ),
      Pairwise (fun i j ↦ Disjoint (L i) (L j)) → Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
      (∀ i, whole a b (L i)) → (∀ j, whole a b (P j)) → (∀ i j, meets (L i) (P j)) →
      2*w+2 ≤ Fintype.card I → w+2 ≤ Fintype.card J → w < linearWidth (graph a b) := by
  intro E V I J _ _ _ _ a b L P k left right across along cross many long
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  have linj : Injective L := by
    intro i j eq
    obtain ⟨x, hx, _⟩ := cross i j₀
    exact by_contra fun ne ↦ Set.disjoint_left.mp (left ne) hx (eq ▸ hx)
  have pinj : Injective P := by
    intro i j eq
    obtain ⟨x, _, hx⟩ := cross i₀ i
    exact by_contra fun ne ↦ Set.disjoint_left.mp (right ne) hx (eq ▸ hx)
  apply w a b (Set.range L) (Set.range P) k
  · constructor
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
      exact left (fun eq ↦ ne (congrArg L eq))
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
      exact right (fun eq ↦ ne (congrArg P eq))
    · rintro _ ⟨i, rfl⟩
      exact across i
    · rintro _ ⟨j, rfl⟩
      exact along j
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact cross i j
  · rwa [Set.ncard_range_of_injective linj, Nat.card_eq_fintype_card]
  rwa [Set.ncard_range_of_injective pinj, Nat.card_eq_fintype_card]

end GroupOptimization.DeltaModularIP.Shared.Traversal

/-! # Many disjoint connected levels and transversals force large linear width -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Traversal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem zeroStep :
    open Relations Block PairRepair WallGraph Clique in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (L P : Set (Set V)) (X : Set E) (e : E),
      Mesh a b L P → 2 ≤ L.ncard → 2 ≤ P.ncard → e ∉ X →
      resolves a b X Xᶜ ∅ → resolves a b (insert e X) (insert e X)ᶜ ∅ →
      carrier a b Xᶜ L ∅ → ¬carrier a b (insert e X) L ∅ := zeroStep_of_compare cleanTwo compareOn

theorem sideChange :
    open Relations Block PairRepair WallGraph Clique in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V) (L P : Set (Set V)) (X : Set E)
      (e : E) (w : ℕ), Mesh a b L P → 2*w+2 ≤ L.ncard → w+2 ≤ P.ncard → e ∉ X →
      orderCut a b X ≤ w → orderCut a b (insert e X) ≤ w →
      hasSide a b (insert e X) L w → hasSide a b X L w := sideChange_of_zero zeroStep

theorem wide :
    open Relations Block PairRepair WallGraph Clique in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V)
      (L P : Set (Set V)) (w : ℕ), Mesh a b L P →
      2*w+2 ≤ L.ncard → w+2 ≤ P.ncard → w < linearWidth (graph a b) := wide_of_step oneCut eitherSide sideChange

theorem traversals :
    open Relations Block PairRepair WallGraph Clique in
    ∀ {E V I J : Type} [Fintype E] [Fintype V] [Fintype I] [Fintype J]
      (a b : E → V) (L : I → Set V) (P : J → Set V) (w : ℕ),
      Pairwise (fun i j ↦ Disjoint (L i) (L j)) → Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
      (∀ i, whole a b (L i)) → (∀ j, whole a b (P j)) → (∀ i j, meets (L i) (P j)) →
      2*w+2 ≤ Fintype.card I → w+2 ≤ Fintype.card J → w < linearWidth (graph a b) := traversals_of_wide wide

end GroupOptimization.DeltaModularIP.Shared.Traversal

end
