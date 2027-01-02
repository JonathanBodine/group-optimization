import GroupOptimization.DeltaModularIP.Shared.Surface.Delete

/-! # Nested separators in a graph with integer heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def ring (f : V → ℕ) (i : ℕ) := {x | f x = 2*i}

def outerEdges (a b : E → V) (H : Set E) (f : V → ℕ) (i : ℕ) :=
  {e | e ∈ H ∧ (f (a e) < 2*i ∨ f (b e) < 2*i)}

def belt (a b : E → V) (H : Set E) (f : V → ℕ) (i : ℕ) :=
  induced a b H (ring f i)

def step (f : V → ℕ) (x y : V) :=
  ∀ i : ℕ, (f x < 2*i → f y ≤ 2*i) ∧ (f y < 2*i → f x ≤ 2*i)

def Graded (a b : E → V) (H : Set E) (f : V → ℕ) :=
  ∀ e ∈ H, step f (a e) (b e)

end GroupOptimization.DeltaModularIP.Shared.Rings

end

/-! # Reaching a given ring using only the edges on its outer side -/

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open WallGraph Traversal

private theorem step_out {E V : Type} {a b : E → V} {H : Set E} {f : V → ℕ}
    {x y : V} {i : ℕ} (graded : Graded a b H f) (low : f x < 2*i)
    (edge : Adj a b H x y) :
    f y ≤ 2*i ∧ Adj a b (outerEdges a b H f i) x y := by
  obtain ⟨e,he,link⟩ := edge
  rcases link with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨(graded e he i).1 low,e,⟨he,.inl low⟩,.inl ⟨rfl,rfl⟩⟩
  exact ⟨(graded e he i).2 low,e,⟨he,.inr low⟩,.inr ⟨rfl,rfl⟩⟩

theorem intermediate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Linkage Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ),
      Graded a b H f → ∀ A, Tied a b H A →
      ∀ x ∈ A, ∀ y ∈ A, ∀ i, f x ≤ 2*i → 2*i ≤ f y → meets (ring f i) A := by
  intro E V a b H f graded A tied x hx y hy i lo hi
  by_contra miss
  have below (v) (hv : v ∈ A) (le : f v ≤ 2*i) : f v < 2*i :=
    lt_of_le_of_ne le fun eq ↦ miss ⟨v,eq,hv⟩
  have all : A ⊆ {v | f v < 2*i} := by
    apply tied.closed _ hx (below x hx lo)
    exact fun _ _ low v hv edge ↦ below v hv (step_out graded low edge).1
  exact hi.not_gt (all hy)

theorem prefixHit :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Linkage Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ),
      Graded a b H f → ∀ i T, Tied a b H T →
      ∀ x ∈ T, f x < 2*i → meets (ring f i) T →
      ∃ B ⊆ T, Tied a b (outerEdges a b H f i) B ∧ x ∈ B ∧ meets (ring f i) B := by
  rintro E V a b H f graded i T tied x hx lo ⟨y,hy,mem⟩
  let Z := outerEdges a b H f i
  have seed : Tied a b Z {x} := by
    rintro w _ u (rfl : u = x) v (rfl : v = u)
    rfl
  let B := sector a b Z T {x}
  have comp := makeComponent a b Z T {x} (Set.singleton_subset_iff.mpr hx) seed
  have start : x ∈ B := comp.contains (Set.mem_singleton _)
  refine ⟨B,comp.within,comp.tied,start,?_⟩
  by_contra miss
  have all : T ⊆ {v | v ∈ B ∧ f v < 2*i} := by
    apply tied.closed {v | v ∈ B ∧ f v < 2*i} hx ⟨start,lo⟩
    rintro u _ ⟨hu,lt⟩ v hv edge
    obtain ⟨le,adj⟩ := step_out graded lt edge
    have hit := comp.extend u hu v hv adj
    exact ⟨hit,lt_of_le_of_ne le fun eq ↦ miss ⟨v,eq,hit⟩⟩
  exact miss ⟨y,hy,(all mem).1⟩

end GroupOptimization.DeltaModularIP.Shared.Rings

/-! # Two distant rings with equal disjoint path counts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def bounded (a b : E → V) (H : Set E) (X Y : Set V) (w : ℕ) :=
  ∃ D K, Barrier (sub a H) (sub b H) X Y D K ∧ K.ncard ≤ w+1

def span (w t : ℕ) := (w+2)*(t+1)

end GroupOptimization.DeltaModularIP.Shared.Rings

end

/-! # Finding equally linked rings by sampling at a fixed spacing -/

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Linkage
open Terrace (sub)

theorem repeatValue :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Scenery Strip in
    open Terrace (sub induced) in
    ∀ (g : ℕ → ℕ) (n w t : ℕ), (∀ i, n ≤ i → i ≤ n + span w t → g i ≤ w+1) →
      ∃ i j, n ≤ i ∧ i+t < j ∧ j ≤ n + span w t ∧ g i = g j := by
  intro g n w t bound
  let pos (i : Fin (w+3)) := n + i.val * (t+1)
  have low (i) : n ≤ pos i := Nat.le_add_right _ _
  have high (i) : pos i ≤ n + span w t :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)) n
  have gap (i j) (lt : i < j) : pos i + t < pos j := by
    have le := Nat.mul_le_mul_right (t+1) (show i.val+1 ≤ j.val from lt)
    rw [Nat.add_mul,one_mul] at le
    unfold pos
    omega
  let value (i : Fin (w+3)) : Fin (w+2) :=
    ⟨g (pos i),Nat.lt_succ_of_le (bound _ (low i) (high i))⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt value (by simp)
  have same : g (pos i) = g (pos j) := congrArg Fin.val eq
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨_,_,low i,gap i j lt,high j,same⟩
  exact ⟨_,_,low j,gap j i gt,high i,same.symm⟩

theorem twin :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E)
      (X : Set V) (Y : ℕ → Set V) (n w t : ℕ),
      (∀ i, n ≤ i → i ≤ n + span w t → bounded a b H X (Y i) w) →
      ∃ i j D K P, n ≤ i ∧ i+t < j ∧ j ≤ n + span w t ∧
        Barrier (sub a H) (sub b H) X (Y i) D K ∧
        paths (sub a H) (sub b H) X (Y j) P ∧ K.ncard = P.ncard ∧ K.ncard ≤ w+1 := by
  intro E V _ a b H X Y n w t small
  choose D K P cut routes eq using fun i ↦ exactBarrier (sub a H) (sub b H) X (Y i)
  have bound (i) (lo : n ≤ i) (hi : i ≤ n + span w t) : (K i).ncard ≤ w+1 := by
    obtain ⟨A,B,barrier,size⟩ := small i lo hi
    rw [eq i]
    exact (capacity B (P i) (routes i).1
      (fun S hs ↦ hit _ _ _ _ _ _ barrier S ((routes i).2 S hs))).trans size
  obtain ⟨i,j,lo,gap,hi,same⟩ := repeatValue (fun i ↦ (K i).ncard) n w t bound
  exact ⟨i,j,D i,K i,P j,lo,gap,hi,cut i,routes j,same.trans (eq j),bound i lo (by omega)⟩

end GroupOptimization.DeltaModularIP.Shared.Rings

/-! # Passing the disjoint tails to the inner annulus -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def rest (a b : E → V) (H : Set E) (D : Set V) :=
  induced a b H Dᶜ

def annulus (a b : E → V) (H : Set E) (f : V → ℕ) (D : Set V) (j : ℕ) :=
  rest a b (outerEdges a b H f j) D

def list (f : V → ℕ) (i : ℕ) (k : Fin t) := ring f (i+k.val+1)

end GroupOptimization.DeltaModularIP.Shared.Rings

end

/-! # Restricting tails and intermediate rings to the annulus -/

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open WallGraph Traversal Terrace

theorem tails :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Linkage Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V I : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
      (D K : Set V) (p : I → V) (j : ℕ),
      Graded a b H f → (∀ x ∈ K, f x < 2*j) → Disjoint D K →
      Injective p → Set.range p = K →
      (∃ g, Connects (sub a H) (sub b H) (D ∪ K)ᶜ K (ring f j) g) →
      let L := annulus a b H f D j
      Journey.Paths (sub a L) (sub b L) p (ring f j) := by
  rintro E V I a b H f D K p j graded low apart inj range ⟨g,dis,paths⟩ L
  let root (i : I) : K := ⟨p i,by rw [← range]; exact Set.mem_range_self i⟩
  have piece (i) : ∃ T ⊆ g (root i), whole (sub a L) (sub b L) T ∧
      p i ∈ T ∧ meets (ring f j) T := by
    obtain ⟨connected,start,hit,inside⟩ := paths (root i)
    have tied := (restricted a b H _).mp connected
    obtain ⟨T,part,short,first,last⟩ :=
      prefixHit a b H f graded j _ tied (p i) start (low _ (root i).property) hit
    refine ⟨T,part,(restricted a b L T).mpr ?_,first,last⟩
    refine lift a b (outerEdges a b H f j) Dᶜ T ?_ short
    intro v hv hd
    rcases inside (part hv) with eq | out
    · exact Set.disjoint_left.mp apart hd (eq.symm ▸ (root i).property)
    exact out (.inl hd)
  choose T subT good using piece
  refine ⟨T,fun i k ne ↦ ?_,good⟩
  have diff : root i ≠ root k := fun eq ↦ ne (inj (congrArg Subtype.val eq))
  exact (dis diff).mono (subT i) (subT k)

theorem inner :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Linkage Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
      (D : Set V) (i j k : ℕ), (∀ x ∈ D, f x < 2*i) → i ≤ k → k < j →
      belt a b H f k ⊆ annulus a b H f D j ∧
      (Tied a b H (ring f k) → Tied a b (annulus a b H f D j) (ring f k)) := by
  intro E V a b H f D i j k low ik kj
  have outside {x} (h : x ∈ ring f k) : x ∈ Dᶜ := by
    intro hd
    have := low x hd
    change f x = 2*k at h
    omega
  have subB : belt a b H f k ⊆ annulus a b H f D j := by
    rintro e ⟨he,ha,hb⟩
    refine ⟨⟨he,.inl ?_⟩,outside ha,outside hb⟩
    change f (a e) = 2*k at ha
    omega
  refine ⟨subB,fun tied ↦ ?_⟩
  exact (lift a b H (ring f k) _ Set.Subset.rfl tied).more subB

end GroupOptimization.DeltaModularIP.Shared.Rings

/-! # The annular data beyond a strip -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def seams (a b : E → V) (H : Set E) (f : V → ℕ) (n j : ℕ) :=
  {S | ∃ i, n ≤ i ∧ i < j ∧ S = belt a b H f i}

structure Deep [Fintype E] (a b : E → V) (H : Set E) (f : V → ℕ)
    (u : Fin (d+1) → V) (p : Fin (m+1) → V) (n l : ℕ) : Prop where
  graded : Graded a b H f
  inj : Injective u
  rim : ∀ i, f (u i) = 0
  bottom : ∀ i, 2*l < f (p i)
  annular : Surface.Band a b H u p ∅
  rings : ∀ i, n ≤ i → i ≤ l → Tied a b H (ring f i)
  caps : ∀ j, n ≤ j → j ≤ l →
    ∃ (k : ℕ) (y : Fin (k+1) → V), Set.range y = ring f j ∧
      Surface.Band a b (outerEdges a b H f j) u y (seams a b H f n j)

def pad (w t : ℕ) := (w+3)*(t+2)

def depth (n w t : ℕ) := n + span w (pad w t)

def AtBarrier (a b : E → V) (H : Set E) (f : V → ℕ) (u : Fin (d+1) → V)
    (D K : Set V) (i j : ℕ) :=
  Barrier (sub a H) (sub b H) (Set.range u) (ring f j) D K ∧
    (∀ x ∈ D, f x < 2*i) ∧ (∀ x ∈ K, f x ≤ 2*i) ∧
    (∃ g, Connects (sub a H) (sub b H) D K (Set.range u) g) ∧
    (∃ g, Connects (sub a H) (sub b H) (D ∪ K)ᶜ K (ring f j) g)

end GroupOptimization.DeltaModularIP.Shared.Rings

end

/-! # From a tight separator to the two tests with the same order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def active (G : Scene E V) (S A B P : Set E) := (G.graph \ S) \ discarded A B P

end GroupOptimization.DeltaModularIP.Shared.Rings

end

/-! # Contracting and deleting labels before the protected rings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def slice (f : V → ℕ) (U : Set V) (i : ℕ) := ring f i ∩ U

def row (G : Scene E V) (S : Set E) (f : V → ℕ) (i j : ℕ) :=
  Terrace.touches G S (fun x ↦ f x / 2) i j ∩ Terrace.across G (G.graph \ S) f

def gap (G : Scene E V) (S : Set E) (f : V → ℕ) (i j : ℕ) :=
  Terrace.touches G S (fun x ↦ f x / 2) i j \ Terrace.across G (G.graph \ S) f

def zone (f : V → ℕ) (U : Set V) (i j : ℕ) :=
  {x | x ∈ U ∧ 2*i ≤ f x ∧ f x ≤ 2*j}

structure First (G : Scene E V) (H : Set E) (f : V → ℕ) (n : ℕ)
    (c : V → V) (Z : Set E) : Prop where
  move : Terrace.Move G H f (2*n) c Z
  start : ∀ x, f x = 0 → c x = x
  pin : ∃ P ⊆ H, P ⊆ Z ∧ Collapse G P c

end GroupOptimization.DeltaModularIP.Shared.Rings

end

/-! # Opening a strip below the protected rings -/

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Scenery WallGraph

theorem openStrip :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Traversal Linkage Strip in
    open Terrace (sub induced) in
    ∀ {E V I : Type} (G : Scene E V) (S : Set E) (p : I → V) (f : V → ℕ) (i j n : ℕ),
      (∀ x ∈ G.rim, f x = 0) → (∀ x, 2*n ≤ f (p x)) → 0 < i → j < n →
      let A := row G S f i j
      let B := gap G S f i j
      Window G S p A B ∧ Disjoint A B ∧
      A ∪ B = Terrace.touches G S (fun x ↦ f x / 2) i j ∧
      ∀ (P : Set E) (c : V → V), Collapse G (A ∩ P) c →
        First G (G.graph \ S) f n c (discarded A B P) ∧
        let X := zone f (Set.range c) i j
        let L := induced (c ∘ G.a) (c ∘ G.b) (active G S A B P) X
        Strict (reroute G c) S p A B P (Subtype.val : L → E) X := by
  intro E V I G S p f i j n rim roots pos small A B
  let band := Terrace.active (fun x ↦ f x / 2) i j
  have eq : A ∪ B = Terrace.touches G S (fun x ↦ f x / 2) i j := by
    ext e
    simp only [A,B,row,gap,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
    tauto
  have range (x) (h : x ∈ band) : 0 < f x ∧ f x < 2*n := by
    change i ≤ f x / 2 ∧ f x / 2 ≤ j at h
    omega
  have inside : vertices G.a G.b A ⊆ band := by
    have ends (e) (he : e ∈ A) : G.a e ∈ band ∧ G.b e ∈ band := by
      have same : G.a e ∈ band ↔ G.b e ∈ band := by
        simp only [band,Terrace.active,Set.mem_ofPred_eq,he.2.2]
      exact he.1.2.elim (fun h ↦ ⟨h,same.mp h⟩) (fun h ↦ ⟨same.mpr h,h⟩)
    rintro _ (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact (ends e he).1
    exact (ends e he).2
  refine ⟨⟨?_,?_,?_⟩,Set.disjoint_left.mpr (fun _ ha hb ↦ hb.2 ha.2),eq,?_⟩
  · rw [eq]
    exact fun _ he ↦ he.1
  · exact Set.disjoint_left.mpr fun x hx hr ↦ (range x (inside hx)).1.ne' (rim x hr)
  · exact fun k hk ↦ (range _ (inside hk)).2.not_ge (roots k)
  intro P c collapse
  obtain ⟨preserve,fix,_⟩ := collapseFix collapse
  have level (x) : f (c x) = f x := congrFun (preserve f (fun _ he ↦ he.1.2.2)) x
  have fixed (x) (h : x ∉ band) : c x = x := by
    apply fix
    rintro (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact h (inside (.inl ⟨e,he.1,rfl⟩))
    exact h (inside (.inr ⟨e,he.1,rfl⟩))
  constructor
  · refine ⟨⟨level,fun x hx ↦ fixed x (fun h ↦ (range x h).2.not_ge hx),?_,?_⟩,
      fun x hx ↦ fixed x (fun h ↦ (range x h).1.ne' hx),
      A ∩ P,fun _ he ↦ he.1.2.1,Set.subset_union_left,collapse⟩
    · intro e he
      have touch : e ∈ A ∪ B := he.imp And.left And.left
      rw [eq] at touch
      exact touch.2.imp (fun ha ↦ (range _ ha).2) (fun hb ↦ (range _ hb).2)
    rintro e he same (hit | hit)
    · exact collapse.constant e hit
    exact (hit.1.2 ⟨he,same⟩).elim
  intro X L
  have original (x) (hx : c x ∈ X) : x ∈ band := by
    obtain ⟨lo,hi⟩ := hx.2
    rw [level] at lo hi
    change i ≤ f x / 2 ∧ f x / 2 ≤ j
    omega
  have touched (e : E) (he : e ∈ G.graph \ S)
      (hit : c (G.a e) ∈ X ∨ c (G.b e) ∈ X) : e ∈ A ∪ B := by
    rw [eq]
    exact ⟨he,hit.imp (original _) (original _)⟩
  refine ⟨Subtype.val_injective,?_,fun e ↦ e.property.2,?_,?_,?_⟩
  · rintro _ ⟨⟨e,he⟩,rfl⟩
    rcases touched e he.1.1 (Or.inl he.2.1) with ha | hb
    · exact Or.inl ⟨ha,fun hp ↦ he.1.2 (Or.inl ⟨ha,hp⟩)⟩
    exact Or.inr ⟨hb,by_contra fun hp ↦ he.1.2 (Or.inr ⟨hb,hp⟩)⟩
  · apply Set.disjoint_left.mpr
    intro x hx hr
    have := hx.2.1
    have := rim x hr
    omega
  · intro k hk
    have := hk.2.2
    have := roots k
    omega
  intro e he
  exact ⟨fun ha ↦ he.2 (touched e he.1 (Or.inl ha)),
    fun hb ↦ he.2 (touched e he.1 (Or.inr hb))⟩

end GroupOptimization.DeltaModularIP.Shared.Rings

/-! # Separating a strip of rings in the image of a contraction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

structure Layers [Fintype E] (G : Scene E V) (S : Set E)
    (u : Fin (d+1) → V) (p : Fin (m+1) → V) (f : V → ℕ) (n l : ℕ) : Prop where
  rim : G.rim ⊆ Set.range u
  low : ∀ i, 0 < i → i < n →
    (ring f i).Nonempty ∧ Tied G.a G.b (G.graph \ S) (ring f i)
  deep : Deep G.a G.b (G.graph \ S) f u p n l

end GroupOptimization.DeltaModularIP.Shared.Rings

end

/-! # Crossing the induced strip and extending its separator -/

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open WallGraph

theorem upward :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Traversal Linkage Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
      (U X Y : Set V) (i j w : ℕ), Graded a b H f →
      (∀ e ∈ H, a e ∈ U ∧ b e ∈ U) → i ≤ j →
      (∀ x ∈ X, f x < 2*i) → (∀ y ∈ Y, 2*j < f y) →
      let B := induced a b H (zone f U i j)
      separated (sub a B) (sub b B) (slice f U i) (slice f U j) w →
      bounded a b H X Y w := by
  intro E V a b H f U X Y i j w graded live ij start finish B
  rintro ⟨D,K,cut,size,_⟩
  let L := {x | f x < 2*i} \ K
  let R := D ∩ zone f U i j
  have low {x} (lt : f x < 2*i) : x ∈ (L ∪ R) ∪ K := by
    by_cases hk : x ∈ K
    · exact Or.inr hk
    exact Or.inl (Or.inl ⟨lt,hk⟩)
  have middle {x} (hx : x ∈ zone f U i j) (mem : x ∈ D ∪ K) : x ∈ (L ∪ R) ∪ K := by
    rcases mem with hd | hk
    · exact Or.inl (Or.inr ⟨hd,hx⟩)
    exact Or.inr hk
  refine ⟨L ∪ R,K,⟨fun x hx ↦ low (start x hx),?_,?_,?_⟩,size⟩
  · apply Set.disjoint_left.mpr
    rintro x (hl|hr) hy
    · have lt : f x < 2*i := hl.1
      have gt := finish x hy
      omega
    exact (finish x hy).not_ge hr.2.2.2
  · apply Set.disjoint_left.mpr
    rintro x (hl|hr) hk
    · exact hl.2 hk
    exact Set.disjoint_left.mp cut.apart hr.1 hk
  intro x hx y adj
  obtain ⟨e,he,edge⟩ := (Terrace.adjacent a b H x y).mp adj
  have info : y ∈ U ∧ ∀ k, f x < 2*k → f y ≤ 2*k := by
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(live e he).2,fun k ↦ (graded e he k).1⟩
    exact ⟨(live e he).1,fun k ↦ (graded e he k).2⟩
  by_cases lt : f y < 2*i
  · exact low lt
  have lo := le_of_not_gt lt
  rcases hx with hl | ⟨hd,hx⟩
  · have eq := le_antisymm (info.2 i hl.1) lo
    exact middle ⟨info.1,lo,by omega⟩ (cut.side ⟨eq,info.1⟩)
  have below : f x < 2*j := lt_of_le_of_ne hx.2.2
    (fun eq ↦ Set.disjoint_left.mp cut.far hd ⟨eq,hx.1⟩)
  have hy : y ∈ zone f U i j := ⟨info.1,lo,info.2 j below⟩
  refine middle hy (cut.stop x hd y ((Terrace.adjacent a b B x y).mpr ⟨e,⟨he,?_⟩,edge⟩))
  rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hx,hy⟩
  exact ⟨hy,hx⟩

theorem across :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Traversal Linkage Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
      (U : Set V) (i j : ℕ), Graded a b H f →
      (∀ k, i ≤ k → k ≤ j → (slice f U k).Nonempty ∧ Tied a b H (slice f U k)) →
      let B := induced a b H (zone f U i j)
      ∃ L, layers (sub a B) (sub b B) (slice f U i) (slice f U j) L ∧ L.ncard = j+1-i := by
  intro E V a b H f U i j graded rows B
  have eq {x k l} (hk : x ∈ slice f U k) (hl : x ∈ slice f U l) : k = l := by
    have a : f x = 2*k := hk.1
    have b : f x = 2*l := hl.1
    omega
  refine ⟨slice f U '' Set.Icc i j,⟨?_,?_,?_⟩,?_⟩
  · rintro _ ⟨k,_,rfl⟩ _ ⟨l,_,rfl⟩ ne
    exact Set.disjoint_left.mpr fun _ hk hl ↦ ne (congrArg (slice f U) (eq hk hl))
  · rintro _ ⟨k,⟨lo,hi⟩,rfl⟩
    apply (Terrace.restricted a b B _).mpr
    refine Terrace.lift a b H _ _ ?_ (rows k lo hi).2
    rintro x ⟨(level : f x = 2*k),xu⟩
    exact ⟨xu,by omega,by omega⟩
  · rintro S ⟨whole,⟨x,⟨(hx : f x = 2*i),xu⟩,xs⟩,⟨y,⟨(hy : f y = 2*j),_⟩,ys⟩⟩
      _ ⟨k,⟨lo,hi⟩,rfl⟩
    have tied := (Terrace.restricted a b B S).mp whole
    have full := tied.more (show B ⊆ H from fun _ he ↦ he.1)
    obtain ⟨z,hz,zs⟩ := intermediate a b H f graded S full x xs y ys k (by omega) (by omega)
    refine ⟨z,⟨hz,?_⟩,zs⟩
    rcases Terrace.spread a b B S tied with single | sub
    · exact single xs zs ▸ xu
    rcases sub zs with ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩
    · exact he.2.1.1
    exact he.2.2.1
  have inj : Set.InjOn (slice f U) (Set.Icc i j) := by
    intro k hk l _ same
    obtain ⟨x,hx⟩ := (rows k hk.1 hk.2).1
    exact eq hx (same ▸ hx)
  rw [inj.ncard_image,← Finset.coe_Icc,Set.ncard_coe_finset,Nat.card_Icc]

end GroupOptimization.DeltaModularIP.Shared.Rings

/-! # Uniform disk repair and pair joins -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

open Block PairRepair Exterior ReturnTest GroupOptimization.DeltaModularIP.Shared.Flag

def Placed [Fintype E] (W : Space E) (S : Set E) (N : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (d m n l : ℕ) (G : Scene E V) (p : Fin (m+1) → V)
    (u : Fin (d+1) → V) (D : Set V) (f : V → ℕ),
    W = total G ∧ Divide G S p D ∧ DiskOrder G.a G.b S p ∧
    Layers G S u p f n l ∧ N ≤ n ∧ n + N ≤ l

def scale (s w t : ℕ) := max ((2*s+1)*(2*w+2)+1) (span w (pad w t))

end GroupOptimization.DeltaModularIP.Shared.Rings

end

/-! # Two sufficient configurations in a wall compass -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

open Block Compass Device

/-- The size of both configurations may be prescribed before seeing the display. -/
def Configurations : Prop :=
  ∀ N h : ℕ, 1 ≤ h → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (W : Space E), Displayed (@Spokes) W r →
    ∃ (I : Type) (_ : Fintype I) (Z : Space I) (S : Set I), Compression W Z ∧
      h < branchWidth (project Z S) ∧ h < branchWidth (project Z Sᶜ) ∧
      (Placed Z S N ∨ ∃ n ≥ N, Terrace.Placed Z S n)

end GroupOptimization.DeltaModularIP.Shared.Rings

end

/-! # Truncating a barrier at a ring crossed by every path -/

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Linkage
open Terrace (sub)

theorem lower :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
      (X D K : Set V) (i : ℕ), Graded a b H f → (∀ x ∈ X, f x < 2*i) →
      Barrier (sub a H) (sub b H) X (ring f i) D K →
      let A := D ∩ {x | f x < 2*i}
      let B := K ∩ {x | f x ≤ 2*i}
      ∀ j, i ≤ j → Barrier (sub a H) (sub b H) X (ring f j) A B := by
  intro E V a b H f X D K i grade low cut A B j le
  constructor
  · intro x hx
    rcases cut.side hx with h | h
    · exact Or.inl ⟨h,low x hx⟩
    exact Or.inr ⟨h,(low x hx).le⟩
  · apply Set.disjoint_left.mpr
    rintro x ⟨_,h⟩ eq
    change f x < 2*i at h
    change f x = 2*j at eq
    omega
  · exact cut.apart.mono Set.inter_subset_left Set.inter_subset_left
  intro x hx y adj
  have bound : f y ≤ 2*i := by
    obtain ⟨e,he,ends⟩ := (Terrace.adjacent a b H x y).mp adj
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (grade e he i).1 hx.2
    exact (grade e he i).2 hx.2
  rcases cut.stop x hx.1 y adj with h | h
  · exact Or.inl ⟨h,lt_of_le_of_ne bound (Set.disjoint_left.mp cut.far h)⟩
  exact Or.inr ⟨h,bound⟩

theorem approach :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (f : V → ℕ)
      (X D K : Set V) (P : Set (Set V)) (i j : ℕ), Graded a b H f →
      (∀ x ∈ X, f x < 2*i) → i < j →
      Barrier (sub a H) (sub b H) X (ring f i) D K →
      paths (sub a H) (sub b H) X (ring f j) P → K.ncard = P.ncard →
      ∃ A, Barrier (sub a H) (sub b H) X (ring f j) A K ∧
        (∀ x ∈ A, f x < 2*i) ∧ (∀ x ∈ K, f x ≤ 2*i) ∧
        (∃ g, Connects (sub a H) (sub b H) A K X g) ∧
        (∃ g, Connects (sub a H) (sub b H) (A ∪ K)ᶜ K (ring f j) g) := by
  intro E V _ a b H f X D K P i j grade low lt cut pack size
  let A := D ∩ {x | f x < 2*i}
  let B := K ∩ {x | f x ≤ 2*i}
  have barrier : Barrier (sub a H) (sub b H) X (ring f j) A B :=
    lower a b H f X D K i grade low cut j lt.le
  have count : P.ncard ≤ B.ncard := capacity B P pack.1 fun S hs ↦
    hit _ _ _ _ _ _ barrier S (pack.2 S hs)
  have eq : B = K := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (size.le.trans count)
  rw [eq] at barrier
  obtain ⟨g,h,left,right,_⟩ := halves _ _ _ _ _ _ P barrier pack size
  refine ⟨A,barrier,fun _ hx ↦ hx.2,?_,⟨g,left⟩,⟨h,right⟩⟩
  intro x hx
  exact (show x ∈ B by rwa [eq]).2

end GroupOptimization.DeltaModularIP.Shared.Rings

/-! # Intermediate height rings form a nest -/

namespace GroupOptimization.DeltaModularIP.Shared.Rings

theorem nest :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Linkage Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V I : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
      (p : I → V) (Y : Set V) (i j t : ℕ), Graded a b H f → i+t < j →
      (∀ x, f (p x) ≤ 2*i) → (∀ x ∈ Y, 2*j ≤ f x) →
      (∀ k, i < k → k < j → Tied a b H (ring f k)) →
      Journey.Nest (sub a H) (sub b H) p Y (list (t := t) f i) := by
  intro E V I a b H f p Y i j t graded gap outer inner tied
  have level (k : Fin t) (x) (hx : x ∈ list f i k) : f x = 2*(i+k.val+1) := hx
  constructor
  · intro k l ne
    apply Set.disjoint_left.mpr
    intro x hk hl
    have eq := (level k x hk).symm.trans (level l x hl)
    omega
  · intro k
    exact (Terrace.restricted a b H _).mpr (tied (i+k.val+1) (by omega) (by omega))
  · intro k
    apply Set.disjoint_left.mpr
    rintro _ hk ⟨x,rfl⟩
    have hi := level k _ hk
    have lo := outer x
    omega
  · intro k
    apply Set.disjoint_left.mpr
    intro x hk hy
    have lo := level k _ hk
    have hi := inner x hy
    omega
  intro k A connected left right
  have low : ∃ x ∈ A, f x ≤ 2*(i+k.val+1) := by
    rcases left with ⟨_,⟨x,rfl⟩,hx⟩ | ⟨l,lt,x,hl,hx⟩
    · have bound := outer x
      exact ⟨_,hx,by omega⟩
    exact ⟨x,hx,by rw [level l x hl]; omega⟩
  have high : ∃ y ∈ A, 2*(i+k.val+1) ≤ f y := by
    rcases right with ⟨y,hy,ha⟩ | ⟨l,gt,y,hl,ha⟩
    · have bound := inner y hy
      exact ⟨y,ha,by omega⟩
    exact ⟨y,ha,by rw [level l y hl]; omega⟩
  obtain ⟨x,hx,lo⟩ := low
  obtain ⟨y,hy,hi⟩ := high
  exact intermediate a b H f graded A ((Terrace.restricted a b H A).mp connected)
    x hx y hy (i+k.val+1) lo hi

end GroupOptimization.DeltaModularIP.Shared.Rings

/-! # The disk rooted at the new boundary of the annulus -/

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open WallGraph

theorem rooted :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Traversal Linkage Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l w t : ℕ}
      {a b : E → V} {H : Set E} {f : V → ℕ} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
      Deep a b H f u p n l → ∀ {D K : Set V} {i j h : ℕ} {q : Fin (h+1) → V},
      n ≤ i → i + pad w t < j → j ≤ l → h ≤ w →
      AtBarrier a b H f u D K i j → Surface.Landing a b (outerEdges a b H f j) u D K q →
      let L := annulus a b H f D j
      Cylinder.linkedDisk (sub a L) (sub b L) q t := by
  rintro E V _ _ d m n l w t a b H f u p deep D K i j h q lo gap hi size
    ⟨bar,low,edge,_,connect⟩ landing L
  obtain ⟨k,y,eq,caps⟩ := deep.caps j (by omega) hi
  let X := outerEdges a b H f j
  let C := seams a b H f (i+1) j
  have keep : Surface.Band a b X u y C := by
    obtain ⟨F,inst,c,d,q,r,data,all⟩ := caps
    refine ⟨F,inst,c,d,q,r,data,?_⟩
    rintro S ⟨s,lower,upper,rfl⟩
    exact all _ ⟨s,by omega,upper,rfl⟩
  have away : Disjoint (vertices a b L) D := by
    apply Set.disjoint_left.mpr
    rintro _ (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact he.2.1
    exact he.2.2
  have clear : Disjoint (Set.range y) (D ∪ K) := by
    rw [eq]
    apply Set.disjoint_left.mpr
    rintro x (hit : f x = 2*j) (hd|hk)
    · have := low x hd
      omega
    have := edge x hk
    omega
  have support (S) (hs : S ∈ C) : S ∩ X ⊆ L := by
    obtain ⟨s,lower,upper,rfl⟩ := hs
    exact Set.inter_subset_left.trans (inner a b H f D i j s low (by omega) upper).1
  have band := landing.shift y X L C Set.Subset.rfl (fun _ he ↦ he.1) away clear keep support
  apply Surface.disk band (list (t := pad w t) f i)
  · rw [eq]
    apply nest a b L f q (ring f j) i j (pad w t) _ gap
    · exact fun x ↦ edge _ (landing.exact ▸ Set.mem_range_self x)
    · exact fun _ hx ↦ le_of_eq (Eq.symm hx)
    · intro s is sj
      exact (inner a b H f D i j s low is.le sj).2 (deep.rings s (by omega) (by omega))
    exact fun e he ↦ deep.graded e he.1.1
  · intro z
    refine ⟨belt a b H f (i+z.val+1),⟨_,by omega,by omega,rfl⟩,?_⟩
    rintro _ (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact he.1.2.1
    exact he.1.2.2
  · rw [eq]
    exact tails a b H f D K q j deep.graded (fun x hx ↦ by have := edge x hx; omega)
      bar.apart landing.inj landing.exact connect
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right size 3)

end GroupOptimization.DeltaModularIP.Shared.Rings

/-! # Choosing a well-separated pair of rings and ordering the barrier -/

namespace GroupOptimization.DeltaModularIP.Shared.Rings

theorem select :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Linkage Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l w t : ℕ}
      {a b : E → V} {H : Set E} {f : V → ℕ} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
      Deep a b H f u p n l → 0 < n → depth n w t ≤ l →
      (∀ j, n ≤ j → j ≤ l → bounded a b H (Set.range u) (ring f j) w) →
      ∃ i j D K, n ≤ i ∧ i + pad w t < j ∧ j ≤ l ∧
        K.ncard ≤ w+1 ∧ AtBarrier a b H f u D K i j := by
  intro E V _ _ d m n l w t a b H f u p deep pos high small
  obtain ⟨i,j,D,K,P,lo,gap,hi,cut,pack,eq,size⟩ :=
    twin a b H (Set.range u) (ring f) n w (pad w t)
      (fun r le hr ↦ small r le (hr.trans high))
  have low : ∀ x ∈ Set.range u, f x < 2*i := by
    rintro _ ⟨k,rfl⟩
    rw [deep.rim]
    omega
  obtain ⟨A,barrier⟩ := approach a b H f (Set.range u) D K P i j deep.graded low
    (by omega) cut pack eq
  exact ⟨i,j,A,K,lo,gap,hi.trans high,size,barrier⟩

theorem landing :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallGraph Traversal Linkage Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l : ℕ}
      {a b : E → V} {H : Set E} {f : V → ℕ} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
      Deep a b H f u p n l → ∀ {D K : Set V} {i j h : ℕ},
      AtBarrier a b H f u D K i j → i < j → K.ncard = h+1 →
        ∃ q : Fin (h+1) → V, Surface.Landing a b (outerEdges a b H f j) u D K q := by
  rintro E V _ _ d m n l a b H f u p deep D K i j h
    ⟨cut,low,bound,⟨g,dis,paths⟩,_⟩ lt size
  refine Surface.arrive (L := g) deep.inj cut.side cut.apart size ⟨dis,?_⟩
  intro k
  obtain ⟨tied,start,meet,sub⟩ := paths k
  refine ⟨(Terrace.restricted _ _ _ _).mpr ?_,start,meet,sub⟩
  have below : g k ⊆ {x | f x < 2*j} := by
    intro x hx
    change f x < 2*j
    rcases sub hx with rfl | hd
    · have := bound _ k.property
      omega
    have := low _ hd
    omega
  have inner := Terrace.lift a b H _ _ below ((Terrace.restricted a b H _).mp tied)
  exact inner.more (fun _ he ↦ ⟨he.1,Or.inl he.2.1⟩)

end GroupOptimization.DeltaModularIP.Shared.Rings

/-! # Preservation of the protected rings under a strip move -/

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open WallGraph Scenery

theorem keepRow :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Traversal Linkage Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} {G : Scene E V} {H Z : Set E} {f : V → ℕ} {n : ℕ} {c : V → V},
      First G H f n c Z → ∀ i, Tied G.a G.b H (ring f i) →
      Tied (c ∘ G.a) (c ∘ G.b) (H \ Z) (slice f (Set.range c) i) := by
  intro E V G H Z f n c pre i tied
  have eq : slice f (Set.range c) i = c '' ring f i := by
    ext x
    constructor
    · rintro ⟨hx,y,rfl⟩
      exact ⟨y,(pre.move.level y).symm.trans hx,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨(pre.move.level y).trans hy,Set.mem_range_self _⟩
  rw [eq]
  have row := Terrace.lift G.a G.b H (ring f i) _ Set.Subset.rfl tied
  refine Terrace.push _ _ _ _ _ c row ?_
  intro e he
  by_cases drop : e ∈ Z
  · have a : f (G.a e) = 2*i := he.2.1
    have b : f (G.b e) = 2*i := he.2.2
    exact .inr (pre.move.same e he.1 (a.trans b.symm) drop)
  exact .inl ⟨he.1, drop⟩

private theorem keepBand {E V : Type} [Fintype E] {d m n : ℕ} {G : Scene E V}
    {H Z L : Set E} {f : V → ℕ} {c : V → V} {C : Set (Set E)}
    {u : Fin (d+1) → V} {y : Fin (m+1) → V}
    (pre : First G H f n c Z) (bnd : Surface.Band G.a G.b L u y C)
    (sub : ∀ e ∈ H, e ∈ Z → e ∈ L) (low : ∀ i, f (u i) = 0)
    (high : ∀ i, 2*n ≤ f (y i)) (off : ∀ S ∈ C, ∀ e ∈ S, e ∉ Z) :
    Surface.Band (c ∘ G.a) (c ∘ G.b) (L \ Z) u y C := by
  obtain ⟨P,ph,pz,coll⟩ := pre.pin
  have idn : Surface.Identify G.a G.b P c := ⟨coll.constant,coll.preserve⟩
  have fixed (v) (hv : v ∈ Set.range u ∪ Set.range y) : c v = v := by
    rcases hv with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact pre.start _ (low i)
    exact pre.move.high _ (high i)
  have sep : Surface.separate c u y :=
    fun _ hv _ hw eq ↦ (fixed _ hv).symm.trans (eq.trans (fixed _ hw))
  have pl : P ⊆ L := fun e he ↦ sub e (ph he) (pz he)
  have dis : Disjoint (L \ Z) P := Set.disjoint_left.mpr fun _ h h' ↦ h.2 (pz h')
  have band := Surface.minor bnd (show L \ Z ⊆ L from fun _ h ↦ h.1) pl dis idn sep
    (Set.empty_subset _) (fun _ ↦ ⟨0,fun _ h ↦ h.elim⟩)
    (fun S hs e he ↦ .inl ⟨he.2,off S hs e he.1⟩)
  rw [show c ∘ u = u from funext fun i ↦ pre.start _ (low i),
      show c ∘ y = y from funext fun i ↦ pre.move.high _ (high i)] at band
  exact band

theorem stay :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Traversal Linkage Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} [Fintype E] {d m n l : ℕ} {G : Scene E V} {H Z : Set E}
      {f : V → ℕ} {c : V → V} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
      Deep G.a G.b H f u p n l → n ≤ l → First G H f n c Z →
      Deep (c ∘ G.a) (c ∘ G.b) (H \ Z) f u p n l := by
  intro E V _ d m n l G H Z f c u p deep nl pre
  refine ⟨?_,deep.inj,deep.rim,deep.bottom,?_,?_,?_⟩
  · intro e he
    simpa only [step,Function.comp_apply,pre.move.level] using deep.graded e he.1
  · exact keepBand pre deep.annular (fun _ h _ ↦ h) deep.rim
      (fun i ↦ by have := deep.bottom i; omega) (fun _ h ↦ h.elim)
  · intro i ni il
    have sub : ring f i ⊆ Set.range c := fun v hv ↦
      ⟨v,pre.move.high v (by change f v = 2*i at hv; omega)⟩
    have row := keepRow pre i (deep.rings i ni il)
    rwa [slice,Set.inter_eq_left.mpr sub] at row
  · intro j nj jl
    obtain ⟨k,y,eq,cap⟩ := deep.caps j nj jl
    refine ⟨k,y,eq,?_⟩
    have out : outerEdges (c ∘ G.a) (c ∘ G.b) (H \ Z) f j =
        outerEdges G.a G.b H f j \ Z := by
      ext e
      simp only [outerEdges, Set.mem_sdiff, Set.mem_ofPred_eq,Function.comp_apply,pre.move.level]
      tauto
    have safe (i) (ni : n ≤ i) (e) (he : e ∈ belt G.a G.b H f i) : e ∉ Z := by
      have a : f (G.a e) = 2*i := he.2.1
      have b : f (G.b e) = 2*i := he.2.2
      intro hz
      have := pre.move.dropped e hz
      omega
    have same (i) (ni : n ≤ i) : belt (c ∘ G.a) (c ∘ G.b) (H \ Z) f i =
        belt G.a G.b H f i := by
      ext e
      simp only [belt,Terrace.induced,ring, Set.mem_sdiff,Set.mem_ofPred_eq,
        Function.comp_apply,pre.move.level]
      exact ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun h ↦ ⟨⟨h.1,safe i ni e h⟩,h.2⟩⟩
    have seam : seams (c ∘ G.a) (c ∘ G.b) (H \ Z) f n j =
        seams G.a G.b H f n j := by
      ext S
      constructor <;> rintro ⟨i,ni,ij,rfl⟩
      · exact ⟨i,ni,ij,same i ni⟩
      exact ⟨i,ni,ij,(same i ni).symm⟩
    rw [out,seam]
    refine keepBand pre cap ?_ deep.rim ?_ ?_
    · intro e he hz
      refine ⟨he,?_⟩
      have := pre.move.dropped e hz
      omega
    · intro i
      have hi : f (y i) = 2*j := (show y i ∈ ring f j from eq ▸ Set.mem_range_self i)
      omega
    rintro _ ⟨i,ni,_,rfl⟩
    exact safe i ni

end GroupOptimization.DeltaModularIP.Shared.Rings

/-! # Using one ordered barrier in the frontier and the disk tests -/

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Scenery WallGraph
open scoped Classical

theorem partition :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Traversal Linkage Strip in
    open Terrace (sub induced) in
    ∀ {E V I J : Type} {d i j : ℕ} (G : Scene E V) (S A B P : Set E) (p : I → V)
      (u : Fin (d+1) → V) (f : V → ℕ) (D K : Set V),
      G.rim ⊆ Set.range u → AtBarrier G.a G.b (active G S A B P) f u D K i j →
      (∀ x, p x ∉ D) → ∀ q : J → V, Injective q → Set.range q = K →
      Frontier G S p A B P D q (rest G.a G.b (active G S A B P) D) := by
  intro E V I J d i j G S A B P p u f D K rim atCut miss q inj range
  let H := active G S A B P
  have cut := atCut.1
  refine ⟨⟨inj,?_,?_,?_⟩,?_,?_,miss⟩
  · intro x hx
    exact Set.disjoint_left.mp cut.apart hx (range ▸ Set.mem_range_self x)
  · rw [range]
    exact rim.trans cut.side
  · intro e he
    rw [range]
    have live : e.val ∈ H := ⟨he,fun h ↦ e.property (Or.inl h)⟩
    have edge := (Terrace.adjacent G.a G.b H (G.a e.val) (G.b e.val)).mpr
      ⟨e.val,live,Or.inl ⟨rfl,rfl⟩⟩
    by_cases ha : G.a e.val ∈ D
    · exact ⟨Or.inl ha,cut.stop _ ha _ edge⟩
    have hb : G.b e.val ∈ D := by
      by_contra off
      exact e.property (Or.inr ⟨live,ha,off⟩)
    exact ⟨cut.stop _ hb _ edge.flip,Or.inl hb⟩
  · exact fun e ↦ ⟨e.property.1.1.1,e.property.2⟩
  exact Set.disjoint_left.mpr fun _ he ↦ he.1.1.2

theorem transportBack :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Traversal Linkage Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l : ℕ}
      {a b : E → V} {H : Set E} {f : V → ℕ} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
      Deep a b H f u p n l → ∀ {D K : Set V} {i j h : ℕ} {q : Fin (h+1) → V},
      i < j → j ≤ l → AtBarrier a b H f u D K i j →
      Surface.Landing a b (outerEdges a b H f j) u D K q →
      let R := rest a b H D
      Transport.Annulus (sub a R) (sub b R) (Sum.elim q p) := by
  intro E V _ _ d m n l a b H f u p deep D K i j h q lt hi atCut land R
  have away : Disjoint (vertices a b R) D := by
    apply Set.disjoint_left.mpr
    rintro _ (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact he.2.1
    exact he.2.2
  have clear : Disjoint (Set.range p) (D ∪ K) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ mem
    have high := deep.bottom x
    rcases mem with hd | hk
    · have low := atCut.2.1 _ hd
      omega
    have low := atCut.2.2.1 _ hk
    omega
  exact Surface.transfer (land.shift p H R ∅ (fun _ he ↦ he.1) (fun _ he ↦ he.1)
    away clear deep.annular (fun _ hs ↦ False.elim hs))

theorem tested :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Traversal Linkage Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l w t : ℕ}
      (G : Scene E V) (S A B P : Set E) {f : V → ℕ} {u : Fin (d+1) → V}
      {p : Fin (m+1) → V},
      Deep G.a G.b (active G S A B P) f u p n l → G.rim ⊆ Set.range u →
      0 < n → depth n w t ≤ l →
      (∀ j, n ≤ j → j ≤ l →
        bounded G.a G.b (active G S A B P) (Set.range u) (ring f j) w) →
      Ring G S p A B P t := by
  intro E V _ _ d m n l w t G S A B P f u p deep rim pos high small
  obtain ⟨i,j,D,K,lo,gap,hi,bound,atCut⟩ := select deep pos high small
  have lt : i < j := by omega
  have miss (x) : p x ∉ D := by
    intro mem
    have low := atCut.2.1 _ mem
    have bottom := deep.bottom x
    omega
  let H := active G S A B P
  let R := rest G.a G.b H D
  cases card : K.ncard with
  | zero =>
    refine Or.inl ⟨↥K,inferInstance,D,Subtype.val,R,
      partition G S A B P p u f D K rim atCut miss (Subtype.val : K → V)
        Subtype.val_injective (by ext x; simp),Or.inl ?_⟩
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card]
    exact Nat.zero_le _
  | succ h =>
    obtain ⟨q,land⟩ := landing deep atCut lt card
    let L := annulus G.a G.b H f D j
    refine Or.inr ⟨h,D,q,R,partition G S A B P p u f D K rim atCut miss q land.inj land.exact,
      transportBack deep lt hi atCut land,↥L,inferInstance,Subtype.val,?_,
      rooted deep lo gap hi (by omega) atCut land⟩
    exact fun e ↦ ⟨e.property.1.1.1.1,e.property.2⟩

end GroupOptimization.DeltaModularIP.Shared.Rings

/-! # A strip before all the protected seams -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

theorem ringedOf (window : (
    ∀ {E V I : Type} (G : Scene E V) (S : Set E) (p : I → V) (f : V → ℕ) (i j n : ℕ),
      (∀ x ∈ G.rim, f x = 0) → (∀ x, 2*n ≤ f (p x)) → 0 < i → j < n →
      let A := row G S f i j
      let B := gap G S f i j
      Window G S p A B ∧ Disjoint A B ∧
      A ∪ B = Terrace.touches G S (fun x ↦ f x / 2) i j ∧
      ∀ (P : Set E) (c : V → V), Collapse G (A ∩ P) c →
        First G (G.graph \ S) f n c (discarded A B P) ∧
        let X := zone f (Set.range c) i j
        let L := induced (c ∘ G.a) (c ∘ G.b) (active G S A B P) X
        Strict (reroute G c) S p A B P (Subtype.val : L → E) X)) (stay : (
    ∀ {E V : Type} [Fintype E] {d m n l : ℕ} {G : Scene E V} {H Z : Set E}
      {f : V → ℕ} {c : V → V} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
      Deep G.a G.b H f u p n l → n ≤ l → First G H f n c Z →
      Deep (c ∘ G.a) (c ∘ G.b) (H \ Z) f u p n l)) (rowTied : (
    ∀ {E V : Type} {G : Scene E V} {H Z : Set E} {f : V → ℕ} {n : ℕ} {c : V → V},
      First G H f n c Z → ∀ i, Tied G.a G.b H (ring f i) →
      Tied (c ∘ G.a) (c ∘ G.b) (H \ Z) (slice f (Set.range c) i)))
    (across : (
    ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
      (U : Set V) (i j : ℕ), Graded a b H f →
      (∀ k, i ≤ k → k ≤ j → (slice f U k).Nonempty ∧ Tied a b H (slice f U k)) →
      let B := induced a b H (zone f U i j)
      ∃ L, layers (sub a B) (sub b B) (slice f U i) (slice f U j) L ∧ L.ncard = j+1-i)) (upward : (
    ∀ {E V : Type} (a b : E → V) (H : Set E) (f : V → ℕ)
      (U X Y : Set V) (i j w : ℕ), Graded a b H f →
      (∀ e ∈ H, a e ∈ U ∧ b e ∈ U) → i ≤ j →
      (∀ x ∈ X, f x < 2*i) → (∀ y ∈ Y, 2*j < f y) →
      let B := induced a b H (zone f U i j)
      separated (sub a B) (sub b B) (slice f U i) (slice f U j) w →
      bounded a b H X Y w)) (test : (
    ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l w t : ℕ}
      (G : Scene E V) (S A B P : Set E) {f : V → ℕ} {u : Fin (d+1) → V}
      {p : Fin (m+1) → V},
      Deep G.a G.b (active G S A B P) f u p n l → G.rim ⊆ Set.range u →
      0 < n → depth n w t ≤ l →
      (∀ j, n ≤ j → j ≤ l →
        bounded G.a G.b (active G S A B P) (Set.range u) (ring f j) w) →
      Ring G S p A B P t)) :
    ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l s w t : ℕ}
      {G : Scene E V} {S : Set E} {f : V → ℕ} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
      Layers G S u p f n l → (2*s+1)*(2*w+2) < n → depth n w t ≤ l →
      Scenery.Ringed G S p t s w := by
  intro E V _ _ d m n l s w t G S f u p lv room size Q few
  have height : n ≤ l := le_trans (Nat.le_add_right _ _) size
  have onRim : ∀ x ∈ G.rim, f x = 0 := by
    intro x hx
    obtain ⟨a,rfl⟩ := lv.rim hx
    exact lv.deep.rim a
  obtain ⟨i,j,pos,ij,low,wide,off⟩ :=
    Terrace.clearBand G S (fun x ↦ f x / 2) Q s n w few room
  obtain ⟨win,apart,eq,change⟩ := window G S p f i j n onRim
    (fun x ↦ by have := lv.deep.bottom x; omega) pos low
  let A := row G S f i j
  let B := gap G S f i j
  refine ⟨A,B,win,apart,by rwa [eq],?_⟩
  intro P _ c collapse narrow
  obtain ⟨first,strict⟩ := change P c collapse
  have high := stay lv.deep height first
  let H := active G S A B P
  let U := Set.range c
  have rows : ∀ k, i ≤ k → k ≤ j →
      (slice f U k).Nonempty ∧ Tied (c ∘ G.a) (c ∘ G.b) H (slice f U k) := by
    intro k ik kj
    obtain ⟨⟨x,hx⟩,tied⟩ := lv.low k (pos.trans_le ik) (kj.trans_lt low)
    exact ⟨⟨c x,(first.move.level x).trans hx,Set.mem_range_self x⟩,rowTied first k tied⟩
  obtain ⟨L,layers,count⟩ := across _ _ H f U i j high.graded rows
  have cut := narrow _ _ _ _ L strict layers (wide.trans count.ge)
  apply test (reroute G c) S A B P high lv.rim (by omega) size
  intro k nk _
  refine upward _ _ H f U _ _ i j w high.graded
    (fun e _ ↦ ⟨Set.mem_range_self _,Set.mem_range_self _⟩) ij ?_ ?_ cut
  · rintro _ ⟨x,rfl⟩
    rw [lv.deep.rim x]
    omega
  intro x hx
  change f x = 2*k at hx
  omega

end GroupOptimization.DeltaModularIP.Shared.Rings

end

/-! # Producing both disk tests from nested rings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem ringed :
    open Relations WallGraph Traversal Linkage Scenery Strip in
    open Terrace (sub induced) in
    ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l s w t : ℕ}
      {G : Scene E V} {S : Set E} {f : V → ℕ} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
      Layers G S u p f n l → (2*s+1)*(2*w+2) < n → depth n w t ≤ l →
      Scenery.Ringed G S p t s w := ringedOf openStrip stay keepRow across upward tested

end GroupOptimization.DeltaModularIP.Shared.Rings

end
