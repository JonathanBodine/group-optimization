import GroupOptimization.DeltaModularIP.Shared.Scenery.Divide

/-! # Edges of an induced strip and their vertex cuts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def sub (a : E → V) (H : Set E) := a ∘ (Subtype.val : H → E)

def induced (a b : E → V) (H : Set E) (X : Set V) :=
  {e | e ∈ H ∧ a e ∈ X ∧ b e ∈ X}

end GroupOptimization.DeltaModularIP.Shared.Terrace

end

/-! # Transporting connected sets and graph models on induced strips -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open WallGraph Traversal

theorem adjacent :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Grid Scenery Linkage Strip Cylinder in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (x y : V),
      Adj (sub a H) (sub b H) Set.univ x y ↔ Adj a b H x y := by
  intro E V a b H x y
  constructor
  · rintro ⟨i,_,h⟩
    exact ⟨i.val,i.property,h⟩
  rintro ⟨e,he,h⟩
  exact ⟨⟨e,he⟩,Set.mem_univ _,h⟩

theorem restricted :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Grid Scenery Linkage Strip Cylinder in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A : Set V),
      whole (sub a H) (sub b H) A ↔ Tied a b H A := by
  intro E V a b H A
  simp only [whole,Tied,adjacent a b H]

private theorem induced_adj {E V : Type} {a b : E → V} {H : Set E} {X : Set V}
    {x y : V} (hx : x ∈ X) (hy : y ∈ X) (edge : Adj a b H x y) :
    Adj a b (induced a b H X) x y := by
  obtain ⟨e,he,h⟩ := edge
  refine ⟨e,⟨he,?_⟩,h⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hx,hy⟩
  exact ⟨hy,hx⟩

theorem lift :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Grid Scenery Linkage Strip Cylinder in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (X A : Set V),
      A ⊆ X → Tied a b H A → Tied a b (induced a b H X) A := by
  intro E V a b H X A sub tied w eq
  exact tied w fun x hx y hy h ↦ eq x hx y hy (induced_adj (sub hx) (sub hy) h)

theorem retain :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Grid Scenery Linkage Strip Cylinder in
    ∀ {E V F I : Type} (a b : E → V) (H : Set E) (X : Set V)
      (l r : F → I) (R : I → Set V),
      Model a b H l r R → (∀ j, R j ⊆ X) →
      Model a b (induced a b H X) l r R := by
  intro E V F I a b H X l r R model sub
  refine ⟨model.live,model.apart,fun i ↦ lift a b H X (R i) (sub i) (model.tied i),?_⟩
  intro e
  obtain ⟨x,hx,y,hy,edge⟩ := model.crosses e
  exact ⟨x,hx,y,hy,induced_adj (sub _ hx) (sub _ hy) edge⟩

theorem read :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Grid Scenery Linkage Strip Cylinder in
    ∀ {E V F I : Type} (a b : E → V) (H : Set E) (l r : F → I) (R : I → Set V),
      Model a b H l r R → Model (sub a H) (sub b H) Set.univ l r R := by
  intro E V F I a b H l r R model
  refine ⟨model.live,model.apart,fun i ↦ (restricted a b H (R i)).mpr (model.tied i),?_⟩
  intro e
  obtain ⟨x,hx,y,hy,edge⟩ := model.crosses e
  exact ⟨x,hx,y,hy,(adjacent a b H x y).mpr edge⟩

theorem spread :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Grid Scenery Linkage Strip Cylinder in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A : Set V), Tied a b H A →
      A.Subsingleton ∨ A ⊆ vertices a b H := by
  intro E V a b H A tied
  by_cases sub : A ⊆ vertices a b H
  · exact Or.inr sub
  obtain ⟨v,hv,miss⟩ := Set.not_subset.mp sub
  have single : A ⊆ {v} := by
    apply tied.closed _ hv (Set.mem_singleton v)
    rintro i _ (rfl : i = v) j _ ⟨e,he,h⟩
    rcases h with ⟨ha,_⟩ | ⟨_,hb⟩
    · exact (miss (.inl ⟨e,he,ha⟩)).elim
    exact (miss (.inr ⟨e,he,hb⟩)).elim
  left
  intro x hx y hy
  exact (show x = v from single hx).trans (show y = v from single hy).symm

theorem push :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Grid Scenery Linkage Strip Cylinder in
    ∀ {E V : Type} (a b : E → V) (H L : Set E) (A : Set V) (c : V → V),
      Tied a b H A →
      (∀ e ∈ H, e ∈ L ∨ c (a e) = c (b e)) →
      Tied (c ∘ a) (c ∘ b) L (c '' A) := by
  intro E V a b H L A c tied keep w eq
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  refine tied (w ∘ c) ?_ x hx y hy
  rintro i hi j hj ⟨e,he,h⟩
  rcases keep e he with stay | same
  · apply eq _ (Set.mem_image_of_mem c hi) _ (Set.mem_image_of_mem c hj)
    refine ⟨e,stay,?_⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    exact Or.inr ⟨rfl,rfl⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact congrArg w same
  exact congrArg w same.symm

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # Intermediate levels of an ordinary graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def slice (U : Set V) (f : V → ℕ) (k : ℕ) := {x | x ∈ U ∧ f x = k}

def band (U : Set V) (f : V → ℕ) (i j : ℕ) := {x | x ∈ U ∧ i ≤ f x ∧ f x ≤ j}

def Step (f : V → ℕ) (x y : V) := f x ≤ f y + 1 ∧ f y ≤ f x + 1

structure Route (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ) : Prop where
  live : ∀ e ∈ H, a e ∈ U ∧ b e ∈ U
  step : ∀ e ∈ H, Step f (a e) (b e)

def Rows (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ) (l : ℕ) :=
  ∀ i : ℕ, 0 < i → i < l →
    (slice U f i).Nonempty ∧ Tied a b H (slice U f i)

end GroupOptimization.DeltaModularIP.Shared.Terrace

end

/-! # Crossing an induced band visits every intermediate level -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open WallGraph Traversal Linkage

theorem intermediate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Grid Scenery Strip Cylinder in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ),
      Route a b H U f → ∀ A, Tied a b H A →
      ∀ x ∈ A, x ∈ U → ∀ y ∈ A, ∀ k, f x ≤ k → k ≤ f y → meets (slice U f k) A := by
  intro E V a b H U f route A tied x hx xu y hy k lo hi
  by_contra miss
  have below (v) (hv : v ∈ A) (vu : v ∈ U) (le : f v ≤ k) : f v < k :=
    lt_of_le_of_ne le (fun eq ↦ miss ⟨v,⟨vu,eq⟩,hv⟩)
  have all : A ⊆ {v | f v < k} := by
    apply tied.closed _ hx (below x hx xu lo)
    rintro u _ (lt : f u < k) v hv ⟨e,he,edge⟩
    have ends := route.live e he
    have step := route.step e he
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact below _ hv ends.2 (step.2.trans lt)
    · exact below _ hv ends.1 (step.1.trans lt)
  exact hi.not_gt (all hy)

theorem bands :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Grid Scenery Strip Cylinder in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
      (l i j : ℕ), Route a b H U f → Rows a b H U f l →
      0 < i → i ≤ j → j < l →
      let B := induced a b H (band U f i j)
      ∃ L, layers (sub a B) (sub b B) (slice U f i) (slice U f j) L ∧ L.ncard = j+1-i := by
  intro E V a b H U f l i j route rows pos _ last B
  have good (k) (hk : k ∈ Set.Icc i j) :=
    rows k (pos.trans_le hk.1) (hk.2.trans_lt last)
  refine ⟨slice U f '' Set.Icc i j, ⟨?_,?_,?_⟩,?_⟩
  · rintro _ ⟨k,_,rfl⟩ _ ⟨r,_,rfl⟩ ne
    exact Set.disjoint_left.mpr fun _ h g ↦ ne (congrArg (slice U f) (h.2.symm.trans g.2))
  · rintro _ ⟨k,hk,rfl⟩
    apply (restricted a b B _).mpr
    refine lift a b H _ _ ?_ (good k hk).2
    rintro x ⟨xu,eq⟩
    exact ⟨xu,eq.symm ▸ hk⟩
  · rintro S ⟨whole,⟨x,⟨xu,hx⟩,xs⟩,⟨y,⟨_,hy⟩,ys⟩⟩ _ ⟨k,hk,rfl⟩
    have tied := ((restricted a b B S).mp whole).more (show B ⊆ H from fun _ h ↦ h.1)
    exact intermediate a b H U f route S tied x xs xu y ys k
      (hx.trans_le hk.1) (hk.2.trans_eq hy.symm)
  · have inj : Set.InjOn (slice U f) (Set.Icc i j) := by
      intro k hk r _ eq
      obtain ⟨x,hx⟩ := (good k hk).1
      have hr : x ∈ slice U f r := eq ▸ hx
      exact hx.2.symm.trans hr.2
    rw [inj.ncard_image, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # A tight barrier that misses the deep part of the graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def Traffic (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
    (Y : Set V) (n : ℕ) :=
  ∃ P, paths (sub a H) (sub b H) (slice U f (2*n)) Y P ∧ n ≤ P.ncard

end GroupOptimization.DeltaModularIP.Shared.Terrace

end

/-! # Localizing an optimal barrier before an untouched level -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Linkage

theorem early :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Traversal Grid Scenery Strip Cylinder in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
      (Y D K : Set V) (l : ℕ), Route a b H U f →
      Barrier (sub a H) (sub b H) (slice U f 0) Y D K →
      0 < l → Disjoint (slice U f l) (D ∪ K) →
      let Z := {x | x ∈ U ∧ f x < l}
      Barrier (sub a H) (sub b H) (slice U f 0) Y (D ∩ Z) (K ∩ Z) := by
  intro E V a b H U f Y D K l route cut pos free Z
  have keep {x} (hx : x ∈ D ∪ K) (hz : x ∈ Z) : x ∈ (D ∩ Z) ∪ (K ∩ Z) := by
    rcases hx with h | h
    · exact .inl ⟨h,hz⟩
    exact .inr ⟨h,hz⟩
  refine ⟨?_,cut.far.mono_left Set.inter_subset_left,
    cut.apart.mono Set.inter_subset_left Set.inter_subset_left,?_⟩
  · exact fun x hx ↦ keep (cut.side hx) ⟨hx.1,hx.2.trans_lt pos⟩
  intro x hx y edge
  have hy := cut.stop x hx.1 y edge
  obtain ⟨e,he,h⟩ := (adjacent a b H x y).mp edge
  have info : y ∈ U ∧ f y ≤ f x + 1 := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(route.live e he).2,(route.step e he).2⟩
    exact ⟨(route.live e he).1,(route.step e he).1⟩
  have ne : f y ≠ l := fun eq ↦ Set.disjoint_left.mp free ⟨info.1,eq⟩ hy
  exact keep hy ⟨info.1,lt_of_le_of_ne (info.2.trans hx.2.2) ne⟩

theorem exactOf (wallOff : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Traversal Grid Scenery Strip Cylinder in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
      (Y D K : Set V) (n : ℕ), Route a b H U f → Rows a b H U f (3*n) →
      (∀ y ∈ Y, 3*n ≤ f y) → Traffic a b H U f Y n →
      Barrier (sub a H) (sub b H) (slice U f 0) Y D K → K.ncard + 1 < n →
      ∃ l, 2*n < l ∧ l < 3*n ∧ Disjoint (slice U f l) (D ∪ K))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Traversal Grid Scenery Strip Cylinder in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
      (Y : Set V) (n w : ℕ), Route a b H U f → Rows a b H U f (3*n) →
      (∀ y ∈ Y, 3*n ≤ f y) → Traffic a b H U f Y n → w+2 < n →
      (∃ D K, Barrier (sub a H) (sub b H) (slice U f 0) Y D K ∧ K.ncard ≤ w+1) →
      ∃ D K, Barrier (sub a H) (sub b H) (slice U f 0) Y D K ∧
        D ∪ K ⊆ {x | x ∈ U ∧ f x < 3*n} ∧ K.ncard ≤ w+1 ∧
        ∃ g, Connects (sub a H) (sub b H) (D ∪ K)ᶜ K Y g := by
  rintro E V _ a b H U f Y n w route rows high traffic small ⟨D₀,K₀,cut₀,size⟩
  obtain ⟨D,K,P,cut,paths,eq⟩ := exactBarrier (sub a H) (sub b H) (slice U f 0) Y
  have bound {C R} (h : Barrier (sub a H) (sub b H) (slice U f 0) Y C R) :
      P.ncard ≤ R.ncard :=
    capacity R P paths.1 (fun S hs ↦ hit _ _ _ _ _ _ h S (paths.2 S hs))
  have few := (bound cut₀).trans size
  obtain ⟨l,lo,hi,free⟩ := wallOff a b H U f Y D K n route rows high traffic cut (by omega)
  let Z := {x | x ∈ U ∧ f x < l}
  have trim := early a b H U f Y D K l route cut (by omega) free
  have same : (K ∩ Z).ncard = P.ncard :=
    le_antisymm ((Set.ncard_le_ncard Set.inter_subset_left).trans eq.le) (bound trim)
  obtain ⟨_,g,_,right,_⟩ := halves _ _ _ _ _ _ P trim paths same
  refine ⟨D ∩ Z,K ∩ Z,trim,?_,same.le.trans few,g,right⟩
  intro x hx
  have hz : x ∈ Z := hx.elim And.right And.right
  exact ⟨hz.1,hz.2.trans hi⟩

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # Attaching a barrier to the spoked grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def top (i : Fin (n+1)) : Option (Grid.Vertex n) := some (i,0)

def contacts (o : V) (K : Set V) : Option K → V := fun i ↦ i.elim o Subtype.val

structure Roots (G : Scene E V) (H : Set E) (f : V → ℕ) (o : V) {n : ℕ}
    (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V) : Prop where
  model : Model G.a G.b G.graph src dst R
  apex : o ∈ R none
  tops : ∀ i, t i ∈ R (top i)
  deep : ∀ j, ∀ x ∈ R j, 3*n ≤ f x
  touch : vertices G.a G.b H ∩ (⋃ j, R j) ⊆ Set.range t

structure Network (G : Scene E V) (H : Set E) (U : Set V) (f : V → ℕ) (o : V) {n : ℕ}
    (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V) : Prop where
  edges : H ⊆ G.graph
  ordinary : o ∉ U
  route : Route G.a G.b H U f
  rows : Rows G.a G.b H U f (3*n)
  grid : Roots G H f o t R
  traffic : Traffic G.a G.b H U f (Set.range t) n

end GroupOptimization.DeltaModularIP.Shared.Terrace

end

/-! # A levels separator gives a tested fan frontier -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

structure Margin (G : Scene E V) (S : Set E) (p : M → V) (Z H : Set E)
    (U : Set V) (f : V → ℕ) (o : V) (n : ℕ) : Prop where
  border : G.rim ⊆ insert o (slice U f 0)
  roots : ∀ i, 3*n ≤ f (p i)
  outer : ∀ e ∈ (G.graph \ S) \ Z, e ∈ H ∨ G.a e = o ∨ G.b e = o

end GroupOptimization.DeltaModularIP.Shared.Terrace

end

/-! # Constructing a frontier from a barrier below the deep levels -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open WallGraph Scenery

theorem split :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Traversal Grid Linkage Strip Cylinder in
    ∀ {E V M : Type} {n : ℕ} (G : Scene E V) (S : Set E) (p : M → V)
      (A B P H : Set E) (U : Set V) (f : V → ℕ) (o : V) (D K Y : Set V),
      Margin G S p (discarded A B P) H U f o n → o ∉ U →
      Barrier (sub G.a H) (sub G.b H) (slice U f 0) Y D K →
      D ∪ K ⊆ {x | x ∈ U ∧ f x < 3*n} →
      ∃ R : Set E, Frontier G S p A B P D (contacts o K) R := by
  intro E V M n G S p A B P H U f o D K Y margin apex barrier shallow
  let R := induced G.a G.b ((G.graph \ S) \ discarded A B P) Dᶜ
  have off : o ∉ D ∪ K := fun h ↦ apex (shallow h).1
  have center : o ∈ D ∪ Set.range (contacts o K) := Or.inr ⟨none,rfl⟩
  have cover : D ∪ K ⊆ D ∪ Set.range (contacts o K) := by
    rintro x (hx | hx)
    · exact Or.inl hx
    exact Or.inr ⟨some ⟨x,hx⟩,rfl⟩
  refine ⟨R,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rintro (_|x) (_|y) eq
    · rfl
    · exact (off (Or.inr ((show o = y.val from eq).symm ▸ y.property))).elim
    · exact (off (Or.inr ((show x.val = o from eq) ▸ x.property))).elim
    exact congrArg some (Subtype.ext eq)
  · rintro (_|x)
    · exact fun h ↦ off (Or.inl h)
    exact fun h ↦ Set.disjoint_left.mp barrier.apart h x.property
  · intro x hx
    rcases margin.border hx with rfl | hs
    · exact center
    exact cover (barrier.side hs)
  · intro i hi
    have left : i.val ∈ (G.graph \ S) \ discarded A B P :=
      ⟨hi,fun h ↦ i.property (Or.inl h)⟩
    have hit : G.a i.val ∈ D ∨ G.b i.val ∈ D := by
      by_cases h : G.a i.val ∈ D
      · exact Or.inl h
      right
      by_contra miss
      exact i.property (Or.inr ⟨left,h,miss⟩)
    rcases margin.outer i.val left with ordinary | a | b
    · have edge := (adjacent G.a G.b H (G.a i.val) (G.b i.val)).mpr
        ⟨i.val,ordinary,Or.inl ⟨rfl,rfl⟩⟩
      rcases hit with ha | hb
      · exact ⟨Or.inl ha,cover (barrier.stop _ ha _ edge)⟩
      exact ⟨cover (barrier.stop _ hb _ edge.flip),Or.inl hb⟩
    · have hb := hit.resolve_left (fun ha ↦ off (Or.inl (a ▸ ha)))
      exact ⟨a.symm ▸ center,Or.inl hb⟩
    have ha := hit.resolve_right (fun hb ↦ off (Or.inl (b ▸ hb)))
    exact ⟨Or.inl ha,b.symm ▸ center⟩
  · exact fun i ↦ ⟨i.property.1.1.1,i.property.2⟩
  · exact Set.disjoint_left.mpr fun _ he ↦ he.1.1.2
  exact fun i h ↦ (Nat.not_lt_of_ge (margin.roots i)) (shallow (Or.inl h)).2

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # Choosing a consecutive strip missed by the observations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def active (f : V → ℕ) (i j : ℕ) := {x | i ≤ f x ∧ f x ≤ j}

def touches (G : Scene E V) (S : Set E) (f : V → ℕ) (i j : ℕ) :=
  {e | e ∈ G.graph \ S ∧ (G.a e ∈ active f i j ∨ G.b e ∈ active f i j)}

def across (G : Scene E V) (H : Set E) (f : V → ℕ) :=
  {e | e ∈ H ∧ f (G.a e) = f (G.b e)}

def horizontal (G : Scene E V) (S H : Set E) (f : V → ℕ) (i j : ℕ) :=
  touches G S f i j ∩ across G H f

def vertical (G : Scene E V) (S H : Set E) (f : V → ℕ) (i j : ℕ) :=
  touches G S f i j \ across G H f

end GroupOptimization.DeltaModularIP.Shared.Terrace

end

/-! # A strip avoiding the observed edges and the prescribed contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open WallGraph

theorem clearBand :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Traversal Grid Scenery Linkage Strip Cylinder in
    ∀ {E V : Type} [Fintype E] (G : Scene E V) (S : Set E) (f : V → ℕ)
      (Q : Set E) (s n w : ℕ), Q.ncard ≤ s → (2*s+1)*(2*w+2) < n →
        ∃ i j, 0 < i ∧ i ≤ j ∧ j < n ∧ 2*w+2 ≤ j+1-i ∧
          Disjoint Q (touches G S f i j) := by
  intro E V _ G S f Q s n w size room
  let r := 2*w+2
  let bucket (x : V) := (f x - 1) / r
  let T := (bucket ∘ G.a) '' Q ∪ (bucket ∘ G.b) '' Q
  have few : T.ncard ≤ 2*s := by
    rw [two_mul]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add (le_trans Set.ncard_image_le size) (le_trans Set.ncard_image_le size))
  have missing : ¬ Set.range (Fin.val : Fin (2*s+1) → ℕ) ⊆ T := by
    intro sub
    have fin : T.Finite := Set.Finite.union (Q.toFinite.image _) (Q.toFinite.image _)
    have le := (Set.ncard_le_ncard sub fin).trans few
    rw [Set.ncard_range_of_injective Fin.val_injective,Nat.card_fin] at le
    omega
  obtain ⟨_,⟨k,rfl⟩,miss⟩ := Set.not_subset.mp missing
  have pos : 0 < r := by unfold r; omega
  have bound : (k.val+1)*r < n := (Nat.mul_le_mul_right r k.isLt).trans_lt room
  have hit {x} (hx : x ∈ active f (k.val*r+1) ((k.val+1)*r)) : bucket x = k.val := by
    obtain ⟨lo,hi⟩ := hx
    have top : f x - 1 < (k.val+1)*r := by omega
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr top))
      ((Nat.le_div_iff_mul_le pos).mpr (by omega))
  refine ⟨k.val*r+1,(k.val+1)*r,Nat.succ_pos _,?_,bound,?_,?_⟩
  · rw [Nat.add_mul,one_mul]
    omega
  · rw [Nat.add_mul,one_mul]
    change r ≤ _
    omega
  apply Set.disjoint_left.mpr
  rintro e he ⟨_,ha|hb⟩
  · exact miss (.inl ⟨e,he,hit ha⟩)
  exact miss (.inr ⟨e,he,hit hb⟩)

theorem window :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Traversal Grid Scenery Linkage Strip Cylinder in
    ∀ {E V M : Type} (G : Scene E V) (S H : Set E) (p : M → V) (U : Set V)
      (f : V → ℕ) (o : V) (i j n : ℕ), Margin G S p ∅ H U f o n →
      3*n ≤ f o → 0 < i → j < n →
      let A := horizontal G S H f i j
      let B := vertical G S H f i j
      Scenery.Window G S p A B ∧ Disjoint A B ∧ A ∪ B = touches G S f i j := by
  intro E V M G S H p U f o i j n margin high pos low A B
  have eq : A ∪ B = touches G S f i j := by
    ext e
    simp only [A,B,horizontal,vertical,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
    tauto
  have ends (e) (he : e ∈ A) : G.a e ∈ active f i j ∧ G.b e ∈ active f i j := by
    have same : G.a e ∈ active f i j ↔ G.b e ∈ active f i j := by
      simp only [active,Set.mem_ofPred_eq,he.2.2]
    exact he.1.2.elim (fun h ↦ ⟨h,same.mp h⟩) (fun h ↦ ⟨same.mpr h,h⟩)
  have inside : vertices G.a G.b A ⊆ active f i j := by
    rintro _ (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
    · exact (ends e he).1
    exact (ends e he).2
  refine ⟨⟨?_,?_,?_⟩,Set.disjoint_left.mpr (fun _ ha hb ↦ hb.2 ha.2),eq⟩
  · rw [eq]
    exact fun _ h ↦ h.1
  · apply Set.disjoint_left.mpr
    intro x hx rim
    obtain ⟨l,r⟩ := inside hx
    rcases margin.border rim with rfl | hz
    · omega
    have := hz.2
    omega
  intro a ha
  have := (inside ha).2
  have := margin.roots a
  omega

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # The part of a levels presentation that must survive the strip -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

structure Levels (G : Scene E V) (S : Set E) (p : M → V) (H : Set E) (U : Set V)
    (f : V → ℕ) (o : V) {n : ℕ} (t : Fin (n+1) → V)
    (R : Option (Grid.Vertex n) → Set V) : Prop where
  net : Network G H U f o t R
  margin : Margin G S p ∅ H U f o n
  deep : ∀ e ∈ S, 3*n ≤ f (G.a e) ∧ 3*n ≤ f (G.b e)
  paths : Traffic G.a G.b (induced G.a G.b H {x | 2*n ≤ f x}) U f (Set.range t) n

structure Move (G : Scene E V) (H : Set E) (f : V → ℕ) (n : ℕ) (c : V → V)
    (Z : Set E) : Prop where
  level : ∀ x, f (c x) = f x
  high : ∀ x, n ≤ f x → c x = x
  dropped : ∀ e ∈ Z, f (G.a e) < n ∨ f (G.b e) < n
  same : ∀ e ∈ H, f (G.a e) = f (G.b e) → e ∈ Z → c (G.a e) = c (G.b e)

end GroupOptimization.DeltaModularIP.Shared.Terrace

end

/-! # Preserving levels and connected rows through a strip move -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Scenery

theorem moveStrip :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Traversal Grid Linkage Strip Cylinder in
    ∀ {E V : Type} (G : Scene E V) (S H : Set E) (f : V → ℕ) (n i j : ℕ)
      (c : V → V) (P : Set E),
      let A := horizontal G S H f i j
      let B := vertical G S H f i j
      j < n → Collapse G (A ∩ P) c → Move G H f n c (discarded A B P) := by
  intro E V G S H f n i j c P A B small collapse
  obtain ⟨preserve,fix,_⟩ := collapseFix collapse
  have low (e : E) (he : e ∈ A ∩ P) : f (G.a e) < n ∧ f (G.b e) < n := by
    have same : f (G.a e) = f (G.b e) := he.1.2.2
    rcases he.1.1.2 with left | right
    · rw [← same]
      exact ⟨lt_of_le_of_lt left.2 small,lt_of_le_of_lt left.2 small⟩
    rw [same]
    exact ⟨lt_of_le_of_lt right.2 small,lt_of_le_of_lt right.2 small⟩
  refine ⟨fun x ↦ congrFun (preserve f (fun _ he ↦ he.1.2.2)) x,?_,?_,?_⟩
  · intro x hx
    apply fix
    rintro (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact (Nat.not_lt_of_ge hx) (low e he).1
    exact (Nat.not_lt_of_ge hx) (low e he).2
  · rintro e (he | he)
    · exact Or.inl (low e he).1
    exact he.1.1.2.imp (fun ha ↦ lt_of_le_of_lt ha.2 small)
      (fun hb ↦ lt_of_le_of_lt hb.2 small)
  rintro e he same (hit | hit)
  · exact collapse.constant e hit
  exact (hit.1.2 ⟨he,same⟩).elim

theorem Move.slice_image {E V : Type} {G : Scene E V} {H Z : Set E}
    {f : V → ℕ} {n : ℕ} {c : V → V} (move : Move G H f n c Z)
    (U : Set V) (i : ℕ) : slice (c '' U) f i = c '' slice U f i := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,level⟩
    exact ⟨y,⟨hy,(move.level y).symm.trans level⟩,rfl⟩
  rintro ⟨y,⟨hy,level⟩,rfl⟩
  exact ⟨Set.mem_image_of_mem c hy,(move.level y).trans level⟩

theorem moveRows :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Traversal Grid Linkage Strip Cylinder in
    ∀ {E V : Type} (G : Scene E V) (H : Set E) (U : Set V) (f : V → ℕ) (n : ℕ)
      (c : V → V) (Z : Set E), Move G H f n c Z →
      Route G.a G.b H U f → Rows G.a G.b H U f (3*n) →
      Route (c ∘ G.a) (c ∘ G.b) (H \ Z) (c '' U) f ∧
      Rows (c ∘ G.a) (c ∘ G.b) (H \ Z) (c '' U) f (3*n) := by
  intro E V G H U f n c Z move route rows
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨a,b⟩ := route.live e he.1
    exact ⟨Set.mem_image_of_mem c a,Set.mem_image_of_mem c b⟩
  · intro e he
    simpa only [Step,Function.comp_apply,move.level] using route.step e he.1
  intro i pos bound
  obtain ⟨live,tied⟩ := rows i pos bound
  rw [move.slice_image U i]
  refine ⟨live.image c,?_⟩
  have localRow := lift G.a G.b H (slice U f i) (slice U f i) Set.Subset.rfl tied
  apply push G.a G.b _ (H \ Z) _ c localRow
  intro e he
  by_cases hz : e ∈ Z
  · exact Or.inr (move.same e he.1 (he.2.1.2.trans he.2.2.2.symm) hz)
  exact Or.inl ⟨he.1,hz⟩

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # Matching the height and grid parameters in the levels statement -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

structure Layered (G : Scene E V) (S : Set E) (p : M → V) (H : Set E) (U : Set V)
    (f : V → ℕ) (o : V) {n : ℕ} (t : Fin (n+1) → V)
    (R : Option (Grid.Vertex n) → Set V) : Prop where
  edges : H ⊆ G.graph
  ordinary : o ∉ U
  route : Route G.a G.b H U f
  rows : Rows G.a G.b H U f (3*(n+1))
  margin : Margin G S p ∅ H U f o (n+1)
  deep : ∀ e ∈ S, 3*(n+1) ≤ f (G.a e) ∧ 3*(n+1) ≤ f (G.b e)
  grid : Model G.a G.b G.graph src dst R
  apex : o ∈ R none
  tops : ∀ i, t i ∈ R (top i)
  inside : ∀ j, ∀ x ∈ R j, 3*(n+1) ≤ f x
  touch : vertices G.a G.b H ∩ (⋃ j, R j) ⊆ Set.range t
  paths : Traffic G.a G.b (induced G.a G.b H {x | 2*(n+1) ≤ f x}) U f (Set.range t) (n+1)

def Placed (W : Relations.Space E) (S : Set E) (n : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (d : ℕ) (G : Scene E V) (p : Fin (d+1) → V)
    (D : Set V) (H : Set E) (U : Set V) (f : V → ℕ) (o : V)
    (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V),
    W = total G ∧ Divide G S p D ∧ Layered G S p H U f o t R

end GroupOptimization.DeltaModularIP.Shared.Terrace

end

/-! # A deep row on the far side of a small barrier -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open WallGraph Traversal Linkage

theorem wallOff :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Grid Scenery Strip Cylinder in
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
      (Y D K : Set V) (n : ℕ), Route a b H U f → Rows a b H U f (3*n) →
      (∀ y ∈ Y, 3*n ≤ f y) → Traffic a b H U f Y n →
      Barrier (sub a H) (sub b H) (slice U f 0) Y D K → K.ncard + 1 < n →
      ∃ l, 2*n < l ∧ l < 3*n ∧ Disjoint (slice U f l) (D ∪ K) := by
  rintro E V _ a b H U f Y D K n route rows far ⟨P,⟨dis,cross⟩,many⟩ barrier small
  have free : ∃ S ∈ P, ¬meets K S := by
    by_contra! hit
    have bound := many.trans (capacity K P dis hit)
    omega
  obtain ⟨S,hs,miss⟩ := free
  obtain ⟨whole,⟨x,⟨xu,hx⟩,xs⟩,⟨y,hy,ys⟩⟩ := cross S hs
  have tied := (restricted a b H S).mp whole
  have gap : ¬ Set.Ioo (2*n) (3*n) ⊆ f '' K := by
    intro sub
    have bound := (Set.ncard_le_ncard sub).trans Set.ncard_image_le
    rw [← Finset.coe_Ioo, Set.ncard_coe_finset, Nat.card_Ioo] at bound
    omega
  obtain ⟨l,⟨lo,hi⟩,out⟩ := Set.not_subset.mp gap
  refine ⟨l,lo,hi,Set.disjoint_left.mpr ?_⟩
  have meet := intermediate a b H U f route S tied x xs xu y ys l
    (hx.trans_le lo.le) (hi.le.trans (far y hy))
  have joined := ((rows l (by omega) hi).2).merge tied meet
  have avoid (v) (hv : v ∈ slice U f l ∪ S) : v ∉ K := by
    intro vk
    rcases hv with hl | vs
    · exact out ⟨v,vk,hl.2⟩
    · exact miss ⟨v,vk,vs⟩
  intro z hz bad
  have zd := bad.resolve_right (avoid z (.inl hz))
  have sub : slice U f l ∪ S ⊆ D := by
    apply joined.closed D (.inl hz) zd
    intro u _ ud v hv edge
    exact (barrier.stop u ud v ((adjacent a b H u v).mpr edge)).resolve_right (avoid v hv)
  exact Set.disjoint_left.mp barrier.far (sub (.inr ys)) hy

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # Preserving the deep model and the paths above the moving strip -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open WallGraph Scenery

variable {E V : Type} {a b : E → V} {c : V → V} {H : Set E} {x y : V}

private theorem fixed_adj (hx : c x = x) (hy : c y = y) (adj : Adj a b H x y) :
    Adj (c ∘ a) (c ∘ b) H x y := by
  obtain ⟨e,he,edge⟩ := adj
  refine ⟨e,he,?_⟩
  rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨hx,hy⟩
  · exact .inr ⟨hy,hx⟩

theorem moveRoots :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Traversal Grid Linkage Strip Cylinder in
    ∀ {E V : Type} {n : ℕ} (G : Scene E V) (H : Set E) (f : V → ℕ)
      (o : V) (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V)
      (c : V → V) (Z : Set E), Move G H f n c Z →
      Roots G H f o t R → Roots (reroute G c) (H \ Z) f o t R := by
  intro E V n G H f o t R c Z move roots
  have fixed (j) (x) (hx : x ∈ R j) : c x = x :=
    move.high x ((by omega : n ≤ 3*n).trans (roots.deep j x hx))
  refine ⟨⟨roots.model.live,roots.model.apart,?_,?_⟩,roots.apex,roots.tops,roots.deep,?_⟩
  · intro j w step
    exact roots.model.tied j w fun x hx y hy adj ↦
      step x hx y hy (fixed_adj (fixed j x hx) (fixed j y hy) adj)
  · intro e
    obtain ⟨x,hx,y,hy,adj⟩ := roots.model.crosses e
    exact ⟨x,hx,y,hy,fixed_adj (fixed _ x hx) (fixed _ y hy) adj⟩
  · rintro x ⟨touch,hx⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    have high : n ≤ f x := (by omega : n ≤ 3*n).trans (roots.deep j x hj)
    have same (u : V) (eq : c u = x) : u = x := by
      have hu : n ≤ f u := by rw [← move.level u,eq]; exact high
      exact (move.high u hu).symm.trans eq
    apply roots.touch
    refine ⟨?_,hx⟩
    rcases touch with ⟨e,he,eq⟩ | ⟨e,he,eq⟩
    · exact .inl ⟨e,he.1,same _ eq⟩
    · exact .inr ⟨e,he.1,same _ eq⟩

theorem movePaths :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Traversal Grid Linkage Strip Cylinder in
    ∀ {E V : Type} (G : Scene E V) (H : Set E) (U : Set V) (f : V → ℕ)
      (Y : Set V) (n : ℕ) (c : V → V) (Z : Set E), Move G H f n c Z →
      Traffic G.a G.b (induced G.a G.b H {x | 2*n ≤ f x}) U f Y n →
      Traffic (c ∘ G.a) (c ∘ G.b) (H \ Z) (c '' U) f Y n := by
  rintro E V G H U f Y n c Z move ⟨P,⟨apart,cross⟩,many⟩
  let L := induced G.a G.b H {x | 2*n ≤ f x}
  have fixed (x : V) (hx : 2*n ≤ f x) : c x = x := move.high x (by omega)
  refine ⟨P,⟨apart,?_⟩,many⟩
  intro A hA
  obtain ⟨whole,⟨x,⟨xu,hx⟩,xa⟩,meet⟩ := cross A hA
  refine ⟨?_,⟨x,⟨⟨x,xu,fixed x hx.ge⟩,hx⟩,xa⟩,meet⟩
  apply (restricted _ _ _ _).mpr
  intro w step
  apply (restricted G.a G.b L A).mp whole w
  rintro u hu v hv ⟨e,he,edge⟩
  have ha : 2*n ≤ f (G.a e) := he.2.1
  have hb : 2*n ≤ f (G.b e) := he.2.2
  have keep : e ∈ H \ Z := by
    refine ⟨he.1,fun hz ↦ ?_⟩
    have low := move.dropped e hz
    omega
  apply step u hu v hv
  rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨e,keep,.inl ⟨fixed _ ha,fixed _ hb⟩⟩
  · exact ⟨e,keep,.inr ⟨fixed _ ha,fixed _ hb⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # Combining the preserved rows and the preserved inside model -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

theorem moveAllOf (moveRows : (
    ∀ {E V : Type} (G : Scene E V) (H : Set E) (U : Set V) (f : V → ℕ) (n : ℕ)
      (c : V → V) (Z : Set E), Move G H f n c Z →
      Route G.a G.b H U f → Rows G.a G.b H U f (3*n) →
      Route (c ∘ G.a) (c ∘ G.b) (H \ Z) (c '' U) f ∧
      Rows (c ∘ G.a) (c ∘ G.b) (H \ Z) (c '' U) f (3*n))) (moveRoots : (
    ∀ {E V : Type} {n : ℕ} (G : Scene E V) (H : Set E) (f : V → ℕ)
      (o : V) (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V)
      (c : V → V) (Z : Set E), Move G H f n c Z →
      Roots G H f o t R → Roots (reroute G c) (H \ Z) f o t R))
    (movePaths : (
    ∀ {E V : Type} (G : Scene E V) (H : Set E) (U : Set V) (f : V → ℕ)
      (Y : Set V) (n : ℕ) (c : V → V) (Z : Set E), Move G H f n c Z →
      Traffic G.a G.b (induced G.a G.b H {x | 2*n ≤ f x}) U f Y n →
      Traffic (c ∘ G.a) (c ∘ G.b) (H \ Z) (c '' U) f Y n)) :
    ∀ {E V M : Type} {n : ℕ} (G : Scene E V) (S : Set E) (p : M → V)
      (H : Set E) (U : Set V) (f : V → ℕ) (o : V) (t : Fin (n+1) → V)
      (R : Option (Grid.Vertex n) → Set V) (c : V → V) (Z : Set E),
      Levels G S p H U f o t R → Move G H f n c Z → (∀ v ∈ G.rim, c v = v) →
      Network (reroute G c) (H \ Z) (c '' U) f o t R ∧
      Margin (reroute G c) S p Z (H \ Z) (c '' U) f o n := by
  intro E V M n G S p H U f o t R c Z lv m rim
  obtain ⟨route,rows⟩ := moveRows G H U f n c Z m lv.net.route lv.net.rows
  have deep : 3*n ≤ f o := lv.net.grid.deep _ _ lv.net.grid.apex
  have fix := m.high o (by omega)
  refine ⟨⟨fun _ he ↦ lv.net.edges he.1,?_,route,rows,
    moveRoots G H f o t R c Z m lv.net.grid,
    movePaths G H U f _ n c Z m lv.paths⟩,?_,lv.margin.roots,?_⟩
  · rintro ⟨x,hx,eq⟩
    have he := m.level x
    rw [eq] at he
    have ho := (m.high x (by omega)).symm.trans eq
    exact lv.net.ordinary (ho ▸ hx)
  · intro v hv
    rcases lv.margin.border hv with rfl | ⟨hu,zero⟩
    · exact .inl rfl
    · exact .inr ⟨⟨v,hu,rim v hv⟩,zero⟩
  · rintro e ⟨he,off⟩
    rcases lv.margin.outer e ⟨he,by simp⟩ with edge | ha | hb
    · exact .inl ⟨edge,off⟩
    · exact .inr (.inl ((congrArg c ha).trans fix))
    · exact .inr (.inr ((congrArg c hb).trans fix))

end GroupOptimization.DeltaModularIP.Shared.Terrace

end

/-! # Extending a separator of the middle band to the entire graph -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open WallGraph

theorem liftCut :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Traversal Grid Scenery Linkage Strip Cylinder in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
      (Y : Set V) (i j w : ℕ), Route a b H U f → 0 < i → i ≤ j →
      (∀ y ∈ Y, j < f y) →
      let B := induced a b H (band U f i j)
      separated (sub a B) (sub b B) (slice U f i) (slice U f j) w →
      ∃ D K, Barrier (sub a H) (sub b H) (slice U f 0) Y D K ∧ K.ncard ≤ w + 1 := by
  intro E V a b H U f Y i j w route pos ij high B
  rintro ⟨D,K,cut,size,_⟩
  -- Keep the separator unchanged, even if the ambient vertex set is infinite.
  let L := {x ∈ U | f x < i} \ K
  let R := D ∩ band U f i j
  have low {x} (hx : x ∈ U) (lt : f x < i) : x ∈ (L ∪ R) ∪ K := by
    by_cases h : x ∈ K
    · exact .inr h
    exact .inl (.inl ⟨⟨hx,lt⟩,h⟩)
  have middle {x} (hx : x ∈ band U f i j) (h : x ∈ D ∪ K) : x ∈ (L ∪ R) ∪ K := by
    rcases h with h | h
    · exact .inl (.inr ⟨h,hx⟩)
    exact .inr h
  refine ⟨L ∪ R,K,⟨?_,?_,?_,?_⟩,size⟩
  · exact fun x hx ↦ low hx.1 (hx.2.trans_lt pos)
  · apply Set.disjoint_left.mpr
    rintro x (hl | hr) y
    · exact (high x y).not_ge (hl.1.2.le.trans ij)
    exact (high x y).not_ge hr.2.2.2
  · apply Set.disjoint_left.mpr
    rintro x (hl | hr) hk
    · exact hl.2 hk
    exact Set.disjoint_left.mp cut.apart hr.1 hk
  intro x hx y adj
  obtain ⟨e,he,edge⟩ := (adjacent a b H x y).mp adj
  have info : y ∈ U ∧ f y ≤ f x + 1 := by
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(route.live e he).2,(route.step e he).2⟩
    exact ⟨(route.live e he).1,(route.step e he).1⟩
  by_cases lt : f y < i
  · exact low info.1 lt
  rcases hx with hl | ⟨hd,hx⟩
  · have eq : f y = i := by have := hl.1.2; omega
    exact middle ⟨info.1,eq.ge,eq.le.trans ij⟩ (cut.side ⟨info.1,eq⟩)
  have ne : f x ≠ j := fun eq ↦ Set.disjoint_left.mp cut.far hd ⟨hx.1,eq⟩
  have hy : y ∈ band U f i j := ⟨info.1,le_of_not_gt lt,by have := hx.2.2; omega⟩
  refine middle hy (cut.stop x hd y ((adjacent a b B x y).mpr ⟨e,⟨he,?_⟩,edge⟩))
  rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hx,hy⟩
  exact ⟨hy,hx⟩

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # Reading the surviving edges between the chosen levels -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Scenery

theorem clear :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Traversal Grid Linkage Strip Cylinder in
    ∀ {E V M : Type} {n : ℕ} (G : Scene E V) (S : Set E) (p : M → V)
      (H : Set E) (U : Set V) (f : V → ℕ) (o : V) (t : Fin (n+1) → V)
      (R : Option (Grid.Vertex n) → Set V) (i j : ℕ) (P : Set E) (c : V → V),
      let A := horizontal G S H f i j
      let B := vertical G S H f i j
      let X := band (c '' U) f i j
      let L := induced (c ∘ G.a) (c ∘ G.b) (H \ discarded A B P) X
      Levels G S p H U f o t R → 0 < i → j < n → Move G H f n c (discarded A B P) →
      Strict (reroute G c) S p A B P (Subtype.val : L → E) X := by
  intro E V M n G S p H U f o t R i j P c A B X L levels pos bound move
  have original (x : V) (hx : c x ∈ X) : x ∈ active f i j := by
    change i ≤ f x ∧ f x ≤ j
    rw [← move.level x]
    exact hx.2
  have touched (e : E) (he : e ∈ G.graph \ S)
      (hit : c (G.a e) ∈ X ∨ c (G.b e) ∈ X) : e ∈ A ∪ B := by
    have mem : e ∈ touches G S f i j := ⟨he,hit.imp (original _) (original _)⟩
    by_cases h : e ∈ across G H f
    · exact Or.inl ⟨mem,h⟩
    exact Or.inr ⟨mem,h⟩
  refine ⟨Subtype.val_injective,?_,fun e ↦ e.property.2,?_,?_,?_⟩
  · rintro _ ⟨⟨e,he⟩,rfl⟩
    have small := (original (G.a e) he.2.1).2
    have miss : e ∉ S := by
      intro hs
      have large := (levels.deep e hs).1
      omega
    have hg := levels.net.edges he.1.1
    rcases touched e ⟨hg,miss⟩ (Or.inl he.2.1) with ha | hb
    · exact Or.inl ⟨ha,fun hp ↦ he.1.2 (Or.inl ⟨ha,hp⟩)⟩
    exact Or.inr ⟨hb,by_contra fun hp ↦ he.1.2 (Or.inr ⟨hb,hp⟩)⟩
  · apply Set.disjoint_left.mpr
    intro x hx rim
    obtain ⟨low,high⟩ := hx.2
    rcases levels.margin.border rim with rfl | zero
    · have deep := levels.net.grid.deep none _ levels.net.grid.apex
      omega
    have eq := zero.2
    omega
  · intro k hk
    have high := hk.2.2
    have deep := levels.margin.roots k
    omega
  intro e he
  exact ⟨fun ha ↦ he.2 (touched e he.1 (Or.inl ha)),
    fun hb ↦ he.2 (touched e he.1 (Or.inr hb))⟩

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # Lowering the levels to match the grid parameter -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

private theorem lowerTraffic {E V : Type} {a b : E → V} {H L : Set E}
    {U Y : Set V} {f : V → ℕ} {n : ℕ} (traffic : Traffic a b H U f Y (n+1))
    (sub : H ⊆ L) : Traffic a b L U (fun x ↦ f x - 2) Y n := by
  obtain ⟨P,⟨apart,cross⟩,size⟩ := traffic
  refine ⟨P,⟨apart,?_⟩,Nat.le_of_succ_le size⟩
  intro A hA
  obtain ⟨connected,⟨x,⟨hx,level⟩,ha⟩,last⟩ := cross A hA
  have tied := (restricted a b H A).mp connected
  have shifted : f x - 2 = 2*n := by omega
  exact ⟨(restricted a b L A).mpr (tied.more sub),⟨x,⟨hx,shifted⟩,ha⟩,last⟩

theorem adjust :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open WallGraph Traversal Grid Scenery Linkage Strip Cylinder in
    ∀ {E V M : Type} {n : ℕ} (G : Scene E V) (S : Set E) (p : M → V)
      (H : Set E) (U : Set V) (f : V → ℕ) (o : V) (t : Fin (n+1) → V)
      (R : Option (Grid.Vertex n) → Set V), Layered G S p H U f o t R →
      Levels G S p H U (fun x ↦ f x - 2) o t R := by
  intro E V M n G S p H U f o t R layer
  have rows : Rows G.a G.b H U (fun x ↦ f x - 2) (3*n) := by
    intro i hi lt
    have eq : slice U (fun x ↦ f x - 2) i = slice U f (i+2) := by
      ext x
      change (x ∈ U ∧ f x - 2 = i) ↔ x ∈ U ∧ f x = i+2
      exact and_congr_right fun _ ↦ by omega
    rw [eq]
    exact layer.rows (i+2) (by omega) (by omega)
  have deep (x : V) (hx : 3*(n+1) ≤ f x) : 3*n ≤ f x - 2 := by omega
  refine ⟨⟨layer.edges,layer.ordinary,⟨layer.route.live,?_⟩,rows,
    ⟨layer.grid,layer.apex,layer.tops,fun j x hx ↦ deep x (layer.inside j x hx),layer.touch⟩,
    lowerTraffic layer.paths (fun _ he ↦ he.1)⟩,
    ⟨?_,fun i ↦ deep _ (layer.margin.roots i),layer.margin.outer⟩,?_,lowerTraffic layer.paths ?_⟩
  · intro e he
    obtain ⟨l,r⟩ := layer.route.step e he
    dsimp only [Step]
    omega
  · intro x hx
    rcases layer.margin.border hx with rfl | ⟨hu,hf⟩
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨hu,show f x - 2 = 0 by omega⟩
  · intro e he
    obtain ⟨a,b⟩ := layer.deep e he
    exact ⟨deep _ a,deep _ b⟩
  rintro e ⟨he,ha,hb⟩
  change 2*(n+1) ≤ f (G.a e) at ha
  change 2*(n+1) ≤ f (G.b e) at hb
  exact ⟨he,by change 2*n ≤ f (G.a e) - 2; omega,by change 2*n ≤ f (G.b e) - 2; omega⟩

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # Stopping disjoint paths at their first model contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open WallGraph Traversal Function

theorem first :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Grid Scenery Linkage Strip Cylinder in
    ∀ {E V : Type} (a b : E → V) (H : Set E) (A B : Set V) (i : V),
      Tied a b H A → i ∈ A → meets B A →
        ∃ S ⊆ A, Tied a b H S ∧ i ∈ S ∧ ∃ x, S ∩ B = {x} := by
  rintro E V a b H A B i tied hi ⟨v,hb,ha⟩
  obtain ⟨n,f,walk,start,finish,sub⟩ := travel a b H A tied i hi v ha
  let hits := f ⁻¹' B
  have live : hits.Nonempty := ⟨Fin.last n,show f (Fin.last n) ∈ B by rwa [finish]⟩
  obtain ⟨j,hit,least⟩ := Set.exists_min_image hits id hits.toFinite live
  refine ⟨f '' Set.Icc 0 j,(Set.image_subset_range _ _).trans sub,
    traceWalk a b H n f walk 0 j (Fin.zero_le _),
    ⟨0,⟨le_rfl,Fin.zero_le _⟩,start⟩,f j,?_⟩
  ext x
  constructor
  · rintro ⟨⟨k,hk,rfl⟩,mem⟩
    exact congrArg f (le_antisymm hk.2 (least k mem))
  · rintro rfl
    exact ⟨⟨j,⟨Fin.zero_le _,le_rfl⟩,rfl⟩,hit⟩

theorem extend :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Grid Scenery Linkage Strip Cylinder in
    ∀ {E V F X J : Type} (a b : E → V) (H : Set E)
      (l r : F → X) (R : X → Set V) (s : J → X) (T : J → Set V),
      Model a b H l r R → Pairwise (fun i j ↦ Disjoint (T i) (T j)) →
      (∀ i, Tied a b H (T i) ∧ meets (R (s i)) (T i)) →
      (∀ i j, meets (R j) (T i) → s i = j) →
        ∃ R', Model a b H l r R' ∧ (∀ j, R j ⊆ R' j) ∧ (∀ i, T i ⊆ R' (s i)) := by
  intro E V F X J a b H l r R s T model dis hits only
  let R' (j : X) := R j ∪ {v | ∃ i, s i = j ∧ v ∈ T i}
  have old (j) : R j ⊆ R' j := Set.subset_union_left
  have added (i) : T i ⊆ R' (s i) := fun v hv ↦ .inr ⟨i,rfl,hv⟩
  refine ⟨R',⟨fun j ↦ (model.live j).mono (old j),?_,?_,?_⟩,old,added⟩
  · rintro i j v (hi | ⟨k,rfl,hk⟩) (hj | ⟨m,rfl,hm⟩)
    · exact model.apart i j v hi hj
    · exact (only m i ⟨v,hi,hm⟩).symm
    · exact only k j ⟨v,hj,hk⟩
    · exact congrArg s (by_contra fun ne ↦ Set.disjoint_left.mp (dis ne) hk hm)
  · intro j w step
    obtain ⟨x,hx⟩ := model.live j
    have base : ∀ y ∈ R j, w x = w y :=
      model.tied j w (fun u hu v hv ↦ step u (old j hu) v (old j hv)) x hx
    have same : ∀ y ∈ R' j, w x = w y := by
      rintro y (hy | ⟨i,rfl,hy⟩)
      · exact base y hy
      obtain ⟨path,z,hz,inside⟩ := hits i
      exact (base z hz).trans (path w
        (fun u hu v hv ↦ step u (added i hu) v (added i hv)) z inside y hy)
    exact fun u hu v hv ↦ (same u hu).symm.trans (same v hv)
  · intro e
    obtain ⟨u,hu,v,hv,adj⟩ := model.crosses e
    exact ⟨u,old _ hu,v,old _ hv,adj⟩

theorem dock :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Grid Scenery Linkage Strip Cylinder in
    ∀ {E V F X J I : Type} (a b : E → V) (H : Set E)
      (l r : F → X) (R : X → Set V) (g : I → X) (t : I → V)
      (p : J → V) (T : J → Set V),
      Model a b H l r R → (∀ i, t i ∈ R (g i)) →
      Pairwise (fun i j ↦ Disjoint (T i) (T j)) →
      (∀ i, Tied a b H (T i) ∧ p i ∈ T i ∧ meets (Set.range t) (T i)) →
      (∀ i, T i ∩ (⋃ j, R j) ⊆ Set.range t) →
        ∃ (s : J → I) (R' : X → Set V), Injective s ∧ Model a b H l r R' ∧
          (∀ j, R j ⊆ R' j) ∧ ∀ i, p i ∈ R' (g (s i)) := by
  intro E V F X J I a b H l r R g t p T model roots dis paths touch
  have piece (j : J) : ∃ S ⊆ T j, Tied a b H S ∧ p j ∈ S ∧
      ∃ i, S ∩ Set.range t = {t i} := by
    obtain ⟨path,hp,meet⟩ := paths j
    obtain ⟨S,sub,tied,mem,x,eq⟩ := first a b H _ _ _ path hp meet
    have hx : x ∈ S ∩ Set.range t := eq.symm ▸ Set.mem_singleton _
    obtain ⟨i,rfl⟩ := hx.2
    exact ⟨S,sub,tied,mem,i,eq⟩
  choose S sub tied mem s eq using piece
  have endpt (j) : t (s j) ∈ S j :=
    (show t (s j) ∈ S j ∩ Set.range t by rw [eq]; exact Set.mem_singleton _).1
  have apart : Pairwise (fun i j ↦ Disjoint (S i) (S j)) :=
    fun i j ne ↦ (dis ne).mono (sub i) (sub j)
  have inj : Injective s := by
    intro i j same
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) (endpt i) (same.symm ▸ endpt j)
  have only (i j) (meet : meets (R j) (S i)) : (g ∘ s) i = j := by
    obtain ⟨x,hx,hi⟩ := meet
    have ht := touch i ⟨sub i hi,Set.mem_iUnion.mpr ⟨j,hx⟩⟩
    have hx' : x ∈ S i ∩ Set.range t := ⟨hi,ht⟩
    rw [eq,Set.mem_singleton_iff] at hx'
    exact model.apart _ _ x (hx'.symm ▸ roots (s i)) hx
  obtain ⟨R',new,old,added⟩ := extend a b H l r R (g ∘ s) S model apart
    (fun i ↦ ⟨tied i,t (s i),roots _,endpt i⟩) only
  exact ⟨s,R',inj,new,old,fun j ↦ added j (mem j)⟩

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # Linking a separator to the surviving fan model -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open WallGraph Traversal Scenery Linkage Cylinder
open scoped Classical

theorem link :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Grid Strip in
    ∀ {E V : Type} [Fintype E] {n : ℕ} (G : Scene E V) (H : Set E)
      (U : Set V) (f : V → ℕ) (o : V) (t : Fin (n+1) → V)
      (R : Option (Grid.Vertex n) → Set V) (D K : Set V),
      Network G H U f o t R → Disjoint D K → D ∪ K ⊆ {x | x ∈ U ∧ f x < 3*n} →
      (∃ g, Connects (sub G.a H) (sub G.b H) (D ∪ K)ᶜ K (Set.range t) g) →
      ∃ (I : Type) (_ : Fintype I) (i : I → E),
        Near G D i ∧ linkedFan (G.a ∘ i) (G.b ∘ i) (contacts o K) := by
  rintro E V _ n G H U f o t R D K net dis low ⟨g,apart,paths⟩
  let L := induced G.a G.b G.graph Dᶜ
  have model : Model G.a G.b L src dst R := by
    refine retain G.a G.b G.graph Dᶜ src dst R net.grid.model ?_
    intro j x hx dx
    exact (net.grid.deep j x hx).not_gt (low (.inl dx)).2
  have tied (i : K) : Tied G.a G.b H (g i) :=
    (restricted G.a G.b H _).mp (paths i).1
  have stays (i : K) : g i ⊆ Dᶜ := by
    intro x hx
    rcases (paths i).2.2.2 hx with eq | out
    · exact (show x = i.val from eq).symm ▸ Set.disjoint_right.mp dis i.property
    · exact fun dx ↦ out (.inl dx)
  have touch (i : K) : g i ∩ (⋃ j, R j) ⊆ Set.range t := by
    rintro x ⟨hx,modelx⟩
    rcases spread G.a G.b H _ (tied i) with single | incident
    · obtain ⟨z,hz,zi⟩ := (paths i).2.2.1
      exact single zi hx ▸ hz
    · exact net.grid.touch ⟨incident hx,modelx⟩
  have ready (i : K) : Tied G.a G.b L (g i) ∧ i.val ∈ g i ∧ meets (Set.range t) (g i) :=
    ⟨lift G.a G.b G.graph Dᶜ _ (stays i) ((tied i).more net.edges),
      (paths i).2.1,(paths i).2.2.1⟩
  obtain ⟨s,R',inj,larger,old,joined⟩ := dock G.a G.b L src dst R top t
    (Subtype.val : K → V) g model net.grid.tops apart ready touch
  refine ⟨L,inferInstance,Subtype.val,fun e ↦ e.property,n,R',Option.map s,?_,
    read G.a G.b L src dst R' larger,?_⟩
  · rintro (_|x) (_|y) eq
    · rfl
    · cases eq
    · cases eq
    · exact congrArg some (inj (Option.some.inj eq))
  · rintro (_|i)
    · exact old none net.grid.apex
    · exact joined i

end GroupOptimization.DeltaModularIP.Shared.Terrace

/-! # A linked separator supplies a fan frontier -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

theorem earlyBarrier :
    ∀ {E V : Type} [Fintype V] (a b : E → V) (H : Set E) (U : Set V) (f : V → ℕ)
      (Y : Set V) (n w : ℕ), Route a b H U f → Rows a b H U f (3*n) →
      (∀ y ∈ Y, 3*n ≤ f y) → Traffic a b H U f Y n → w+2 < n →
      (∃ D K, Barrier (sub a H) (sub b H) (slice U f 0) Y D K ∧ K.ncard ≤ w+1) →
      ∃ D K, Barrier (sub a H) (sub b H) (slice U f 0) Y D K ∧
        D ∪ K ⊆ {x | x ∈ U ∧ f x < 3*n} ∧ K.ncard ≤ w+1 ∧
        ∃ g, Connects (sub a H) (sub b H) (D ∪ K)ᶜ K Y g := exactOf wallOff

theorem atCut :
    ∀ {E V M : Type} [Fintype E] [Fintype V] {n : ℕ} (G : Scene E V) (S : Set E)
      (p : M → V) (A B P H : Set E) (U : Set V) (f : V → ℕ) (o : V)
      (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V) (w : ℕ),
      Network G H U f o t R → Margin G S p (discarded A B P) H U f o n → w+2 < n →
      (∃ D K, Barrier (sub G.a H) (sub G.b H) (slice U f 0) (Set.range t) D K ∧
        K.ncard ≤ w+1) → Scenery.Fan G S p A B P := by
  intro E V M _ _ n G S p A B P H U f o t R w net margin size bound
  have high : ∀ y ∈ Set.range t, 3*n ≤ f y := by
    rintro _ ⟨i,rfl⟩
    exact net.grid.deep _ _ (net.grid.tops i)
  obtain ⟨D,K,bar,low,_,tails⟩ :=
    earlyBarrier G.a G.b H U f _ n w net.route net.rows high net.traffic size bound
  obtain ⟨Z,front⟩ := split G S p A B P H U f o D K _ margin net.ordinary bar low
  exact ⟨Option K,inferInstance,D,contacts o K,Z,front,
    .inr (link G H U f o t R D K net bar.apart low tails)⟩

end GroupOptimization.DeltaModularIP.Shared.Terrace

end

/-! # From a thin strip of levels to a fan frontier -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrace

open Scenery
open scoped Classical

theorem moveAll :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Traversal Grid Linkage Strip Cylinder in
    ∀ {E V M : Type} {n : ℕ} (G : Scene E V) (S : Set E) (p : M → V)
      (H : Set E) (U : Set V) (f : V → ℕ) (o : V) (t : Fin (n+1) → V)
      (R : Option (Grid.Vertex n) → Set V) (c : V → V) (Z : Set E),
      Levels G S p H U f o t R → Move G H f n c Z → (∀ v ∈ G.rim, c v = v) →
      Network (reroute G c) (H \ Z) (c '' U) f o t R ∧
      Margin (reroute G c) S p Z (H \ Z) (c '' U) f o n := moveAllOf moveRows moveRoots movePaths

theorem traverseOf (clear : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Traversal Grid Linkage Strip Cylinder in
    ∀ {E V M : Type} {n : ℕ} (G : Scene E V) (S : Set E) (p : M → V)
      (H : Set E) (U : Set V) (f : V → ℕ) (o : V) (t : Fin (n+1) → V)
      (R : Option (Grid.Vertex n) → Set V) (i j : ℕ) (P : Set E) (c : V → V),
      let A := horizontal G S H f i j
      let B := vertical G S H f i j
      let X := band (c '' U) f i j
      let L := induced (c ∘ G.a) (c ∘ G.b) (H \ discarded A B P) X
      Levels G S p H U f o t R → 0 < i → j < n → Move G H f n c (discarded A B P) →
      Strict (reroute G c) S p A B P (Subtype.val : L → E) X)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Traversal Grid Linkage Strip Cylinder in
    ∀ {E V M : Type} [Fintype E] [Fintype V] {n : ℕ} (G : Scene E V) (S : Set E)
      (p : M → V) (H : Set E) (U : Set V) (f : V → ℕ) (o : V)
      (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V) (i j w : ℕ)
      (P : Set E) (c : V → V),
      let A := horizontal G S H f i j
      let B := vertical G S H f i j
      Levels G S p H U f o t R → 0 < i → i ≤ j → j < n → 2*w+2 ≤ j+1-i →
      Collapse G (A ∩ P) c → thin (reroute G c) S p A B P w →
      Scenery.Fan (reroute G c) S p A B P := by
  intro E V M _ _ n G S p H U f o t R i j w P c A B lv pos ij low wide hc thin
  have high := lv.net.grid.deep _ _ lv.net.grid.apex
  have win := (window G S H p U f o i j n lv.margin high pos low).1
  have move := moveStrip G S H f n i j c P low hc
  obtain ⟨net,margin⟩ := moveAll G S p H U f o t R c _ lv move (windowFix win hc).2.1
  obtain ⟨L,layers,count⟩ :=
    bands _ _ _ _ _ _ i j net.route net.rows pos ij (by omega)
  have strict := clear G S p H U f o t R i j P c lv pos low move
  have cut := thin _ _ _ _ L strict layers (wide.trans count.ge)
  apply atCut (reroute G c) S p A B P _ _ f o t R w net margin (by omega)
  refine liftCut _ _ _ _ _ _ i j w net.route pos ij ?_ cut
  rintro _ ⟨a,rfl⟩
  exact lt_of_lt_of_le (by omega : j < 3*n) (net.grid.deep _ _ (net.grid.tops a))

theorem fannedOf (traverse : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Traversal Grid Linkage Strip Cylinder in
    ∀ {E V M : Type} [Fintype E] [Fintype V] {n : ℕ} (G : Scene E V) (S : Set E)
      (p : M → V) (H : Set E) (U : Set V) (f : V → ℕ) (o : V)
      (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V) (i j w : ℕ)
      (P : Set E) (c : V → V),
      let A := horizontal G S H f i j
      let B := vertical G S H f i j
      Levels G S p H U f o t R → 0 < i → i ≤ j → j < n → 2*w+2 ≤ j+1-i →
      Collapse G (A ∩ P) c → thin (reroute G c) S p A B P w →
      Scenery.Fan (reroute G c) S p A B P)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Traversal Grid Linkage Strip Cylinder in
    ∀ {E V M : Type} [Fintype E] [Fintype V] {n : ℕ} (G : Scene E V) (S : Set E)
      (p : M → V) (H : Set E) (U : Set V) (f : V → ℕ) (o : V)
      (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V) (s w : ℕ),
      Levels G S p H U f o t R → (2*s+1)*(2*w+2) < n → Scenery.Fanned G S p s w := by
  intro E V M _ _ n G S p H U f o t R s w lv room Q few
  obtain ⟨i,j,pos,ij,low,wide,off⟩ := clearBand G S f Q s n w few room
  have high := lv.net.grid.deep _ _ lv.net.grid.apex
  obtain ⟨win,apart,eq⟩ := window G S H p U f o i j n lv.margin high pos low
  refine ⟨_,_,win,apart,by rwa [eq],?_⟩
  intro P _ c
  exact traverse G S p H U f o t R i j w P c lv pos ij low wide

end GroupOptimization.DeltaModularIP.Shared.Terrace
