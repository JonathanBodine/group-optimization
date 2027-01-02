import GroupOptimization.DeltaModularIP.Shared.WallRegion.Belt

/-! # Vertex supports in a graphical representation of the marked list -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

def graph (a b : M → V) := LinearMap.range (cuts a b)

def vertices (a b : M → V) (X : Set M) := a '' X ∪ b '' X

def Linked (a b : M → V) (X : Set M) (D : Set V) :=
  ∀ w : Bits V, (∀ e ∈ X, a e ∉ D → b e ∉ D → w (a e) = w (b e)) →
    ∀ u ∈ vertices a b X, u ∉ D → ∀ v ∈ vertices a b X, v ∉ D → w u = w v

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Paths and branch sets in a graph with specified available edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

def Adj (a b : M → V) (X : Set M) (u v : V) :=
  ∃ e ∈ X, join a b e u v

def Tied (a b : M → V) (X : Set M) (A : Set V) :=
  ∀ w : Bits V, (∀ u ∈ A, ∀ v ∈ A, Adj a b X u v → w u = w v) →
    ∀ u ∈ A, ∀ v ∈ A, w u = w v

def Walk (a b : M → V) (X : Set M) {n : ℕ} (p : Fin (n+1) → V) :=
  Injective p ∧ ∀ i : Fin n, Adj a b X (p i.castSucc) (p i.succ)

def Fan (a b : M → V) (X : Set M) (S : Set V) (p : E → V)
    (o : V) (A : E → Set V) :=
  o ∈ S ∧ (∀ i, A i ⊆ S ∧ o ∈ A i ∧ p i ∈ A i ∧ Tied a b X (A i)) ∧
    ∀ i j, i ≠ j → ∀ v ∈ A i, v ∈ A j → v = o

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Subcubic minors inside a sufficiently wide graphical projection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

structure Model (a b : M → V) (X : Set M) (l r : E → H) (R : H → Set V) : Prop where
  live : ∀ h, (R h).Nonempty
  apart : ∀ i j v, v ∈ R i → v ∈ R j → i = j
  tied : ∀ i, Tied a b X (R i)
  crosses : ∀ e, ∃ u ∈ R (l e), ∃ v ∈ R (r e), Adj a b X u v

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Perimeters supported on a wide set of edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

def hit (a b : M → V) (A : Set V) (e : M) := a e ∈ A ∨ b e ∈ A

structure Zone (a b : M → V) (X : Set M) (D A P : Set V) : Prop where
  clear : Disjoint A D
  boundary : P ⊆ A
  onDisk : P ⊆ vertices a b X
  exit : ∀ e, hit a b (A \ P) e → a e ∈ A ∪ D ∧ b e ∈ A ∪ D
  tied : ∀ K : Set V, P ⊆ K →
    (∀ e, a e ∈ A → b e ∈ A → (a e ∈ K ↔ b e ∈ K)) → A ⊆ K

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Routing subcubic edges along branches with private interiors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

def Corridor (a b : M → V) (X : Set M) (l r : E → H) (o : H → V) (C : E → Set V) :=
  Injective o ∧
  (∀ i, o (l i) ∈ C i ∧ o (r i) ∈ C i ∧ Tied a b X (C i)) ∧
  (∀ i h, o h ∈ C i → l i = h ∨ r i = h) ∧
  (∀ i j, i ≠ j → ∀ v ∈ C i, v ∈ C j → v ∈ Set.range o)

structure Mapping (a b : M → V) (X : Set M) (l r : E → H) where
  d : E → ℕ
  nodes : Nodes H d → V
  steps : Steps d → M
  vertices : Injective nodes
  edges : Injective steps
  sub : ∀ i, steps i ∈ X
  reads : ∀ i, join a b (steps i) (nodes (source l d i)) (nodes (target r d i))

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Two disjoint regions before dealing with the fringe -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

def Carries (Q : Geometry) [Fintype V] (a b : M → V) (D A P : Set V) (r : ℕ) :=
  ∃ (K : Type) (_ : Fintype K) (j : K → M), Injective j ∧
    (∀ k, hit a b A (j k) ∧ a (j k) ∈ A ∪ D ∧ b (j k) ∈ A ∪ D) ∧
    (∀ e, hit a b (A \ P) e → e ∈ Set.range j) ∧
    Q (vertex A ∘ a ∘ j) (vertex A ∘ b ∘ j) none (some '' ((Subtype.val : A → V) ⁻¹' P)) r

def Flat (Q : Geometry) :=
  ∀ p, ∃ h : ℕ, ∀ r, ∃ w, ∀ {M V : Type} [Fintype M] [Fintype V]
    (a b : M → V) (X : Set M),
    Live (graph a b) → DeviceClique.Lacks p (graph a b) → w < branchWidth (project (graph a b) X) →
    ∃ (D : Set V) (A P : Fin 2 → Set V), D.ncard ≤ h ∧ Disjoint (A 0) (A 1) ∧
      ∀ i, Zone a b X D (A i) (P i) ∧ Carries (@Q) a b D (A i) (P i) r

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Two compass regions in a graph with a specified wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}

abbrev Drawing (a b : M → V) (X : Set M) (s : ℕ) := Mapping a b X (lo s) (hi s)

def WithWall (Q : Geometry) :=
  ∀ p, ∃ h : ℕ, ∀ r, ∃ s₀, ∀ s : ℕ, s₀ ≤ s → s%2 = 1 →
    ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M),
    Live (graph a b) → DeviceClique.Lacks p (graph a b) → Drawing a b X s →
    ∃ (D : Set V) (A P : Fin 2 → Set V), D.ncard ≤ h ∧ Disjoint (A 0) (A 1) ∧
      ∀ i, Zone a b X D (A i) (P i) ∧ Carries (@Q) a b D (A i) (P i) r

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Perimeter and corners of an even wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def rimSite (v : Site h) :=
  row v = 1 ∨ row v = h ∨ col v ≤ 2 ∨ 2*h ≤ col v + 1

def rimLink (i : Wall.Link h) :=
  (row (lo h i) = row (hi h i) ∧ (row (lo h i) = 1 ∨ row (lo h i) = h)) ∨
  (col (lo h i) ≤ 2 ∧ col (hi h i) ≤ 2) ∨
  (2*h ≤ col (lo h i) + 1 ∧ 2*h ≤ col (hi h i) + 1)

def rim (d : Wall.Link h → ℕ) : Set (Tracks.Mark d) :=
  {v | Sum.elim rimSite (fun i ↦ rimLink i.1) v}

def corner (h : ℕ) (i : Fin 4) (v : Site h) :=
  col v = ![2,2*h,2*h-1,1] i ∧ row v = ![1,1,h,h] i

def endPoint (W : Drawing a b X h) (i : Fin 4) (v : V) :=
  ∃ t, corner h i t ∧ W.nodes (.inl t) = v

def outline (W : Drawing a b X h) := W.nodes '' rim W.d

def joinsCorners (W : Drawing a b X h) (S : Set V) (i j : Fin 4) :=
  Tied a b Set.univ S ∧ (∃ v ∈ S, endPoint W i v) ∧ ∃ v ∈ S, endPoint W j v

def Cross (W : Drawing a b X h) (A : Set V) :=
  ∃ S ⊆ A, ∃ T ⊆ A, Disjoint S T ∧ joinsCorners W S 0 2 ∧ joinsCorners W T 1 3

def insideEdges (a b : M → V) (A : Set V) : Set M :=
  {e | a e ∈ A ∧ b e ∈ A}

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Corners and incidence in wall drawings -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Subdivision GroupOptimization.DeltaModularIP.Shared.Wall Tracks
open scoped Classical

theorem corners :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Grid in
    ∀ h, 5 ≤ h → h%2 = 1 →
      (∀ i, ∃! v, corner h i v) ∧
      (∀ i v, corner h i v → rimSite v) ∧
      (∀ i j v, corner h i v → corner h j v → i = j) := by
  intro h high odd
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have ok : Point h (![2,2*h,2*h-1,1] i) (![1,1,h,h] i) := by
      fin_cases i <;> simp [Point, odd] <;> omega
    obtain ⟨v, x, y⟩ := (wallPoints h).2.1 _ _ ok
    refine ⟨v, ⟨x, y⟩, ?_⟩
    rintro w ⟨u, z⟩
    exact (wallPoints h).2.2 w v (u.trans x.symm) (z.trans y.symm)
  · intro i v hv
    fin_cases i <;> simp [corner, rimSite] at hv ⊢ <;> omega
  intro i j v hi hj
  fin_cases i <;> fin_cases j <;> simp [corner] at hi hj ⊢ <;> omega

private theorem incident {h : ℕ} (high : 2 ≤ h) (v : Site h) :
    ∃ i, lo h i = v ∨ hi h i = v := by
  have valid := (wallPoints h).1 v
  by_cases small : col v ≤ 2
  · have ok : Point h (col v + 1) (row v) := by
      unfold Point at valid ⊢
      split_ifs at valid ⊢ <;> omega
    obtain ⟨w, x, y⟩ := (wallPoints h).2.1 _ _ ok
    obtain ⟨i, l, _⟩ := (wallSteps h v w).mpr (.inl ⟨x.symm, y.symm⟩)
    exact ⟨i, .inl l⟩
  have ok : Point h (col v - 1) (row v) := by
    unfold Point at valid ⊢
    split_ifs at valid ⊢ <;> omega
  obtain ⟨w, x, y⟩ := (wallPoints h).2.1 _ _ ok
  obtain ⟨i, _, r⟩ := (wallSteps h w v).mpr (.inl ⟨by omega, y⟩)
  exact ⟨i, .inr r⟩

theorem endsInside :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Grid in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h),
      2 ≤ h → Set.range W.nodes ⊆ vertices a b X := by
  intro M V a b X h W high
  have ends (e : Steps W.d) : W.nodes (source (lo h) W.d e) ∈ vertices a b X ∧
      W.nodes (target (hi h) W.d e) ∈ vertices a b X := by
    rcases W.reads e with ⟨l, r⟩ | ⟨r, l⟩
    · exact ⟨.inl ⟨_, W.sub e, l⟩, .inr ⟨_, W.sub e, r⟩⟩
    exact ⟨.inr ⟨_, W.sub e, l⟩, .inl ⟨_, W.sub e, r⟩⟩
  rintro _ ⟨v | ⟨e,j⟩, rfl⟩
  · obtain ⟨i, eq | eq⟩ := incident high v
    · simpa only [source, Fin.cases_zero, eq] using (ends ⟨i,0⟩).1
    · simpa only [target, Fin.lastCases_last, eq] using (ends ⟨i,Fin.last _⟩).2
  exact (ends ⟨e,j.succ⟩).1

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Relabelling an induced subgraph and transporting wall vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

variable {K : Type} {c d : K → U} {B' : Set U} {i : V → U} {j : K → M}

structure Copy (a b : M → V) (A : Set V) (c d : K → U) (B' : Set U)
    (i : V → U) (j : K → M) : Prop where
  bij : Set.BijOn i A B'
  covered : ∀ e ∈ insideEdges a b A, ∃ k ∈ insideEdges c d B', j k = e
  sub : ∀ k ∈ insideEdges c d B', j k ∈ insideEdges a b A
  left : ∀ k ∈ insideEdges c d B', c k = i (a (j k))
  right : ∀ k ∈ insideEdges c d B', d k = i (b (j k))

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # An uncrossed wall compass, with an apex allowed outside the compass -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def FlatCompass (a b : M → V) (A P : Set V) (n : ℕ) :=
  P ⊆ A ∧ Tied a b Set.univ (A \ P) ∧
  ∃ h, 5 ≤ h ∧ n < h ∧ h%2 = 1 ∧
    ∃ W : Drawing a b (insideEdges a b A) h, outline W = P ∧ ¬ Cross W A

def Spokes : Geometry :=
  fun a b o P n ↦ FlatCompass a b {o}ᶜ P n

def Twin : Prop :=
  ∀ p, ∃ h : ℕ, ∀ r, ∃ s₀, ∀ s : ℕ, s₀ ≤ s → s%2 = 1 →
    ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M),
    Live (graph a b) → DeviceClique.Lacks p (graph a b) → Drawing a b X s →
    ∃ (D : Set V) (A P : Fin 2 → Set V), D.ncard ≤ h ∧ Disjoint (A 0) (A 1) ∧
      ∀ i, Zone a b X D (A i) (P i) ∧ FlatCompass a b (A i) (P i) r

def SecondCompression : Prop := Wall.Finish (@Displayed (@Spokes))

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Connectivity in an arbitrary subdivided wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def core (W : Drawing a b X h) := Set.range W.nodes \ outline W

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Connectivity of a subdivided wall and its interior -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Subdivision GroupOptimization.DeltaModularIP.Shared.Wall Tracks

variable {M V : Type} {a b : M → V} {X : Set M} {h : ℕ}

/-- Each retained link needs only one retained end to attach its internal vertices. -/
theorem liftTied (W : Drawing a b X h) (A : Set V) (S : Set (Site h))
    (L : Set (Wall.Link h)) (sub : A ⊆ Set.range W.nodes)
    (sites : ∀ v, W.nodes (.inl v) ∈ A ↔ v ∈ S)
    (inner : ∀ i j, W.nodes (.inr ⟨i,j⟩) ∈ A ↔ i ∈ L)
    (both : ∀ i, lo h i ∈ S → hi h i ∈ S → i ∈ L)
    (one : ∀ i ∈ L, lo h i ∈ S ∨ hi h i ∈ S)
    (tied : BoxGrid.Tied (lo h) (hi h) S) : Tied a b X A := by
  intro w hw
  let read (v : Site h) := w (W.nodes (.inl v))
  have step (i : Wall.Link h) (j : Fin (W.d i + 1))
      (left : W.nodes (source (lo h) W.d ⟨i,j⟩) ∈ A)
      (right : W.nodes (target (hi h) W.d ⟨i,j⟩) ∈ A) :
      w (W.nodes (source (lo h) W.d ⟨i,j⟩)) = w (W.nodes (target (hi h) W.d ⟨i,j⟩)) :=
    hw _ left _ right ⟨_, W.sub _, W.reads _⟩
  have forward (i : Wall.Link h) (keep : i ∈ L) (left : lo h i ∈ S) (j : Fin (W.d i + 1)) :
      W.nodes (source (lo h) W.d ⟨i,j⟩) ∈ A ∧
        w (W.nodes (source (lo h) W.d ⟨i,j⟩)) = read (lo h i) := by
    induction j using Fin.induction with
    | zero => exact ⟨(sites _).mpr left, rfl⟩
    | succ j ih =>
      have mem := (inner i j).mpr keep
      have eq := step i j.castSucc ih.1 (by simpa only [target, Fin.lastCases_castSucc] using mem)
      exact ⟨mem, by simpa only [source, target, Fin.cases_succ, Fin.lastCases_castSucc]
        using eq.symm.trans ih.2⟩
  have backward (i : Wall.Link h) (keep : i ∈ L) (right : hi h i ∈ S) (j : Fin (W.d i + 1)) :
      W.nodes (target (hi h) W.d ⟨i,j⟩) ∈ A ∧
        w (W.nodes (target (hi h) W.d ⟨i,j⟩)) = read (hi h i) := by
    induction j using Fin.reverseInduction
    · simp only [target, Fin.lastCases_last]
      exact ⟨(sites _).mpr right, rfl⟩
    · rename_i j ih
      have mem := (inner i j).mpr keep
      have eq := step i j.succ mem ih.1
      simpa only [target, source, Fin.lastCases_castSucc, Fin.cases_succ] using
        And.intro mem (eq.trans ih.2)
  have constant := tied read (by
    intro i l r
    obtain ⟨mem, eq⟩ := forward i (both i l r) l (Fin.last _)
    have last := step i _ mem (by simpa only [target, Fin.lastCases_last] using (sites _).mpr r)
    simpa only [target, Fin.lastCases_last] using eq.symm.trans last)
  have anchor (x : V) (hx : x ∈ A) : ∃ v ∈ S, w x = read v := by
    obtain ⟨v | ⟨i,j⟩, rfl⟩ := sub hx
    · exact ⟨v, (sites v).mp hx, rfl⟩
    have keep := (inner i j).mp hx
    rcases one i keep with l | r
    · exact ⟨_, l, (forward i keep l j.succ).2⟩
    exact ⟨_, r, by simpa only [target, Fin.lastCases_castSucc] using
      (backward i keep r j.castSucc).2⟩
  intro x hx y hy
  obtain ⟨u, hu, eq⟩ := anchor x hx
  obtain ⟨v, hv, eq'⟩ := anchor y hy
  exact eq.trans ((constant u hu v hv).trans eq'.symm)

private theorem member (W : Drawing a b X h) (v : Tracks.Mark W.d) :
    W.nodes v ∈ core W ↔ v ∉ rim W.d := by
  constructor
  · exact fun h m ↦ h.2 ⟨_, m, rfl⟩
  intro off
  refine ⟨Set.mem_range_self _, ?_⟩
  rintro ⟨u, hu, eq⟩
  exact off (W.vertices eq ▸ hu)

theorem coreTied :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Grid in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h),
      5 ≤ h → h%2 = 1 → (core W).Nonempty ∧ Tied a b X (core W) := by
  intro M V a b X h W high _
  let S := Perimeter.box (col (r := h)) row 3 (2*h-2) 2 (h-1)
  have interior (v : Site h) : ¬ rimSite v ↔ v ∈ S := by
    have hv := (wallPoints h).1 v
    unfold Point at hv
    simp only [S, Perimeter.box, Set.mem_ofPred_eq, rimSite]
    omega
  constructor
  · obtain ⟨v, x, y⟩ := (wallPoints h).2.1 3 2 (by unfold Point; split_ifs <;> omega)
    refine ⟨_, (member W (.inl v)).mpr ((interior v).mpr ?_)⟩
    simp only [S, Perimeter.box, Set.mem_ofPred_eq]
    omega
  refine liftTied W _ S {i | ¬ rimLink i} (fun _ hx ↦ hx.1)
    (fun v ↦ (member W (.inl v)).trans (interior v)) (fun i j ↦ member W (.inr ⟨i,j⟩))
    ?_ ?_ (Perimeter.rectTied h 3 (2*h-2) 2 (h-1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega))
  · intro i left _
    have off := (interior _).mpr left
    simp only [Set.mem_ofPred_eq, rimLink]
    unfold rimSite at off
    tauto
  intro i keep
  have low := (wallPoints h).1 (lo h i)
  have up := (wallPoints h).1 (hi h i)
  unfold Point at low up
  change ¬ rimLink i at keep
  unfold rimLink at keep
  simp only [S, Perimeter.box, Set.mem_ofPred_eq]
  rcases (wallSteps h _ _).mp ⟨i, rfl, rfl⟩ with hor | vert <;> omega

theorem drawingTied :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Grid in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h),
      5 ≤ h → h%2 = 1 → (outline W).Nonempty ∧ Tied a b X (Set.range W.nodes) := by
  intro M V a b X h W high odd
  obtain ⟨v, hv, _⟩ := (corners h high odd).1 0
  refine ⟨⟨_, .inl v, (corners h high odd).2.1 0 v hv, rfl⟩, ?_⟩
  refine liftTied W _ Set.univ Set.univ le_rfl
    (fun _ ↦ iff_of_true (Set.mem_range_self _) trivial)
    (fun _ _ ↦ iff_of_true (Set.mem_range_self _) trivial)
    (fun _ _ _ ↦ trivial) (fun _ _ ↦ .inl trivial) ?_
  have eq : (Set.univ : Set (Site h)) = Perimeter.box col row 1 (2*h) 1 h := by
    ext u
    obtain ⟨l, r, b, t, _⟩ := (wallPoints h).1 u
    exact iff_of_true trivial ⟨l, r, b, t⟩
  rw [eq]
  exact Perimeter.rectTied h 1 _ 1 _ le_rfl (by omega) le_rfl le_rfl (by omega) le_rfl

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Components and the compass after deleting vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def sector (a b : M → V) (X : Set M) (A S : Set V) : Set V :=
  {v | ∃ T ⊆ A, Tied a b X T ∧ (T ∩ S).Nonempty ∧ v ∈ T}

structure Component (a b : M → V) (X : Set M) (A S T : Set V) : Prop where
  contains : S ⊆ T
  within : T ⊆ A
  tied : Tied a b X T
  extend : ∀ u ∈ T, ∀ v ∈ A, Adj a b X u v → v ∈ T
  least : ∀ K : Set V, S ⊆ K → (∀ u ∈ K, ∀ v ∈ A, Adj a b X u v → v ∈ K) → T ⊆ K

def room (W : Drawing a b X h) (D : Set V) :=
  sector a b Set.univ (D ∪ outline W)ᶜ (core W)

def yard (W : Drawing a b X h) (D : Set V) := outline W ∪ room W D

structure Grounded (W : Drawing a b X h) (D : Set V) : Prop where
  comp : Component a b Set.univ (D ∪ outline W)ᶜ (core W) (room W D)
  sub : Set.range W.nodes ⊆ yard W D
  diff : yard W D \ outline W = room W D
  zone : Zone a b X D (yard W D) (outline W)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Components generated by a connected set of vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Relations
open scoped Classical

variable {M V : Type} {a b : M → V} {X Y : Set M} {S T : Set V} {u v : V}

theorem Adj.flip (h : Adj a b X u v) : Adj a b X v u := by
  obtain ⟨e, he, edge⟩ := h
  exact ⟨e, he, Or.symm edge⟩

theorem Tied.more (h : Tied a b X S) (sub : X ⊆ Y) : Tied a b Y S := by
  intro w eq
  apply h w
  rintro i hi j hj ⟨e, he, edge⟩
  exact eq i hi j hj ⟨e, sub he, edge⟩

/-- Membership in an edge-closed set propagates from any starting vertex. -/
theorem Tied.closed (h : Tied a b X S) (K : Set V) (start : u ∈ S) (hu : u ∈ K)
    (carry : ∀ i ∈ S, i ∈ K → ∀ j ∈ S, Adj a b X i j → j ∈ K) : S ⊆ K := by
  let w : Bits V := fun i ↦ if i ∈ K then 1 else 0
  have eq : ∀ i ∈ S, ∀ j ∈ S, Adj a b X i j → w i = w j := by
    intro i hi j hj edge
    have same : i ∈ K ↔ j ∈ K :=
      ⟨fun p ↦ carry i hi p j hj edge, fun p ↦ carry j hj p i hi edge.flip⟩
    simp only [w, same]
  intro i hi
  by_contra hn
  simpa [w, hu, hn] using h w eq u start i hi

theorem Tied.adjoin (h : Tied a b X S) (inSet : u ∈ S) (edge : Adj a b X u v) :
    Tied a b X (insert v S) := by
  intro w eq
  have same (i : V) (hi : i ∈ insert v S) : w u = w i := by
    rcases hi with rfl | hi
    · exact eq u (Set.mem_insert_of_mem _ inSet) _ (Set.mem_insert _ _) edge
    exact h w (fun x hx y hy ↦ eq x (Or.inr hx) y (Or.inr hy)) u inSet i hi
  exact fun x hx y hy ↦ (same x hx).symm.trans (same y hy)

theorem Tied.merge (hs : Tied a b X S) (ht : Tied a b X T) (meet : (S ∩ T).Nonempty) :
    Tied a b X (S ∪ T) := by
  obtain ⟨i, hi, hi'⟩ := meet
  intro w eq
  have same (x : V) (hx : x ∈ S ∪ T) : w i = w x := by
    rcases hx with hx | hx
    · exact hs w (fun j hj k hk ↦ eq j (Or.inl hj) k (Or.inl hk)) i hi x hx
    exact ht w (fun j hj k hk ↦ eq j (Or.inr hj) k (Or.inr hk)) i hi' x hx
  exact fun x hx y hy ↦ (same x hx).symm.trans (same y hy)

/-- The union of all connected sets meeting the seed is its least closed extension. -/
theorem makeComponent :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (A S : Set V),
      S ⊆ A → Tied a b X S → Component a b X A S (sector a b X A S) := by
  intro M V a b X A S sub tied
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx ↦ ⟨S, sub, tied, ⟨x, hx, hx⟩, hx⟩
  · rintro x ⟨T, hT, _, _, hx⟩
    exact hT hx
  · rintro w eq x ⟨T, hT, t, meet, hx⟩ y ⟨U, hU, s, meet', hy⟩
    obtain ⟨i, hi, his⟩ := meet'
    have joint := (t.merge tied meet).merge s ⟨i, Or.inr his, hi⟩
    have within : T ∪ S ∪ U ⊆ A := Set.union_subset (Set.union_subset hT sub) hU
    have cover : T ∪ S ∪ U ⊆ sector a b X A S :=
      fun z hz ↦ ⟨_, within, joint, ⟨i, Or.inr hi, his⟩, hz⟩
    exact joint w (fun i p j q ↦ eq i (cover p) j (cover q)) x (Or.inl (Or.inl hx)) y (Or.inr hy)
  · rintro u ⟨T, hT, t, ⟨i, hi, his⟩, hu⟩ v hv edge
    exact ⟨insert v T, Set.insert_subset hv hT, t.adjoin hu edge,
      ⟨i, Or.inr hi, his⟩, Set.mem_insert _ _⟩
  rintro K base carry v ⟨T, hT, t, ⟨i, hi, his⟩, hv⟩
  exact t.closed K hi (base his) (fun x _ hx y hy ↦ carry x hx y (hT hy)) hv

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Clique models with separate connecting sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

variable {p : ℕ}

abbrev Requests (p : ℕ) := Fin p × Fin p

def part (i : Requests p) (s : Bool) := if s then i.2 else i.1

def Contacts (a b : M → V) (Z : Set V) (L R : Set V) :=
  Tied a b Set.univ Z ∧ (Z ∩ L).Nonempty ∧ (Z ∩ R).Nonempty

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # One source per block and a common exterior target -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

structure Blocked (a b : M → V) (S A T D K : Set V) : Prop where
  start : S ⊆ K
  miss : Disjoint K T
  carry : ∀ u ∈ K, ∀ v ∈ (A ∪ T) \ D, Adj a b Set.univ u v → v ∈ K

structure ReachArm (a b : M → V) (S A T : Set V) (u v : V) (R : Set V) : Prop where
  source : u ∈ S
  target : v ∈ T
  first : u ∈ R
  last : v ∈ R
  tied : Tied a b Set.univ R
  uses : R ⊆ insert u (insert v A)

def FromBlocks (a b : M → V) {I : Type} (S : I → Set V) (A T : Set V) :=
  ∃ (x y : I → V) (R : I → Set V), (∀ i, ReachArm a b (S i) A T (x i) (y i) (R i)) ∧
    Pairwise (fun i j ↦ Disjoint (R i) (R j))

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Vertex-disjoint paths from blocks

One artificial source represents each block. Its outgoing arcs remember the
existence of a first edge. Disjointness of the blocks allows us to choose
the physical starting vertices after obtaining a linkage.
-/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open DirectedPaths Finset
open scoped Classical

namespace BlockPaths

variable {M V I : Type}

def network (a b : M → V) (S : I → Set V) (A T : Set V) : Digraph (I ⊕ V) where
  Adj
    | .inl i, .inr v => v ∈ A ∪ T ∧ ∃ x ∈ S i, Adj a b Set.univ x v
    | .inr u, .inr v => u ∈ A ∧ v ∈ A ∪ T ∧ Adj a b Set.univ u v
    | _, .inl _ => False

def terminal (T : Set V) : I ⊕ V → Prop
  | .inl _ => False
  | .inr v => v ∈ T

variable {a b : M → V} {S : I → Set V} {A T : Set V}

theorem tail (l : List (I ⊕ V)) (u : V)
    (chain : (Sum.inr u :: l).IsChain (network a b S A T).Adj)
    (dest : terminal T ((Sum.inr u :: l).getLast (by simp))) :
    ∃ y ∈ T, ∃ R : Set V, u ∈ R ∧ y ∈ R ∧ Tied a b Set.univ R ∧ R ⊆ insert y A ∧
      ∀ v ∈ R, Sum.inr v ∈ Sum.inr u :: l := by
  induction l generalizing u with
  | nil =>
    refine ⟨u, dest, {u}, rfl, rfl, ?_, Set.singleton_subset_iff.mpr (Set.mem_insert _ _), ?_⟩
    · intro w _ i hi j hj
      rw [Set.mem_singleton_iff.mp hi, Set.mem_singleton_iff.mp hj]
    rintro _ rfl
    exact List.mem_cons_self
  | cons z l ih =>
    obtain ⟨step, rest⟩ := List.isChain_cons_cons.mp chain
    cases z with
    | inl _ => exact False.elim step
    | inr v =>
      change u ∈ A ∧ v ∈ A ∪ T ∧ Adj a b Set.univ u v at step
      obtain ⟨y, yt, R, vr, yr, tied, sub, used⟩ := ih v rest dest
      refine ⟨y, yt, insert u R, Set.mem_insert _ _, .inr yr, tied.adjoin vr step.2.2.flip,
        Set.insert_subset (.inr step.1) sub, ?_⟩
      rintro t (rfl | mem)
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (used t mem)

theorem arm {i : I} (P : DirPath (network a b S A T))
    (start : P.start = Sum.inl i) (dest : terminal T P.finish) :
    ∃ x y R, ReachArm a b (S i) A T x y R ∧
      ∀ v ∈ R, v ∈ S i ∨ (v ∈ A ∪ T ∧ Sum.inr v ∈ P.verts) := by
  rcases P with ⟨⟨_ | ⟨z,l⟩, ne, chain⟩, _⟩
  · exact (ne rfl).elim
  change z = Sum.inl i at start
  subst z
  cases l with
  | nil => exact False.elim dest
  | cons z l =>
    obtain ⟨step, rest⟩ := List.isChain_cons_cons.mp chain
    cases z with
    | inl _ => exact False.elim step
    | inr u =>
      change u ∈ A ∪ T ∧ ∃ x ∈ S i, Adj a b Set.univ x u at step
      obtain ⟨x, xs, edge⟩ := step.2
      obtain ⟨y, yt, R, ur, yr, tied, sub, used⟩ := tail l u rest dest
      refine ⟨x, y, insert x R, ⟨xs, yt, Set.mem_insert _ _, .inr yr,
        tied.adjoin ur edge.flip, Set.insert_subset (Set.mem_insert _ _)
          (sub.trans (Set.subset_insert _ _))⟩, ?_⟩
      rintro v (rfl | mem)
      · exact .inl xs
      refine .inr ⟨?_, List.mem_cons_of_mem _ (used v mem)⟩
      rcases sub mem with rfl | ha
      · exact .inr yt
      exact .inl ha

variable [Fintype V] [Fintype I]

theorem linked (apart : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (away : ∀ i, Disjoint (S i) (A ∪ T))
    (L : Linkage (network a b S A T) (Fintype.card I))
    (start : L.starts ⊆ (Set.range Sum.inl).toFinset)
    (stop : L.ends ⊆ {z | terminal T z}.toFinset) : FromBlocks a b S A T := by
  have size : (Set.range (Sum.inl : I → I ⊕ V)).toFinset.card = Fintype.card I := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset, Set.ncard_range_of_injective Sum.inl_injective,
      Nat.card_eq_fintype_card]
  have all := eq_of_subset_of_card_le start (size.trans L.card_starts.symm).le
  have pick (i : I) : ∃ j, (L.paths j).start = Sum.inl i := by
    have hi : Sum.inl i ∈ L.starts := all.symm ▸ Set.mem_toFinset.mpr (Set.mem_range_self i)
    obtain ⟨j, _, eq⟩ := mem_image.mp hi
    exact ⟨j, eq⟩
  choose f hf using pick
  have sink (i : I) : terminal T (L.paths (f i)).finish :=
    Set.mem_toFinset.mp (stop (mem_image_of_mem _ (mem_univ (f i))))
  choose x y R arms mem using fun i ↦ arm (L.paths (f i)) (hf i) (sink i)
  refine ⟨x, y, R, arms, fun i j ne ↦ Set.disjoint_left.mpr ?_⟩
  intro v vi vj
  rcases mem i v vi with s | ⟨p, u⟩ <;> rcases mem j v vj with t | ⟨q, w⟩
  · exact Set.disjoint_left.mp (apart ne) s t
  · exact Set.disjoint_left.mp (away i) s q
  · exact Set.disjoint_left.mp (away j) t p
  have diff : f i ≠ f j := fun eq ↦ ne (Sum.inl.inj ((hf i).symm.trans (eq.symm ▸ hf j)))
  exact L.disjoint diff u w

end BlockPaths

open BlockPaths

theorem blockMenger :
    open Matrix Module Binary Function Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V I : Type} [Fintype V] [Fintype I] (a b : M → V)
      (S : I → Set V) (A T : Set V), Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
      (∀ i, Disjoint (S i) (A ∪ T)) → Disjoint A T →
      FromBlocks a b S A T ∨ ∃ (i : I) (D K : Set V),
        D ⊆ A ∪ T ∧ D.ncard < Fintype.card I ∧ Blocked a b (S i) A T D K := by
  intro M V I _ _ a b S A T apart away dis
  let sources := (Set.range (Sum.inl : I → I ⊕ V)).toFinset
  let sinks := {z : I ⊕ V | terminal T z}.toFinset
  rcases linkage_or_barrier (network a b S A T) sources sinks (Fintype.card I) with
    ⟨L, start, stop⟩ | ⟨P, C, start, stop, _, step, small⟩
  · exact .inl (linked apart away L start stop)
  right
  have live : ∃ i : I, Sum.inl i ∈ P := by
    by_contra! none
    have sub : Set.range (Sum.inl : I → I ⊕ V) ⊆ (↑(C \ P) : Set (I ⊕ V)) := by
      rintro _ ⟨i, rfl⟩
      exact mem_sdiff.mpr ⟨start (Set.mem_toFinset.mpr (Set.mem_range_self i)), none i⟩
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
      Set.ncard_coe_finset] at le
    exact small.not_ge le
  obtain ⟨i, hi⟩ := live
  let D := {v ∈ A ∪ T | Sum.inr v ∈ C \ P}
  let K := S i ∪ {v ∈ A | Sum.inr v ∈ P}
  refine ⟨i, D, K, fun _ h ↦ h.1, ?_, Set.subset_union_left, ?_, ?_⟩
  · have sub : (Sum.inr : V → I ⊕ V) '' D ⊆ (↑(C \ P) : Set (I ⊕ V)) := by
      rintro _ ⟨v, h, rfl⟩
      exact h.2
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset] at le
    exact le.trans_lt small
  · refine Set.disjoint_left.mpr ?_
    rintro v (hs | ⟨ha, _⟩) ht
    · exact Set.disjoint_left.mp (away i) hs (.inr ht)
    exact Set.disjoint_left.mp dis ha ht
  rintro u hu v ⟨hv, clear⟩ edge
  have reach : Sum.inr v ∈ C := by
    rcases hu with hs | ⟨ha, hp⟩
    · exact step _ hi (.inr v) ⟨hv, u, hs, edge⟩
    exact step _ hp (.inr v) ⟨ha, hv, edge⟩
  have inside : Sum.inr v ∈ P := by_contra fun h ↦ clear ⟨hv, mem_sdiff.mpr ⟨reach, h⟩⟩
  refine .inr ⟨?_, inside⟩
  exact hv.resolve_right fun ht ↦ disjoint_left.mp stop inside (Set.mem_toFinset.mpr ht)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Connecting arbitrarily assigned separated vertices of a drawn wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def widthNeed (p : ℕ) := 2*p*p + p

def spacing (p : ℕ) := margin (widthNeed p)

def Chord (W : Drawing a b X h) (x y : Tracks.Mark W.d) (S : Set V) :=
  W.nodes x ∈ S ∧ W.nodes y ∈ S ∧ Tied a b Set.univ S ∧
    ∀ z, W.nodes z ∈ S → z = x ∨ z = y

def Spans (W : Drawing a b X h) {I : Type} (x : I × Bool → Tracks.Mark W.d)
    (S : I → Set V) (d : ℕ) :=
  Clear W.d x d ∧ (∀ i, Chord W (x (i,false)) (x (i,true)) (S i)) ∧
    Pairwise (fun i j ↦ Disjoint (S i) (S j))

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Routing separated chords to a clique minor -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks

/-- Route two ends per request to their assigned branch sets. Every other
branch set misses the chord since it contains neither end and lies on the wall. -/
theorem manySpans_of_channel (channels : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V I J : Type} [Fintype I] [Fintype J] (a b : M → V) (X : Set M)
      (h : ℕ) (W : Drawing a b X h) (n : ℕ) (x : I → Tracks.Mark W.d) (f : I → J),
      Fintype.card I + Fintype.card J ≤ n → 2*margin n ≤ h → Clear W.d x (margin n) →
      ∃ A : J → Set V, Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
        (∀ j, A j ⊆ Set.range W.nodes ∧ Tied a b X (A j)) ∧
        ∀ i, W.nodes (x i) ∈ A (f i))) (joinAll : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (p : ℕ)
      (A : Fin p → Set V) (B : Requests p → Set V),
      (∀ i, Tied a b Set.univ (A i)) → Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
      (∀ i, Contacts a b (B i) (A i.1) (A i.2)) →
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
      (∀ i j, i.1 ≠ j → i.2 ≠ j → Disjoint (B i) (A j)) →
        HasMinor (graph a b) (Clique.gradient p))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V I : Type} [Fintype I] (a b : M → V) (X : Set M)
      (h : ℕ) (W : Drawing a b X h) (p : ℕ) (x : I × Bool → Tracks.Mark W.d) (S : I → Set V),
      p*p ≤ Fintype.card I → 2*spacing p ≤ h → Spans W x S (spacing p) →
      HasMinor (graph a b) (Clique.gradient p) := by
  intro M V I _ a b X h W p x S many size spans
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Requests p) ≤ Fintype.card I by simpa [Requests] using many)
  let f : Requests p × Bool → I × Bool := Prod.map e id
  have inj : Function.Injective f := fun _ _ eq ↦
    Prod.ext (e.injective (congrArg Prod.fst eq)) (congrArg (@Prod.snd I Bool) eq)
  have clear : Clear W.d (x ∘ f) (spacing p) :=
    ⟨fun i ↦ spans.1.1 (f i), fun i j near ↦ inj (spans.1.2 (f i) (f j) near)⟩
  have enough : Fintype.card (Requests p × Bool) + Fintype.card (Fin p) ≤ widthNeed p := by
    simp [Requests, widthNeed, mul_comm, mul_assoc]
  obtain ⟨A, dis, wall, ends⟩ :=
    channels a b X h W (widthNeed p) (x ∘ f) (fun i ↦ part i.1 i.2) enough size clear
  have left (i : Requests p) : W.nodes (x (e i, false)) ∈ A i.1 := ends (i, false)
  have right (i : Requests p) : W.nodes (x (e i, true)) ∈ A i.2 := ends (i, true)
  refine joinAll a b p A (S ∘ e) (fun i ↦ (wall i).2.more (Set.subset_univ X)) dis ?_
    (fun i j ne ↦ spans.2.2 (e.injective.ne ne)) ?_
  · intro i
    obtain ⟨l, r, tied, _⟩ := spans.2.1 (e i)
    exact ⟨tied, ⟨_, l, left i⟩, ⟨_, r, right i⟩⟩
  intro i j hl hr
  apply Set.disjoint_left.mpr
  intro v chord branch
  obtain ⟨z, rfl⟩ := (wall j).1 branch
  rcases (spans.2.1 (e i)).2.2.2 z chord with rfl | rfl
  · exact Set.disjoint_left.mp (dis hl) (left i) branch
  exact Set.disjoint_left.mp (dis hr) (right i) branch

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Pairing marked vertices in sets of bounded degree -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def degree (a b : M → V) (X : Set M) (d : ℕ) :=
  ∀ u, {v | Adj a b X u v}.ncard ≤ d

def quota (d n : ℕ) := 2*(d+2)^n

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Excluding a simultaneous escape to a connected exterior -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def Blocks (W : Drawing a b X h) {I : Type} (B : I → Set V) (d : ℕ) :=
  (∀ i, B i ⊆ Set.range W.nodes) ∧
    (∀ i x, W.nodes x ∈ B i → inside (owner W.d x) d) ∧
    ∀ i j x y, W.nodes x ∈ B i → W.nodes y ∈ B j →
      far d (owner W.d x) (owner W.d y) → i = j

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Physical subwalls with no exit along the larger wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def Stays (W : Drawing a b X h) (R : Drawing a b X g) :=
  ∀ e ∈ Set.range W.steps, hit a b (core R) e →
    a e ∈ Set.range R.nodes ∧ b e ∈ Set.range R.nodes

structure Aligned (W : Drawing a b X h) (R : Drawing a b X g) (i j : ℕ) : Prop where
  sub : Set.range R.nodes ⊆ Set.range W.nodes
  edges : Set.range R.steps ⊆ Set.range W.steps
  sites : ∀ u : Site g, ∃ v : Site h, col v = i + col u ∧ row v = j + row u ∧
    R.nodes (.inl u) = W.nodes (.inl v)
  links : ∀ e : Wall.Link g, ∃ f : Wall.Link h, col (lo h f) = i + col (lo g e) ∧
    row (lo h f) = j + row (lo g e) ∧ col (hi h f) = i + col (hi g e) ∧
    row (hi h f) = j + row (hi g e) ∧
    (∀ k, ∃ t, R.nodes (.inr ⟨e,k⟩) = W.nodes (.inr ⟨f,t⟩))
  copy : ∃ p l, WallRegion.Placed i j (s := g) (r := h) p l ∧
    Set.range R.nodes = Set.range (W.nodes ∘ WallRegion.node W.d p l) ∧
    Set.range R.steps = Set.range (W.steps ∘ WallRegion.step W.d l) ∧
    outline R = (W.nodes ∘ WallRegion.node W.d p l) '' rim (W.d ∘ l) ∧
    ∀ u, R.nodes (.inl u) = W.nodes (.inl (p u))
  stays : Stays W R

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Induced subdivision paths at the interior of a translated subwall -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Subdivision Wall Tracks WallRegion

variable {g h i j : ℕ} {p : Site g → Site h} {l : Wall.Link g → Wall.Link h}
    {D : Wall.Link h → ℕ} {M V : Type} {a b : M → V} {X : Set M}

private theorem neighbor_inside (place : Placed i j p l) {u : Site g} (inner : ¬ rimSite u)
    {v : Site h} (near : far 1 (p u) v) : v ∈ Set.range p := by
  have bounds := (wallPoints g).1 u
  have inside : Point g (col v - i) (row v - j) := by
    unfold far within close at near
    rw [place.column,place.level] at near
    unfold rimSite at inner
    unfold Point at bounds ⊢
    split <;> omega
  obtain ⟨w,x,y⟩ := (wallPoints g).2.1 _ _ inside
  refine ⟨w,(wallPoints h).2.2 _ _ ?_ ?_⟩
  · rw [place.column,x]
    unfold Point at inside
    omega
  rw [place.level,y]
  unfold Point at inside
  omega

private def OnLink (e : Wall.Link h) : Tracks.Mark D → Prop :=
  Sum.elim (fun v ↦ lo h e = v ∨ hi h e = v) (fun k ↦ k.1 = e)

private theorem on_link (k : Steps D) :
    OnLink k.1 (source (lo h) D k) ∧ OnLink k.1 (target (hi h) D k) := by
  constructor
  · unfold source
    cases k.2 using Fin.cases <;> simp [OnLink]
  unfold target
  cases k.2 using Fin.lastCases <;> simp [OnLink]

private theorem link_inside (place : Placed i j p l) {e : Wall.Link h}
    {v : Tracks.Mark (D ∘ l)} (inner : v ∉ rim (D ∘ l))
    (on : OnLink e (node D p l v)) : e ∈ Set.range l := by
  rcases v with u|⟨f,k⟩
  · change ¬ rimSite u at inner
    change lo h e = p u ∨ hi h e = p u at on
    have near := (wallSteps h _ _).mp ⟨e,rfl,rfl⟩
    apply (fill _ _ _ _ p l place).2
    · apply neighbor_inside place inner
      rcases on with eq|eq <;> rw [← eq] <;> unfold far within close <;> omega
    apply neighbor_inside place inner
    rcases on with eq|eq <;> rw [← eq] <;> unfold far within close <;> omega
  exact ⟨f,on⟩

private theorem step_inside (place : Placed i j p l) (W : Drawing a b X h)
    (k : Steps W.d) (v : Tracks.Mark (W.d ∘ l)) (inner : v ∉ rim (W.d ∘ l))
    (atNode : W.nodes (node W.d p l v) = a (W.steps k) ∨
      W.nodes (node W.d p l v) = b (W.steps k)) :
    k ∈ Set.range (step W.d l) := by
  have on : OnLink k.1 (node W.d p l v) := by
    obtain ⟨src,tgt⟩ := on_link k
    rcases W.reads k with ⟨left,right⟩ | ⟨right,left⟩ <;>
      rcases atNode with eq|eq <;> first | rw [left] at eq | rw [right] at eq
    all_goals rwa [W.vertices eq]
  have inc := link_inside place inner on
  rcases k with ⟨e,n⟩
  change e ∈ Set.range l at inc
  obtain ⟨f,rfl⟩ := inc
  exact ⟨⟨f,n⟩,rfl⟩

theorem translate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Clique Compass in
    open Interior Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (g i j : ℕ), 5 ≤ g → g%2 = 1 → 1 ≤ i → 1 ≤ j → i+2*g < 2*h → j+g < h →
        (i+j)%2 = 0 → ∃ R : Drawing a b X g, Aligned W R i j := by
  intro M V a b X h W g i j _ _ left bottom right top parity
  obtain ⟨p,l,placed⟩ := place h g i j left bottom right top parity
  obtain ⟨steps,nodes,src,tgt,_⟩ := WallRegion.restrict h g i j W.d p l placed
  let R : Drawing a b X g := {
    d := W.d ∘ l
    nodes := W.nodes ∘ node W.d p l
    steps := W.steps ∘ step W.d l
    vertices := W.vertices.comp nodes
    edges := W.edges.comp steps
    sub := fun k ↦ W.sub _
    reads := by
      intro k
      have read := W.reads (step W.d l k)
      rw [src,tgt] at read
      exact read }
  refine ⟨R,?_,?_,?_,?_,⟨p,l,placed,rfl,rfl,rfl,fun _ ↦ rfl⟩,?_⟩
  · rintro _ ⟨v,rfl⟩
    exact ⟨node W.d p l v,rfl⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨step W.d l k,rfl⟩
  · exact fun u ↦ ⟨p u,placed.column u,placed.level u,rfl⟩
  · intro e
    refine ⟨l e,?_,?_,?_,?_,fun k ↦ ⟨k,rfl⟩⟩ <;>
      simp only [placed.left,placed.right,placed.column,placed.level]
  rintro _ ⟨k,rfl⟩ hit
  have inc : k ∈ Set.range (step W.d l) := by
    rcases hit with ⟨⟨v,eq⟩,inner⟩|⟨⟨v,eq⟩,inner⟩
    · exact step_inside placed W k v (fun hv ↦ inner ⟨v,hv,eq⟩) (.inl eq)
    exact step_inside placed W k v (fun hv ↦ inner ⟨v,hv,eq⟩) (.inr eq)
  obtain ⟨t,rfl⟩ := inc
  rcases R.reads t with ⟨one,two⟩|⟨one,two⟩ <;> exact ⟨⟨_,one.symm⟩,⟨_,two.symm⟩⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # A maximal family of paths with separated tips -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def admissible (W : Drawing a b X h) {I : Type} (x : I → Tracks.Mark W.d)
    (d : ℕ) (z : Tracks.Mark W.d) :=
  inside (owner W.d z) d ∧ ∀ i, ¬ far d (owner W.d z) (owner W.d (x i))

structure Reserve (W : Drawing a b X h) (p : ℕ) where
  n : ℕ
  count : n ≤ p*p
  tip : Fin n × Bool → Tracks.Mark W.d
  path : Fin n → Set V
  support : Fin n → Set M
  spans : Spans W tip path (spacing p)
  thin : ∀ i, degree a b (support i) 2
  tied : ∀ i, Tied a b (support i) (path i)
  maximal : ∀ u v, admissible W tip (spacing p) u → admissible W tip (spacing p) v →
    ∀ S, Chord W u v S → (∀ i, Disjoint S (path i)) →
      far (spacing p) (owner W.d u) (owner W.d v)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Saturating a system of disjoint chords with separated ends -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks
open scoped Classical

variable {M V : Type} {a b : M → V} {X : Set M} {h n d : ℕ} {W : Drawing a b X h}
  {x : Fin n × Bool → Tracks.Mark W.d} {S : Fin n → Set V}

private theorem addChord (spans : Spans W x S d) {u v : Tracks.Mark W.d}
    (hu : admissible W x d u) (hv : admissible W x d v) {T : Set V} (chord : Chord W u v T)
    (dis : ∀ i, Disjoint T (S i)) (sep : ¬ far d (owner W.d u) (owner W.d v)) :
    ∃ (y : Fin (n+1) × Bool → Tracks.Mark W.d) (R : Fin (n+1) → Set V), Spans W y R d := by
  let z : Bool → Tracks.Mark W.d := fun b ↦ if b then v else u
  have ok (b) : admissible W x d (z b) := by cases b <;> [exact hu; exact hv]
  let y : Fin (n+1) × Bool → Tracks.Mark W.d :=
    fun i ↦ Fin.cons (α := fun _ ↦ Tracks.Mark W.d) (z i.2) (fun j ↦ x (j, i.2)) i.1
  let R : Fin (n+1) → Set V := Fin.cons T S
  have old (i : Fin n) (b) : y (i.succ, b) = x (i, b) := Fin.cons_succ ..
  have keep (i : Fin n) : R i.succ = S i := Fin.cons_succ ..
  refine ⟨y, R, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨i, b⟩
    cases i using Fin.cases with
    | zero => exact (ok b).1
    | succ i => rw [old]; exact spans.1.1 (i, b)
  · rintro ⟨i, b⟩ ⟨j, c⟩ near
    change far d (owner W.d (y (i, b))) (owner W.d (y (j, c))) at near
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        cases b <;> cases c
        · rfl
        · exact (sep near).elim
        · exact (sep ⟨near.1.symm, near.2.symm⟩).elim
        rfl
      | succ j =>
        rw [old] at near
        exact ((ok b).2 (j, c) near).elim
    | succ i =>
      rw [old] at near
      cases j using Fin.cases with
      | zero => exact ((ok c).2 (i, b) ⟨near.1.symm, near.2.symm⟩).elim
      | succ j =>
        rw [old] at near
        exact congrArg (Prod.map Fin.succ id) (spans.1.2 (i, b) (j, c) near)
  · intro i
    cases i using Fin.cases with
    | zero => exact chord
    | succ i => rw [old, old, keep]; exact spans.2.1 i
  intro i j ne
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ j => rw [keep]; exact dis j
  | succ i =>
    rw [keep]
    cases j using Fin.cases with
    | zero => exact (dis i).symm
    | succ j =>
      rw [keep]
      exact spans.2.2 (fun eq ↦ ne (congrArg Fin.succ eq))

/-- If shrinking the current family never gives a reserve, another separated
chord can be added to the shrunken family. -/
theorem saturate_of_paths (limit : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V I : Type} [Fintype I] (a b : M → V) (X : Set M)
      (h : ℕ) (W : Drawing a b X h) (p : ℕ) (x : I × Bool → Tracks.Mark W.d) (S : I → Set V),
      p*p ≤ Fintype.card I → 2*spacing p ≤ h → Spans W x S (spacing p) →
      HasMinor (graph a b) (Clique.gradient p))) (shrink : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} [Fintype V] (a b : M → V) (X : Set M) (S : Set V),
      Tied a b X S → ∀ u ∈ S, ∀ v ∈ S, ∃ (Y : Set M) (T : Set V),
        Y ⊆ X ∧ T ⊆ S ∧ u ∈ T ∧ v ∈ T ∧ Tied a b Y T ∧ degree a b Y 2)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M)
      (h : ℕ) (W : Drawing a b X h) (p : ℕ),
      DeviceClique.Lacks p (graph a b) → 2*spacing p ≤ h → Nonempty (Reserve W p) := by
  intro M V _ _ a b X h W p lacks size
  by_contra fail
  have build (n : ℕ) (bound : n ≤ p*p) :
      ∃ (x : Fin n × Bool → Tracks.Mark W.d) (S : Fin n → Set V), Spans W x S (spacing p) := by
    induction n with
    | zero =>
      refine ⟨fun i ↦ Fin.elim0 i.1, Fin.elim0, ⟨fun i ↦ Fin.elim0 i.1,
        fun i ↦ Fin.elim0 i.1⟩, fun i ↦ Fin.elim0 i, ?_⟩
      exact fun {i} ↦ Fin.elim0 i
    | succ n ih =>
      obtain ⟨x, S, spans⟩ := ih (by omega)
      choose Y T spec using fun i ↦ shrink a b Set.univ (S i) (spans.2.1 i).2.2.1
        _ (spans.2.1 i).1 _ (spans.2.1 i).2.1
      have small : Spans W x T (spacing p) := by
        refine ⟨spans.1, ?_, fun i j ne ↦ (spans.2.2 ne).mono (spec i).2.1 (spec j).2.1⟩
        intro i
        obtain ⟨sub, inc, left, right, tied, _⟩ := spec i
        exact ⟨left, right, tied.more sub, fun z hz ↦ (spans.2.1 i).2.2.2 z (inc hz)⟩
      by_contra stuck
      apply fail
      refine ⟨⟨n, by omega, x, T, Y, small, fun i ↦ (spec i).2.2.2.2.2,
        fun i ↦ (spec i).2.2.2.2.1, ?_⟩⟩
      intro u v hu hv R chord dis
      by_contra sep
      exact stuck (addChord small hu hv chord dis sep)
  obtain ⟨x, S, spans⟩ := build (p*p) le_rfl
  exact lacks.1 (limit a b X h W p x S (by simp) size spans)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Division by bounding the attachments of each bridge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def linkedTo (a b : M → V) (S : Set V) (v : V) :=
  ∃ u ∈ S, Adj a b Set.univ v u

def offWall (W : Drawing a b X h) (D : Set V) := (Set.range W.nodes ∪ D)ᶜ

def bridge (W : Drawing a b X h) (D : Set V) (u v : V) :=
  Adj a b (Set.range W.steps)ᶜ u v ∨
    ∃ S ⊆ offWall W D, Tied a b Set.univ S ∧ linkedTo a b S u ∧ linkedTo a b S v

def Divides (W : Drawing a b X h) (R : Drawing a b X g) (D : Set V) :=
  ∀ u ∈ core R, ∀ v ∈ Set.range W.nodes \ D, bridge W D u v → v ∈ Set.range R.nodes

def Confined (W : Drawing a b X h) (R : Drawing a b X g) (D : Set V) :=
  yard R D ∩ Set.range W.nodes ⊆ Set.range R.nodes

def Good (W : Drawing a b X h) (R : Drawing a b X g) (D : Set V) :=
  Disjoint (Set.range R.nodes) D ∧ Divides W R D ∧ ¬ Cross R (yard R D)

def DividingPair : Prop :=
  ∀ p, ∃ k : ℕ, ∀ r, ∃ s₀, ∀ s : ℕ, s₀ ≤ s → s%2 = 1 →
    ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M),
    Live (graph a b) → DeviceClique.Lacks p (graph a b) → ∀ W : Drawing a b X s,
    ∃ (D : Set V) (g : ℕ) (R : Fin 2 → Drawing a b X g),
      D.ncard ≤ k ∧ 5 ≤ g ∧ r < g ∧ g%2 = 1 ∧
      Disjoint (Set.range (R 0).nodes) (Set.range (R 1).nodes) ∧
      ∀ i, Set.range (R i).nodes ⊆ Set.range W.nodes ∧ Stays W (R i) ∧ Good W (R i) D

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # A connected exterior surrounding a translated wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def frame (h t g : ℕ) : Set (Site h) :=
  {v | col v ≤ t ∨ row v ≤ t ∨ t + 2*g < col v ∨ t + g < row v}

def shell (W : Drawing a b X h) (t g : ℕ) :=
  W.nodes '' (owner W.d ⁻¹' frame h t g)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Connecting the frame around a translated wall -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks GroupOptimization.DeltaModularIP.Shared.Wall Perimeter

private theorem frameTied {h t g : ℕ} (wide : 4 ≤ t) (room : t + g + 4 ≤ h) :
    BoxGrid.Tied (lo h) (hi h) (frame h t g) := by
  intro w step
  have strip (l r b d : ℕ) (bounds : 1 ≤ l ∧ l+3 ≤ r ∧ r ≤ 2*h ∧ 1 ≤ b ∧ b ≤ d ∧ d ≤ h)
      (side : r ≤ t ∨ d ≤ t ∨ t + 2*g < l ∨ t + g < b) :
      ∀ u ∈ box (col (r := h)) row l r b d, ∀ v ∈ box col row l r b d, w u = w v := by
    have sub : box (col (r := h)) row l r b d ⊆ frame h t g := by
      intro v hv
      simp only [box, frame, Set.mem_ofPred_eq] at hv ⊢
      omega
    exact rectTied h l r b d (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) w (fun e a z ↦ step e (sub a) (sub z))
  have left := strip 1 t 1 h (by omega) (by omega)
  have bottom := strip 1 (2*h) 1 t (by omega) (by omega)
  have right := strip (t+2*g+1) (2*h) 1 h (by omega) (by omega)
  have top := strip 1 (2*h) (t+g+1) h (by omega) (by omega)
  obtain ⟨sw, sx, sy⟩ := (wallPoints h).2.1 2 2 (by unfold Point; split_ifs <;> omega)
  obtain ⟨se, ex, ey⟩ := (wallPoints h).2.1 (2*h) 2 (by unfold Point; split_ifs <;> omega)
  obtain ⟨nw, nx, ny⟩ := (wallPoints h).2.1 2 h (by unfold Point; split_ifs <;> omega)
  have across : w se = w sw := by
    apply bottom <;> simp only [box, Set.mem_ofPred_eq] <;> omega
  have up : w nw = w sw := by
    apply left <;> simp only [box, Set.mem_ofPred_eq] <;> omega
  have same (v : Site h) (hv : v ∈ frame h t g) : w v = w sw := by
    obtain ⟨_, _, _, _, _⟩ := (wallPoints h).1 v
    rcases hv with side | side | side | side
    · apply left <;> simp only [box, Set.mem_ofPred_eq] <;> omega
    · apply bottom <;> simp only [box, Set.mem_ofPred_eq] <;> omega
    · refine (right v ?_ se ?_).trans across <;> simp only [box, Set.mem_ofPred_eq] <;> omega
    refine (top v ?_ nw ?_).trans up <;> simp only [box, Set.mem_ofPred_eq] <;> omega
  exact fun u hu v hv ↦ (same u hu).trans (same v hv).symm

theorem surround :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (t g : ℕ), 4 ≤ t → t + g + 4 ≤ h →
      Tied a b (Set.range W.steps) (shell W t g) ∧
        ∀ R : Drawing a b X g, Aligned W R t t → Disjoint (Set.range R.nodes) (shell W t g) := by
  intro M V a b X h W t g wide room
  have mem (z : Tracks.Mark W.d) : W.nodes z ∈ shell W t g ↔ owner W.d z ∈ frame h t g := by
    constructor
    · rintro ⟨y, hy, eq⟩
      exact W.vertices eq ▸ hy
    exact fun hz ↦ ⟨z, hz, rfl⟩
  constructor
  · let W' : Drawing a b (Set.range W.steps) h :=
      ⟨W.d, W.nodes, W.steps, W.vertices, W.edges, Set.mem_range_self, W.reads⟩
    exact liftTied W' _ (frame h t g) {i | lo h i ∈ frame h t g}
      (Set.image_subset_range _ _) (fun v ↦ mem (.inl v)) (fun i j ↦ mem (.inr ⟨i,j⟩))
      (fun _ l _ ↦ l) (fun _ l ↦ .inl l) (frameTied wide room)
  intro R aligned
  have out (v : Site g) (u : Site h) (x : col u = t + col v) (y : row u = t + row v) :
      u ∉ frame h t g := by
    have valid := (wallPoints g).1 v
    unfold Point at valid
    simp only [frame, Set.mem_ofPred_eq]
    omega
  apply Set.disjoint_left.mpr
  rintro _ ⟨v | ⟨e,k⟩, rfl⟩ inside
  · obtain ⟨u, x, y, eq⟩ := aligned.sites v
    rw [eq] at inside
    exact out v u x y ((mem _).mp inside)
  obtain ⟨f, x, y, _, _, matchNodes⟩ := aligned.links e
  obtain ⟨j, eq⟩ := matchNodes k
  rw [eq] at inside
  exact out _ _ x y ((mem _).mp inside)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # A region in which all bridge attachments are local -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

variable {p : ℕ}

def exterior (W : Drawing a b X h) (C : Reserve W p) (t g : ℕ) :=
  shell W t g ∪ ⋃ i, C.path i

def escapeDegree (p : ℕ) := 3 + p*p*2

def exteriorSize (p : ℕ) := quota (escapeDegree p) (p*p)

def Secure (W : Drawing a b X h) (B D : Set V) (d : ℕ) :=
  Disjoint B D ∧ ∀ x, W.nodes x ∈ B → ∀ y, W.nodes y ∉ D →
    bridge W D (W.nodes x) (W.nodes y) → far d (owner W.d x) (owner W.d y)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Coordinates and separated source rectangles -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def patch (W : Drawing a b X h) (i j g : ℕ) :=
  W.nodes '' (owner W.d ⁻¹' Perimeter.box col row (i+1) (i+2*g) (j+1) (j+g))

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Retaining a set of sites and some incident subdivided links -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def cloth (W : Drawing a b X h) (S : Set (Site h)) :=
  W.nodes '' {m | Sum.elim (· ∈ S) (fun k ↦ lo h k.1 ∈ S ∧ hi h k.1 ∈ S) m}

def pad (W : Drawing a b X h) (S : Set (Site h)) :=
  W.nodes '' {m | Sum.elim (· ∈ S) (fun k ↦ lo h k.1 ∈ S ∨ hi h k.1 ∈ S) m}

def anchorAt (W : Drawing a b X h) (m : Tracks.Mark W.d) (v : Site h) :=
  Sum.elim (· = v) (fun k ↦ lo h k.1 = v ∨ hi h k.1 = v) m

def rect (h l u y z : ℕ) := Perimeter.box (col (r := h)) row l u y z

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Retaining subdivided links by their endpoint sites -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks GroupOptimization.DeltaModularIP.Shared.Wall

private theorem mem_nodes {M V : Type} {a b : M → V} {X : Set M} {h : ℕ}
    (W : Drawing a b X h) (m : Tracks.Mark W.d) (S : Set (Tracks.Mark W.d)) :
    W.nodes m ∈ W.nodes '' S ↔ m ∈ S := by
  constructor
  · rintro ⟨n, hn, eq⟩
    exact W.vertices eq ▸ hn
  exact fun hm ↦ ⟨m, hm, rfl⟩

theorem clothTied :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (S : Set (Site h)), BoxGrid.Tied (lo h) (hi h) S →
      Tied a b Set.univ (cloth W S) ∧ Tied a b Set.univ (pad W S) := by
  intro M V a b X h W S tied
  constructor
  · exact (liftTied W (cloth W S) S {i | lo h i ∈ S ∧ hi h i ∈ S}
      (Set.image_subset_range _ _) (fun v ↦ mem_nodes W (.inl v) _)
      (fun i j ↦ mem_nodes W (.inr ⟨i,j⟩) _) (fun _ l r ↦ ⟨l, r⟩)
      (fun _ m ↦ .inl m.1) tied).more (Set.subset_univ X)
  exact (liftTied W (pad W S) S {i | lo h i ∈ S ∨ hi h i ∈ S}
    (Set.image_subset_range _ _) (fun v ↦ mem_nodes W (.inl v) _)
    (fun i j ↦ mem_nodes W (.inr ⟨i,j⟩) _) (fun _ l _ ↦ .inl l)
    (fun _ m ↦ m) tied).more (Set.subset_univ X)

theorem anchorRead :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (m : Tracks.Mark W.d),
      (∀ v, anchorAt W m v → far 1 (owner W.d m) v) ∧
      ∀ S, (W.nodes m ∈ cloth W S ↔ ∀ v, anchorAt W m v → v ∈ S) ∧
        (W.nodes m ∈ pad W S ↔ ∃ v, anchorAt W m v ∧ v ∈ S) := by
  intro M V a b X h W m
  constructor
  · intro v hv
    rcases m with u | ⟨i,j⟩
    · change u = v at hv
      subst v
      change far 1 u u
      unfold far within close
      omega
    change far 1 (lo h i) v
    change lo h i = v ∨ hi h i = v at hv
    have step := (wallSteps h _ _).mp ⟨i, rfl, rfl⟩
    rcases hv with rfl | rfl <;> unfold far within close <;> omega
  intro S
  unfold cloth pad
  rw [mem_nodes, mem_nodes]
  rcases m with u | ⟨i,j⟩
  · simp [anchorAt]
  change ((lo h i ∈ S ∧ hi h i ∈ S) ↔ ∀ v, lo h i = v ∨ hi h i = v → v ∈ S) ∧
    ((lo h i ∈ S ∨ hi h i ∈ S) ↔ ∃ v, (lo h i = v ∨ hi h i = v) ∧ v ∈ S)
  grind

theorem noTouch :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (S T : Set (Site h)), Disjoint S T → Disjoint (cloth W S) (pad W T) := by
  intro M V a b X h W S T dis
  apply Set.disjoint_left.mpr
  intro x left right
  obtain ⟨m, rfl⟩ := Set.image_subset_range _ _ left
  have anchors := (anchorRead a b X h W m).2
  obtain ⟨v, hv, vt⟩ := (anchors T).2.mp right
  exact Set.disjoint_left.mp dis ((anchors S).1.mp left v hv) vt

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Which sites and links belong to a translated test wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def test (h i j g : ℕ) : Set (Site h) :=
  {v | i < col v ∧ col v ≤ i+2*g ∧ j < row v ∧ row v ≤ j+g ∧
    ¬(col v = i+1 ∧ row v = j+1) ∧ ¬(col v = i+2*g ∧ row v = j+g)}

def centerBox (h i j g : ℕ) := rect h (i+3) (i+2*g-2) (j+2) (j+g-1)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Coordinates of a translated test wall, its core and its four ends -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open GroupOptimization.DeltaModularIP.Shared.Wall Tracks

private theorem testSites {h g i j : ℕ} {p : Site g → Site h} {l : Wall.Link g → Wall.Link h}
    (place : WallRegion.Placed i j p l) (odd : g%2 = 1) :
    Set.range p = test h i j g := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    have point := (wallPoints g).1 u
    simp only [test, Set.mem_ofPred_eq, place.column, place.level]
    simp only [Point, odd, one_ne_zero, ite_false] at point
    omega
  intro mem
  obtain ⟨u, x, y⟩ := (wallPoints g).2.1 (col v - i) (row v - j) (by
    simp only [test, Set.mem_ofPred_eq] at mem
    simp only [Point, odd, one_ne_zero, ite_false]
    omega)
  simp only [test, Set.mem_ofPred_eq] at mem
  exact ⟨u, (wallPoints h).2.2 _ _ (by rw [place.column]; omega) (by rw [place.level]; omega)⟩

/-- Internal subdivision vertices are retained precisely on links whose
two ends lie in the translated test set. -/
theorem testRange :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g), 5 ≤ g → g%2 = 1 → Aligned W R i j →
        Set.range R.nodes = cloth W (test h i j g) := by
  intro M V a b X h g i j W R _ odd align
  obtain ⟨p, l, placed, nodes, _⟩ := align.copy
  rw [nodes, ← testSites placed odd]
  apply Set.Subset.antisymm
  · rintro _ ⟨u | ⟨e, k⟩, rfl⟩
    · exact ⟨.inl (p u), Set.mem_range_self _, rfl⟩
    exact ⟨.inr ⟨l e, k⟩, ⟨⟨_, (placed.left e).symm⟩, ⟨_, (placed.right e).symm⟩⟩, rfl⟩
  rintro _ ⟨u | ⟨e, k⟩, mem, rfl⟩
  · obtain ⟨v, rfl⟩ := (show u ∈ Set.range p from mem)
    exact ⟨.inl v, rfl⟩
  change lo h e ∈ Set.range p ∧ hi h e ∈ Set.range p at mem
  obtain ⟨f, rfl⟩ := (WallRegion.fill h g i j p l placed).2 e mem.1 mem.2
  exact ⟨.inr ⟨f, k⟩, rfl⟩

theorem coreAnchors :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g), 5 ≤ g → g%2 = 1 → Aligned W R i j →
        core R ⊆ pad W (centerBox h i j g) := by
  intro M V a b X h g i j W R high _ align v mem
  obtain ⟨u | ⟨e, k⟩, rfl⟩ := mem.1
  · have interior : ¬ rimSite u := fun r ↦ mem.2 ⟨.inl u, r, rfl⟩
    obtain ⟨z, x, y, eq⟩ := align.sites u
    refine ⟨.inl z, ?_, eq.symm⟩
    change z ∈ centerBox h i j g
    have point := (wallPoints g).1 u
    unfold Point at point
    unfold rimSite at interior
    simp only [centerBox, rect, Perimeter.box, Set.mem_ofPred_eq]
    omega
  have interior : ¬ rimLink e := fun r ↦ mem.2 ⟨.inr ⟨e, k⟩, r, rfl⟩
  obtain ⟨f, x, y, x', y', matchNodes⟩ := align.links e
  obtain ⟨t, eq⟩ := matchNodes k
  refine ⟨.inr ⟨f, t⟩, ?_, eq.symm⟩
  change lo h f ∈ centerBox h i j g ∨ hi h f ∈ centerBox h i j g
  have low := (wallPoints g).1 (lo g e)
  have up := (wallPoints g).1 (hi g e)
  unfold Point at low up
  unfold rimLink at interior
  simp only [centerBox, rect, Perimeter.box, Set.mem_ofPred_eq]
  rcases (wallSteps g _ _).mp ⟨e, rfl, rfl⟩ with hor | vert <;> omega

theorem testEnds :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g), 5 ≤ g → g%2 = 1 → Aligned W R i j →
      ∀ k v, endPoint R k v ↔ ∃ u : Site h, W.nodes (.inl u) = v ∧
        col u = i + ![2,2*g,2*g-1,1] k ∧ row u = j + ![1,1,g,g] k := by
  intro M V a b X h g i j W R high odd align k v
  constructor
  · rintro ⟨u, ⟨x, y⟩, rfl⟩
    obtain ⟨z, cx, cy, eq⟩ := align.sites u
    exact ⟨z, eq.symm, by rw [cx, x], by rw [cy, y]⟩
  rintro ⟨z, rfl, x, y⟩
  obtain ⟨u, c, _⟩ := (corners g high odd).1 k
  obtain ⟨w, cx, cy, eq⟩ := align.sites u
  have same : w = z := (wallPoints h).2.2 _ _ (by rw [cx, c.1, x]) (by rw [cy, c.2, y])
  exact ⟨u, c, by rw [eq, same]⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Separated tests and the off-wall parts of their compasses -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def vents (W : Drawing a b X h) (D B : Set V) : Set V :=
  {v | ∃ S ⊆ offWall W D, Tied a b Set.univ S ∧ v ∈ S ∧ ∃ u ∈ B, linkedTo a b S u}

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Off-wall portions of confined compasses -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

theorem vents_disjoint {M V : Type} {a b : M → V} {X : Set M} {h : ℕ}
    (W : Drawing a b X h) (D B : Set V) :
    Disjoint (vents W D B) (Set.range W.nodes) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨S, off, _, mem, _⟩ wall
  exact off mem (.inl wall)

theorem ventYard :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g) (D : Set V), Grounded R D → Confined W R D →
      yard R D ⊆ Set.range R.nodes ∪ vents W D (Set.range R.nodes) := by
  intro M V a b X h g W R D ground confined
  rintro v (rim | inside)
  · exact .inl (Set.image_subset_range _ _ rim)
  obtain ⟨_, _, _, ⟨x, _, core⟩, _⟩ := show v ∈ room R D from inside
  refine ground.comp.tied.closed (Set.range R.nodes ∪ vents W D (Set.range R.nodes))
    (ground.comp.contains core) (.inl core.1) ?_ inside
  intro u _ fromU y hy edge
  by_cases wall : y ∈ Set.range W.nodes
  · exact .inl (confined ⟨.inr hy, wall⟩)
  have outside : y ∈ offWall W D := by
    rintro (onWall | deleted)
    · exact wall onWall
    exact ground.comp.within hy (.inl deleted)
  right
  rcases fromU with onR | ⟨S, off, tied, mem, z, hz, w, hw, link⟩
  · have single : Tied a b Set.univ {y} := by
      intro f _ i hi j hj
      rw [Set.mem_singleton_iff.mp hi, Set.mem_singleton_iff.mp hj]
    exact ⟨{y}, Set.singleton_subset_iff.mpr outside, single, rfl, u, onR, y, rfl, edge⟩
  exact ⟨insert y S, Set.insert_subset outside off, tied.adjoin mem edge,
    Set.mem_insert _ _, z, hz, w, .inr hw, link⟩

theorem ventGap :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (B D S T : Set V) (d : ℕ), Secure W B D d → S ⊆ B → T ⊆ B →
      S ⊆ Set.range W.nodes → T ⊆ Set.range W.nodes →
      (∀ x y, W.nodes x ∈ S → W.nodes y ∈ T → ¬far d (owner W.d x) (owner W.d y)) →
        Disjoint (vents W D S) (vents W D T) := by
  intro M V a b X h W B D S T d safe sb tb sw tw gap
  apply Set.disjoint_left.mpr
  rintro v ⟨P, pOff, pTied, vp, u, us, j, jp, uj⟩ ⟨Q, qOff, qTied, vq, w, wt, k, kq, wk⟩
  obtain ⟨x, rfl⟩ := sw us
  obtain ⟨y, rfl⟩ := tw wt
  apply gap x y us wt
  apply safe.2 x (sb us) y (Set.disjoint_left.mp safe.1 (tb wt))
  exact .inr ⟨P ∪ Q, Set.union_subset pOff qOff, pTied.merge qTied ⟨v, vp, vq⟩,
    ⟨j, .inl jp, uj⟩, ⟨k, .inr kq, wk⟩⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Crossings of a square inside a larger wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

structure Square (h x y w : ℕ) : Prop where
  left : 2 ≤ x
  top : 2 ≤ y
  right : x+w < 2*h
  bottom : y+w < h
  wide : 12 ≤ w

structure Fit (h x y w i j g d : ℕ) : Prop extends Square h x y w where
  smallX : x + 8 + d ≤ i
  smallY : y + 8 + d ≤ j
  bigX : i + 2*g + 8 + d ≤ x+w
  bigY : j + g + 8 + d ≤ y+w
  parity : (i+j)%2 = 0
  high : 5 ≤ g
  odd : g%2 = 1

def laneH (x y w : ℕ) (v : Site h) :=
  x ≤ col v + 1 ∧ col v ≤ x+w+1 ∧ y+2 ≤ row v ∧ row v + 2 ≤ y+w

def laneV (x y w : ℕ) (v : Site h) :=
  y ≤ row v + 1 ∧ row v ≤ y+w+1 ∧ x+2 ≤ col v ∧ col v + 2 ≤ x+w

def sideH (x y w : ℕ) (v : Site h) :=
  x ≤ col v ∧ col v ≤ x+w ∧ y+4 ≤ row v ∧ row v + 4 ≤ y+w

def sideV (x y w : ℕ) (v : Site h) :=
  y ≤ row v ∧ row v ≤ y+w ∧ x+4 ≤ col v ∧ col v + 4 ≤ x+w

structure Strand (W : Drawing a b X h) (E : Set V) (P : Site h → Prop)
    (f : Site h → ℕ) (l u : ℕ) (S : Set V) : Prop where
  tied : Tied a b Set.univ S
  uses : S ⊆ Set.range W.nodes ∪ E
  within : ∀ z, W.nodes z ∈ S → P (owner W.d z)
  start : ∃ v : Site h, f v = l ∧ W.nodes (.inl v) ∈ S
  finish : ∃ v : Site h, f v = u ∧ W.nodes (.inl v) ∈ S

def Tile (W : Drawing a b X h) (E : Set V) (x y w : ℕ) :=
  ∃ H K : Set V, Disjoint H K ∧ Strand W E (laneH x y w) col x (x+w) H ∧
    Strand W E (laneV x y w) row y (y+w) K

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Extending horizontal and vertical connections into the next gap -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def gapH (h x y w : ℕ) := rect h (x+w) (x+w+4) (y+2) (y+w-2)
def gapV (h x y w : ℕ) := rect h (x+2) (x+w-2) (y+w) (y+w+4)

structure Cell (W : Drawing a b X h) (E : Set V) (x y w : ℕ) (A B F : Set V) : Prop where
  separate : Disjoint A B
  across : Tied a b Set.univ A
  along : Tied a b Set.univ B
  joins : Contacts a b F A B
  ordinary : F ⊆ Set.range W.nodes
  support : A ∪ B ⊆ Set.range W.nodes ∪ E
  bounds : ∀ z, W.nodes z ∈ F → owner W.d z ∈ rect h x (x+w) y (y+w)
  rowSpan : ∀ z, W.nodes z ∈ A → let u := owner W.d z
              x ≤ col u + 1 ∧ col u ≤ x+w+4 ∧ y+2 ≤ row u ∧ row u + 2 ≤ y+w
  colSpan : ∀ z, W.nodes z ∈ B → let u := owner W.d z
              y ≤ row u + 1 ∧ row u ≤ y+w+4 ∧ x+2 ≤ col u ∧ col u + 2 ≤ x+w
  firstH : ∃ u : Site h, col u = x ∧ W.nodes (.inl u) ∈ A
  firstV : ∃ u : Site h, row u = y ∧ W.nodes (.inl u) ∈ B
  nextH : cloth W (gapH h x y w) ⊆ A
  nextV : cloth W (gapV h x y w) ⊆ B

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Routing rows and columns of a square array of tiles -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def Lineup {p : ℕ} (x : Fin p → ℕ) (w : ℕ) :=
  (∀ i j : Fin p, i < j → x i + w + 4 ≤ x j) ∧
  (∀ i j : Fin p, i.val + 1 = j.val → x j = x i + w + 4)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Combining the rows and columns of a tile array -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

private theorem sameIndex {p w : ℕ} {x : Fin p → ℕ} (arr : Lineup x w) {i j : Fin p}
    (left : x i ≤ x j + w + 3) (right : x j ≤ x i + w + 3) : i = j := by
  rcases lt_trichotomy i j with lt | eq | lt
  · have := arr.1 i j lt
    omega
  · exact eq
  have := arr.1 j i lt
  omega

theorem tiledClique_of_cells (extend : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (E : Set V) (x y w : ℕ), Square h x y w → x+w+4 < 2*h → y+w+4 < h →
      Tile W E x y w → ∃ A B F, Cell W E x y w A B F)) (touch : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (E E' : Set V) (x y u v w : ℕ) (A B F A' B' F' : Set V),
      Cell W E x y w A B F → Cell W E' u v w A' B' F' →
      (u = x+w+4 → v = y → (A ∩ A').Nonempty) ∧
      (v = y+w+4 → u = x → (B ∩ B').Nonempty)))
    (link : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (p : ℕ) (R : Fin p → Set V),
      (∀ i, Tied a b Set.univ (R i)) →
      (∀ i j : Fin p, i.val + 1 = j.val → (R i ∩ R j).Nonempty) →
        Tied a b Set.univ (⋃ i, R i))) (make : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (p : ℕ) (R C : Fin p → Set V) (F : Requests p → Set V),
      (∀ i, Tied a b Set.univ (R i)) → (∀ i, Tied a b Set.univ (C i)) →
      Pairwise (fun i j ↦ Disjoint (R i) (R j)) → Pairwise (fun i j ↦ Disjoint (C i) (C j)) →
      (∀ i j, Disjoint (R i) (C j)) → Pairwise (fun i j ↦ Disjoint (F i) (F j)) →
      (∀ i, Contacts a b (F i) (R i.1) (C i.2)) →
      (∀ i j, i.1 ≠ j → Disjoint (F i) (R j)) →
      (∀ i j, i.2 ≠ j → Disjoint (F i) (C j)) →
        HasMinor (graph a b) (Clique.gradient p))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (p w : ℕ) (x y : Fin p → ℕ) (E : Requests p → Set V),
      Lineup x w → Lineup y w → Pairwise (fun i j ↦ Disjoint (E i) (E j)) →
      (∀ i : Requests p, Square h (x i.2) (y i.1) w ∧ x i.2+w+4 < 2*h ∧
        y i.1+w+4 < h ∧ Tile W (E i) (x i.2) (y i.1) w) →
          HasMinor (graph a b) (Clique.gradient p) := by
  intro M V a b X h W p w x y E cols rows off tiles
  choose A B F cell using fun i : Requests p ↦
    extend a b X h W (E i) (x i.2) (y i.1) w (tiles i).1 (tiles i).2.1
      (tiles i).2.2.1 (tiles i).2.2.2
  let R (i : Fin p) := ⋃ j, A (i,j)
  let C (j : Fin p) := ⋃ i, B (i,j)
  have common (i j : Requests p) (v : V) (hi : v ∈ A i ∪ B i) (hj : v ∈ A j ∪ B j) :
      i = j ∨ v ∈ Set.range W.nodes := by
    by_cases eq : i = j
    · exact .inl eq
    right
    by_contra outside
    exact Set.disjoint_left.mp (off eq) (((cell i).support hi).resolve_left outside)
      (((cell j).support hj).resolve_left outside)
  have rowRow (i j : Requests p) (v : V) (hi : v ∈ A i) (hj : v ∈ A j) : i.1 = j.1 := by
    rcases common i j v (.inl hi) (.inl hj) with rfl | ⟨z, rfl⟩
    · rfl
    have l := (cell i).rowSpan z hi
    have r := (cell j).rowSpan z hj
    apply sameIndex rows <;> omega
  have colCol (i j : Requests p) (v : V) (hi : v ∈ B i) (hj : v ∈ B j) : i.2 = j.2 := by
    rcases common i j v (.inr hi) (.inr hj) with rfl | ⟨z, rfl⟩
    · rfl
    have l := (cell i).colSpan z hi
    have r := (cell j).colSpan z hj
    apply sameIndex cols <;> omega
  have rowCol (i j : Requests p) (v : V) (hi : v ∈ A i) (hj : v ∈ B j) : False := by
    have eq : i = j := by
      rcases common i j v (.inl hi) (.inr hj) with eq | ⟨z, rfl⟩
      · exact eq
      have l := (cell i).rowSpan z hi
      have r := (cell j).colSpan z hj
      exact Prod.ext (sameIndex rows (by omega) (by omega)) (sameIndex cols (by omega) (by omega))
    subst j
    exact Set.disjoint_left.mp (cell i).separate hi hj
  refine make a b p R C F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    apply link a b p (fun j ↦ A (i,j)) (fun j ↦ (cell (i,j)).across)
    intro j k next
    exact (touch a b X h W _ _ _ _ _ _ _ _ _ _ _ _ _
      (cell (i,j)) (cell (i,k))).1 (cols.2 j k next) rfl
  · intro j
    apply link a b p (fun i ↦ B (i,j)) (fun i ↦ (cell (i,j)).along)
    intro i k next
    exact (touch a b X h W _ _ _ _ _ _ _ _ _ _ _ _ _
      (cell (i,j)) (cell (k,j))).2 (rows.2 i k next) rfl
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hv'
    exact ne (rowRow (i,k) (j,l) v hk hl)
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hv'
    exact ne (colCol (k,i) (l,j) v hk hl)
  · intro i j
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hv'
    exact rowCol (i,k) (l,j) v hk hl
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨z, rfl⟩ := (cell i).ordinary hv
    have l := (cell i).bounds z hv
    have r := (cell j).bounds z hv'
    simp only [rect, Perimeter.box, Set.mem_ofPred_eq] at l r
    exact ne (Prod.ext (sameIndex rows (by omega) (by omega)) (sameIndex cols (by omega) (by omega)))
  · intro i
    obtain ⟨tied, ⟨u, uf, ua⟩, ⟨v, vf, vb⟩⟩ := (cell i).joins
    exact ⟨tied, ⟨u, uf, Set.mem_iUnion.mpr ⟨i.2, ua⟩⟩,
      ⟨v, vf, Set.mem_iUnion.mpr ⟨i.1, vb⟩⟩⟩
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨z, rfl⟩ := (cell i).ordinary hv
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv'
    have l := (cell i).bounds z hv
    have r := (cell (j,k)).rowSpan z hk
    dsimp only at r
    simp only [rect, Perimeter.box, Set.mem_ofPred_eq] at l
    exact ne (sameIndex rows (by omega) (by omega))
  intro i j ne
  refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
  obtain ⟨z, rfl⟩ := (cell i).ordinary hv
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv'
  have l := (cell i).bounds z hv
  have r := (cell (k,j)).colSpan z hk
  dsimp only at r
  simp only [rect, Perimeter.box, Set.mem_ofPred_eq] at l
  exact ne (sameIndex cols (by omega) (by omega))

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Two arrays of well-separated test walls inside one protected patch -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

structure TestArray {p : ℕ} (h g d t l w : ℕ) (x y : Fin p → ℕ) : Prop where
  horizontal : Lineup x w
  vertical : Lineup y w
  fits : ∀ r c, Fit h (x c) (y r) w (x c + 8 + d) (y r + 8 + d) g d
  coverX : ∀ c, t ≤ x c ∧ x c + w + 4 ≤ t + 2*l
  coverY : ∀ r, t ≤ y r ∧ y r + w + 4 ≤ t + l

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Selecting a region inside the retained edges -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

theorem select :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    ∀ Q : Geometry, ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V)
      (X F : Set M) (D A P : Set V) (h r : ℕ),
      Zone a b X D A P → Carries (@Q) a b D A P r → D.ncard ≤ h →
        Disjoint A (vertices a b Fᶜ) → Selected (@Q) (graph a b) F h r := by
  intro Q M V _ _ a b X F D A P h r zone carries size dis
  obtain ⟨K,inst,j,inj,ends,inside,geometry⟩ := carries
  have mem (k : K) : j k ∈ F := by
    by_contra out
    rcases (ends k).1 with left | right
    · exact Set.disjoint_left.mp dis left (.inl ⟨_,out,rfl⟩)
    exact Set.disjoint_left.mp dis right (.inr ⟨_,out,rfl⟩)
  let l : K → F := fun k ↦ ⟨j k,mem k⟩
  refine ⟨K,V,inst,inferInstance,a,b,l,A,P,D,rfl,?_,size,geometry⟩
  exact ⟨fun _ _ eq ↦ inj (congrArg Subtype.val eq),zone.clear,zone.boundary,
    fun k ↦ (ends k).2.1,fun k ↦ (ends k).2.2,inside⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Simple walks in a tied vertex set -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Relations Function
open scoped Classical

variable {M V : Type} {a b : M → V} {X : Set M} {S : Set V} {x u v : V}

private def Reach (a b : M → V) (X : Set M) (S : Set V) (x u : V) :=
  ∃ (n : ℕ) (p : Fin (n+1) → V),
    Walk a b X p ∧ p 0 = x ∧ p (Fin.last n) = u ∧ Set.range p ⊆ S

private theorem advance (path : Reach a b X S x u) (hv : v ∈ S)
    (adj : Adj a b X u v) : Reach a b X S x v := by
  obtain ⟨n,p,⟨inj,edges⟩,first,rfl,sub⟩ := path
  by_cases visited : v ∈ Set.range p
  · obtain ⟨j,rfl⟩ := visited
    let q := fun i : Fin (j.val+1) ↦ (⟨i.val,by omega⟩ : Fin (n+1))
    have mono : Injective q := fun _ _ eq ↦ Fin.ext (congrArg (fun i : Fin (n+1) ↦ i.val) eq)
    refine ⟨j.val,p ∘ q,⟨inj.comp mono,?_⟩,first,rfl,?_⟩
    · exact fun k ↦ edges ⟨k.val,by omega⟩
    rintro _ ⟨k,rfl⟩
    exact sub ⟨q k,rfl⟩
  let q : Fin (n+1+1) → V := Fin.snoc p v
  have old (k : Fin (n+1)) : q k.castSucc = p k := Fin.snoc_castSucc ..
  have last : q (Fin.last (n+1)) = v := Fin.snoc_last ..
  refine ⟨n+1,q,⟨?_,?_⟩,(old 0).trans first,last,?_⟩
  · intro i j eq
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j => exact (visited ⟨j,(old j).symm.trans (eq.symm.trans last)⟩).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact (visited ⟨i,(old i).symm.trans (eq.trans last)⟩).elim
      | cast j => exact congrArg Fin.castSucc (inj ((old i).symm.trans (eq.trans (old j))))
  · intro i
    cases i using Fin.lastCases with
    | last =>
      change Adj a b X (q (Fin.last n).castSucc) (q (Fin.last (n+1)))
      rwa [old,last]
    | cast i =>
      change Adj a b X (q i.castSucc.castSucc) (q i.succ.castSucc)
      rw [old,old]
      exact edges i
  rintro _ ⟨i,rfl⟩
  cases i using Fin.lastCases with
  | last => rwa [last]
  | cast i => exact sub ⟨i,(old i).symm⟩

theorem travel :
    open Finset Matrix Module Binary Cap Saturation in
    open WallRegion Clique Compass in
    open Interior Subdivision Grid Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (S : Set V), Tied a b X S →
      ∀ x ∈ S, ∀ y ∈ S, ∃ (n : ℕ) (p : Fin (n+1) → V),
        Walk a b X p ∧ p 0 = x ∧ p (Fin.last n) = y ∧ Set.range p ⊆ S := by
  intro M V a b X S tied x hx y hy
  have here : Reach a b X S x x := by
    refine ⟨0,fun _ ↦ x,⟨fun _ _ _ ↦ by omega,fun i ↦ Fin.elim0 i⟩,rfl,rfl,?_⟩
    rintro _ ⟨_,rfl⟩
    exact hx
  let w : Bits V := fun u ↦ if Reach a b X S x u then 1 else 0
  have constant (u) (hu : u ∈ S) (v) (hv : v ∈ S) (adj : Adj a b X u v) : w u = w v := by
    have rev : Adj a b X v u := by
      obtain ⟨e,he,h⟩ := adj
      exact ⟨e,he,h.symm⟩
    have iff : Reach a b X S x u ↔ Reach a b X S x v :=
      ⟨fun path ↦ advance path hv adj,fun path ↦ advance path hu rev⟩
    simp only [w,iff]
  have same := tied w constant x hx y hy
  by_contra miss
  change ¬ Reach a b X S x y at miss
  simp [w,here,miss] at same

theorem traceWalk :
    open Finset Matrix Module Binary Cap Saturation in
    open WallRegion Clique Compass in
    open Interior Subdivision Grid Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (n : ℕ) (p : Fin (n+1) → V),
      Walk a b X p → ∀ i j : Fin (n+1), i ≤ j →
        Tied a b X (p '' Set.Icc i j) := by
  intro M V a b X n p walk i j _ w step
  have same (k : Fin (n+1)) (hk : k ∈ Set.Icc i j) : w (p i) = w (p k) := by
    induction k using Fin.induction with
    | zero => rw [show i = 0 from le_antisymm hk.1 (Fin.zero_le _)]
    | succ k ih =>
      by_cases eq : i = k.succ
      · rw [eq]
      have prev : k.castSucc ∈ Set.Icc i j := by
        obtain ⟨lo,hi⟩ := hk
        have succ := Fin.val_succ k
        have cast := Fin.val_castSucc k
        exact ⟨by omega,by omega⟩
      exact (ih prev).trans (step _ ⟨_,prev,rfl⟩ _ ⟨_,hk,rfl⟩ (walk.2 k))
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  exact (same u hu).symm.trans (same v hv)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # A common vertex of the separated shores meets the belt -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Relations WallRegion Clique
open scoped Classical

variable {M V : Type} {a b : M → V} {X : Set M} {v : V}

private theorem other_end (live : Live (graph a b)) (hv : v ∈ vertices a b X) :
    ∃ e ∈ X, ∃ u ∈ vertices a b Set.univ, u ≠ v ∧
      ∀ p, cuts a b p e = p v + p u := by
  have different (e : M) : a e ≠ b e := by
    obtain ⟨_,⟨p,rfl⟩,nz⟩ := live e
    intro eq
    apply nz
    change p (a e) + p (b e) = 0
    rw [eq,CharTwo.add_self_eq_zero]
  rcases hv with ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩
  · exact ⟨e,he,b e,.inr ⟨e,Set.mem_univ _,rfl⟩,(different e).symm,fun _ ↦ rfl⟩
  exact ⟨e,he,a e,.inl ⟨e,Set.mem_univ _,rfl⟩,different e,fun p ↦ add_comm (p (a e)) _⟩

theorem crossing_of_robust (conn : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Compass in
    ∀ {M V : Type} (a b : M → V) (X : Set M),
      Together (graph a b) X X → ∀ D, (vertices a b X ∩ D).Subsingleton → Linked a b X D)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Compass in
    ∀ {M V : Type} (a b : M → V) (I O B : Set M),
      Live (graph a b) → Together (graph a b) Set.univ Set.univ →
      Disjoint I O → I ∪ O = Bᶜ → Splits (graph a b) I O →
      vertices a b I ∩ vertices a b O ⊆ vertices a b B := by
  intro M V a b I O B live whole dis cover split v hv
  by_contra away
  obtain ⟨i,hi,u,hu,nu,readI⟩ := other_end live hv.1
  obtain ⟨j,hj,w,hw,nw,readO⟩ := other_end live hv.2
  let p : Bits V := Pi.single v 1
  have vanishes (e : M) (na : a e ≠ v) (nb : b e ≠ v) : cuts a b p e = 0 := by
    change p (a e) + p (b e) = 0
    simp [p,Pi.single_eq_of_ne na,Pi.single_eq_of_ne nb]
  have support : ∀ e ∉ I ∪ O, cuts a b p e = 0 := by
    rw [cover]
    intro e he
    have mem := not_not.mp (show ¬ e ∉ B from he)
    exact vanishes e (fun eq ↦ away (.inl ⟨e,mem,eq⟩)) (fun eq ↦ away (.inr ⟨e,mem,eq⟩))
  obtain ⟨q,eq⟩ := split _ ⟨p,rfl⟩ support
  have flat : ∀ e ∈ (Set.univ : Set M), a e ∉ ({v} : Set V) → b e ∉ ({v} : Set V) →
      q (a e) = q (b e) := by
    intro e _ na nb
    have zero : q (a e) + q (b e) = 0 := by
      refine (congrFun eq e).trans ?_
      by_cases h : e ∈ I
      · exact (Set.indicator_of_mem h _).trans (vanishes e na nb)
      exact Set.indicator_of_notMem h _
    exact add_right_cancel (zero.trans (CharTwo.add_self_eq_zero _).symm)
  have same := conn a b _ whole {v}
    (fun _ h _ k ↦ (Set.mem_singleton_iff.mp h.2).trans (Set.mem_singleton_iff.mp k.2).symm)
    q flat u hu nu w hw nw
  have left := congrFun eq i
  have right := congrFun eq j
  rw [Set.indicator_of_mem hi,readI,readI,same] at left
  rw [Set.indicator_of_notMem (Set.disjoint_right.mp dis hj),readO] at right
  rw [right] at left
  simp [p,Pi.single_eq_of_ne nu] at left

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Vertex connectivity of a graphical list after one deletion -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Relations WallRegion Clique
open scoped Classical

theorem robust :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Compass in
    ∀ {M V : Type} (a b : M → V) (X : Set M),
      Together (graph a b) X X → ∀ D, (vertices a b X ∩ D).Subsingleton → Linked a b X D := by
  intro M V a b X together D small w step u hu out v hv away
  let A := {z | z ∉ D ∧ w z = w u}
  let S := {e | a e ∈ A ∨ b e ∈ A}
  have first : ∃ e ∈ X, e ∈ S := by
    rcases hu with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
    · exact ⟨e,he,.inl ⟨out,rfl⟩⟩
    exact ⟨e,he,.inr ⟨out,rfl⟩⟩
  have both (e : M) (he : e ∈ X) (hit : e ∈ S) :
      (a e ∉ D → a e ∈ A) ∧ (b e ∉ D → b e ∈ A) := by
    rcases hit with h|h
    · exact ⟨fun _ ↦ h,fun n ↦ ⟨n,(step e he h.1 n).symm.trans h.2⟩⟩
    exact ⟨fun n ↦ ⟨n,(step e he n h.1).trans h.2⟩,fun _ ↦ h⟩
  have mask : Mask (graph a b) X S := by
    rintro _ ⟨p,rfl⟩
    -- Normalize at the unique deleted vertex incident to the list, if present.
    obtain ⟨c,base⟩ : ∃ c : ZMod 2, ∀ z ∈ vertices a b X, z ∈ D → p z = c := by
      rcases (vertices a b X ∩ D).eq_empty_or_nonempty with empty|⟨z,hz⟩
      · exact ⟨0,fun y hy d ↦ (Set.notMem_empty y (empty ▸ ⟨hy,d⟩)).elim⟩
      exact ⟨p z,fun y hy d ↦ congrArg p (small ⟨hy,d⟩ hz)⟩
    let q := A.indicator (fun z ↦ p z + c)
    have norm (z) (hz : z ∈ vertices a b X) (keep : z ∉ D → z ∈ A) : q z = p z + c := by
      by_cases d : z ∈ D
      · have miss : z ∉ A := fun h ↦ h.1 d
        rw [base z hz d,CharTwo.add_self_eq_zero]
        exact Set.indicator_of_notMem miss _
      exact Set.indicator_of_mem (keep d) _
    refine ⟨_,⟨q,rfl⟩,?_⟩
    intro e he
    by_cases hit : e ∈ S
    · rw [Set.indicator_of_mem hit]
      change q (a e) + q (b e) = p (a e) + p (b e)
      rw [norm _ (.inl ⟨e,he,rfl⟩) (both e he hit).1,
        norm _ (.inr ⟨e,he,rfl⟩) (both e he hit).2,
        add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    rw [Set.indicator_of_notMem hit]
    change q (a e) + q (b e) = 0
    have left : a e ∉ A := fun h ↦ hit (.inl h)
    have right : b e ∉ A := fun h ↦ hit (.inr h)
    simp [q,left,right]
  have all : X ⊆ S := (together.2 S mask).resolve_right (by
    obtain ⟨e,he,hit⟩ := first
    exact fun sub ↦ sub he hit)
  rcases hv with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
  · exact ((both e he (all he)).1 away).2.symm
  exact ((both e he (all he)).2 away).2.symm

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Common vertices of independent connected edge sets -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Relations Clique
open scoped Classical

theorem joint :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallRegion Compass in
    ∀ {M V : Type} (a b : M → V) (X Y : Set M),
      Linked a b X ∅ → Linked a b Y ∅ → WallRegion.Apart (graph a b) X Y →
      (vertices a b X ∩ vertices a b Y).Subsingleton := by
  intro M V a b X Y left right apart u hu v hv
  by_contra ne
  let w : Bits V := Pi.single u 1
  obtain ⟨_,⟨p,rfl⟩,matchX,flatY⟩ := apart (cuts a b w) ⟨w,rfl⟩
  have py : p u = p v := by
    refine right p ?_ u hu.2 (by simp) v hv.2 (by simp)
    intro e he _ _
    exact (by decide : ∀ i j : ZMod 2, i+j = 0 → i = j) _ _ (flatY e he)
  have px : (p-w) u = (p-w) v := by
    refine left (p-w) ?_ u hu.1 (by simp) v hv.1 (by simp)
    intro e he _ _
    exact (by decide : ∀ i j k l : ZMod 2, i+j = k+l → i-k = j-l)
      (p (a e)) (p (b e)) (w (a e)) (w (b e)) (matchX e he)
  simp [Pi.sub_apply,w,py,Ne.symm ne] at px

theorem survives :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallRegion Compass in
    ∀ {V : Type} [Fintype V] (n : ℕ) (B : Fin n → Set V) (D : Set V),
      D.ncard * D.ncard < n → (∀ i j, i ≠ j → (B i ∩ B j).Subsingleton) →
        ∃ i, (B i ∩ D).Subsingleton := by
  intro V _ n B D few separate
  by_contra no
  have pair (i) : ∃ p : D × D, p.1.val ∈ B i ∧ p.2.val ∈ B i ∧ p.1.val ≠ p.2.val := by
    by_contra miss
    apply no
    refine ⟨i,?_⟩
    intro x hx y hy
    exact Classical.byContradiction fun ne ↦
      miss ⟨(⟨x,hx.2⟩,⟨y,hy.2⟩),hx.1,hy.1,ne⟩
  choose p first second diff using pair
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    apply diff i
    apply separate i j ne
    · exact ⟨first i,by rw [eq]; exact first j⟩
    exact ⟨second i,by rw [eq]; exact second j⟩
  have bound := Nat.card_le_card_of_injective p inj
  rw [Nat.card_fin,Nat.card_prod,Nat.card_coe_set_eq] at bound
  exact few.not_ge bound

end GroupOptimization.DeltaModularIP.Shared.WallGraph
