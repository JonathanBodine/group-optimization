import GroupOptimization.DeltaModularIP.Shared.Rectangle.Clean

/-! # Levels from an ordered family of connected separators -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fences

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Terrace

variable {E V I J : Type} {h n m k r l i j : ℕ} {a b : E → V} {H : Set E}
  {A B C D X Y Z U S T : Set V} {R : ℕ → Set V} {o : V} {G : Scene E V}
  {f : V → ℕ} {P : ℕ → ℕ → Set V}

def seeds (X : Set V) (R : ℕ → Set V) (i : ℕ) :=
  X ∪ {v | ∃ j, 0 < j ∧ j < i ∧ v ∈ R j}

def later (Y : Set V) (R : ℕ → Set V) (l i : ℕ) :=
  Y ∪ {v | ∃ j, i < j ∧ j ≤ l ∧ v ∈ R j}

structure Chain (a b : E → V) (H : Set E) (U X Y : Set V) (R : ℕ → Set V) (l : ℕ) : Prop where
  low : X ⊆ U
  high : Y ⊆ U
  body : ∀ i, 0 < i → i ≤ l → R i ⊆ U ∧ (R i).Nonempty ∧ Tied a b H (R i)
  left : ∀ i, 0 < i → i ≤ l → Disjoint (seeds X R i) (R i)
  right : ∀ i, 0 < i → i ≤ l → Disjoint (later Y R l i) (R i)
  stop : ∀ i, 0 < i → i ≤ l → ∀ S ⊆ U, Tied a b H S → Disjoint S (R i) →
    (S ∩ seeds X R i).Nonempty → Disjoint S (later Y R l i)

def bank (a b : E → V) (H : Set E) (U X : Set V) (R : ℕ → Set V) (i : ℕ) :=
  sector a b H (U \ R i) (seeds X R i)

structure Levels (a b : E → V) (H : Set E) (U X Y : Set V) (f : V → ℕ) (l : ℕ) : Prop where
  route : Route a b H U f
  rows : Rows a b H U f l
  start : ∀ v ∈ X, f v = 0
  endAt : ∀ v ∈ Y, f v = l
  off : ∀ v ∉ U, f v = l
  buffer : ∀ v ∈ Y, ∀ w, Adj a b H v w → f w = l

end GroupOptimization.DeltaModularIP.Shared.Fences

end

/-! # The last parts of disjoint approaches to a grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fences

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Terrace

variable {E V I J : Type} {h n m k r l i j : ℕ} {a b : E → V} {H : Set E}
  {A B C D X Y Z U S T : Set V} {R : ℕ → Set V} {o : V} {G : Scene E V}
  {f : V → ℕ} {P : ℕ → ℕ → Set V}

structure Arrivals (a b : E → V) (H : Set E) (X Y : Set V)
    (t : Fin (n+1) → V) (P : Fin (n+1) → Set V) : Prop where
  dis : Pairwise fun i j ↦ Disjoint (P i) (P j)
  tied : ∀ i, Tied a b H (P i)
  low : ∀ i, (P i ∩ X).Nonempty
  endAt : ∀ i, t i ∈ P i ∩ Y
  last : ∀ i, P i ∩ Y ⊆ {t i}

def avoid (a b : E → V) (H : Set E) (Y T : Set V) :=
  induced a b H (Y \ T)ᶜ

def high (G : Scene E V) (f : V → ℕ) (l : ℕ) :=
  induced G.a G.b G.graph {w | l ≤ f w}

end GroupOptimization.DeltaModularIP.Shared.Fences

end

/-! # A sufficient arrangement of separators and top contacts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fences

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Terrace

variable {E V I J : Type} {h n m k r l i j : ℕ} {a b : E → V} {H : Set E}
  {A B C D X Y Z U S T : Set V} {R : ℕ → Set V} {o : V} {G : Scene E V}
  {f : V → ℕ} {P : ℕ → ℕ → Set V}

def pinned (P : ℕ → ℕ → Set V) (o : V) : Option (Grid.Vertex n) → Set V :=
  fun j ↦ Option.elim j {o} (fun i ↦ P i.1.val i.2.val)

structure Setup (G : Scene E V) (o : V) (X : Set V) (R : ℕ → Set V) (P : ℕ → ℕ → Set V)
    (n k : ℕ) : Prop where
  chain : Chain G.a G.b (Torso.ordinary G o) {o}ᶜ X (area P n) R (3*(n+1))
  rim : G.rim ⊆ insert o X
  width : Tiers.Square G.a G.b (Torso.ordinary G o) X k
  size : k ≤ n
  grid : Layout G.a G.b (Torso.ordinary G o) P n
  top : ∀ i, i ≤ n → ∃ w ∈ P i 0, Adj G.a G.b G.graph o w
  routes : ∃ (t : Fin (n+1) → V) (D : Fin (n+1) → Set V),
    Arrivals G.a G.b (Torso.ordinary G o) X (area P n) t D ∧
      ∀ i, t i ∈ P i.val 0

end GroupOptimization.DeltaModularIP.Shared.Fences

end

/-! # Numbering the layers between consecutive fences -/

namespace GroupOptimization.DeltaModularIP.Shared.Fences

open WallGraph Terrace

theorem number :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rooms in
    ∀ {V : Type} (D : ℕ → Set V) (l : ℕ),
      (∀ i, 0 < i → i < l → D i ⊆ D (i+1)) →
      ∃ f : V → ℕ, (∀ v, f v ≤ l) ∧ ∀ i, 0 < i → i ≤ l → ∀ v, f v < i ↔ v ∈ D i := by
  classical
  intro V D l next
  let out (v : V) (i : ℕ) := i = 0 ∨ v ∉ D i
  let f (v : V) := Nat.findGreatest (out v) l
  have bound (v) : f v ≤ l := Nat.findGreatest_le _
  refine ⟨f,bound,?_⟩
  intro i pos le v
  constructor
  · intro lt
    by_contra off
    exact lt.not_ge (Nat.le_findGreatest le (show out v i from Or.inr off))
  intro hit
  by_contra! ge
  have large : out v (f v) :=
    Nat.findGreatest_spec (Nat.zero_le l) (show out v 0 from Or.inl rfl)
  apply large.resolve_left (pos.trans_le ge).ne'
  have grow (j : ℕ) (ij : i ≤ j) (jl : j ≤ l) : v ∈ D j := by
    induction j, ij using Nat.le_induction with
    | base => exact hit
    | succ j hj ih => exact next j (pos.trans_le hj) jl (ih (by omega))
  exact grow _ ge (bound v)

theorem assign_of : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rooms in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {U X Y : Set V} {R : ℕ → Set V} {l : ℕ},
      Chain a b H U X Y R l → ∀ i, 0 < i → i ≤ l →
      let D := bank a b H U X R i
      seeds X R i ⊆ D ∧ D ⊆ U \ R i ∧ Disjoint D (later Y R l i) ∧
      (∀ x ∈ D, ∀ y ∈ U, Adj a b H x y → y ∈ D ∪ R i) ∧
      (i < l → D ∪ R i ⊆ bank a b H U X R (i+1))) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rooms in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {U X Y : Set V} {R : ℕ → Set V} {l : ℕ},
      Chain a b H U X Y R l → ∀ i, 0 < i → i < l →
      let B := bank a b H U X R (i+1) \ bank a b H U X R i
      B.Nonempty ∧ Tied a b H B) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rooms in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {U X Y : Set V} {R : ℕ → Set V} {l : ℕ},
      Chain a b H U X Y R l → 0 < l → vertices a b H ⊆ U →
      ∃ f, Levels a b H U X Y f l) := by
  intro banks diff E V a b H U X Y R l chain pos inside
  let D := bank a b H U X R
  have step (i) (hi : 0 < i) (il : i < l) : D i ∪ R i ⊆ D (i+1) :=
    (banks chain i hi il.le).2.2.2.2 il
  obtain ⟨f,bound,mem⟩ := number D l (fun i hi il ↦ Set.subset_union_left.trans (step i hi il))
  have rise (x y : V) (hy : y ∈ U) (adj : Adj a b H x y) : f y ≤ f x + 1 := by
    by_cases lt : f x + 1 < l
    · have hx := (mem (f x+1) (by omega) lt.le x).mp (by omega)
      have move := (banks chain _ (by omega : 0 < f x+1) lt.le).2.2.2.1 x hx y hy adj
      exact Nat.le_of_lt_succ ((mem _ (by omega) lt y).mpr (step _ (by omega) lt move))
    exact (bound y).trans (le_of_not_gt lt)
  have live (e) (he : e ∈ H) : a e ∈ U ∧ b e ∈ U :=
    ⟨inside (.inl ⟨e,he,rfl⟩),inside (.inr ⟨e,he,rfl⟩)⟩
  obtain ⟨_,within,dis,move,_⟩ := banks chain l pos le_rfl
  have full (x) (off : x ∉ D l) : f x = l :=
    le_antisymm (bound x) (le_of_not_gt (fun lt ↦ off ((mem l pos le_rfl x).mp lt)))
  refine ⟨f,⟨live,?_⟩,?_,?_,?_,?_,?_⟩
  · intro e he
    exact ⟨rise _ _ (live e he).1 ⟨e,he,.inr ⟨rfl,rfl⟩⟩,
      rise _ _ (live e he).2 ⟨e,he,.inl ⟨rfl,rfl⟩⟩⟩
  · intro i hi il
    have eq : slice U f i = D (i+1) \ D i := by
      ext x
      constructor
      · rintro ⟨_,eq⟩
        exact ⟨(mem (i+1) (by omega) il x).mp (by omega),
          fun h ↦ (show ¬ f x < i by omega) ((mem i hi il.le x).mpr h)⟩
      rintro ⟨hx,off⟩
      have low := (mem (i+1) (by omega) il x).mpr hx
      have high := mt (mem i hi il.le x).mp off
      exact ⟨((banks chain (i+1) (by omega) il).2.1 hx).1,by omega⟩
    rw [eq]
    exact diff chain i hi il
  · intro v hv
    have lt := (mem 1 (by omega) pos v).mpr ((banks chain 1 (by omega) pos).1 (.inl hv))
    omega
  · exact fun v hv ↦ full v (Set.disjoint_right.mp dis (.inl hv))
  · exact fun v hv ↦ full v (fun h ↦ hv (within h).1)
  rintro v hv w ⟨e,he,join⟩
  apply full
  intro hw
  rcases move w hw v (chain.high hv) ⟨e,he,Or.symm join⟩ with low | hit
  · exact Set.disjoint_left.mp dis low (.inl hv)
  exact Set.disjoint_left.mp (chain.right l pos le_rfl) (.inl hv) hit

end GroupOptimization.DeltaModularIP.Shared.Fences

/-! # Nested banks and the connected layer between successive banks -/

namespace GroupOptimization.DeltaModularIP.Shared.Fences

open WallGraph

variable {E V : Type} {a b : E → V} {H : Set E} {U X Y : Set V} {R : ℕ → Set V} {l : ℕ}

private theorem seed_mem (chain : Chain a b H U X Y R l) (i : ℕ) (pos : 0 < i) (hi : i ≤ l) :
    seeds X R i ⊆ bank a b H U X R i := by
  intro x hx
  have hu : x ∈ U := by
    rcases hx with h | ⟨j,p,lt,h⟩
    · exact chain.low h
    exact (chain.body j p (lt.le.trans hi)).1 h
  refine ⟨{x},Set.singleton_subset_iff.mpr ⟨hu,Set.disjoint_left.mp (chain.left i pos hi) hx⟩,
    ?_,⟨x,rfl,hx⟩,rfl⟩
  rintro _ _ _ rfl _ rfl
  rfl

theorem banks :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rooms Terrace in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {U X Y : Set V} {R : ℕ → Set V} {l : ℕ},
      Chain a b H U X Y R l → ∀ i, 0 < i → i ≤ l →
      let D := bank a b H U X R i
      seeds X R i ⊆ D ∧ D ⊆ U \ R i ∧ Disjoint D (later Y R l i) ∧
      (∀ x ∈ D, ∀ y ∈ U, Adj a b H x y → y ∈ D ∪ R i) ∧
      (i < l → D ∪ R i ⊆ bank a b H U X R (i+1)) := by
  intro E V a b H U X Y R l chain i pos hi D
  have away (S : Set V) (sub : S ⊆ U \ R i) (tied : Tied a b H S)
      (meet : (S ∩ seeds X R i).Nonempty) : Disjoint S (later Y R l i) :=
    chain.stop i pos hi S (fun _ h ↦ (sub h).1) tied
      (Set.disjoint_left.mpr fun _ h ↦ (sub h).2) meet
  refine ⟨seed_mem chain i pos hi,?_,?_,?_,?_⟩
  · rintro x ⟨S,sub,_,_,hx⟩
    exact sub hx
  · apply Set.disjoint_left.mpr
    rintro x ⟨S,sub,tied,meet,hx⟩
    exact Set.disjoint_left.mp (away S sub tied meet) hx
  · rintro x ⟨S,sub,tied,⟨z,hz,seed⟩,hx⟩ y hy edge
    by_cases h : y ∈ R i
    · exact Or.inr h
    exact Or.inl ⟨insert y S,Set.insert_subset ⟨hy,h⟩ sub,tied.adjoin hx edge,
      ⟨z,Or.inr hz,seed⟩,Set.mem_insert _ _⟩
  rintro lt x (⟨S,sub,tied,⟨z,hz,seed⟩,hx⟩|h)
  · have dis := away S sub tied ⟨z,hz,seed⟩
    refine ⟨S,?_,tied,⟨z,hz,?_⟩,hx⟩
    · intro y hy
      exact ⟨(sub hy).1,fun hit ↦ Set.disjoint_left.mp dis hy
        (Or.inr ⟨i+1,Nat.lt_succ_self i,lt,hit⟩)⟩
    rcases seed with h | ⟨j,p,ji,h⟩
    · exact Or.inl h
    exact Or.inr ⟨j,p,by omega,h⟩
  exact seed_mem chain (i+1) (Nat.succ_pos _) lt (Or.inr ⟨i,pos,Nat.lt_succ_self i,h⟩)

theorem difference :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rooms Terrace in
    ∀ {E V : Type} {a b : E → V} {H : Set E} {U X Y : Set V} {R : ℕ → Set V} {l : ℕ},
      Chain a b H U X Y R l → ∀ i, 0 < i → i < l →
      let B := bank a b H U X R (i+1) \ bank a b H U X R i
      B.Nonempty ∧ Tied a b H B := by
  intro E V a b H U X Y R l chain i pos lt B
  let D := bank a b H U X R i
  obtain ⟨seed,sub,_,step,grow⟩ := banks chain i pos lt.le
  obtain ⟨_,⟨r,hr⟩,ring⟩ := chain.body i pos lt.le
  have incl : R i ⊆ B := fun _ h ↦ ⟨grow lt (Or.inr h),fun inD ↦ (sub inD).2 h⟩
  refine ⟨⟨r,incl hr⟩,?_⟩
  intro w flat
  have base (x) (hx : x ∈ R i) : w x = w r :=
    ring w (fun _ p _ q ↦ flat _ (incl p) _ (incl q)) x hx r hr
  have same (x) (hx : x ∈ B) : w x = w r := by
    obtain ⟨S,within,tied,⟨z,hz,start⟩,hit⟩ := hx.1
    have next (y) (hy : y ∈ S) : y ∈ bank a b H U X R (i+1) :=
      ⟨S,within,tied,⟨z,hz,start⟩,hy⟩
    let K := {y | y ∉ D → w y = w r}
    have init : z ∈ K := by
      intro out
      rcases start with h|⟨j,p,ji,h⟩
      · exact (out (seed (Or.inl h))).elim
      by_cases eq : j = i
      · exact base z (eq ▸ h)
      exact (out (seed (Or.inr ⟨j,p,by omega,h⟩))).elim
    have all : S ⊆ K := by
      apply tied.closed K hz init
      intro u hu good v hv edge off
      by_cases h : u ∈ D
      · exact base v ((step u h v (within hv).1 edge).resolve_left off)
      exact (flat u ⟨next u hu,h⟩ v ⟨next v hv,off⟩ edge).symm.trans (good h)
    exact all hit hx.2
  exact fun x hx y hy ↦ (same x hx).trans (same y hy).symm

end GroupOptimization.DeltaModularIP.Shared.Fences

/-! # Opening the last level and retaining the two square models -/

namespace GroupOptimization.DeltaModularIP.Shared.Fences

open WallGraph Terrace

theorem openPart :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rooms in
    ∀ {E V : Type} {G : Scene E V} {f : V → ℕ} {l : ℕ} {o : V} {X Y : Set V},
      Levels G.a G.b (Torso.ordinary G o) {o}ᶜ X Y f l → ∀ T : Set V,
      let H := avoid G.a G.b (Torso.ordinary G o) Y T
      Route G.a G.b H {o}ᶜ f ∧ Rows G.a G.b H {o}ᶜ f l ∧
        (∀ e ∈ G.graph \ high G f l, e ∈ H ∨ G.a e = o ∨ G.b e = o) ∧
        vertices G.a G.b H ∩ insert o Y ⊆ T := by
  intro E V G f l o X Y levels T H
  refine ⟨⟨fun e he ↦ levels.route.live e he.1,fun e he ↦ levels.route.step e he.1⟩,
    ?_,?_,?_⟩
  · intro i hi il
    obtain ⟨live,tied⟩ := levels.rows i hi il
    refine ⟨live,Terrace.lift _ _ _ _ _ ?_ tied⟩
    rintro v ⟨_,eq⟩ ⟨hy,_⟩
    exact il.ne (eq.symm.trans (levels.endAt v hy))
  · rintro e ⟨he,low⟩
    by_cases ha : G.a e = o
    · exact Or.inr (Or.inl ha)
    by_cases hb : G.b e = o
    · exact Or.inr (Or.inr hb)
    have ord : e ∈ Torso.ordinary G o := ⟨he,ha,hb⟩
    refine Or.inl ⟨ord,?_,?_⟩
    · rintro ⟨hy,_⟩
      exact low ⟨he,(levels.endAt _ hy).ge,
        (levels.buffer _ hy _ ⟨e,ord,Or.inl ⟨rfl,rfl⟩⟩).ge⟩
    rintro ⟨hy,_⟩
    exact low ⟨he,(levels.buffer _ hy _ ⟨e,ord,Or.inr ⟨rfl,rfl⟩⟩).ge,
      (levels.endAt _ hy).ge⟩
  have keep (v : V) (out : v ∈ ({o} : Set V)ᶜ) (ok : v ∈ (Y \ T)ᶜ)
      (hit : v ∈ insert o Y) : v ∈ T := by
    by_contra miss
    exact ok ⟨hit.resolve_left (fun eq ↦ out eq),miss⟩
  rintro _ ⟨⟨e,he,rfl⟩|⟨e,he,rfl⟩,hit⟩
  · exact keep _ he.1.2.1 he.2.1 hit
  exact keep _ he.1.2.2 he.2.2 hit

theorem wide :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rooms in
    ∀ {E V : Type} {G : Scene E V} {f : V → ℕ} {l k : ℕ} {o : V} {X Y : Set V},
      Levels G.a G.b (Torso.ordinary G o) {o}ᶜ X Y f l → 0 < l →
      Tiers.Square G.a G.b (Torso.ordinary G o) X k →
      Tiers.Square G.a G.b (Torso.ordinary G o) Y k → Torso.WideCut G (high G f l) k := by
  intro E V G f l k o X Y levels pos left right
  have inner : Tiers.Square G.a G.b (G.graph ∩ high G f l) Y k := by
    apply Tiers.transfer right Set.Subset.rfl
    rintro x hx y hy _ ⟨e,he,join⟩
    refine ⟨e,⟨he.1,he.1,?_⟩,join⟩
    rcases join with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(levels.endAt _ hx).ge,(levels.endAt _ hy).ge⟩
    exact ⟨(levels.endAt _ hy).ge,(levels.endAt _ hx).ge⟩
  have outer : Tiers.Square G.a G.b (G.graph ∩ (high G f l)ᶜ) X k := by
    apply Tiers.transfer left Set.Subset.rfl
    rintro x hx y _ _ ⟨e,he,join⟩
    refine ⟨e,⟨he.1,fun highEdge ↦ pos.not_ge ?_⟩,join⟩
    rw [← levels.start x hx]
    rcases join with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact highEdge.2.1
    exact highEdge.2.2
  obtain ⟨R,modelR,_⟩ := inner
  obtain ⟨L,modelL,_⟩ := outer
  exact ⟨⟨R,modelR⟩,L,modelL⟩

end GroupOptimization.DeltaModularIP.Shared.Fences

/-! # Taking the high terminal components of disjoint approaches -/

namespace GroupOptimization.DeltaModularIP.Shared.Fences

open WallGraph Terrace

theorem last :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Rooms in
    ∀ {E V : Type} [Fintype V] {a b : E → V} {H : Set E} {U X Y : Set V} {f : V → ℕ}
      {n : ℕ} {t : Fin (n+1) → V} {P : Fin (n+1) → Set V},
      Levels a b H U X Y f (3*(n+1)) → Y ⊆ U → Arrivals a b H X Y t P →
      Traffic a b (induced a b (avoid a b H Y (Set.range t)) {w | 2*(n+1) ≤ f w})
        U f (Set.range t) (n+1) := by
  intro E V _ a b H U X Y f n t P levels _ arr
  let D := {w | 2*(n+1) ≤ f w}
  let Q := fun i ↦ sector a b H (P i ∩ D) {t i}
  have comp (i) : Component a b H (P i ∩ D) {t i} (Q i) := by
    apply makeComponent
    · apply Set.singleton_subset_iff.mpr
      refine ⟨(arr.endAt i).1,?_⟩
      change 2*(n+1) ≤ f (t i)
      rw [levels.endAt _ (arr.endAt i).2]
      omega
    rintro w _ x (rfl : x = t i) y (rfl : y = t i)
    rfl
  have tip (i) : t i ∈ Q i := (comp i).contains (Set.mem_singleton _)
  have sub (i) : Q i ⊆ P i := fun _ h ↦ ((comp i).within h).1
  have dis : Pairwise fun i j ↦ Disjoint (Q i) (Q j) :=
    fun i j h ↦ (arr.dis h).mono (sub i) (sub j)
  have inj : Function.Injective Q := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (dis ne) (tip i) (eq ▸ tip i)
  refine ⟨Set.range Q,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact dis (fun eq ↦ ne (congrArg Q eq))
  · rintro _ ⟨i,rfl⟩
    refine ⟨?_,?_,t i,Set.mem_range_self _,tip i⟩
    · apply (restricted a b _ _).mpr
      apply lift a b _ D _ (fun _ h ↦ ((comp i).within h).2)
      apply lift a b H (Y \ Set.range t)ᶜ _ _ (comp i).tied
      intro x hx miss
      have eq : x = t i := arr.last i ⟨sub i hx,miss.1⟩
      exact miss.2 ⟨i,eq.symm⟩
    by_contra miss
    have all : P i ⊆ Q i := by
      apply (arr.tied i).closed _ (arr.endAt i).1 (tip i)
      intro x _ hx y hy edge
      have bound : 2*(n+1) ≤ f x := ((comp i).within hx).2
      have neq : f x ≠ 2*(n+1) := by
        intro eq
        have mem : x ∈ U := by
          by_contra off
          have := levels.off x off
          omega
        exact miss ⟨x,⟨mem,eq⟩,hx⟩
      have step : f x ≤ f y + 1 := by
        obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := edge
        · exact (levels.route.step e he).1
        exact (levels.route.step e he).2
      exact (comp i).extend x hx y ⟨hy,show 2*(n+1) ≤ f y by omega⟩ edge
    obtain ⟨x,hx,low⟩ := arr.low i
    have bound : 2*(n+1) ≤ f x := ((comp i).within (all hx)).2
    rw [levels.start x low] at bound
    omega
  rw [Set.ncard_range_of_injective inj,Nat.card_fin]

end GroupOptimization.DeltaModularIP.Shared.Fences

/-! # Reading a level cut at every high vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fences

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Terrace

variable {E V I J : Type} {h n m k r l i j : ℕ} {a b : E → V} {H : Set E}
  {A B C D X Y Z U S T : Set V} {R : ℕ → Set V} {o : V} {G : Scene E V}
  {f : V → ℕ} {P : ℕ → ℕ → Set V}

theorem shore :
    ∀ {E V : Type} [Fintype V] {G : Scene E V} {f : V → ℕ} {l : ℕ} {o : V}
      {X Y : Set V}, Levels G.a G.b (Torso.ordinary G o) {o}ᶜ X Y f l →
      ∃ (j : ℕ) (p : Fin (j+1) → V),
        Divide G (high G f l) p {w | f w < l} ∧ ∀ i, l ≤ f (p i) := by
  intro E V _ G f l o X Y lev
  let K := {w | l ≤ f w}
  have member : o ∈ K := le_of_eq (lev.off o (by simp)).symm
  have pos := Fintype.card_pos_iff.mpr (show Nonempty K from ⟨o,member⟩)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt pos)
  let g := (Fintype.equivFinOfCardEq hj).symm
  let p := Subtype.val ∘ g
  have highAt (i) : l ≤ f (p i) := (g i).property
  have any (w : V) : w ∈ {w | f w < l} ∪ Set.range p := by
    rcases lt_or_ge (f w) l with h|h
    · exact Or.inl h
    exact Or.inr ⟨g.symm ⟨w,h⟩,by simp [p]⟩
  refine ⟨j,p,⟨fun _ h ↦ h.1,Subtype.val_injective.comp g.injective,
    fun i ↦ not_lt.mpr (highAt i),fun w _ ↦ any w,?_,fun _ _ ↦ ⟨any _,any _⟩⟩,highAt⟩
  intro i h
  exact ⟨fun h' ↦ (not_lt_of_ge (show l ≤ f (G.a i) from h.2.1)) h',
    fun h' ↦ (not_lt_of_ge (show l ≤ f (G.b i) from h.2.2)) h'⟩

end GroupOptimization.DeltaModularIP.Shared.Fences

end

/-! # Assembling the level alternative with all high vertices as contacts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fences

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Terrace

variable {E V I J : Type} {h n m k r l i j : ℕ} {a b : E → V} {H : Set E}
  {A B C D X Y Z U S T : Set V} {R : ℕ → Set V} {o : V} {G : Scene E V}
  {f : V → ℕ} {P : ℕ → ℕ → Set V}

theorem assign :
    ∀ {E V : Type} {a b : E → V} {H : Set E} {U X Y : Set V} {R : ℕ → Set V} {l : ℕ},
      Chain a b H U X Y R l → 0 < l → vertices a b H ⊆ U →
      ∃ f, Levels a b H U X Y f l := assign_of banks difference

theorem place_of (attach : (
    ∀ {E V : Type} {n : ℕ} {G : Scene E V} {o : V} {P : ℕ → ℕ → Set V},
      Layout G.a G.b (Torso.ordinary G o) P n → area P n ⊆ {o}ᶜ →
      (∀ i, i ≤ n → ∃ w ∈ P i 0, Adj G.a G.b G.graph o w) →
      Model G.a G.b G.graph Cylinder.src Cylinder.dst (pinned (n := n) P o) ∧
      (⋃ i, pinned (n := n) P o i) ⊆ insert o (area P n))) :
    ∀ {E V : Type} [Fintype E] [Fintype V] {n k N : ℕ} {G : Scene E V} {o : V}
      {P : ℕ → ℕ → Set V} {X : Set V} {R : ℕ → Set V},
      Setup G o X R P n k → N ≤ n → Torso.Levels G N k := by
  intro E V _ _ n k N G o P X R cfg big
  have ends : vertices G.a G.b (Torso.ordinary G o) ⊆ {o}ᶜ := by
    rintro _ (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · exact hi.2.1
    exact hi.2.2
  obtain ⟨f,lev⟩ := assign cfg.chain (by omega) ends
  have grid : Tiers.Square G.a G.b (Torso.ordinary G o) (area P n) k := by
    apply Tiers.transfer (Rooms.square cfg.grid 0 0 k (by simpa using cfg.size) (by simpa using cfg.size))
    · rintro v ⟨i,j,_,hi,_,hj,hv⟩
      have sz := cfg.size
      exact ⟨i,j,by omega,by omega,by omega,by omega,hv⟩
    exact fun _ _ _ _ _ ↦ id
  obtain ⟨j,p,cut,roots⟩ := shore lev
  obtain ⟨model,sub⟩ := attach cfg.grid cfg.chain.high cfg.top
  obtain ⟨t,D,paths,top⟩ := cfg.routes
  obtain ⟨route,rows,outer,touch⟩ := openPart lev (Set.range t)
  refine ⟨_,wide lev (by omega) cfg.width grid,n,big,V,inferInstance,j,G,p,_,
    avoid G.a G.b (Torso.ordinary G o) (area P n) (Set.range t),{o}ᶜ,f,o,t,pinned P o,
    rfl,cut,fun e he ↦ he.1.1,by simp,route,rows,⟨?_,roots,fun i hi ↦ outer i hi.1⟩,
    fun e he ↦ he.2,model,rfl,top,?_,?_,last lev cfg.chain.high paths⟩
  · intro w hw
    rcases cfg.rim hw with ho|h
    · exact Or.inl ho
    exact Or.inr ⟨cfg.chain.low h,lev.start w h⟩
  · intro i w hw
    rcases sub (Set.mem_iUnion.mpr ⟨i,hw⟩) with eq|h
    · subst w
      exact le_of_eq (lev.off _ (by simp)).symm
    exact le_of_eq (lev.endAt w h).symm
  exact fun w hw ↦ touch ⟨hw.1,sub hw.2⟩

end GroupOptimization.DeltaModularIP.Shared.Fences

end

/-! # Adjoining a single apex to the top contacts of a grid -/

namespace GroupOptimization.DeltaModularIP.Shared.Fences

open Rooms WallGraph

theorem pin :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Scenery Terrace in
    ∀ {E V : Type} {n : ℕ} {G : Scene E V} {o : V} {P : ℕ → ℕ → Set V},
      Layout G.a G.b (Torso.ordinary G o) P n → area P n ⊆ {o}ᶜ →
      (∀ i, i ≤ n → ∃ w ∈ P i 0, Adj G.a G.b G.graph o w) →
      Model G.a G.b G.graph Cylinder.src Cylinder.dst (pinned (n := n) P o) ∧
      (⋃ i, pinned (n := n) P o i) ⊆ insert o (area P n) := by
  intro E V n G o P layout off top
  have sub (i : Grid.Vertex n) : P i.1.val i.2.val ⊆ area P n :=
    fun _ h ↦ ⟨i.1.val,i.2.val,Nat.zero_le _,Nat.le_of_lt_succ i.1.isLt,
      Nat.zero_le _,Nat.le_of_lt_succ i.2.isLt,h⟩
  have lift {A B : Set V} (h : touch G.a G.b (Torso.ordinary G o) A B) :
      touch G.a G.b G.graph A B := by
    obtain ⟨x,hx,y,hy,e,he,hit⟩ := h
    exact ⟨x,hx,y,hy,e,he.1,hit⟩
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rintro (_ | i)
    · exact Set.singleton_nonempty o
    exact layout.live i.1.val i.2.val (by omega) (by omega)
  · rintro (_ | i) (_ | j) v hi hj
    · rfl
    · exact (off (sub j hj) hi).elim
    · exact (off (sub i hi) hj).elim
    obtain ⟨x,y⟩ := layout.apart i.1.val i.2.val j.1.val j.2.val
      (by omega) (by omega) (by omega) (by omega) v hi hj
    exact congrArg some (Prod.ext (Fin.ext x) (Fin.ext y))
  · rintro (_ | i)
    · change Tied _ _ _ {o}
      rintro _ _ _ rfl _ rfl
      rfl
    exact (layout.tied i.1.val i.2.val (by omega) (by omega)).more Set.inter_subset_left
  · rintro (i | (⟨i,j⟩ | ⟨i,j⟩))
    · exact ⟨o,rfl,top i.val (by omega)⟩
    · exact lift (layout.across i.val j.val i.isLt (by omega))
    exact lift (layout.along i.val j.val (by omega) j.isLt)
  apply Set.iUnion_subset
  rintro (_ | i)
  · exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  exact (sub i).trans (Set.subset_insert _ _)

end GroupOptimization.DeltaModularIP.Shared.Fences

/-! # The level alternative for connected separators with spoked grid data -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fences

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem place :
    open Relations WallGraph Scenery Rooms Terrace in
    ∀ {E V : Type} [Fintype E] [Fintype V] {n k N : ℕ} {G : Scene E V} {o : V}
      {P : ℕ → ℕ → Set V} {X : Set V} {R : ℕ → Set V},
      Setup G o X R P n k → N ≤ n → Torso.Levels G N k := place_of pin

end GroupOptimization.DeltaModularIP.Shared.Fences

end
