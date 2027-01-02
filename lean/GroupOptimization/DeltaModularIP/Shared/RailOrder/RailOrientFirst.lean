import GroupOptimization.DeltaModularIP.Shared.RailGrid.Boundary
import GroupOptimization.DeltaModularIP.Shared.RailPlan.Ties

/-! # Disjoint intervals for tracks and groups of four -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailOrder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails RailPlan

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

def precedes (s t : Set (Rim n)) := ∀ a ∈ s, ∀ b ∈ t, a < b

def separate (s t : Set (Rim n)) := precedes s t ∨ precedes t s

def hull (s : Set (Rim n)) := {x | ∃ a ∈ s, ∃ b ∈ s, a ≤ x ∧ x ≤ b}

def roles (v : Fin m → R → Rim n) (a : R) :=
  {x | ∃ i b, together v b a ∧ v i b = x}

def track (v : Fin m → R → Rim n) (a : R) := hull (roles v a)

def item (i : Fin p) (j : Fin 4) : Fin (p*4) := finProdFinEquiv (i,j)

def group (v : Fin (p*4) → R → Rim n) (i : Fin p) (x : Spot R) := v (item i x.1) x.2

def positions (v : Fin (p*4) → R → Rim n) (i : Fin p) (a : R) :=
  {x | ∃ b : Spot R, together v b.2 a ∧ group v i b = x}

def strip (v : Fin (p*4) → R → Rim n) (i : Fin p) (a : R) := hull (positions v i a)

end GroupOptimization.DeltaModularIP.Shared.RailOrder

end

/-! # Choosing the direction and ordering the three positions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailOrder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails RailPlan

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

def reverse (v : Fin m → R → Rim n) (rev : Bool) := v ∘ transform rev

def Oriented (dir : Bool) (v : Fin (p*4) → R → Rim n) (f : Fin 3 → Spot R) :=
  ∀ i, ∀ j k, j < k → before dir (group v i (f j)) (group v i (f k))

def orient (dir : Bool) (i : Fin 3) := if dir then i else i.rev

def primary {P : J → Bits (Rim n)} (q : Pattern P h (p*4)) (a : Fin 3) (u : Upper k)
    (e : Equiv.Perm (Fin 3)) :=
  Located (together q.first.col) u a ∧ Solves Laminar.triple (firstTail q) u colors ∧
    Oriented (forward q.first.col a) q.first.col (u.target ∘ e)

def secondary {P : J → Bits (Rim n)} (q : Pattern P h (p*4)) (dir rev : Bool) (a : Arm)
    (u : Lower k) :=
  let v := sampleCol q rev
  Orderly v ∧ forward v a = dir ∧ Located (together v) u a ∧
    Solves (fun _ ↦ q.diag - eraser q rev) (fun _ ↦ q.low - q.high) u stripe ∧
    Oriented dir v (u.target ∘ orient dir)

end GroupOptimization.DeltaModularIP.Shared.RailOrder

end

/-! # Placement of a row of triples and its auxiliary equalities -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailOrder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails RailPlan

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

open RailGrid

abbrev Laces (p k : ℕ) := Fin p × Fin k

def route (v : Fin (p*4) → R → Rim n) (t : Fin 3 → Spot R) (i : Rung p) :=
  group v i.1 (t i.2)

def links (v : Fin (p*4) → R → Rim n) (u : Plan R M W k) (i : Laces p k) (b : Bool) :=
  group v i.1 (if b then u.stop i.2 else u.start i.2)

def passage (f : Rung p → Rim n) (i : Fin p) (a b : Fin 3) := region (f (i,a)) (f (i,b))

structure Strand (v : Fin (p*4) → R → Rim n) (dir : Bool)
    (f : Rung p → Rim n) (g : F → Bool → Rim n) : Prop where
  margin : ∀ i, safe (p*3+1) (f i)
  sideEq : ∀ i a b, side (f (i,a)) = side (f (i,b))
  order : ∀ i j, ord i < ord j → before dir (f i) (f j)
  through : ∃ a, ∀ i j l, passage f i j l ⊆ track v a
  safePin : ∀ i b, safe 1 (g i b)
  pinSide : ∀ i, side (g i false) = side (g i true)
  pinTrack : ∀ i, ∃ a, pinRange g i ⊆ track v a
  distinct : ∀ i j, i ≠ j → Disjoint (pinRange g i) (pinRange g j)
  avoid : ∀ i j a b, Disjoint (pinRange g i) (passage f j a b)

def paired (f r : Rung p → Rim n) (i : Node p) :=
  if i.2.1 then r (i.1,i.2.2) else f (i.1,i.2.2)

end GroupOptimization.DeltaModularIP.Shared.RailOrder

end

/-! # Ordering the first three outputs consistently across groups -/

namespace GroupOptimization.DeltaModularIP.Shared.RailOrder

open Function Records Rails RailPlan SquareTest Finset

theorem sortThree :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest in
    ∀ {n : ℕ} (f : Fin 3 → Rim n), Injective f → ∀ dir, ∃ e : Equiv.Perm (Fin 3),
      ∀ j k, j < k → before dir (f (e j)) (f (e k)) := by
  intro n f inj dir
  let s := univ.image f
  have count : s.card = 3 := (card_image_of_injective _ inj).trans (by simp)
  let sorted := s.orderEmbOfFin count
  have pre (i : Fin 3) : ∃ j, f j = sorted i := by
    obtain ⟨j,_,eq⟩ := mem_image.mp (s.orderEmbOfFin_mem count i)
    exact ⟨j,eq⟩
  choose g read using pre
  have mono : StrictMono (f ∘ g) := by
    intro i j lt
    simp only [comp_apply,read]
    exact sorted.strictMono lt
  have ig : Injective g := fun _ _ eq ↦ mono.injective (congrArg f eq)
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ig)
  cases dir
  · let rev : Equiv.Perm (Fin 3) := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
    exact ⟨rev.trans e,fun _ _ lt ↦ mono (Fin.rev_lt_rev.mpr lt)⟩
  · exact ⟨e,fun _ _ lt ↦ mono lt⟩

private theorem item_lt {p : ℕ} (i : Fin p) {x y : Fin 4} (lt : x < y) :
    item i x < item i y := by
  rw [Fin.lt_def]
  simpa [item,finProdFinEquiv] using lt

private theorem moveComparison {R : Type} {n p : ℕ} {v : Fin (p*4) → R → Rim n}
    (ord : Orderly v) (i j : Fin p) (a b : Spot R)
    (lt : group v i a < group v i b) : group v j a < group v j b := by
  rcases a with ⟨s,x⟩
  rcases b with ⟨t,y⟩
  rcases lt_trichotomy s t with st | rfl | ts
  · exact (ord.pair _ _ _ _ (item_lt i st) (item_lt j st) x y).mp lt
  · exact (ord.atOne (item i s) (item j s) x y).mp lt
  · apply lt_of_le_of_ne _ (ord.apart _ _ (item_lt j ts) y x).symm
    exact le_of_not_gt fun gt ↦ lt.not_gt
      ((ord.pair _ _ _ _ (item_lt j ts) (item_lt i ts) y x).mp gt)

theorem propagate :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest in
    ∀ {R : Type} {n p : ℕ} (v : Fin (p*4) → R → Rim n), Orderly v →
      ∀ (i : Fin p) (f : Fin 3 → Spot R) (dir : Bool),
      (∀ j k, j < k → before dir (group v i (f j)) (group v i (f k))) →
      Oriented dir v f := by
  intro R n p v ord i f dir sorted j a b lt
  cases dir
  · exact moveComparison ord i j (f b) (f a) (sorted a b lt)
  · exact moveComparison ord i j (f a) (f b) (sorted a b lt)

theorem primaryResult :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest in
    ∀ {J : Type} {n h p : ℕ} {P : J → Bits (Rim n)} (q : Pattern P h (p*4)),
      0 < p → ∃ k a, ∃ u : Upper k, ∃ e, primary q a u e := by
  intro J n h p P q large
  have eq := (cohorts q.first.col (by omega) q.firstOrdered).1
  obtain ⟨k,a,u,whereAt,inj,works⟩ := RailPlan.top _ (firstTail q) eq
  let i : Fin p := ⟨0,large⟩
  have unique : Injective (group q.first.col i) := by
    rintro ⟨s,x⟩ ⟨t,y⟩ same
    have hit : (item i s,x) = (item i t,y) := q.first.cols same
    obtain ⟨st,xy⟩ := Prod.mk.inj hit
    exact Prod.ext (Prod.mk.inj (finProdFinEquiv.injective st)).2 xy
  obtain ⟨e,sorted⟩ := sortThree _ (unique.comp inj) (forward q.first.col a)
  exact ⟨k,a,u,e,whereAt,works,propagate _ q.firstOrdered i _ _ sorted⟩

end GroupOptimization.DeltaModularIP.Shared.RailOrder

/-! # The orders of strips along a track and between tracks -/

namespace GroupOptimization.DeltaModularIP.Shared.RailOrder

open Records Rails SquareTest

variable {R : Type} {n p : ℕ}

theorem strip_sub (v : Fin (p*4) → R → Rim n) (i : Fin p) (a : R) :
    strip v i a ⊆ track v a := by
  have sub : positions v i a ⊆ roles v a := by
    rintro _ ⟨b,together,rfl⟩
    exact ⟨item i b.1,b.2,together,rfl⟩
  rintro _ ⟨x,hx,y,hy,lo,hi⟩
  exact ⟨x,sub hx,y,sub hy,lo,hi⟩

theorem lt_item {i j : Fin p} (e : i < j) (a b : Fin 4) : item i a < item j b := by
  simp [item,Fin.lt_def,finProdFinEquiv]
  omega

theorem inOrder :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest RailPlan in
    ∀ {R : Type} {n p : ℕ} (v : Fin (p*4) → R → Rim n), Orderly v →
      ∀ (i j : Fin p), i < j → ∀ a, ∀ x ∈ strip v i a, ∀ y ∈ strip v j a,
        before (forward v a) x y := by
  intro R n p v ord i j ij a
  obtain ⟨equiv,order⟩ := cohorts v (by omega) ord
  have cmp {x y} (hx : x ∈ positions v i a) (hy : y ∈ positions v j a) :
      before (forward v a) x y := by
    obtain ⟨b,hb,rfl⟩ := hx
    obtain ⟨c,hc,rfl⟩ := hy
    rw [← (order _ _ hb).1]
    exact (order _ _ (equiv.trans hb (equiv.symm hc))).2 _ _ (lt_item ij b.1 c.1)
  rintro x ⟨s,hs,t,ht,sx,xt⟩ y ⟨u,hu,w,hw,uy,yw⟩
  have up := cmp ht hu
  have down := cmp hs hw
  cases h : forward v a
  · rw [h] at down
    exact yw.trans_lt (lt_of_lt_of_le (show w < s from down) sx)
  · rw [h] at up
    exact xt.trans_lt (lt_of_lt_of_le (show t < u from up) uy)

theorem stripOrderOf (trackOrder : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest RailPlan in
    ∀ {R : Type} {n m : ℕ} (v : Fin m → R → Rim n), 3 ≤ m → Orderly v →
      ∀ a b, ¬together v a b → separate (track v a) (track v b))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest RailPlan in
    ∀ {R : Type} {n p : ℕ} (v : Fin (p*4) → R → Rim n), Orderly v →
      ∀ (i j : Fin p) a b, (i ≠ j ∨ ¬together v a b) → Disjoint (strip v i a) (strip v j b) := by
  intro R n p v ord i j a b diff
  have size : 3 ≤ p*4 := by have := i.isLt; omega
  apply Set.disjoint_left.mpr
  intro x xi xj
  by_cases ab : together v a b
  · have ij := diff.resolve_right (not_not.mpr ab)
    have equiv := (cohorts v size ord).1
    have change : positions v j b ⊆ positions v j a := by
      rintro _ ⟨c,hc,rfl⟩
      exact ⟨c,equiv.trans hc (equiv.symm ab),rfl⟩
    obtain ⟨s,hs,t,ht,sx,xt⟩ := xj
    have xj' : x ∈ strip v j a := ⟨s,change hs,t,change ht,sx,xt⟩
    have bad : before (forward v a) x x := by
      rcases lt_or_gt_of_ne ij with lt | gt
      · exact inOrder v ord i j lt a x xi x xj'
      · exact inOrder v ord j i gt a x xj' x xi
    cases h : forward v a <;> simp [before,h] at bad
  have xa := strip_sub v i a xi
  have xb := strip_sub v j b xj
  rcases trackOrder v size ord a b ab with lt | gt
  · exact lt_irrefl x (lt x xa x xb)
  · exact lt_irrefl x (gt x xb x xa)

end GroupOptimization.DeltaModularIP.Shared.RailOrder

/-! # Ordering the convex hulls of role classes -/

namespace GroupOptimization.DeltaModularIP.Shared.RailOrder

open Records Rails SquareTest

variable {R S : Type} {n m l : ℕ} {v : Fin m → R → Rim n} {w : Fin l → S → Rim n}

private theorem hull_before {s t : Set (Rim n)} (h : precedes s t) :
    precedes (hull s) (hull t) := by
  rintro x ⟨_, _, b, hb, _, xb⟩ y ⟨a, ha, _, _, ay, _⟩
  exact lt_of_le_of_lt xb ((h b hb a ha).trans_le ay)

private def prior (v : Fin m → R → Rim n) (w : Fin l → S → Rim n) (a : R) (b : S) :=
  ∀ i j, v i a < w j b

private theorem order_roles {a : R} {b : S} (i : Fin m) (j : Fin l)
    (test : ∀ c d, together v c a → together w d b → prior v w c d ∨ prior w v d c)
    (ab : prior v w a b) : precedes (track v a) (track w b) := by
  apply hull_before
  rintro _ ⟨u, c, ca, rfl⟩ _ ⟨z, d, db, rfl⟩
  have bb : together w b b := by
    have no : ¬ earlier w b b := fun h ↦ (h j j).false
    exact ⟨no, no⟩
  have cb := (test c b ca bb).resolve_right fun bc ↦
    ca.2 fun k t ↦ (ab k j).trans (bc j t)
  exact ((test c d ca db).resolve_right fun dc ↦
    db.1 fun k t ↦ (dc k i).trans (cb i t)) u z

private theorem separate_tracks {a : R} {b : S} (i : Fin m) (j : Fin l)
    (test : ∀ c d, together v c a → together w d b → prior v w c d ∨ prior w v d c) :
    separate (track v a) (track w b) := by
  have aa : ¬ earlier v a a := fun h ↦ (h i i).false
  have bb : ¬ earlier w b b := fun h ↦ (h j j).false
  rcases test a b ⟨aa, aa⟩ ⟨bb, bb⟩ with ab | ba
  · exact Or.inl (order_roles i j test ab)
  · exact Or.inr (order_roles j i (fun d c db ca ↦ (test c d ca db).symm) ba)

theorem trackOrder :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest RailPlan in
    ∀ {R : Type} {n m : ℕ} (v : Fin m → R → Rim n), 3 ≤ m → Orderly v →
      ∀ a b, ¬together v a b → separate (track v a) (track v b) := by
  intro R n m v hm ord a b diff
  let i : Fin m := ⟨0, by omega⟩
  apply separate_tracks i i
  intro c d ca db
  by_contra bad
  have cd : together v c d := ⟨fun h ↦ bad (.inl h), fun h ↦ bad (.inr h)⟩
  have equiv := (cohorts v hm ord).1
  exact diff (equiv.trans (equiv.symm ca) (equiv.trans cd db))

theorem between :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest RailPlan in
    ∀ {R S : Type} {n m l : ℕ} (v : Fin m → R → Rim n) (w : Fin l → S → Rim n),
      3 ≤ m → 3 ≤ l → Orderly v → Orderly w → independent v w →
      ∀ a b, separate (track v a) (track w b) := by
  intro R S n m l v w hm hl _ _ ind a b
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin l := ⟨0, by omega⟩
  apply separate_tracks i j
  intro c d _ _
  by_cases h : v i c < w j d
  · exact Or.inl fun u z ↦ (ind i j u z c d).2.mp h
  · right
    intro z u
    obtain ⟨ne, iff⟩ := ind u z i j c d
    exact lt_of_le_of_ne (le_of_not_gt (mt iff.mp h)) ne.symm

end GroupOptimization.DeltaModularIP.Shared.RailOrder

/-! # Reversing the order of copies -/

namespace GroupOptimization.DeltaModularIP.Shared.RailOrder

open Records Rails SquareTest
open scoped Classical

variable {R : Type} {n m : ℕ} {v : Fin m → R → Rim n}

private theorem opposite (ord : Orderly v) {i j : Fin m} (lt : i < j) (a b : R) :
    v j b < v i a ↔ ¬ v i a < v j b :=
  ⟨fun h ↦ h.not_gt, fun h ↦ lt_of_le_of_ne (le_of_not_gt h) (ord.apart _ _ lt a b).symm⟩

private theorem flip_order (ord : Orderly v) : Orderly (reverse v true) := by
  refine ⟨fun i j ↦ ord.sideEq i.rev j.rev, fun i j ↦ ord.atOne i.rev j.rev, ?_, ?_⟩
  · intro i j u w ij uw a b
    have h := Fin.rev_lt_rev.mpr ij
    have k := Fin.rev_lt_rev.mpr uw
    exact (opposite ord h b a).trans
      ((not_congr (ord.pair _ _ _ _ h k b a)).trans (opposite ord k b a).symm)
  · intro i j ij a b
    exact (ord.apart _ _ (Fin.rev_lt_rev.mpr ij) b a).symm

private theorem flip_earlier (a b : R) :
    earlier (reverse v true) a b ↔ earlier v a b := by
  constructor
  · intro h i j
    simpa [reverse, transform] using h i.rev j.rev
  · exact fun h i j ↦ h i.rev j.rev

private theorem flip_rises (ord : Orderly v) (hm : 3 ≤ m) (a : R) :
    rises (reverse v true) a a ↔ ¬ rises v a a := by
  constructor
  · intro h k
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have ij : i < j := by simp [i, j, Fin.lt_def]
    exact (opposite ord (Fin.rev_lt_rev.mpr ij) a a).mp (h i j ij)
      (k _ _ (Fin.rev_lt_rev.mpr ij))
  · intro h i j ij
    have lt := Fin.rev_lt_rev.mpr ij
    exact (opposite ord lt a a).mpr fun p ↦ h fun u w uw ↦
      (ord.pair _ _ _ _ lt uw a a).mp p

theorem reversed :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Block PairRepair CyclicTest RailPlan in
    ∀ {R : Type} {n m : ℕ} (v : Fin m → R → Rim n), 3 ≤ m → Orderly v → ∀ rev,
      Orderly (reverse v rev) ∧ together (reverse v rev) = together v ∧
        ∀ a, forward (reverse v rev) a = if rev then !(forward v a) else forward v a := by
  intro R n m v hm ord rev
  cases rev
  · exact ⟨ord, rfl, fun _ ↦ rfl⟩
  · refine ⟨flip_order ord, ?_, ?_⟩
    · funext a b
      simp only [together, flip_earlier]
    · intro a
      simp [forward, flip_rises ord hm]

end GroupOptimization.DeltaModularIP.Shared.RailOrder

/-! # Combining two independent strands in opposite directions -/

namespace GroupOptimization.DeltaModularIP.Shared.RailOrder

open Records Rails SquareTest RailGrid

private theorem apart {n : ℕ} {A B C D : Set (Rim n)} (sep : separate A B)
    (ac : C ⊆ A) (bd : D ⊆ B) : Disjoint C D := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases sep with h | h
  · exact (h x (ac hx) x (bd hy)).false
  · exact (h x (bd hy) x (ac hx)).false

private theorem in_track {n p : ℕ} {f : Rung p → Rim n} {A : Set (Rim n)}
    (h : ∀ i j l, passage f i j l ⊆ A) (u : Rung p) : f u ∈ A := by
  exact h u.1 u.2 u.2 (by simp [passage, region])

theorem matchStrands :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest RailPlan in
    ∀ {R S I J : Type} {n p : ℕ} {v : Fin (p*4) → R → Rim n} {w : Fin (p*4) → S → Rim n}
      {dir : Bool} {f r : Rung p → Rim n} {g : I → Bool → Rim n} {j : J → Bool → Rim n},
      0 < p → Orderly v → Orderly w → independent v w →
      Strand v dir f g → Strand w (!dir) r j →
      Lines (paired f r) dir ∧ Pins (paired f r) (Sum.elim g j) := by
  intro R S I J n p v w dir f r g j hp vo wo ind left right
  have sep := between v w (by omega) (by omega) vo wo ind
  obtain ⟨a,ha⟩ := left.through
  obtain ⟨b,hb⟩ := right.through
  have far (i : I) (k : J) : Disjoint (pinRange g i) (pinRange j k) := by
    obtain ⟨u,hu⟩ := left.pinTrack i
    obtain ⟨t,ht⟩ := right.pinTrack k
    exact apart (sep u t) hu ht
  constructor
  · constructor
    · rintro ⟨i,(_|_),k⟩
      · exact left.margin (i,k)
      · exact right.margin (i,k)
    · rintro i (_|_) x y
      · exact left.sideEq i x y
      · exact right.sideEq i x y
    · rintro (_|_) i k h
      · exact left.order i k h
      · exact right.order i k h
    · rcases sep a b with h | h
      · exact Or.inl fun i k ↦ h _ (in_track ha i) _ (in_track hb k)
      · exact Or.inr fun i k ↦ h _ (in_track hb i) _ (in_track ha k)
  · constructor
    · rintro (i|k)
      · exact left.safePin i
      · exact right.safePin k
    · rintro (i|k)
      · exact left.pinSide i
      · exact right.pinSide k
    · rintro (i|k) (u|t) ne
      · exact left.distinct i u (fun eq ↦ ne (congrArg Sum.inl eq))
      · exact far i t
      · exact (far u k).symm
      · exact right.distinct k t (fun eq ↦ ne (congrArg Sum.inr eq))
    · rintro (i|k) ⟨m,(_|_),x⟩
      · exact left.avoid i m x.castSucc x.succ
      · obtain ⟨u,hu⟩ := left.pinTrack i
        exact apart (sep u b) hu (hb m x.castSucc x.succ)
      · obtain ⟨t,ht⟩ := right.pinTrack k
        exact (apart (sep a t) (ha m x.castSucc x.succ) ht).symm
      · exact right.avoid k m x.castSucc x.succ

end GroupOptimization.DeltaModularIP.Shared.RailOrder
