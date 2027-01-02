import GroupOptimization.DeltaModularIP.Shared.Tracks.TrackMesh

/-! # Separated pairs of marked positions in a strip -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

def Schedule (N : ℕ) (u : PairIndex J → ℕ) :=
  (∀ i, 12 ≤ u (i,false) ∧ u (i,false) + 12 ≤ u (i,true) ∧ u (i,true) + 12 ≤ N) ∧
  ∀ i j, i ≠ j → u (i,true) + 12 ≤ u (j,false) ∨ u (j,true) + 12 ≤ u (i,false)

def start (u : PairIndex J → ℕ) (i : PairIndex J) :=
  u (i.1,false) + if i.2 then 5 else 1

def stop (u : PairIndex J → ℕ) (i : PairIndex J) :=
  if i.2 then u i - 1 else u i + 4

def body (u : PairIndex J → ℕ) (i : PairIndex J) (t : ℕ) :=
  start u i ≤ t ∧ t ≤ stop u i

def extent (u : PairIndex J → ℕ) (i : PairIndex J) (t : ℕ) := t = u i ∨ body u i t

def openRow (u : PairIndex J → ℕ) (t : ℕ) := ∀ i, ¬ extent u i t

def nextRow (t : ℕ) (up : Bool) := if up then t+1 else t-1

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # Length and separation of the scheduled strips -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Switch

variable {J : Type} {N t : ℕ} {u : PairIndex J → ℕ}

/-- Both extents of a pair together occupy exactly the interval between its marks. -/
private theorem range_iff (sch : Schedule N u) (i : J) (t : ℕ) :
    u (i,false) ≤ t ∧ t ≤ u (i,true) ↔
      extent u (i,false) t ∨ extent u (i,true) t := by
  have := sch.1 i
  simp only [extent,body,start,stop,Bool.false_eq_true,↓reduceIte]
  omega

private theorem inside (sch : Schedule N u) {i : PairIndex J} (h : extent u i t) :
    u (i.1,false) ≤ t ∧ t ≤ u (i.1,true) := by
  rcases i with ⟨i,_|_⟩
  · exact (range_iff sch i t).mpr (.inl h)
  exact (range_iff sch i t).mpr (.inr h)

theorem unique :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Tracks in
    ∀ {J : Type} (N : ℕ) (u : PairIndex J → ℕ), Schedule N u →
      ∀ i j t, extent u i t → extent u j t → i = j := by
  intro J N u sch i j t hi hj
  have same : i.1 = j.1 := by
    by_contra ne
    have := sch.2 _ _ ne
    have := inside sch hi
    have := inside sch hj
    omega
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  change i = j at same
  subst j
  have := sch.1 i
  cases b <;> cases c <;> simp only [extent,body,start,stop,Bool.false_eq_true,↓reduceIte] at hi hj
  all_goals first | rfl | omega

theorem lengths :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Tracks in
    ∀ {J : Type} (N : ℕ) (u : PairIndex J → ℕ), Schedule N u →
      ∀ i, 12 ≤ u i ∧ u i + 12 ≤ N ∧ 1 ≤ start u i ∧ start u i + 3 ≤ stop u i ∧
        stop u i ≤ N ∧ ¬ body u i (u i) ∧ body u i (nextRow (u i) (!i.2)) ∧
        openRow u (nextRow (u i) i.2) := by
  rintro J N u sch ⟨i,b⟩
  have len := sch.1 i
  have free : openRow u (nextRow (u (i,b)) b) := by
    intro j occ
    have here := inside sch occ
    by_cases eq : i = j.1
    · rw [← eq] at here
      cases b <;> simp [nextRow] at here
      omega
    have sep := sch.2 _ _ eq
    cases b <;> simp [nextRow] at here <;> omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,free⟩ <;>
    cases b <;> simp [body,start,stop,nextRow] at * <;> omega

/-- Start with a four-row interval ending at the requested row, clamped at
the lower boundary. If a pair obstructs it, the gap after that pair suffices. -/
theorem openInterval :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Tracks in
    ∀ {J : Type} (N : ℕ) (u : PairIndex J → ℕ), Schedule N u → 4 ≤ N →
      ∀ t, 1 ≤ t → t ≤ N → openRow u t →
        ∃ l, 1 ≤ l ∧ l ≤ t ∧ t ≤ l+3 ∧ l+3 ≤ N ∧ ∀ y, l ≤ y → y ≤ l+3 → openRow u y := by
  intro J N u sch size t lo hi free
  let l := max 1 (t-3)
  by_cases ok : ∀ y, l ≤ y → y ≤ l+3 → openRow u y
  · refine ⟨l,?_,?_,?_,?_,ok⟩ <;> unfold l <;> omega
  push Not at ok
  obtain ⟨y,hy,hy',bad⟩ := ok
  unfold openRow at bad
  push Not at bad
  obtain ⟨i,occ⟩ := bad
  have here := inside sch occ
  have bounds := sch.1 i.1
  have after : u (i.1,true) < t := by
    by_contra! ge
    have mem : u (i.1,false) ≤ t ∧ t ≤ u (i.1,true) := by unfold l at *; omega
    exact ((range_iff sch i.1 t).mp mem).elim (free _) (free _)
  refine ⟨t,lo,le_rfl,Nat.le_add_right _ _,?_,?_⟩
  · unfold l at *
    omega
  intro z hz hz' j hit
  have there := inside sch hit
  by_cases eq : i.1 = j.1
  · rw [← eq] at there
    omega
  have sep := sch.2 _ _ eq
  unfold l at *
  omega

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # Strip rectangles and their contacts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

def box (s t : V → ℕ) (l r lo hi : ℕ) := {v | l ≤ s v ∧ s v ≤ r ∧ lo ≤ t v ∧ t v ≤ hi}

def layer (s : V → ℕ) (A : ℕ) := {v | s v ≤ A+4}

/-- A row meeting a mark has two possible directions of attachment.
An initial segment starting at the outside attaches on the side indicated
by f. A sufficiently wide final segment attaches in either direction. -/
def CanAttach (a z : E → V) (s t : V → ℕ) (A y : ℕ) (f : Bool) :=
  ∀ (w : Bits V) (S : Set V) (q : Bool) (v : V) (l r : ℕ),
    t v = y → l ≤ s v → s v ≤ r → 1 ≤ l → r ≤ A →
    ((l = 1 ∧ f = q) ∨ (l+1 ≤ A ∧ r = A)) →
    box s t l r y y ⊆ S → box s t 1 A (nextRow y q) (nextRow y q) ⊆ S →
    (∀ e, a e ∈ S → z e ∈ S → w (a e) = w (z e)) →
    ∃ u ∈ box s t 1 A (nextRow y q) (nextRow y q), w v = w u

structure Canvas (a z : E → V) (s t : V → ℕ) (A N : ℕ) (f : ℕ → Bool) : Prop where
  wide : 4 ≤ A
  long : 4 ≤ N
  bounds : ∀ v, 1 ≤ s v ∧ 1 ≤ t v ∧ t v ≤ N
  small : ∀ e, close 1 (s (a e)) (s (z e))
  full : ∀ x y, 2 ≤ x → x ≤ A+4 → 1 ≤ y → y ≤ N → ∃ v, s v = x ∧ t v = y
  rect : ∀ l r lo hi, 1 ≤ l → l+3 ≤ r → r ≤ A+4 → 1 ≤ lo → lo+3 ≤ hi → hi ≤ N →
    Tied a z (box s t l r lo hi)
  neighbor : ∀ y, 1 ≤ y → y < N →
    Bridge a z (box s t 1 A y y) (box s t 1 A (y+1) (y+1))
  endRow : ∀ y, 1 ≤ y → y < N →
    Bridge a z (box s t 1 A y (y+1)) (box s t (A+1) (A+4) 1 N)
  attach : ∀ y, 12 ≤ y → y+12 ≤ N → CanAttach a z s t A y (f y)

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # Assigning each end row to ground or a strip -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

variable {f : ℕ → Bool} {c : PairIndex J → ℕ → Bool}

def chosen (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool) (i : PairIndex J)
    (s t : ℕ) :=
  body u i t ∨ (t = u i ∧ c i s ≠ i.2)

def hue (A : ℕ) (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool)
    (s t : V → ℕ) (v : V) : Option (PairIndex J) :=
  if h : s v ≤ A ∧ ∃ i, chosen u c i (s v) (t v) then some h.2.choose else none

def Cut (A : ℕ) (f : Bool) (c : ℕ → Bool) :=
  (∀ x, 1 ≤ x → x ≤ A → c x = false) ∨
  ∃ k, k+2 ≤ A ∧ ∀ x, 1 ≤ x → x ≤ A → c x = if x ≤ k then f else !f

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # The end row of each strip attaches in exactly one direction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

variable {f : ℕ → Bool} {c : PairIndex J → ℕ → Bool}
    {C : Canvas a z s t A N f} {U : Schedule N u} {j : PairIndex J}

theorem hueEq :
    ∀ {J V : Type} (N A : ℕ) (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool)
      (s t : V → ℕ), Schedule N u → ∀ v i,
      hue A u c s t v = some i ↔ s v ≤ A ∧ chosen u c i (s v) (t v) := by
  intro J V N A u c s t sched v i
  unfold hue
  split
  · rename_i h
    have ext (j) (b : chosen u c j (s v) (t v)) : extent u j (t v) :=
      b.elim Or.inr (fun w ↦ Or.inl w.1)
    constructor
    · intro eq
      cases Option.some.inj eq
      exact ⟨h.1,h.2.choose_spec⟩
    exact fun b ↦ congrArg some (unique N u sched _ _ _ (ext _ h.2.choose_spec) (ext _ b.2))
  rename_i h
  exact iff_of_false (by simp) (fun w ↦ h ⟨w.1,i,w.2⟩)

theorem endHue :
    ∀ {J V : Type} (N A : ℕ) (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool)
      (s t : V → ℕ), Schedule N u → ∀ v i, s v ≤ A → t v = u i →
        hue A u c s t v = if c i (s v) = i.2 then none else some i := by
  intro J V N A u c s t sched v i small atEnd
  split
  · rename_i h
    obtain ⟨_,_,_,_,_,no,_⟩ := lengths N u sched i
    cases val : hue A u c s t v with
    | none => rfl
    | some j =>
      rcases ((hueEq N A u c s t sched v j).mp val).2 with hit|⟨hit,bad⟩
      · have same := unique N u sched i j (t v) (.inl atEnd) (.inr hit)
        subst j
        exact (no (atEnd ▸ hit)).elim
      have same := unique N u sched i j _ (.inl atEnd) (.inl hit)
      subst j
      contradiction
  rename_i ne
  exact (hueEq N A u c s t sched v i).mpr ⟨small,.inr ⟨atEnd,ne⟩⟩

theorem vacant (sched : Schedule N u) (op : openRow u (t v)) :
    hue A u c s t v = none := by
  cases val : hue A u c s t v with
  | none => rfl
  | some j =>
    have h := ((hueEq _ _ _ _ _ _ sched _ _).mp val).2
    exact (op j (h.elim Or.inr (fun w ↦ Or.inl w.1))).elim

private theorem piece {g : ℕ → Bool} {x : ℕ} {q : Bool}
    (cut : Cut A q g) (large : 4 ≤ A) (lo : 1 ≤ x) (hi : x ≤ A) :
    ∃ l r, l ≤ x ∧ x ≤ r ∧ 1 ≤ l ∧ r ≤ A ∧
      ((l = 1 ∧ q = g x) ∨ (l+1 ≤ A ∧ r = A)) ∧
      ∀ y, l ≤ y → y ≤ r → g y = g x := by
  rcases cut with full|⟨k,small,split⟩
  · exact ⟨1,A,lo,hi,le_rfl,le_rfl,.inr ⟨by omega,rfl⟩,fun y l r ↦
      (full y l r).trans (full x lo hi).symm⟩
  by_cases left : x ≤ k
  · refine ⟨1,k,lo,left,le_rfl,by omega,.inl ⟨rfl,?_⟩,?_⟩
    · rw [split x lo hi,ite_eq_left left]
    intro y ly hy
    rw [split y ly (by omega),split x lo hi,ite_eq_left hy,ite_eq_left left]
  refine ⟨k+1,A,by omega,hi,by omega,le_rfl,.inr ⟨by omega,rfl⟩,?_⟩
  intro y ly hy
  rw [split y (by omega) hy,split x lo hi,ite_eq_right (by omega),ite_eq_right left]

theorem exitRow :
    ∀ {E V J : Type} (a z : E → V) (N A : ℕ) (s t : V → ℕ) (f : ℕ → Bool)
      (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool), Canvas a z s t A N f → Schedule N u →
      ∀ i, Cut A (f (u i)) (c i) → ∀ v, s v ≤ A → t v = u i → ∀ w : Bits V,
      let S := zone (layer s A) (hue A u c s t) (hue A u c s t v)
      (∀ e, a e ∈ S → z e ∈ S → w (a e) = w (z e)) →
        ∃ y ∈ S, w v = w y ∧ s y ≤ A ∧ t y = nextRow (u i) (c i (s v)) := by
  intro E V J a z N A s t f u c sheet sched i cut v small atEnd w S flat
  obtain ⟨lo,hi,_,_,_,_,marked,other⟩ := lengths _ _ sched i
  obtain ⟨l,r,hx,hy,low,high,how,all⟩ :=
    piece cut sheet.wide (sheet.bounds v).1 small
  have here : box s t l r (u i) (u i) ⊆ S := by
    rintro y ⟨left,right,h,k⟩
    have fit := right.trans high
    refine ⟨show s y ≤ A+4 by omega,?_⟩
    rw [endHue _ _ _ _ _ _ sched v i small atEnd,
      endHue _ _ _ _ _ _ sched y i fit (le_antisymm k h),all _ left right]
  have there : box s t 1 A (nextRow (u i) (c i (s v))) (nextRow (u i) (c i (s v))) ⊆ S := by
    rintro y ⟨_,bound,h,k⟩
    have ht := le_antisymm k h
    refine ⟨show s y ≤ A+4 by omega,?_⟩
    rw [endHue _ _ _ _ _ _ sched v i small atEnd]
    split
    · rename_i hit
      rw [hit] at ht
      exact vacant sched (ht.symm ▸ other)
    rename_i miss
    have bit : c i (s v) = !i.2 := by
      revert miss
      cases c i (s v) <;> cases i.2 <;> simp
    rw [bit] at ht
    exact (hueEq _ _ _ _ _ _ sched _ i).mpr ⟨bound,.inl (ht.symm ▸ marked)⟩
  obtain ⟨y,hy,same⟩ := sheet.attach _ lo hi w S _ v l r atEnd hx hy low high how here there flat
  exact ⟨y,there hy,same,hy.2.1,le_antisymm hy.2.2.2 hy.2.2.1⟩

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # Connected strip regions, ground and pair contacts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

variable {f : ℕ → Bool} {c : PairIndex J → ℕ → Bool}
    {C : Canvas a z s t A N f} {U : Schedule N u} {j : PairIndex J}

def base (s t : V → ℕ) (A : ℕ) (u : PairIndex J → ℕ) (i : PairIndex J) :=
  box s t 1 A (start u i) (stop u i)

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # Coordinates relative to one side of a wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

structure Side where
  vertical : Bool
  upper : Bool

instance finiteSide : Fintype Side :=
  Fintype.ofEquiv (Bool × Bool)
    ⟨fun p ↦ ⟨p.1,p.2⟩, fun e ↦ (e.vertical,e.upper), fun _ ↦ rfl, fun _ ↦ rfl⟩

def size (r : ℕ) (e : Side) := if e.vertical then 2*r else r
def length (r : ℕ) (e : Side) := if e.vertical then r else 2*r

def insideOf (n : ℕ) (b : Bool) (x : ℕ) := if b then n+1 - x else x

def depth (e : Side) (P : Site r) :=
  insideOf (size r e) e.upper (if e.vertical then col P else row P)

def along (e : Side) (P : Site r) := if e.vertical then row P else col P

def direction (r : ℕ) (e : Side) (y : ℕ) :=
  decide (((if e.upper then 2*r else 1) + y) % 2 = 1)

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # Controlling the marks at the two ends of a pair -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

def AtEnd (s t : V → ℕ) (A : ℕ) (a z : E → V) (D : E → ℕ)
    (v : Nodes V D) (y : ℕ) :=
  Sum.elim (fun P ↦ t P = y ∧ 1 ≤ s P ∧ s P + 2 ≤ A)
    (fun e ↦ t (a e.1) = y ∧ 1 ≤ s (a e.1) ∧ s (a e.1) + 2 ≤ A ∧
      ((s (a e.1) = s (z e.1) ∧ t (z e.1) = y+1) ∨
      (t (z e.1) = y ∧ 1 ≤ s (z e.1) ∧
       (s (a e.1)+1 = s (z e.1) ∨ s (z e.1)+1 = s (a e.1))))) v

def onEnd (side : Bool) (c : ℕ → Bool) (x : ℕ) := decide (c x ≠ side)

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # The geometric alternative for large separated sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {e : Side} {x : PairIndex J → Mark D} {X Y : Set (Mark D)}

def stripWidth (h : ℕ) := margin h + 4
def spacing (h : ℕ) := guarding h (stripWidth h + 6)

def usable (r h : ℕ) : Set (Site r) :=
  {P | ∀ e, depth e P + 2 ≤ stripWidth h → 12 ≤ along e P ∧ along e P + 12 ≤ length r e}

def deep (r h : ℕ) : Set (Site r) := {P | Tracks.inside P (2*spacing h)}

def ratio (n k : ℕ) := n + Fintype.card Side * (2*k)

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # Uniform bounds for corner exceptions and repeated colors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {e : Side} {x : PairIndex J → Mark D} {X Y : Set (Mark D)}

open TableRegion

abbrev Shade (k : ℕ) := Fin (2*k+1) × Fin (2*k+1)

def shade (k : ℕ) (P : Site r) : Shade k :=
  (⟨col P % (2*k+1), Nat.mod_lt _ (by omega)⟩,
   ⟨row P % (2*k+1), Nat.mod_lt _ (by omega)⟩)

abbrev CornerCode (h : ℕ) := Side × Fin (stripWidth h + 1) × Bool × Fin 13

def center (r : ℕ) :=
  {P : Site r | within (r / 1000) (col P) (row P) r (r/2)}

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # Colors of neighboring wall sites and depth of the central region -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Tracks

/-- A neighborhood projects to at most one full period in each coordinate. -/
private theorem same_coordinate {x y z k : ℕ} (hy : close k x y) (hz : close k x z)
    (eq : y % (2*k+1) = z % (2*k+1)) : y = z := by
  unfold close at hy hz
  rcases lt_trichotomy y z with lt | same | gt
  · have dvd := (Nat.modEq_iff_dvd' lt.le).mp eq
    have := Nat.le_of_dvd (by omega) dvd
    omega
  · exact same
  have dvd := (Nat.modEq_iff_dvd' gt.le).mp eq.symm
  have := Nat.le_of_dvd (by omega) dvd
  omega

theorem colors :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    open TableRegion in
    ∀ r k, Coloring (far k) (shade (r := r) k) := by
  intro r k
  constructor
  · intro P
    unfold far within close
    omega
  · exact fun h ↦ ⟨h.1.symm,h.2.symm⟩
  intro P Q R hq hr eq
  exact (wallPoints r).2.2 Q R
    (same_coordinate hq.1 hr.1 (congrArg Fin.val (congrArg Prod.fst eq)))
    (same_coordinate hq.2 hr.2 (congrArg Fin.val (congrArg Prod.snd eq)))

theorem central :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    open TableRegion in
    ∀ r h, 10*(spacing h+1) ≤ r → center r ⊆ deep r h := by
  intro r h size P hp
  change within (r / 1000) (col P) (row P) r (r/2) at hp
  change Tracks.inside P (2*spacing h)
  unfold within close at hp
  unfold Tracks.inside
  omega

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # Localizing the summands meeting the middle of a wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {e : Side} {x : PairIndex J → Mark D} {X Y : Set (Mark D)}

open Replication PotentialTable TableRegion

variable {F H : Type} {T : Relations.Rel F (Mark D)} {q : F → H} {B' : Set (Site r)}

def middle (r : ℕ) := {P : Site r | Tracks.inside P (r/4)} ∪ center r

def Active (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (j : H) (P : Site r) :=
  ∃ v : Mark D, owner D v = P ∧ meets T q j v

def LocalParts (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (B : Set (Site r)) (k : ℕ) :=
  Supports T q ∧
    ∀ j, (∃ P ∈ middle r, P ∉ B ∧ Active D T q j P) →
      ∀ P Q, P ∉ B → Q ∉ B → Active D T q j P → Active D T q j Q → far k P Q

def wallSpace [Fintype F] (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) :=
  display (source (lo r) D) (target (hi r) D) T

def Near [Fintype F] (D : Link r → ℕ) (U : Relations.Rel F (Steps D)) (k b : ℕ) :=
  ∃ (H : Type) (_ : Fintype H) (T : Relations.Rel F (Mark D)) (q : F → H) (B : Set (Site r)),
    Faithful T ∧ EvenMarks T ∧ B.ncard ≤ k ∧ distance U (wallSpace D T) ≤ b ∧
    LocalParts D T q B k

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # The exact central window, including odd wall heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {e : Side} {x : PairIndex J → Mark D} {X Y : Set (Mark D)}

open Replication PotentialTable TableRegion

variable {F H : Type} {T : Relations.Rel F (Mark D)} {q : F → H} {B' : Set (Site r)}

/-- Both axes are scaled by 1000, retaining the half-integral center exactly. -/
def window (r : ℕ) :=
  {P : Site r | close r (1000 * col P) (1000 * r) ∧ close r (1000 * row P) (500 * r)}

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # The first diameter conclusion in the precise source window -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem inWindow :
    open Relations BoxGrid Subdivision Switch Tracks in
    open Wall in
    open Replication PotentialTable TableRegion in
    ∀ r, window r ⊆ middle r := by
  intro r P bound
  left
  change Tracks.inside P (r/4)
  change Tracks.close r (1000 * Tracks.col P) (1000 * r) ∧
    Tracks.close r (1000 * Tracks.row P) (500 * r) at bound
  unfold Tracks.inside Tracks.close at *
  omega

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # Connectivity of rectangles in the four side coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Tracks Wall

theorem rectTied :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    ∀ (r l u b c : ℕ), 1 ≤ l → l+3 ≤ u → u ≤ 2*r → 1 ≤ b → b ≤ c → c ≤ r →
      Tied (lo r) (hi r) (box col row l u b c) := by
  intro r l u b c hl width hu hb hbc hc w step
  let S := box (col (r := r)) row l u b c
  have horizontal (P Q : Site r) (hp : P ∈ S) (hq : Q ∈ S) (same : row P = row Q) :
      w P = w Q := by
    apply wallLine r P Q S w same _ step
    intro T ht ht₁ ht₂
    simp only [S, box, Set.mem_ofPred_eq] at hp hq ⊢
    omega
  have point (x y : ℕ) (hx : l+1 ≤ x) (hx' : x ≤ l+2) (hy : b ≤ y) (hy' : y ≤ c) :
      ∃ P ∈ S, col P = x ∧ row P = y := by
    have valid : Point r x y := by
      unfold Point
      split_ifs <;> omega
    obtain ⟨P,px,py⟩ := (wallPoints r).2.1 x y valid
    exact ⟨P,⟨by omega, by omega, by omega, by omega⟩,px,py⟩
  obtain ⟨O,ho,_,baseRow⟩ := point (l+1) b le_rfl (by omega) le_rfl hbc
  have reach (y : ℕ) (hy : b ≤ y) (hy' : y ≤ c) :
      ∀ P ∈ S, row P = y → w O = w P := by
    induction y, hy using Nat.le_induction with
    | base =>
      intro P hp py
      exact horizontal O P ho hp (baseRow.trans py.symm)
    | succ y hy ih =>
      intro P hp py
      have parity : ∃ x, l+1 ≤ x ∧ x ≤ l+2 ∧ (x+y)%2 = 1 := by
        by_cases h : (l+1+y)%2 = 1
        · exact ⟨l+1,le_rfl,by omega,h⟩
        exact ⟨l+2,by omega,le_rfl,by omega⟩
      obtain ⟨x,hx,hx',odd⟩ := parity
      obtain ⟨L,hL,lx,ly⟩ := point x y hx hx' hy (by omega)
      obtain ⟨H,hH,hx,hy⟩ := point x (y+1) hx hx' (by omega) hy'
      obtain ⟨e,left,right⟩ := (wallSteps r L H).mpr
        (.inr ⟨lx.trans hx.symm,by omega,by omega⟩)
      have vertical := step e (left.symm ▸ hL) (right.symm ▸ hH)
      rw [left,right] at vertical
      exact (ih (by omega) L hL ly).trans
        (vertical.trans (horizontal H P hH hp (hy.trans py.symm)))
  intro P hp Q hq
  exact (reach _ hp.2.2.1 hp.2.2.2 P hp rfl).symm.trans
    (reach _ hq.2.2.1 hq.2.2.2 Q hq rfl)

theorem sideBox :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    ∀ (r A : ℕ) (e : Side), 4 ≤ A → A+10 ≤ r →
      ∀ l u b c, 1 ≤ l → l+3 ≤ u → u ≤ A+4 → 1 ≤ b → b+3 ≤ c → c ≤ length r e →
      Tied (lo r) (hi r) (box (depth e) (along e) l u b c) := by
  intro r A e _ room l u b c hl width hu hb height hc
  rcases e with ⟨_ | _, _ | _⟩ <;> simp only [length, Bool.false_eq_true, ↓reduceIte] at hc
  · have eq : box (depth ⟨false,false⟩ (r := r)) (along ⟨false,false⟩) l u b c =
        box col row b c l u := by
      ext P
      simp only [box, Set.mem_ofPred_eq, depth, along, insideOf, Bool.false_eq_true, ↓reduceIte]
      omega
    rw [eq]
    exact rectTied r b c l u hb height hc hl (by omega) (by omega)
  · have eq : box (depth ⟨false,true⟩ (r := r)) (along ⟨false,true⟩) l u b c =
        box col row b c (r+1-u) (r+1-l) := by
      ext P
      simp only [box, Set.mem_ofPred_eq, depth, along, insideOf, size,
        Bool.false_eq_true, ↓reduceIte]
      omega
    rw [eq]
    exact rectTied r b c _ _ hb height hc (by omega) (by omega) (by omega)
  · exact rectTied r l u b c hl width (by omega) hb (by omega) hc
  · have eq : box (depth ⟨true,true⟩ (r := r)) (along ⟨true,true⟩) l u b c =
        box col row (2*r+1-u) (2*r+1-l) b c := by
      ext P
      simp only [box, Set.mem_ofPred_eq, depth, along, insideOf, size, ↓reduceIte]
      omega
    rw [eq]
    exact rectTied r _ _ b c (by omega) (by omega) (by omega) hb (by omega) hc

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # Joining the open rows and grounded ends to one common rectangle -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Tracks

theorem freeTie :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    ∀ {E V J : Type} (a z : E → V) (N A : ℕ) (s t : V → ℕ) (f : ℕ → Bool)
      (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool), Canvas a z s t A N f → Schedule N u →
      (∀ i, Cut A (f (u i)) (c i)) →
      (zone (layer s A) (hue A u c s t) none).Nonempty ∧
        Tied a z (zone (layer s A) (hue A u c s t) none) := by
  intro E V J a z N A s t f u c sheet sched cuts
  let S := zone (layer s A) (hue A u c s t) none
  let G := box s t (A+1) (A+4) 1 N
  have wide := sheet.wide
  have long := sheet.long
  have sub : G ⊆ S := by
    rintro y ⟨left,right,_,_⟩
    exact ⟨right,by simp [hue,show ¬ s y ≤ A by omega]⟩
  obtain ⟨o,so,to'⟩ := sheet.full (A+1) 1 (by omega) (by omega) le_rfl (by omega)
  have root : o ∈ G := ⟨so.ge,by omega,to'.ge,by omega⟩
  refine ⟨⟨o,sub root⟩,?_⟩
  intro w flat
  have ground (y) (hy : y ∈ G) : w y = w o :=
    sheet.rect (A+1) (A+4) 1 N (by omega) (by omega) le_rfl le_rfl long le_rfl w
      (fun e l r ↦ flat e (sub l) (sub r)) y hy o root
  have free (v) (sv : s v ≤ A) (op : openRow u (t v)) : w v = w o := by
    obtain ⟨depth,lo,hi⟩ := sheet.bounds v
    obtain ⟨l,start,lv,vl,bound,rows⟩ := openInterval N u sched long _ lo hi op
    have clear : box s t 1 (A+4) l (l+3) ⊆ S := by
      rintro y ⟨_,sy,yl,yh⟩
      exact ⟨sy,vacant sched (rows _ yl yh)⟩
    obtain ⟨y,sy,ty⟩ := sheet.full (A+1) l (by omega) (by omega) start (by omega)
    refine Eq.trans ?_ (ground y ⟨sy.ge,by omega,by omega,by omega⟩)
    exact sheet.rect 1 (A+4) l (l+3) le_rfl (by omega) le_rfl start le_rfl bound w
      (fun e h k ↦ flat e (clear h) (clear k)) v ⟨depth,by omega,lv,vl⟩
      y ⟨by omega,by omega,ty.ge,by omega⟩
  have same (v) (hv : v ∈ S) : w v = w o := by
    by_cases small : s v ≤ A
    · by_cases op : openRow u (t v)
      · exact free v small op
      unfold openRow at op
      push Not at op
      obtain ⟨i,hit⟩ := op
      have none : hue A u c s t v = none := hv.2
      rcases hit with atEnd|body
      · have bit : c i (s v) = i.2 := by
          by_contra bad
          rw [endHue _ _ _ _ _ _ sched v i small atEnd,ite_eq_right bad] at none
          contradiction
        have step := exitRow a z N A s t f u c sheet sched i (cuts i) v small atEnd w
        rw [none] at step
        obtain ⟨y,_,eq,sy,ty⟩ := step flat
        rw [bit] at ty
        obtain ⟨_,_,_,_,_,_,_,openNext⟩ := lengths _ _ sched i
        exact eq.trans (free y sy (ty.symm ▸ openNext))
      have marked := (hueEq N A u c s t sched v i).mpr ⟨small,.inl body⟩
      exact (Option.some_ne_none _ (marked.symm.trans none)).elim
    exact ground v ⟨by omega,hv.1,(sheet.bounds v).2⟩
  exact fun v hv y hy ↦ (same v hv).trans (same y hy).symm

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # The core rectangle and the attached end row of each strip -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

theorem hull :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch Tracks in
    ∀ {E V J : Type} (a z : E → V) (N A : ℕ) (s t : V → ℕ) (f : ℕ → Bool)
      (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool), Canvas a z s t A N f → Schedule N u →
      ∀ i, (base s t A u i).Nonempty ∧ Tied a z (base s t A u i) ∧
        base s t A u i ⊆ zone (layer s A) (hue A u c s t) (some i) := by
  intro E V J a z N A s t f u c sheet sched i
  obtain ⟨_,_,lo,len,hi,_⟩ := lengths N u sched i
  have wide := sheet.wide
  refine ⟨?_,sheet.rect 1 A _ _ le_rfl wide (by omega) lo len hi,?_⟩
  · obtain ⟨v,hv,ht⟩ := sheet.full 2 (start u i) le_rfl (by omega) lo (by omega)
    exact ⟨v,by unfold base box; simp only [Set.mem_ofPred_eq]; omega⟩
  rintro v ⟨_,sv,tv⟩
  exact ⟨show s v ≤ A+4 by omega,(hueEq N A u c s t sched v i).mpr ⟨sv,.inl tv⟩⟩

/-- Every vertex of the end row assigned to this strip takes the same
potential as a vertex in its core rectangle. -/
theorem pairTie :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch Tracks in
    ∀ {E V J : Type} (a z : E → V) (N A : ℕ) (s t : V → ℕ) (f : ℕ → Bool)
      (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool), Canvas a z s t A N f → Schedule N u →
      (∀ i, Cut A (f (u i)) (c i)) →
      ∀ i, Tied a z (zone (layer s A) (hue A u c s t) (some i)) := by
  intro E V J a z N A s t f u c sheet sched cut i w flat
  obtain ⟨⟨p,hp⟩,tied,sub⟩ := hull a z N A s t f u c sheet sched i
  have core := tied w (fun e h k ↦ flat e (sub h) (sub k)) p hp
  have same (v : V) (eq : hue A u c s t v = some i) : w p = w v := by
    obtain ⟨small,hit⟩ := (hueEq N A u c s t sched v i).mp eq
    rcases hit with body | ⟨atEnd,ne⟩
    · exact core v ⟨(sheet.bounds v).1,small,body⟩
    have take := exitRow a z N A s t f u c sheet sched i (cut i) v small atEnd w
    rw [eq] at take
    obtain ⟨y,_,value,sy,ty⟩ := take flat
    have bit : c i (s v) = !i.2 := by
      revert ne
      cases c i (s v) <;> cases i.2 <;> simp
    rw [bit] at ty
    obtain ⟨_,_,_,_,_,_,next,_⟩ := lengths N u sched i
    exact (core y ⟨(sheet.bounds y).1,sy,ty.symm ▸ next⟩).trans value.symm
  exact fun v hv y hy ↦ (same v hv.2).symm.trans (same y hy.2)

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # The partition from consecutive pairs and independent end rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

variable {f : ℕ → Bool} {c : PairIndex J → ℕ → Bool}
    {C : Canvas a z s t A N f} {U : Schedule N u} {j : PairIndex J}

private theorem enlarge {P Q U W : Set V} (h : Bridge a z P Q) (hu : P ⊆ U)
    (hw : Q ⊆ W) : Bridge a z U W := by
  obtain ⟨e,⟨he,ke⟩|⟨he,ke⟩⟩ := h
  · exact ⟨e,.inl ⟨hu he,hw ke⟩⟩
  exact ⟨e,.inr ⟨hw he,hu ke⟩⟩

private theorem edge_contact (sheet : Canvas a z s t A N f) (sched : Schedule N u)
    (c : PairIndex J → ℕ → Bool) (i : PairIndex J) :
    Bridge a z (zone (layer s A) (hue A u c s t) none)
      (zone (layer s A) (hue A u c s t) (some i)) := by
  obtain ⟨_,_,lo,long,hi,_⟩ := lengths N u sched i
  have contact := sheet.endRow _ lo (by omega)
  obtain ⟨e,h⟩ := enlarge contact (U := zone (layer s A) (hue A u c s t) (some i))
    (W := zone (layer s A) (hue A u c s t) none)
    (Set.Subset.trans (by
      rintro v ⟨a,b,c,d⟩
      exact ⟨a,b,c,show t v ≤ stop u i by omega⟩)
      (hull a z N A s t f u c sheet sched i).2.2) (by
      rintro v ⟨hv,le,_⟩
      exact ⟨le,by rw [hue,dite_eq_right (fun h ↦ by have := h.1; omega)]⟩)
  exact ⟨e,h.symm⟩

private theorem partner_contact (sheet : Canvas a z s t A N f) (sched : Schedule N u)
    (j : J) : Bridge a z (base s t A u (j,false)) (base s t A u (j,true)) := by
  have fits := sched.1 j
  refine enlarge (sheet.neighbor (u (j,false)+4) (by omega) (by omega)) ?_ ?_
  all_goals
    rintro v ⟨a,b,c,d⟩
    refine ⟨a,b,?_,?_⟩ <;> simp only [start,stop,Bool.false_eq_true,↓reduceIte] <;> omega

theorem fill :
    ∀ {E V J : Type} (a z : E → V) (N A : ℕ) (s t : V → ℕ) (f : ℕ → Bool)
      (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool), Canvas a z s t A N f → Schedule N u →
      (∀ i, Cut A (f (u i)) (c i)) → Paint a z (layer s A) (hue A u c s t) := by
  intro E V J a z N A s t f u c sheet sched cuts
  have ground := freeTie a z N A s t f u c sheet sched cuts
  have inside := hull a z N A s t f u c sheet sched
  refine ⟨?_,?_,edge_contact sheet sched c,?_,?_,?_⟩
  · rintro (_|i)
    · exact ground.1
    exact (inside i).1.mono (inside i).2.2
  · rintro (_|i)
    · exact ground.2
    exact pairTie a z N A s t f u c sheet sched cuts i
  · intro j
    exact enlarge (partner_contact sheet sched j) (inside _).2.2 (inside _).2.2
  all_goals
    intro e _ h
    change ¬ _ ≤ A+4 at h
    have near := sheet.small e
    unfold close at near
    rw [hue,dite_eq_right (fun h ↦ by have := h.1; omega)]

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end

/-! # Attaching a partial row of a side strip to a neighboring full row -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Wall Tracks Relations

variable {r A y : ℕ} {upper : Bool}

private theorem horizontal (low : 12 ≤ y) (high : y+12 ≤ 2*r) :
    CanAttach (lo r) (hi r) (depth ⟨false,upper⟩) (along ⟨false,upper⟩) A y
      (direction r ⟨false,upper⟩ y) := by
  intro w S q P l u alongP pl pu left right _ here there flat
  change col P = y at alongP
  have hp := (wallPoints r).1 P
  have point : Point r (nextRow y q) (row P) := by
    unfold Point at hp ⊢
    cases q <;> simp only [nextRow,Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> omega
  obtain ⟨Q,qx,qy⟩ := (wallPoints r).2.1 _ _ point
  have old : P ∈ S := here ⟨pl,pu,alongP.ge,alongP.le⟩
  have same : depth ⟨false,upper⟩ Q = depth ⟨false,upper⟩ P := by simp [depth,qy]
  have mem : Q ∈ box (depth ⟨false,upper⟩) (along ⟨false,upper⟩) 1 A
      (nextRow y q) (nextRow y q) :=
    ⟨(left.trans pl).trans_eq same.symm,same.trans_le (pu.trans right),qx.ge,qx.le⟩
  refine ⟨Q,mem,?_⟩
  have new := there mem
  cases q
  · change col Q = y-1 at qx
    obtain ⟨e,rfl,rfl⟩ := (wallSteps r Q P).mpr (.inl ⟨by omega,qy⟩)
    exact (flat e new old).symm
  change col Q = y+1 at qx
  obtain ⟨e,rfl,rfl⟩ := (wallSteps r P Q).mpr (.inl ⟨by omega,qy.symm⟩)
  exact flat e old new

/-- Depth one has the prescribed direction. The final two depths provide
both directions since adjacent columns have opposite parity. -/
private theorem choose_col {l u : ℕ} {q : Bool} (wide : 4 ≤ A) (room : A+10 ≤ r)
    (order : l ≤ u) (side : (l = 1 ∧ direction r ⟨true,upper⟩ y = q) ∨
      (l+1 ≤ A ∧ u = A)) :
    ∃ x, 1 ≤ x ∧ x ≤ 2*r ∧ l ≤ insideOf (2*r) upper x ∧ insideOf (2*r) upper x ≤ u ∧
      decide ((x+y)%2 = 1) = q := by
  rcases side with ⟨initial,dir⟩|⟨final,rfl⟩
  · refine ⟨if upper then 2*r else 1,?_,?_,?_,?_,dir⟩ <;>
      cases upper <;> simp [insideOf] <;> omega
  let a := insideOf (2*r) upper u
  let b := insideOf (2*r) upper (u-1)
  by_cases hit : decide ((a+y)%2 = 1) = q
  · refine ⟨a,?_,?_,?_,?_,hit⟩ <;> cases upper <;> simp [a,insideOf] <;> omega
  refine ⟨b,?_,?_,?_,?_,?_⟩
  all_goals cases upper <;> cases q <;> simp [a,b,insideOf] at hit ⊢ <;> omega

private theorem vertical (wide : 4 ≤ A) (room : A+10 ≤ r) (low : 12 ≤ y) (high : y+12 ≤ r) :
    CanAttach (lo r) (hi r) (depth ⟨true,upper⟩) (along ⟨true,upper⟩) A y
      (direction r ⟨true,upper⟩ y) := by
  intro w S q P l u alongP pl pu left right side here there flat
  change row P = y at alongP
  obtain ⟨x,bx,tx,lx,ux,dir⟩ := choose_col wide room (pl.trans pu) side
  have point (k : ℕ) (bot : 1 < k) (top : k < r) : Point r x k := by
    unfold Point
    omega
  obtain ⟨U,ux',uy⟩ := (wallPoints r).2.1 _ _ (point y (by omega) (by omega))
  obtain ⟨Q,qx,qy⟩ := (wallPoints r).2.1 _ _ (point (nextRow y q)
    (by cases q <;> simp [nextRow] <;> omega) (by cases q <;> simp [nextRow] <;> omega))
  have old : U ∈ S := by
    apply here
    simp only [box,Set.mem_ofPred_eq,depth,along,size,↓reduceIte,ux',uy]
    exact ⟨lx,ux,le_rfl,le_rfl⟩
  have mem : Q ∈ box (depth ⟨true,upper⟩) (along ⟨true,upper⟩) 1 A
      (nextRow y q) (nextRow y q) := by
    simp only [box,Set.mem_ofPred_eq,depth,along,size,↓reduceIte,qx,qy]
    exact ⟨left.trans lx,ux.trans right,le_rfl,le_rfl⟩
  refine ⟨Q,mem,Eq.trans ?_ (show w U = w Q from ?_)⟩
  · refine wallLine r P U S w (alongP.trans uy.symm) ?_ flat
    intro T level loT hiT
    apply here
    simp only [box,Set.mem_ofPred_eq,depth,along,size,↓reduceIte] at pl pu ⊢
    cases upper <;> simp [insideOf] at pl pu lx ux ⊢ <;> omega
  have new := there mem
  cases q
  · change row Q = y-1 at qy
    simp at dir
    obtain ⟨e,rfl,rfl⟩ := (wallSteps r Q U).mpr (.inr ⟨by omega,by omega,by omega⟩)
    exact (flat e new old).symm
  change row Q = y+1 at qy
  simp at dir
  obtain ⟨e,rfl,rfl⟩ := (wallSteps r U Q).mpr (.inr ⟨by omega,by omega,by omega⟩)
  exact flat e old new

theorem sideAttach :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open BoxGrid Subdivision Switch in
    ∀ (r A : ℕ) (e : Side), 4 ≤ A → A+10 ≤ r →
      ∀ y, 12 ≤ y → y+12 ≤ length r e →
        CanAttach (lo r) (hi r) (depth e) (along e) A y (direction r e y) := by
  rintro r A ⟨verticalSide,upper⟩ wide room y low high
  cases verticalSide
  · exact horizontal low high
  exact vertical wide room low high

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # Ordering marked vertices and pairing consecutive positions -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Switch Tracks
open scoped Classical

theorem wellSeparated :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations BoxGrid Subdivision in
    open Wall in
    ∀ {J : Type} (N : ℕ) (u : PairIndex J → ℕ), Schedule N u → Spaced u 12 := by
  rintro J N u sched ⟨i,b⟩ ⟨j,c⟩ ne
  have hi := sched.1 i
  have hj := sched.1 j
  unfold Gap
  by_cases eq : i = j
  · subst j
    cases b <;> cases c <;> first | exact (ne rfl).elim | omega
  have sep := sched.2 i j eq
  cases b <;> cases c <;> omega

theorem ordered :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations BoxGrid Subdivision in
    open Wall in
    ∀ {V : Type} [Fintype V] (t : V → ℕ) (N n : ℕ) (S : Set V), 2*n ≤ S.ncard →
      (∀ v ∈ S, 12 ≤ t v ∧ t v + 12 ≤ N) →
      (∀ v ∈ S, ∀ w ∈ S, v ≠ w → Gap (t v) (t w) 12) →
        ∃ x : PairIndex (Fin n) → V, Injective x ∧ Set.range x ⊆ S ∧ Schedule N (t ∘ x) := by
  intro V _ t N n S size bounds spaced
  have inj : Set.InjOn t S := by
    intro v hv w hw eq
    by_contra ne
    have gap := spaced v hv w hw ne
    unfold Gap at gap
    omega
  let T := (t '' S).toFinset
  have card : T.card = S.ncard := by
    unfold T
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,inj.ncard_image]
  let seq := T.orderEmbOfFin card
  let idx (i : PairIndex (Fin n)) : Fin S.ncard :=
    ⟨2*i.1.val + if i.2 then 1 else 0, by have := i.1.isLt; split <;> omega⟩
  have lift (i) : seq (idx i) ∈ t '' S :=
    Set.mem_toFinset.mp (T.orderEmbOfFin_mem card (idx i))
  choose x sub val using lift
  have step (i j) (lt : idx i < idx j) : t (x i) + 12 ≤ t (x j) := by
    have strict : t (x i) < t (x j) := by rw [val,val]; exact seq.strictMono lt
    have gap := spaced _ (sub i) _ (sub j) (fun eq ↦ strict.ne (congrArg t eq))
    exact gap.resolve_right (by omega)
  have sched : Schedule N (t ∘ x) := by
    constructor
    · intro i
      refine ⟨(bounds _ (sub _)).1,step _ _ ?_,(bounds _ (sub _)).2⟩
      simp [idx,Fin.lt_def]
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · left
      apply step
      simp [idx,Fin.lt_def]
      omega
    right
    apply step
    simp [idx,Fin.lt_def]
    omega
  refine ⟨x,?_,Set.range_subset_iff.mpr sub,sched⟩
  intro i j eq
  by_contra ne
  have gap := wellSeparated _ _ sched i j ne
  simp only [Function.comp_apply,eq,Gap] at gap
  omega

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # Assembling the individual cuts at scheduled end rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Switch Tracks Subdivision

variable {E V J : Type} {a z : E → V} {D : E → ℕ} {N A : ℕ} {s t : V → ℕ}
    {u : PairIndex J → ℕ} {i : PairIndex J}

private theorem same_color (sched : Schedule N u) (c d : PairIndex J → ℕ → Bool)
    (P : V) (same : ∀ i, t P = u i → c i (s P) = d i (s P)) :
    hue A u c s t P = hue A u d s t P := by
  have iff (j) : hue A u c s t P = some j ↔ hue A u d s t P = some j := by
    rw [hueEq _ _ _ _ _ _ sched,hueEq _ _ _ _ _ _ sched]
    by_cases h : t P = u j
    · simp only [chosen,same j h]
    simp [chosen,h]
  cases hc : hue A u c s t P with
  | some j => exact ((iff j).mp hc).symm
  | none =>
    cases hd : hue A u d s t P with
    | none => rfl
    | some j => exact (Option.some_ne_none j (((iff j).mpr hd).symm.trans hc)).elim

private theorem link_colors (sched : Schedule N u) (c : PairIndex J → ℕ → Bool)
    (e : E) (j : Fin (D e)) (atEnd : AtEnd s t A a z D (.inr ⟨e,j⟩) (u i))
    (cuts : (t (z e) = u i → c i (s (a e)) ≠ c i (s (z e))) ∧
      (t (z e) ≠ u i → c i (s (a e)) = false)) :
    (hue A u c s t (a e) = none ∧ hue A u c s t (z e) = some i) ∨
    (hue A u c s t (a e) = some i ∧ hue A u c s t (z e) = none) := by
  simp only [AtEnd,Sum.elim_inr] at atEnd
  obtain ⟨atA,_,fit,step⟩ := atEnd
  rw [endHue _ _ _ _ _ _ sched _ i (by omega) atA]
  rcases step with ⟨same,up⟩|⟨across,_,dist⟩
  · rw [cuts.2 (by omega)]
    obtain ⟨_,_,_,_,_,_,inner,outer⟩ := lengths _ _ sched i
    cases side : i.2
    · left
      refine ⟨rfl,(hueEq _ _ _ _ _ _ sched _ i).mpr ⟨by omega,.inl ?_⟩⟩
      rw [side] at inner
      rw [up]
      exact inner
    right
    refine ⟨rfl,vacant sched ?_⟩
    rw [side] at outer
    rw [up]
    exact outer
  rw [endHue _ _ _ _ _ _ sched _ i (by omega) across]
  have ne := cuts.1 across
  cases l : c i (s (a e)) <;> cases r : c i (s (z e)) <;>
    cases i.2 <;> simp [l,r] at ne ⊢

theorem atEnds_of_choice (choice : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid in
    open Wall in
    ∀ {E V : Type} (s t : V → ℕ) (A : ℕ) (a z : E → V) (D : E → ℕ) (v : Nodes V D)
      (y : ℕ) (f side : Bool), AtEnd s t A a z D v y →
        ∃ c : Bool → ℕ → Bool, (∀ b, Cut A f (c b)) ∧
        (∀ b P, v = Sum.inl P → onEnd side (c b) (s P) = b) ∧
        (∀ b x, (∀ P, v = Sum.inl P → s P ≠ x) → c b x = c false x) ∧
        ∀ b e (j : Fin (D e)), v = Sum.inr ⟨e,j⟩ →
          (t (z e) = y → c b (s (a e)) ≠ c b (s (z e))) ∧
          (t (z e) ≠ y → c b (s (a e)) = false))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid in
    open Wall in
    ∀ {E V J : Type} (a z : E → V) (D : E → ℕ) (N A : ℕ) (s t : V → ℕ) (f : ℕ → Bool)
      (u : PairIndex J → ℕ) (x : PairIndex J → Nodes V D),
      Canvas a z s t A N f → (∀ P Q, s P = s Q → t P = t Q → P = Q) →
      Schedule N u → (∀ i, AtEnd s t A a z D (x i) (u i)) →
        SitePaint a z D (layer s A) x := by
  intro E V J a z D N A s t f u x sheet inj sched ends
  choose cut ok selected stable split using fun i ↦
    choice s t A a z D (x i) (u i) (f (u i)) i.2 (ends i)
  let c (b : PairIndex J → Bool) (i : PairIndex J) := cut i (b i)
  refine ⟨?_,fun b ↦ hue A u (c b) s t,fun b ↦
    fill a z N A s t f u _ sheet sched (fun i ↦ ok i (b i)),?_,?_,?_⟩
  · intro i
    have h := ends i
    cases eq : x i with
    | inl P =>
      rw [eq] at h
      simp only [AtEnd,Sum.elim_inl] at h
      change s P ≤ A+4
      omega
    | inr e =>
      rw [eq] at h
      simp only [AtEnd,Sum.elim_inr] at h
      change s (a e.1) ≤ A+4 ∧ s (z e.1) ≤ A+4
      omega
  · intro b P off
    apply same_color sched
    intro i atP
    apply stable i (b i)
    intro Q hit same
    have h := ends i
    rw [hit] at h
    simp only [AtEnd,Sum.elim_inl] at h
    obtain rfl := inj Q P same (h.1.trans atP.symm)
    exact off ⟨i,hit⟩
  · intro b i P hit
    have h := ends i
    rw [hit] at h
    simp only [AtEnd,Sum.elim_inl] at h
    change hue A u (c b) s t P = if b i then some i else none
    rw [endHue N A u (c b) s t sched P i (by omega) h.1]
    have eq : onEnd i.2 (c b i) (s P) = b i := selected i _ P hit
    rw [← eq]
    by_cases side : c b i (s P) = i.2 <;> simp [onEnd,side]
  intro b i e j hit
  have h := ends i
  rw [hit] at h
  exact link_colors sched (c b) e j h (split i (b i) e j hit)

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # The canvas of a wall side -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Tracks Wall BoxGrid

variable {r A : ℕ}

/-- At depths at least two, the two omitted wall corners cause no exceptions. -/
private theorem realize (e : Side) (room : A+10 ≤ r) (x y : ℕ)
    (hx : 2 ≤ x) (ux : x ≤ A+4) (hy : 1 ≤ y) (uy : y ≤ length r e) :
    ∃ P : Site r, depth e P = x ∧ along e P = y ∧
      col P = (if e.vertical then insideOf (2*r) e.upper x else y) ∧
      row P = (if e.vertical then y else insideOf r e.upper x) := by
  have valid : Point r (if e.vertical then insideOf (2*r) e.upper x else y)
      (if e.vertical then y else insideOf r e.upper x) := by
    rcases e with ⟨_ | _, _ | _⟩ <;>
      simp [Point,insideOf,length] at uy ⊢ <;> split_ifs <;> omega
  obtain ⟨P,px,py⟩ := (wallPoints r).2.1 _ _ valid
  refine ⟨P, ?_, ?_, px, py⟩ <;>
    rcases e with ⟨_ | _, _ | _⟩ <;> simp [depth,along,size,insideOf,px,py] <;> omega

private theorem chooseParity (x y : ℕ) :
    ∃ t, x ≤ t ∧ t ≤ x+1 ∧ (t+y)%2 = 1 := by
  by_cases h : (x+y)%2 = 1
  · exact ⟨x,le_rfl,by omega,h⟩
  exact ⟨x+1,by omega,le_rfl,by omega⟩

private theorem neighbor (e : Side) (wide : 4 ≤ A) (room : A+10 ≤ r)
    (y : ℕ) (hy : 1 ≤ y) (uy : y < length r e) :
    Bridge (lo r) (hi r) (box (depth e) (along e) 1 A y y)
      (box (depth e) (along e) 1 A (y+1) (y+1)) := by
  have pick : ∃ x, 2 ≤ x ∧ x ≤ 3 ∧ (insideOf (2*r) e.upper x + y)%2 = 1 := by
    cases e.upper
    · exact chooseParity 2 y
    obtain ⟨t,ht,ut,h⟩ := chooseParity (2*r-2) y
    refine ⟨2*r+1-t,by omega,by omega,?_⟩
    simp [insideOf]
    omega
  obtain ⟨x,hx,ux,odd⟩ := pick
  obtain ⟨P,px,py,pc,pr⟩ := realize e room x y hx (by omega) hy uy.le
  obtain ⟨Q,qx,qy,qc,qr⟩ := realize e room x (y+1) hx (by omega) (by omega) uy
  have edge : ∃ j, lo r j = P ∧ hi r j = Q := by
    rw [wallSteps]
    split_ifs at pc pr qc qr <;> omega
  obtain ⟨j,rfl,rfl⟩ := edge
  exact ⟨j,.inl ⟨⟨by omega,by omega,py.ge,py.le⟩,⟨by omega,by omega,qy.ge,qy.le⟩⟩⟩

private theorem endRow (e : Side) (wide : 4 ≤ A) (room : A+10 ≤ r)
    (y : ℕ) (hy : 1 ≤ y) (uy : y < length r e) :
    Bridge (lo r) (hi r) (box (depth e) (along e) 1 A y (y+1))
      (box (depth e) (along e) (A+1) (A+4) 1 (length r e)) := by
  obtain ⟨t,ht,ut,odd⟩ := chooseParity y (if e.upper then r-A else A)
  obtain ⟨P,px,py,pc,pr⟩ := realize e room A t (by omega) (by omega) (by omega) (by omega)
  obtain ⟨Q,qx,qy,qc,qr⟩ := realize e room (A+1) t (by omega) (by omega) (by omega) (by omega)
  have first : P ∈ box (depth e) (along e) 1 A y (y+1) :=
    ⟨by omega,px.le,by omega,by omega⟩
  have last : Q ∈ box (depth e) (along e) (A+1) (A+4) 1 (length r e) :=
    ⟨qx.ge,by omega,by omega,by omega⟩
  have edge : (∃ j, lo r j = P ∧ hi r j = Q) ∨ (∃ j, lo r j = Q ∧ hi r j = P) := by
    rw [wallSteps,wallSteps]
    unfold insideOf at pc pr qc qr
    split_ifs at pc pr qc qr odd <;> omega
  rcases edge with ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
  · exact ⟨j,.inl ⟨first,last⟩⟩
  exact ⟨j,.inr ⟨last,first⟩⟩

theorem wallCanvas :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Subdivision Switch in
    ∀ (r A : ℕ) (e : Side), 4 ≤ A → A+10 ≤ r →
      Canvas (lo r) (hi r) (depth e) (along e) A (length r e) (direction r e) := by
  intro r A e wide room
  refine ⟨wide, ?_, ?_, ?_, ?_, sideBox r A e wide room, neighbor e wide room,
    endRow e wide room, sideAttach r A e wide room⟩
  · unfold length
    split <;> omega
  · intro P
    have point := (wallPoints r).1 P
    unfold Point at point
    unfold depth size insideOf along length
    split_ifs <;> omega
  · intro j
    have step := (wallSteps r (lo r j) (hi r j)).mp ⟨j,rfl,rfl⟩
    unfold close depth size insideOf
    split_ifs <;> omega
  intro x y hx ux hy uy
  obtain ⟨P,px,py,_⟩ := realize e room x y hx ux hy uy
  exact ⟨P,px,py⟩

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # Choosing cuts at a marked site or inside a subdivided edge -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

private theorem siteChoice (A p : ℕ) (f side : Bool) (low : 1 ≤ p) (high : p+2 ≤ A) :
    ∃ c : Bool → ℕ → Bool, (∀ b, Cut A f (c b)) ∧
      (∀ b, onEnd side (c b) p = b) ∧ (∀ b x, p ≠ x → c b x = c false x) := by
  let k (b : Bool) := if decide (f ≠ side) = b then p else p-1
  refine ⟨fun b x ↦ if x ≤ k b then f else !f, ?_, ?_, ?_⟩
  · intro b
    exact .inr ⟨k b, by unfold k; split <;> omega, fun _ _ _ ↦ rfl⟩
  · intro b
    have lt : ¬ p ≤ p-1 := by omega
    cases b <;> cases f <;> cases side <;> simp [onEnd,k,lt]
  intro b x ne
  have same : x ≤ k b ↔ x ≤ k false := by
    unfold k
    split_ifs <;> omega
  simp only [same]

theorem endChoice :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch Tracks in
    open Wall in
    ∀ {E V : Type} (s t : V → ℕ) (A : ℕ) (a z : E → V) (D : E → ℕ) (v : Nodes V D)
      (y : ℕ) (f side : Bool), AtEnd s t A a z D v y →
        ∃ c : Bool → ℕ → Bool, (∀ b, Cut A f (c b)) ∧
        (∀ b P, v = Sum.inl P → onEnd side (c b) (s P) = b) ∧
        (∀ b x, (∀ P, v = Sum.inl P → s P ≠ x) → c b x = c false x) ∧
        ∀ b e (j : Fin (D e)), v = Sum.inr ⟨e,j⟩ →
          (t (z e) = y → c b (s (a e)) ≠ c b (s (z e))) ∧
          (t (z e) ≠ y → c b (s (a e)) = false) := by
  intro E V s t A a z D v y f side atEnd
  rcases v with P | ⟨e,j⟩
  · obtain ⟨_,low,high⟩ := atEnd
    obtain ⟨c,cut,hit,fixed⟩ := siteChoice A (s P) f side low high
    refine ⟨c,cut,?_,fun b x h ↦ fixed b x (h P rfl),?_⟩
    · intro b Q eq
      cases eq
      exact hit b
    · intro b e j eq
      cases eq
  simp only [AtEnd, Sum.elim_inr] at atEnd
  obtain ⟨_,_,high,longitudinal | transverse⟩ := atEnd
  · refine ⟨fun _ _ ↦ false, fun _ ↦ .inl (fun _ _ _ ↦ rfl), ?_,
      fun _ _ _ ↦ rfl, ?_⟩
    · intro b P eq
      cases eq
    intro b e' j' eq
    cases eq
    exact ⟨fun h ↦ by omega, fun _ ↦ rfl⟩
  let k := min (s (a e)) (s (z e))
  refine ⟨fun _ x ↦ if x ≤ k then f else !f,
    fun _ ↦ .inr ⟨k, by unfold k; omega, fun _ _ _ ↦ rfl⟩, ?_, fun _ _ _ ↦ rfl, ?_⟩
  · intro b P eq
    cases eq
  intro b e' j' eq
  cases eq
  refine ⟨fun _ ↦ ?_, fun h ↦ (h transverse.1).elim⟩
  simp only [k]
  split_ifs <;> first | omega | simp

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # Side coordinates and isolation of scheduled marks -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Wall Tracks

theorem coordinates {r : ℕ} (e : Side) (P Q : Site r) :
    depth e P = depth e Q → along e P = along e Q → P = Q := by
  intro d t
  have p := (wallPoints r).1 P
  have q := (wallPoints r).1 Q
  unfold Point at p q
  unfold depth size insideOf at d
  unfold along at t
  apply (wallPoints r).2.2 P Q <;> split_ifs at d t <;> omega

private theorem positive {r : ℕ} (e : Side) (P : Site r) : 1 ≤ depth e P := by
  have p := (wallPoints r).1 P
  unfold Point at p
  unfold depth size insideOf
  split_ifs <;> omega

theorem atWall :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    ∀ (r A : ℕ) (e : Side) (D : Link r → ℕ) (x : Mark D),
      4 ≤ A → A+10 ≤ r → depth e (owner D x) + 2 ≤ A →
        AtEnd (depth e) (along e) A (lo r) (hi r) D x (along e (owner D x)) := by
  rintro r A e D (P | ⟨j,k⟩) _ _ bound
  · exact ⟨rfl,positive e P,bound⟩
  refine ⟨rfl,positive e (lo r j),bound,?_⟩
  have p := (wallPoints r).1 (lo r j)
  have q := (wallPoints r).1 (hi r j)
  have step := (wallSteps r (lo r j) (hi r j)).mp ⟨j,rfl,rfl⟩
  unfold Point at p q
  simp only [owner, Sum.elim_inr, depth, size, insideOf, along]
  split_ifs <;> omega

private theorem touched {r : ℕ} {D : Link r → ℕ} {j : Link r} {x : Mark D}
    (e : Side) (t : Touch (lo r) (hi r) D j x) :
    along e (lo r j) ≤ along e (owner D x) ∧
    along e (owner D x) ≤ along e (lo r j) + 1 := by
  have step := (wallSteps r (lo r j) (hi r j)).mp ⟨j,rfl,rfl⟩
  rcases t with rfl | rfl | ⟨k,rfl⟩
  · exact ⟨le_rfl,Nat.le_succ _⟩
  · simp only [owner,Sum.elim_inl,id_eq,along]
    split_ifs <;> omega
  exact ⟨le_rfl,Nat.le_succ _⟩

theorem isolate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    ∀ {J : Type} (r : ℕ) (e : Side) (D : Link r → ℕ) (x : PairIndex J → Mark D),
      Schedule (length r e) (along e ∘ owner D ∘ x) → Isolated (lo r) (hi r) D x := by
  intro J r e D x schedule
  constructor
  · intro j eq
    have step := (wallSteps r (hi r j) (hi r j)).mp ⟨j,eq,rfl⟩
    omega
  intro j i k ti tk
  by_contra ne
  have gap := wellSeparated _ _ schedule i k ne
  simp only [Gap,Function.comp_apply] at gap
  have left := touched e ti
  have right := touched e tk
  omega

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # Distances to the perimeter and separation along a side -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Tracks

theorem thresholds :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    ∀ (h r : ℕ), 2*spacing h ≤ r →
      2*margin h ≤ r ∧ 4 ≤ stripWidth h ∧ stripWidth h + 10 ≤ r ∧
      stripWidth h + 12 ≤ spacing h ∧ margin h ≤ spacing h := by
  intro h r size
  have room : stripWidth h + 12 ≤ spacing h := by
    unfold spacing guarding margin
    omega
  unfold stripWidth at room ⊢
  omega

theorem region :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    ∀ (r h : ℕ), 2*spacing h ≤ r → ∀ P : Site r,
      (P ∈ TableRegion.neighborhood (far (spacing h)) (deep r h) → Tracks.inside P (spacing h)) ∧
      (¬Tracks.inside P (margin h) → ∃ e, depth e P + 2 ≤ stripWidth h) := by
  intro r h _ P
  constructor
  · rintro ⟨Q,hQ,near⟩
    change Tracks.inside Q (2 * spacing h) at hQ
    unfold Tracks.inside at hQ ⊢
    unfold far within close at near
    omega
  intro outside
  by_contra! none
  have left := none ⟨true,false⟩
  have right := none ⟨true,true⟩
  have bottom := none ⟨false,false⟩
  have top := none ⟨false,true⟩
  simp only [depth,insideOf,size,stripWidth,Bool.false_eq_true,↓reduceIte] at left right bottom top
  unfold Tracks.inside at outside
  omega

theorem long :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    ∀ (r h : ℕ), 2*spacing h ≤ r → ∀ e (P Q : Site r),
      depth e P + 2 ≤ stripWidth h → depth e Q + 2 ≤ stripWidth h →
      ¬ far (spacing h) P Q → Gap (along e P) (along e Q) 12 := by
  intro r h size e P Q hp hq sep
  have room := (thresholds h r size).2.2.2.1
  have p := (wallPoints r).1 P
  have q := (wallPoints r).1 Q
  unfold Point at p q
  unfold far within close at sep
  unfold depth insideOf Perimeter.size at hp hq
  unfold Gap along
  split_ifs at hp hq ⊢ <;> omega

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # Painting the two ends of each scheduled pair -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

theorem atEnds :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch Tracks in
    open Wall in
    ∀ {E V J : Type} (a z : E → V) (D : E → ℕ) (N A : ℕ) (s t : V → ℕ) (f : ℕ → Bool)
      (u : PairIndex J → ℕ) (x : PairIndex J → Nodes V D),
      Canvas a z s t A N f → (∀ P Q, s P = s Q → t P = t Q → P = Q) →
      Schedule N u → (∀ i, AtEnd s t A a z D (x i) (u i)) →
        SitePaint a z D (layer s A) x := atEnds_of_choice endChoice

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # Finding a side with enough marks -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Tracks
open scoped Classical

private theorem union_bound {V : Type} [Finite V] (B : Side → Set V) (m : ℕ)
    (bound : ∀ e, (B e).ncard ≤ m) (T : Set Side) :
    (⋃ e ∈ T, B e).ncard ≤ T.ncard * m := by
  induction T, Set.toFinite T using Set.Finite.induction_on with
  | empty => simp
  | @insert e T he _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem he,Nat.succ_mul,add_comm (T.ncard * m)]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (bound e) ih)

theorem sideChoice :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    ∀ (r h n k : ℕ) (D : Link r → ℕ) (Y : Set (Mark D)), 2*spacing h ≤ r →
      ratio n k < Y.ncard → {v ∈ Y | Tracks.inside (owner D v) (margin h)}.ncard ≤ n →
      ∃ e, 2*k ≤ {v ∈ Y | depth e (owner D v) + 2 ≤ stripWidth h}.ncard := by
  intro r h n k D Y size many small
  let I := {v ∈ Y | Tracks.inside (owner D v) (margin h)}
  let B := fun e ↦ {v ∈ Y | depth e (owner D v) + 2 ≤ stripWidth h}
  have cover : Y ⊆ I ∪ (⋃ e ∈ Set.univ, B e) := by
    intro v hv
    by_cases deep : Tracks.inside (owner D v) (margin h)
    · exact .inl ⟨hv,deep⟩
    obtain ⟨e,near⟩ := (region r h size (owner D v)).2 deep
    exact .inr (Set.mem_biUnion (Set.mem_univ e) ⟨hv,near⟩)
  by_contra! few
  have bound := union_bound B (2*k) (fun e ↦ (few e).le) Set.univ
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at bound
  exact many.not_ge ((Set.ncard_le_ncard cover).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add small bound)))

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # Encoding unusable sites by side, depth and distance from an end -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Tracks Wall

private def recorded {r h : ℕ} (P : Site r) (c : CornerCode h) :=
  depth c.1 P = c.2.1.val ∧
    along c.1 P = if c.2.2.1 then length r c.1 - c.2.2.2.val else c.2.2.2.val

private theorem record {r h : ℕ} (P : Site r) (bad : P ∉ usable r h) :
    ∃ c : CornerCode h, recorded P c := by
  change ¬ ∀ e, depth e P + 2 ≤ stripWidth h →
    12 ≤ along e P ∧ along e P + 12 ≤ length r e at bad
  push Not at bad
  obtain ⟨e,shallow,fail⟩ := bad
  let d : Fin (stripWidth h + 1) := ⟨depth e P,by omega⟩
  by_cases near : along e P < 12
  · exact ⟨(e,d,false,⟨along e P,by omega⟩),rfl,rfl⟩
  have bound : along e P ≤ length r e := by
    have point := (wallPoints r).1 P
    unfold Point at point
    unfold along length
    split_ifs <;> omega
  have small : length r e - along e P < 13 := by omega
  refine ⟨(e,d,true,⟨length r e - along e P,small⟩),rfl,?_⟩
  exact (Nat.sub_sub_self bound).symm

theorem fewCorners :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open TableRegion in
    ∀ r h, 2*spacing h ≤ r →
      ((usable r h)ᶜ : Set (Site r)).Nonempty ∧
      ((usable r h)ᶜ : Set (Site r)).ncard ≤ Fintype.card (CornerCode h) := by
  intro r h size
  obtain ⟨_,wide,room,_⟩ := thresholds h r size
  constructor
  · have point : Point r 2 1 := by
      unfold Point
      omega
    obtain ⟨P,px,py⟩ := (wallPoints r).2.1 _ _ point
    refine ⟨P,?_⟩
    intro good
    have depthP : depth ⟨false,false⟩ P + 2 ≤ stripWidth h := by
      change row P + 2 ≤ stripWidth h
      omega
    have far : 12 ≤ col P := (good _ depthP).1
    omega
  let S := (usable r h)ᶜ
  choose code spec using fun P : S ↦ record P.val (h := h) P.property
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_injective code
  intro P Q same
  have p := spec P
  rw [same] at p
  exact Subtype.ext (coordinates (code Q).1 P.val Q.val (p.1.trans (spec Q).1.symm)
    (p.2.trans (spec Q).2.symm))

end GroupOptimization.DeltaModularIP.Shared.Perimeter

/-! # Discarding unusable sites and bounding the diameter of central parts -/

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Tracks Wall

theorem trimCorners :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open Replication PotentialTable TableRegion in
    ∀ {F H : Type} (r h : ℕ) (D : Link r → ℕ) (T : Relations.Rel F (Mark D))
      (q : F → H) (B : Set (Site r)), 10*(spacing h+1) ≤ r →
      Localized T q (owner D) (usable r h) (deep r h) (far (spacing h)) B →
        LocalParts D T q (B ∪ (usable r h)ᶜ) (2 * spacing h) := by
  intro F H r h D T q B size loc
  have interior : middle r ⊆ deep r h := by
    rintro P (insideP | centerP)
    · change Tracks.inside P (r/4) at insideP
      change Tracks.inside P (2 * spacing h)
      unfold Tracks.inside at *
      omega
    exact central r h size centerP
  have good {P : Site r} (off : P ∉ B ∪ (usable r h)ᶜ) : P ∈ usable r h ∧ P ∉ B :=
    ⟨by_contra fun bad ↦ off (.inr bad),fun hit ↦ off (.inl hit)⟩
  refine ⟨loc.1,?_⟩
  rintro j ⟨_,mid,clear,u,rfl,meet⟩ P Q hp hq ⟨v,rfl,atP⟩ ⟨w,rfl,atQ⟩
  have near := loc.2 j u
  have left := near v ⟨(good clear).1,interior mid⟩ (good clear).2
    (good hp).1 (good hp).2 meet atP
  have right := near w ⟨(good clear).1,interior mid⟩ (good clear).2
    (good hq).1 (good hq).2 meet atQ
  unfold far within close at left right ⊢
  omega

end GroupOptimization.DeltaModularIP.Shared.Perimeter
