import GroupOptimization.DeltaModularIP.Shared.LinkedTest.LinkedShort

/-! # Linked graph minors with a retained exterior -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair SquareTest Exterior Readout LinkedTest
open Grid Interior WallGraph

variable {I J K X Y E M F R C S T W V H : Type}
    {d h k m n p r s t l b : ℕ}

def graphTest [Fintype E] [Fintype I] (T : Relations.Rel E M) (a b : I → V)
    (u : M → V) (k : ℕ) :=
  limit T (fun x : Bits V ↦ x ∘ u) (Clique.cuts a b) k

abbrev Fan (n : ℕ) := Fin (n+1) ⊕ Edge n

def src : Fan n → Option (Vertex n) :=
  Sum.elim (fun _ ↦ none) (some ∘ left)

def dst : Fan n → Option (Vertex n) :=
  Sum.elim (fun i ↦ some (i,0)) (some ∘ right)

def post : Option (Fin (n+1)) → Option (Vertex n) :=
  Option.map (fun i ↦ (i,0))

end GroupOptimization.DeltaModularIP.Shared.Cylinder

end

/-! # Contracting intervals consistently on every ring -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair SquareTest Exterior Readout LinkedTest
open Grid Interior WallGraph

variable {I J K X Y E M F R C S T W V H : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Site (d h : ℕ) := Fin (h+1) × Fin (d+1)
abbrev Step (d h : ℕ) := Site d h ⊕ (Fin h × Fin (d+1))

def origin : Step d h → Site d h := Sum.elim id (fun i ↦ (i.1.castSucc,i.2))
def dest : Step d h → Site d h :=
  Sum.elim (fun i ↦ (i.1,after d i.2)) (fun i ↦ (i.1.succ,i.2))

def contacts (h : ℕ) (i : Fin (d+1)) : Site d h := (0,i)

def fiber (q : Fin (d+1) → Fin (m+1)) (x : Site m h) :=
  {v : Site d h | v.1 = x.1 ∧ q v.2 = x.2}

end GroupOptimization.DeltaModularIP.Shared.Cylinder

end

/-! # Bringing a ring inward while retaining the original perimeter -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair SquareTest Exterior Readout LinkedTest
open Grid Interior WallGraph

variable {I J K X Y E M F R C S T W V H : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Layer (m : ℕ) := Fin (m+2)
abbrev Tube (m : ℕ) := Site (4*m+3) (m+1)

def clip (d t : Layer m) := max d (min d.rev t)

def clamp (d : Layer m) (u : Vertex (m+1)) : Vertex (m+1) :=
  (clip d u.1,clip d u.2)

def shell (v : Vertex (m+1)) :=
  {x : Tube m | x.1 ≤ x.1.rev ∧ clamp x.1 (boundary (n := m) x.2) = v}

def cornerStep (a : Fin 4) := a + 1

def label (a : Fin 4) : Layer m → Rim m :=
  Fin.lastCases (slot (cornerStep a) 0) (slot a)

def place (d : Layer m) (a : Fin 4) (t : Layer m) : Tube m := (d,label a t)

def face (d : Layer m) (a : Fin 4) (t : Layer m) : Vertex (m+1) :=
  ![(t,d),(d.rev,t),(t.rev,d.rev),(d,t.rev)] a

def meeting (u v : Vertex (m+1)) :=
  ∃ x ∈ shell u, ∃ y ∈ shell v, Adj origin dest Set.univ x y

end GroupOptimization.DeltaModularIP.Shared.Cylinder

end

/-! # Uniform repair from either linked grid model -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair SquareTest Exterior Readout LinkedTest
open Grid Interior WallGraph

variable {I J K X Y E M F R C S T W V H : Type}
    {d h k m n p r s t l b : ℕ}

def linkedDisk (a b : I → V) (u : Fin (d+1) → V) (m : ℕ) :=
  4*m+3 ≤ d → ∃ R : Site d (m+1) → Set V,
    Model a b Set.univ origin dest R ∧ ∀ i, u i ∈ R (contacts (m+1) i)

def linkedFan (a b : I → V) (u : M → V) :=
  ∃ (n : ℕ) (R : Option (Vertex n) → Set V) (j : M → Option (Fin (n+1))),
    Injective j ∧ Model a b Set.univ src dst R ∧ ∀ i, u i ∈ R (post (j i))

end GroupOptimization.DeltaModularIP.Shared.Cylinder

end

/-! # Constant readings along clipped sides -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair SquareTest Exterior Readout LinkedTest
open Grid Interior WallGraph

variable {I J K X Y E M F R C S T W V H : Type}
    {d h k m n p r s t l b : ℕ}

private theorem line {r : ℕ} (f : Fin (r+1) → ZMod 2) (P : Fin (r+1) → Prop)
    (step : ∀ i : Fin r, P i.castSucc → P i.succ → f i.castSucc = f i.succ)
    (s t : Fin (r+1)) (lt : s ≤ t) (all : ∀ i, s ≤ i → i ≤ t → P i) :
    f s = f t := by
  induction t using Fin.induction with
  | zero =>
    rw [show s = 0 from le_antisymm lt (Fin.zero_le _)]
  | succ i ih =>
    by_cases hit : s = i.succ
    · rw [hit]
    have bound : s ≤ i.castSucc := by
      have h : s.val < i.val+1 := (show s < i.succ from lt_of_le_of_ne lt hit)
      exact Nat.le_of_lt_succ h
    have next : i.castSucc ≤ i.succ := Nat.le_succ i.val
    exact (ih bound (fun j sj ji ↦ all j sj (ji.trans next))).trans
      (step i (all _ bound next) (all _ lt le_rfl))

private theorem face_inj (d : Layer m) (a : Fin 4) : Injective (face d a) := by
  intro s t eq
  fin_cases a <;> simpa [face] using eq

private theorem side_segment (walk : (
    ∀ {m : ℕ} (d : Layer m) (a : Fin 4) (t : Fin (m+1)),
      Adj origin dest Set.univ (place d a t.castSucc) (place d a t.succ))) (mem : (
    ∀ {m : ℕ} {d : Layer m}, d ≤ d.rev → ∀ (a : Fin 4) (t : Layer m),
      place d a t ∈ shell (face d a (clip d t)))) {v : Vertex (m+1)}
    (z : Bits (Tube m))
    (flat : ∀ x ∈ shell v, ∀ y ∈ shell v, Adj origin dest Set.univ x y → z x = z y)
    {d : Layer m} (ok : d ≤ d.rev) (a : Fin 4) (s t : Layer m)
    (hs : face d a (clip d s) = v) (ht : face d a (clip d t) = v) :
    z (place d a s) = z (place d a t) := by
  have direction (i j : Layer m) (hi : face d a (clip d i) = v)
      (hj : face d a (clip d j) = v) (le : i ≤ j) :
      z (place d a i) = z (place d a j) := by
    have mono : Monotone (clip d) := fun _ _ l ↦ max_le_max le_rfl (min_le_min le_rfl l)
    have eq := face_inj d a (hi.trans hj.symm)
    apply line (fun u ↦ z (place d a u)) (fun u ↦ place d a u ∈ shell v)
      (fun u x y ↦ flat _ x _ y (walk d a u)) i j le
    intro u iu uj
    have same : clip d u = clip d i :=
      le_antisymm ((mono uj).trans_eq eq.symm) (mono iu)
    rw [← hi,← same]
    exact mem ok _ _
  rcases le_total s t with l | l
  · exact direction s t hs ht l
  · exact (direction t s ht hs l).symm

private theorem turnLabel (d : Layer m) (a : Fin 4) :
    place d a (Fin.last (m+1)) = place d (cornerStep a) 0 := by
  have first : label (m := m) (cornerStep a) 0 = slot (cornerStep a) 0 := by
    change label _ (0 : Fin (m+1)).castSucc = _
    simp only [label, Fin.lastCases_castSucc]
  unfold place
  rw [first]
  simp [label]

private theorem high_clip {d : Layer m} (hd : d ≤ d.rev) :
    clip d (Fin.last (m+1)) = d.rev := by
  simp [clip,max_eq_right hd,Fin.le_last]

private theorem low_clip (d : Layer m) : clip d 0 = d := by
  simp [clip]

private theorem nearCorner (walk : (
    ∀ {m : ℕ} (d : Layer m) (a : Fin 4) (t : Fin (m+1)),
      Adj origin dest Set.univ (place d a t.castSucc) (place d a t.succ))) (mem : (
    ∀ {m : ℕ} {d : Layer m}, d ≤ d.rev → ∀ (a : Fin 4) (t : Layer m),
      place d a t ∈ shell (face d a (clip d t)))) {v : Vertex (m+1)}
    (z : Bits (Tube m))
    (flat : ∀ x ∈ shell v, ∀ y ∈ shell v, Adj origin dest Set.univ x y → z x = z y)
    {d : Layer m} (ok : d ≤ d.rev) (a b : Fin 4) (s t : Layer m)
    (hs : face d a (clip d s) = v) (ht : face d b (clip d t) = v)
    (join : cornerStep a = b) (h : clip d s = d.rev) (l : clip d t = d) :
    z (place d a s) = z (place d b t) := by
  have along := side_segment walk mem z flat ok
  calc
    _ = z (place d a (Fin.last (m+1))) :=
      along a _ _ hs (by rw [high_clip ok,← h,hs])
    _ = z (place d b 0) := by rw [turnLabel,join]
    _ = _ := along b _ _ (by rw [l] at ht; rw [low_clip,ht]) ht

private theorem constantMid {d : Layer m} (h : d = d.rev) (a : Fin 4) (t : Layer m) :
    face d a (clip d t) = (d,d) := by
  have e : clip d t = d := by
    unfold clip
    rw [← h,max_eq_left (min_le_left _ _)]
  rw [e]
  fin_cases a <;> simp [face,← h]

private theorem aroundFour (f : Fin 4 → ZMod 2) (step : ∀ a, f a = f (cornerStep a)) :
    ∀ a b, f a = f b := by
  have h0 : f 0 = f 1 := step 0
  have h1 : f 1 = f 2 := step 1
  have h2 : f 2 = f 3 := step 2
  have h (a : Fin 4) : f a = f 3 := by
    fin_cases a <;> simp [h0,h1,h2]
  exact fun a b ↦ (h a).trans (h b).symm

private theorem onSquare (walk : (
    ∀ {m : ℕ} (d : Layer m) (a : Fin 4) (t : Fin (m+1)),
      Adj origin dest Set.univ (place d a t.castSucc) (place d a t.succ))) (mem : (
    ∀ {m : ℕ} {d : Layer m}, d ≤ d.rev → ∀ (a : Fin 4) (t : Layer m),
      place d a t ∈ shell (face d a (clip d t)))) (same : (
    ∀ {m : ℕ} {d : Layer m} (a b : Fin 4) (s t : Layer m), d < d.rev →
      face d a (clip d s) = face d b (clip d t) →
      a = b ∨
        (cornerStep a = b ∧ clip d s = d.rev ∧ clip d t = d) ∨
        (cornerStep b = a ∧ clip d s = d ∧ clip d t = d.rev)))
    {v : Vertex (m+1)} (z : Bits (Tube m))
    (flat : ∀ x ∈ shell v, ∀ y ∈ shell v, Adj origin dest Set.univ x y → z x = z y)
    {d : Layer m} (ok : d ≤ d.rev) (a b : Fin 4) (s t : Layer m)
    (hs : face d a (clip d s) = v) (ht : face d b (clip d t) = v) :
    z (place d a s) = z (place d b t) := by
  rcases ok.lt_or_eq with lt | mid
  · rcases same a b s t lt (hs.trans ht.symm) with rfl | ⟨ab,x,y⟩ | ⟨ba,x,y⟩
    · exact side_segment walk mem z flat ok a s t hs ht
    · exact nearCorner walk mem z flat ok a b s t hs ht ab x y
    · exact (nearCorner walk mem z flat ok b a t s ht hs ba y x).symm
  have all c u : face d c (clip d u) = v :=
    (constantMid mid c u).trans ((constantMid mid a s).symm.trans hs)
  have line (c i j) := side_segment walk mem z flat ok c i j (all _ _) (all _ _)
  have turn (c) : z (place d c 0) = z (place d (cornerStep c) 0) := by
    rw [← turnLabel]
    exact line c _ _
  exact (line a s 0).trans ((aroundFour (fun c ↦ z (place d c 0)) turn a b).trans
    (line b 0 t))

theorem foldedOf (walk : (
    ∀ {m : ℕ} (d : Layer m) (a : Fin 4) (t : Fin (m+1)),
      Adj origin dest Set.univ (place d a t.castSucc) (place d a t.succ))) (mem : (
    ∀ {m : ℕ} {d : Layer m}, d ≤ d.rev → ∀ (a : Fin 4) (t : Layer m),
      place d a t ∈ shell (face d a (clip d t)))) (depth : (
    ∀ {m : ℕ} {d e : Layer m} (a b : Fin 4) (s t : Layer m), d ≤ d.rev → e ≤ e.rev →
      face d a (clip d s) = face e b (clip e t) → d = e)) (same : (
    ∀ {m : ℕ} {d : Layer m} (a b : Fin 4) (s t : Layer m), d < d.rev →
      face d a (clip d s) = face d b (clip d t) →
      a = b ∨
        (cornerStep a = b ∧ clip d s = d.rev ∧ clip d t = d) ∨
        (cornerStep b = a ∧ clip d s = d ∧ clip d t = d.rev)))
    (cover : (
    ∀ {m : ℕ} (x : Tube m), ∃ (a : Fin 4) (t : Layer m), x = place x.1 a t)) :
    ∀ {m : ℕ} (v : Vertex (m+1)), Tied origin dest Set.univ (shell v) := by
  intro m v z flat
  have realize (x : Tube m) (h : x ∈ shell v) :
      ∃ d : Layer m, ∃ a t, x = place d a t ∧ d ≤ d.rev ∧ face d a (clip d t) = v := by
    obtain ⟨a,t,eq⟩ := cover x
    refine ⟨x.1,a,t,eq,h.1,?_⟩
    exact (mem h.1 a t).2.symm.trans (show place x.1 a t ∈ shell v from Eq.mp (congrArg (· ∈ shell v) eq) h).2
  intro x hx y hy
  obtain ⟨d,a,s,rfl,ok,hs⟩ := realize x hx
  obtain ⟨e,b,t,rfl,ok',ht⟩ := realize y hy
  obtain rfl := depth a b s t ok ok' (hs.trans ht.symm)
  exact onSquare walk mem same z flat ok a b s t hs ht

end GroupOptimization.DeltaModularIP.Shared.Cylinder

end

/-! # Every edge of the square grid occurs between two shells -/

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open Grid Interior

variable {m : ℕ}

private theorem turn {u v : Vertex (m+1)} (link : meeting u v) : meeting v u := by
  obtain ⟨x,hx,y,hy,e,he,j⟩ := link
  exact ⟨y,hy,x,hx,e,he,j.symm⟩

private theorem atFace (belongs : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open WallGraph in
    ∀ {m : ℕ} {d : Layer m}, d ≤ d.rev → ∀ (a : Fin 4) (t : Layer m),
      place d a t ∈ shell (face d a (clip d t)))) (d : Layer m) (a : Fin 4) (t : Layer m)
    (lo : d ≤ t) (hi : t ≤ d.rev) : place d a t ∈ shell (face d a t) := by
  have h := belongs (lo.trans hi) a t
  rwa [clip,min_eq_right hi,max_eq_right lo] at h

private theorem acrossRing (around : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open WallGraph in
    ∀ {m : ℕ} (d : Layer m) (a : Fin 4) (t : Fin (m+1)),
      Adj origin dest Set.univ (place d a t.castSucc) (place d a t.succ))) (belongs : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open WallGraph in
    ∀ {m : ℕ} {d : Layer m}, d ≤ d.rev → ∀ (a : Fin 4) (t : Layer m),
      place d a t ∈ shell (face d a (clip d t))))
    (d : Layer m) (a : Fin 4) (t : Fin (m+1)) (lo : d ≤ t.castSucc) (hi : t.succ ≤ d.rev) :
    meeting (face d a t.castSucc) (face d a t.succ) := by
  have le : t.castSucc ≤ t.succ := Fin.castSucc_lt_succ.le
  exact ⟨_,atFace belongs _ _ _ lo (le.trans hi),
    _,atFace belongs _ _ _ (lo.trans le) hi,around d a t⟩

private theorem acrossDepth (inward : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open WallGraph in
    ∀ {m : ℕ} (d : Fin (m+1)) (a : Fin 4) (t : Layer m),
      Adj origin dest Set.univ (place d.castSucc a t) (place d.succ a t))) (belongs : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open WallGraph in
    ∀ {m : ℕ} {d : Layer m}, d ≤ d.rev → ∀ (a : Fin 4) (t : Layer m),
      place d a t ∈ shell (face d a (clip d t))))
    (d : Fin (m+1)) (a : Fin 4) (t : Layer m) (lo : d.succ ≤ t) (hi : t ≤ d.succ.rev) :
    meeting (face d.castSucc a t) (face d.succ a t) := by
  have le : d.castSucc ≤ d.succ := Fin.castSucc_lt_succ.le
  exact ⟨_,atFace belongs _ _ _ (le.trans lo) (hi.trans (Fin.rev_le_rev.mpr le)),
    _,atFace belongs _ _ _ lo hi,inward d a t⟩

private theorem axes (around : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open WallGraph in
    ∀ {m : ℕ} (d : Layer m) (a : Fin 4) (t : Fin (m+1)),
      Adj origin dest Set.univ (place d a t.castSucc) (place d a t.succ))) (inward : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open WallGraph in
    ∀ {m : ℕ} (d : Fin (m+1)) (a : Fin 4) (t : Layer m),
      Adj origin dest Set.univ (place d.castSucc a t) (place d.succ a t))) (belongs : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open WallGraph in
    ∀ {m : ℕ} {d : Layer m}, d ≤ d.rev → ∀ (a : Fin 4) (t : Layer m),
      place d a t ∈ shell (face d a (clip d t))))
    (x : Fin (m+1)) (y : Layer m) :
    meeting (x.castSucc,y) (x.succ,y) ∧ meeting (y,x.castSucc) (y,x.succ) := by
  have l : x.rev.castSucc.rev = x.succ := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  have r : x.rev.succ.rev = x.castSucc := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  -- Near either end of the varying coordinate the edge changes depth.
  by_cases near : x.castSucc < y ∧ x.castSucc < y.rev
  · have lo : x.succ ≤ y := near.1
    have hi : y ≤ x.succ.rev := by
      rw [← Fin.rev_le_rev, Fin.rev_rev]
      exact near.2
    have first := acrossDepth inward belongs x 3 y.rev near.2 (Fin.rev_le_rev.mpr lo)
    have second := acrossDepth inward belongs x 0 y lo hi
    simpa [face] using And.intro first second
  by_cases far : y < x.succ ∧ y.rev < x.succ
  · have lo : x.rev.succ ≤ y := by
      rw [← Fin.rev_le_rev, r]
      exact Nat.le_of_lt_succ far.2
    have hi : y ≤ x.rev.succ.rev := by rw [r]; exact Nat.le_of_lt_succ far.1
    have first := turn (acrossDepth inward belongs x.rev 1 y lo hi)
    have second := turn (acrossDepth inward belongs x.rev 2 y.rev
      (by rw [← Fin.rev_le_rev, r, Fin.rev_rev]; exact Nat.le_of_lt_succ far.1)
      (Fin.rev_le_rev.mpr lo))
    simpa [face,l,r] using And.intro first second
  -- Otherwise the edge runs along the ring set by the fixed coordinate.
  have bounds : (y ≤ x.castSucc ∧ x.succ ≤ y.rev) ∨ (y.rev ≤ x.castSucc ∧ x.succ ≤ y) := by
    simp only [Fin.lt_def,Fin.le_def,Fin.val_succ,Fin.val_castSucc] at near far ⊢
    omega
  rcases bounds with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · have first := acrossRing around belongs y 0 x lo hi
    have second := turn (acrossRing around belongs y 3 x.rev
      (by rw [← Fin.rev_le_rev,l]; exact hi) (by rw [← Fin.rev_le_rev,r,Fin.rev_rev]; exact lo))
    simpa [face,l,r] using And.intro first second
  · have first := turn (acrossRing around belongs y.rev 2 x.rev
      (by rw [← Fin.rev_le_rev,l,Fin.rev_rev]; exact hi)
      (by rw [← Fin.rev_le_rev,r,Fin.rev_rev]; exact lo))
    have second := acrossRing around belongs y.rev 1 x lo (by rwa [Fin.rev_rev])
    simpa [face,l,r] using And.intro first second

theorem gridLinksOf (around : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open WallGraph in
    ∀ {m : ℕ} (d : Layer m) (a : Fin 4) (t : Fin (m+1)),
      Adj origin dest Set.univ (place d a t.castSucc) (place d a t.succ))) (inward : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open WallGraph in
    ∀ {m : ℕ} (d : Fin (m+1)) (a : Fin 4) (t : Layer m),
      Adj origin dest Set.univ (place d.castSucc a t) (place d.succ a t))) (belongs : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open WallGraph in
    ∀ {m : ℕ} {d : Layer m}, d ≤ d.rev → ∀ (a : Fin 4) (t : Layer m),
      place d a t ∈ shell (face d a (clip d t)))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout LinkedTest in
    open WallGraph in
    ∀ {m : ℕ} (e : Edge (m+1)), meeting (left e) (right e) := by
  intro m e
  rcases e with ⟨x,y⟩ | ⟨y,x⟩
  · exact (axes around inward belongs x y).1
  · exact (axes around inward belongs x y).2

end GroupOptimization.DeltaModularIP.Shared.Cylinder

/-! # Depth and corner labels of the concentric squares -/

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open SquareTest Grid

theorem spanEq :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Exterior Readout LinkedTest in
    open Interior WallGraph in
    ∀ {m : ℕ} {d e : Layer m} (a b : Fin 4) (s t : Layer m), d ≤ d.rev → e ≤ e.rev →
      face d a (clip d s) = face e b (clip e t) → d = e := by
  intro m d e a b s t hd he eq
  have lo : d ≤ clip d s := le_max_left _ _
  have hi : clip d s ≤ d.rev := max_le hd (min_le_left _ _)
  have low : e ≤ clip e t := le_max_left _ _
  have high : clip e t ≤ e.rev := max_le he (min_le_left _ _)
  simp only [Fin.le_def,Fin.val_rev] at hd he lo hi low high
  fin_cases a <;> fin_cases b <;>
    simp [face,Fin.ext_iff,Fin.val_rev] at eq ⊢ <;> omega

theorem coincide :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Exterior Readout LinkedTest in
    open Interior WallGraph in
    ∀ {m : ℕ} {d : Layer m} (a b : Fin 4) (s t : Layer m), d < d.rev →
      face d a (clip d s) = face d b (clip d t) →
      a = b ∨
        (cornerStep a = b ∧ clip d s = d.rev ∧ clip d t = d) ∨
        (cornerStep b = a ∧ clip d s = d ∧ clip d t = d.rev) := by
  intro m d a b s t hd eq
  have hs := (clip d s).isLt
  have ht := (clip d t).isLt
  simp only [Fin.lt_def,Fin.val_rev] at hd
  fin_cases a <;> fin_cases b <;>
    simp [face,cornerStep,Fin.ext_iff,Fin.val_rev] at eq ⊢ <;> omega

theorem allSlots :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair Exterior Readout LinkedTest in
    open Interior WallGraph in
    ∀ {m : ℕ} (x : Tube m), ∃ (a : Fin 4) (t : Layer m), x = place x.1 a t := by
  rintro m ⟨d,i⟩
  change Rim m at i
  obtain ⟨⟨a,t⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact ⟨a,t.castSucc,by simp [place,label,slot]⟩

end GroupOptimization.DeltaModularIP.Shared.Cylinder

/-! # The grid model of the cylinder retains its outer contacts -/

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open Grid LinkedTest

theorem shellModelOf (gridLinks : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout in
    open Interior WallGraph in
    ∀ {m : ℕ} (e : Edge (m+1)), meeting (left e) (right e))) (folded : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout in
    open Interior WallGraph in
    ∀ {m : ℕ} (v : Vertex (m+1)), Tied origin dest Set.univ (shell v))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair SquareTest Exterior Readout in
    open Interior WallGraph in
    ∀ m : ℕ, Model origin dest Set.univ left right (shell (m := m)) ∧
      ∀ i : Rim m, contacts (m+1) i ∈ shell (boundary i) := by
  intro m
  refine ⟨⟨?_,?_,folded,gridLinks⟩,?_⟩
  · rintro ⟨i,j⟩
    cases i using Fin.cases with
    | zero =>
      obtain ⟨u,hu,_⟩ := gridLinks (m := m) (.inl (0,j))
      exact ⟨u,hu⟩
    | succ i =>
      obtain ⟨_,_,v,hv,_⟩ := gridLinks (m := m) (.inl (i,j))
      exact ⟨v,hv⟩
  · exact fun i j _ hi hj ↦ hi.2.symm.trans hj.2
  · intro i
    have zero (t : Layer m) : clip 0 t = t := by
      rw [clip, Fin.rev_zero, min_eq_right (Fin.le_last t), max_eq_right (Fin.zero_le t)]
    refine ⟨Fin.zero_le _, ?_⟩
    change clamp 0 (boundary i) = boundary i
    rw [clamp,zero,zero]

end GroupOptimization.DeltaModularIP.Shared.Cylinder

/-! # Contracting the same arcs on all rings of a cylinder -/

namespace GroupOptimization.DeltaModularIP.Shared.Cylinder

open Relations PairRepair Exterior

theorem grouped :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block SquareTest Readout LinkedTest in
    open Grid Interior WallGraph in
    ∀ {d m : ℕ} (h : ℕ) (u : Fin (m+1) ↪o Fin (d+1)) (q : Fin (d+1) → Fin (m+1)),
      groups u q → Model origin dest Set.univ origin dest (fiber (h := h) q) := by
  intro d m h u q spec
  constructor
  · intro x
    exact ⟨(x.1,u x.2),rfl,(spec.1 x.2).1⟩
  · rintro i j v ⟨hi,qi⟩ ⟨hj,qj⟩
    exact Prod.ext (hi.symm.trans hj) (qi.symm.trans qj)
  · intro x w along
    let z : Bits (Fin (d+1)) := fun i ↦ if q i = x.2 then w (x.1,i) else 0
    have zero (i) (hi : i ∉ Set.range u) : cyclic d z i = 0 := by
      have same : z i = z (after d i) := by
        have eq := spec.2 i hi
        by_cases hit : q i = x.2
        · have next := eq.symm.trans hit
          simp only [z,hit,next,ite_true]
          exact along (x.1,i) ⟨rfl,hit⟩ (x.1,after d i) ⟨rfl,next⟩
            ⟨.inl (x.1,i),trivial,Or.inl ⟨rfl,rfl⟩⟩
        simp only [z,← eq,ite_eq_right hit]
      change z i + z (after d i) = 0
      rw [same]
      exact (by decide : ∀ a : ZMod 2, a + a = 0) _
    obtain ⟨y,hy⟩ := Exterior.integrate u q spec z zero
    have value (v) (hv : v ∈ fiber q x) : w v = y x.2 := by
      obtain ⟨r,i⟩ := v
      change r = x.1 ∧ q i = x.2 at hv
      have eq : y (q i) = z i := congrFun hy i
      rw [hv.1]
      simpa only [z,hv.2,ite_true] using eq.symm
    exact fun v hv v' hv' ↦ (value v hv).trans (value v' hv').symm
  · rintro (⟨r,i⟩|⟨r,i⟩)
    · exact ⟨(r,u i),⟨rfl,(spec.1 i).1⟩,(r,after d (u i)),⟨rfl,(spec.1 i).2⟩,
        .inl (r,u i),trivial,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨(r.castSucc,u i),⟨rfl,(spec.1 i).1⟩,(r.succ,u i),⟨rfl,(spec.1 i).1⟩,
        .inr (r,u i),trivial,Or.inl ⟨rfl,rfl⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Cylinder
