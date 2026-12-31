import GeneralDeltaChallenges.CylinderFace

/-! # Constant readings along clipped sides -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cylinder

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

private theorem side_segment (walk : Around) (mem : Belongs) {v : Vertex (m+1)}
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

private theorem nearCorner (walk : Around) (mem : Belongs) {v : Vertex (m+1)}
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

private theorem onSquare (walk : Around) (mem : Belongs) (same : Coincide)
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

theorem foldedOf (walk : Around) (mem : Belongs) (depth : Span) (same : Coincide)
    (cover : AllSlots) : Folded := by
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

end GroupOptimization.GeneralDeltaIP.Cylinder
