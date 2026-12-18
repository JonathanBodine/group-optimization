module

public import GroupOptimization.Statements.LinkageWall
public import GroupOptimization.Digraph.ButterflyMinor
import GroupOptimization.Digraph.Menger

/-! # Paths and butterfly models of cylindrical walls -/

public section

namespace GroupOptimization.LinkageWall

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure

universe u v w

variable {U : Type u} {V : Type v} {W : Type w}
variable {G : Digraph U} {D : Digraph V} {H : Digraph W}

private theorem path_frame (P : DirPath D) (len : 2 ≤ P.verts.length) :
    P.verts = P.start :: (P.verts.tail.dropLast ++ [P.finish]) := by
  generalize he : P.verts = l at len
  cases l with
  | nil => simp at len
  | cons x l =>
    cases l with
    | nil => simp at len
    | cons y l =>
      simp only [DirPath.start, DirPath.finish, DirWalk.start, DirWalk.finish, he,
        List.head_cons, List.tail_cons, List.getLast_cons (List.cons_ne_nil _ _),
        List.dropLast_append_getLast]

private theorem grid_loopless (q : ℕ) (c : Fin q × Fin (2*q)) :
    ¬ (CylindricalGrid q).Adj c c := by
  rintro (⟨_, h⟩ | ⟨_, (⟨_, h⟩ | ⟨_, h⟩)⟩) <;> try omega
  have hc := c.2.isLt
  have hr := c.1.isLt
  rcases lt_or_ge (c.2.val + 1) (2*q) with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at h; omega
  · rw [show c.2.val + 1 = 2*q by omega, Nat.mod_self] at h; omega

private theorem half_bound {q : ℕ} (i : Fin q) : lastHalf i ≤ 1 := by
  simp [lastHalf]; split <;> omega

private abbrev Cross (q : ℕ) := Fin q × Fin (2*q)
private abbrev Host (q : ℕ) := Cross (2*q)

private def rowTop {q : ℕ} (i : Fin q) := 2*i.val - 1
private def baseCol {q : ℕ} (c : Fin (2*q)) := 4*(c.val/2)

/-- Boundary rows use one host ring. Each interior row uses two consecutive rings. -/
private def location {q : ℕ} (x : WallVert q) : Host q :=
  (⟨rowTop x.1.1 +
      (if x.1.2.val % 2 = 0 then x.2.val else lastHalf x.1.1 - x.2.val), by
    have hi := x.1.1.isLt
    have hh := half_bound x.1.1
    have hx := x.2.isLt
    unfold rowTop; split <;> omega⟩,
   ⟨baseCol x.1.2 + x.1.2.val%2, by
     have := x.1.2.isLt
     unfold baseCol; omega⟩)

private theorem rowGap {q : ℕ} {i j : Fin q} (h : i.val < j.val) :
    rowTop i + lastHalf i < rowTop j := by
  unfold rowTop lastHalf
  split <;> omega

private theorem location_inj {q : ℕ} : Function.Injective (@location q) := by
  rintro ⟨⟨i,c⟩,a⟩ ⟨⟨j,d⟩,b⟩ h
  have hrow := congrArg (fun v : Host q ↦ v.1.val) h
  have hcol := congrArg (fun v : Host q ↦ v.2.val) h
  simp only [location, baseCol] at hcol hrow
  have cd : c = d := Fin.ext (by omega)
  subst d
  have al := a.isLt
  have bl := b.isLt
  change a.val < lastHalf i + 1 at al
  change b.val < lastHalf j + 1 at bl
  have ij : i = j := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · have hh := rowGap lt
      split at hrow <;> omega
    · have hh := rowGap gt
      split at hrow <;> omega
  subst j
  congr 1
  apply Fin.ext
  split at hrow <;> omega

private def gapVertex {q : ℕ} (x : WallVert q) (n : Fin 2) : Host q :=
  ((location x).1, ⟨baseCol x.1.2+2+n.val, by
    have := x.1.2.isLt
    have := n.isLt
    unfold baseCol; omega⟩)

private def gapList {q : ℕ} (x y : WallVert q) : List (Host q) :=
  if x.1.2 ≠ y.1.2 ∧ x.1.2.val % 2 = 1 then [gapVertex x 0, gapVertex x 1] else []

private theorem gap_not_location {q} (a x : WallVert q) (k : Fin 2) :
    location a ≠ gapVertex x k := by
  intro h
  have hc := congrArg (fun v : Host q ↦ v.2.val) h
  simp only [location, gapVertex, baseCol] at hc
  have := k.isLt
  omega

private theorem gap_nodup {q} (a b : WallVert q) : (gapList a b).Nodup := by
  unfold gapList
  split
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, and_true,
      List.nodup_nil, not_false_eq_true]
    intro h
    have hh := congrArg (fun v : Host q ↦ v.2.val) h
    simp [gapVertex] at hh
  · exact .nil

private theorem gap_avoid {q} (a b c : WallVert q) :
    location c ∉ gapList a b := by
  simp only [gapList]
  split <;> simp [gap_not_location]

private theorem ringCases {n a b : ℕ} (ha : a < n) (h : b = (a+1)%n) :
    (a+1 < n ∧ b = a+1) ∨ (a+1 = n ∧ b = 0) := by
  rcases lt_or_ge (a+1) n with lt | ge
  · exact Or.inl ⟨lt,h.trans (Nat.mod_eq_of_lt lt)⟩
  · have eq : a+1=n := by omega
    exact Or.inr ⟨eq, by simpa [eq] using h⟩

private theorem mod_next {n a b : ℕ} (hb : b < n)
    (h : b = a+1 ∨ (a+1 = n ∧ b = 0)) : b = (a+1)%n := by
  rcases h with rfl | ⟨h,rfl⟩
  · exact (Nat.mod_eq_of_lt hb).symm
  · simp [h]

private theorem wall_ne {q : ℕ} {a b : WallVert q} (e : (CylindricalWall q).Adj a b) : a ≠ b := by
  rintro rfl
  rcases e with ⟨_, hh⟩ | ⟨hh, _⟩
  · omega
  · exact grid_loopless _ _ hh

private theorem next_row {q : ℕ} {i j : Fin q} (h : i.val+1 = j.val) :
    rowTop i + lastHalf i + 1 = rowTop j := by
  have := j.isLt
  unfold rowTop lastHalf
  split <;> omega

private theorem gap_chain {q : ℕ} {a b : WallVert q} (e : (CylindricalWall q).Adj a b) :
    (location a :: (gapList a b ++ [location b])).IsChain (CylindricalGrid (2*q)).Adj := by
  rcases e with ⟨cell, step⟩ | ⟨edge, out_eq, in_eq⟩
  · have cr := congrArg Prod.fst cell
    have cc := congrArg Prod.snd cell
    have ha := a.2.isLt
    have hb := b.2.isLt
    have half := half_bound a.1.1
    simp only [gapList, cc, ne_self_iff_false, false_and, ite_false, List.nil_append,
      List.isChain_cons_cons, List.IsChain.singleton, and_true]
    right
    refine ⟨Fin.ext ?_, ?_⟩
    · simp [location, cc]
    · by_cases even : a.1.2.val % 2 = 0
      · left; simp [location, baseCol, even, ← cc, ← cr]; constructor <;> omega
      · right; simp only [location, ← cc, ← cr, ite_eq_right even, baseCol]
        have same := congrArg lastHalf cr
        constructor <;> omega
  · rcases h : a.1 with ⟨i,c⟩
    rcases h' : b.1 with ⟨j,d⟩
    rw [h, h'] at edge
    rw [h] at out_eq; rw [h'] at in_eq
    subst a b
    change (CylindricalGrid q).Adj (i,c) (j,d) at edge
    rcases edge with ⟨rfl, next⟩ | ⟨rfl, dir⟩
    · change d.val = (c.val+1) % (2*q) at next
      have cases' := ringCases c.isLt next
      have ne : c ≠ d := by
        intro eq; subst d
        have := i.isLt
        rcases cases' with hh | hh <;> omega
      change (location (outNail (i,c)) :: (gapList _ (inNail (i,d)) ++ [_])).IsChain _
      have changeRow : (location (outNail (i,c))).1 = (location (inNail (i,d))).1 := by
        apply Fin.ext
        simp only [location, outNail, inNail, Fin.val_last, Fin.val_zero]
        by_cases ec : c.val%2=0 <;> by_cases ed : d.val%2=0 <;> simp [ec,ed] <;> rcases cases' with ⟨_,h⟩ | ⟨h,h'⟩ <;> omega
      by_cases odd : c.val % 2 = 1
      · have hlist : gapList (outNail (i,c)) (inNail (i,d)) =
            [gapVertex (outNail (i,c)) 0, gapVertex (outNail (i,c)) 1] :=
          ite_eq_left ⟨ne,odd⟩
        rw [hlist]
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
          List.IsChain.singleton, and_true]
        refine ⟨Or.inl ⟨rfl, ?_⟩, Or.inl ⟨rfl, ?_⟩, Or.inl ⟨changeRow, ?_⟩⟩ <;>
          apply mod_next (Fin.isLt _) <;>
          simp only [gapVertex, location, baseCol, outNail, inNail, Fin.val_zero, Fin.val_one',
            Nat.add_zero] <;> rcases cases' with ⟨lt, eq⟩ | ⟨wrap, eq⟩ <;> first | exact Or.inl (by first | trivial | omega) | exact Or.inr ⟨by omega, by omega⟩
      · have hlist : gapList (outNail (i,c)) (inNail (i,d)) = [] :=
          ite_eq_right (fun h ↦ odd h.2)
        rw [hlist]
        simp only [List.nil_append, List.isChain_cons_cons, List.IsChain.singleton, and_true]
        refine Or.inl ⟨changeRow, mod_next (Fin.isLt _) ?_⟩
        simp only [location, baseCol, inNail, outNail]
        rcases cases' with hh | hh <;> omega
    · have hlist : gapList (outNail (i,c)) (inNail (j,c)) = [] :=
        ite_eq_right (fun h ↦ h.1 rfl)
      rw [hlist]
      simp only [List.nil_append, List.isChain_cons_cons, List.IsChain.singleton, and_true]
      refine Or.inr ⟨rfl, ?_⟩
      change (c.val % 2 = 0 ∧ i.val + 1 = j.val) ∨ (c.val % 2 = 1 ∧ j.val + 1 = i.val) at dir
      rcases dir with ⟨even, h⟩ | ⟨odd, h⟩
      · left
        simp only [location, outNail, inNail, Fin.val_last, Fin.val_zero, baseCol]
        exact ⟨by omega, by simpa [even] using next_row h⟩
      · right
        have ne : ¬c.val%2=0 := by omega
        simp only [location, outNail, inNail, Fin.val_last, Fin.val_zero, ite_eq_right ne,
          baseCol, Nat.sub_self, Nat.sub_zero, Nat.add_zero]
        exact ⟨by omega, by simpa [ne] using next_row h⟩

private theorem gap_spec {q} {a b : WallVert q} {v : Host q} (hv : v ∈ gapList a b) :
    a.1.2 ≠ b.1.2 ∧ a.1.2.val % 2 = 1 ∧ ∃ k, v = gapVertex a k := by
  unfold gapList at hv
  split at hv
  next h =>
    refine ⟨h.1,h.2,?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨0,rfl⟩
    · exact ⟨1,List.mem_singleton.mp hv⟩
  next => simp at hv

private theorem ring_target {q} {a b : WallVert q} (e : (CylindricalWall q).Adj a b)
    (ne : a.1.2 ≠ b.1.2) :
    b = inNail b.1 ∧ a.1.1 = b.1.1 ∧ b.1.2.val = (a.1.2.val+1)%(2*q) := by
  rcases e with ⟨hh,_⟩ | ⟨h,_,hb⟩
  · exact (ne (congrArg Prod.snd hh)).elim
  · refine ⟨hb, ?_⟩
    exact h.resolve_right (fun h ↦ ne h.1)

private theorem gap_disjoint {q} {a b c d : WallVert q}
    (e : (CylindricalWall q).Adj a b) (f : (CylindricalWall q).Adj c d)
    (ne : (a,b) ≠ (c,d)) : (gapList a b).Disjoint (gapList c d) := by
  intro v hv hw
  obtain ⟨ab,odd, k, rfl⟩ := gap_spec hv
  obtain ⟨cd,odd', l, hl⟩ := gap_spec hw
  have ac : a = c := by
    apply location_inj
    apply Prod.ext
    · have hh := congrArg (fun v : Host q ↦ v.1) hl
      exact hh
    apply Fin.ext
    have hh := congrArg (fun v : Host q ↦ v.2.val) hl
    simp only [location, baseCol, gapVertex] at hh ⊢
    have := k.isLt
    have := l.isLt
    omega
  subst c
  obtain ⟨bb,rb,cb⟩ := ring_target e ab
  obtain ⟨dd,rd,cc⟩ := ring_target f cd
  have eq : b.1 = d.1 := Prod.ext (rb.symm.trans rd) (Fin.ext (cb.trans cc.symm))
  exact ne (congrArg (Prod.mk a) (bb.trans ((congrArg inNail eq).trans dd.symm)))

private def gridArcPath {q} {a b : WallVert q} (e : (CylindricalWall q).Adj a b) :
    DirPath (CylindricalGrid (2*q)) where
  verts := location a :: (gapList a b ++ [location b])
  nonempty := List.cons_ne_nil _ _
  chain := gap_chain e
  nodup := by
    have ne := (location_inj.ne (wall_ne e))
    rw [List.nodup_cons, List.nodup_append]
    simp [gap_nodup, gap_avoid, ne]
    rintro x y hv eq
    exact gap_avoid a b b (eq ▸ hv)

/-- The ring of each interior wall row alternates between the two rings of its
host row pair. Two unused host positions follow every odd wall column. -/
def doubledGridWall (q : ℕ) : WallSubdivision (CylindricalGrid (2*q)) q where
  branch := ⟨location, location_inj⟩
  arcPath := gridArcPath
  endpoints _ := by simp [gridArcPath, DirPath.start, DirPath.finish, DirWalk.start, DirWalk.finish]
  positiveLength _ := by simp [gridArcPath]
  avoidsBranch := by
    intro a b e c
    simpa [gridArcPath] using gap_avoid a b c
  disjointInteriors := by
    intro a b c d e f ne
    simpa [gridArcPath] using gap_disjoint e f ne

/-- Walk between two ports with a prescribed set of allowed internal vertices. -/
private def Passage (D : Digraph V) (A : Set V) (x y : V) : Prop :=
  ∃ l : List V, (x :: (l ++ [y])).IsChain D.Adj ∧ ∀ v ∈ l, v ∈ A

private theorem Passage.arc {A : Set V} {x y : V} (h : D.Adj x y) : Passage D A x y :=
  ⟨[], List.isChain_cons_cons.mpr ⟨h, .singleton _⟩, by simp⟩

private theorem Passage.prepend {A : Set V} {x y z : V} (h : D.Adj x y) (hy : y ∈ A)
    (p : Passage D A y z) : Passage D A x z := by
  obtain ⟨l, hc, hl⟩ := p
  exact ⟨y :: l, List.isChain_cons_cons.mpr ⟨h,hc⟩,
    fun v hv ↦ (List.mem_cons.mp hv).elim (fun e ↦ e ▸ hy) (hl v)⟩

private theorem Passage.extend {A : Set V} {x y z : V} (p : Passage D A x y)
    (hy : y ∈ A) (h : D.Adj y z) : Passage D A x z := by
  obtain ⟨l, hc, hl⟩ := p
  refine ⟨l ++ [y], ?_, by intro v hv; rcases List.mem_append.mp hv with h | h; exact hl _ h; exact (List.mem_singleton.mp h) ▸ hy⟩
  have h' : ([y] ++ [z]).IsChain D.Adj := List.isChain_cons_cons.mpr ⟨h, .singleton _⟩
  have ch := List.IsChain.append_overlap (l₁ := x :: l) (l₂ := [y]) (l₃ := [z]) hc h' (by simp)
  simpa [List.append_assoc] using ch

private theorem length_of_ne {P : DirPath D} (h : P.start ≠ P.finish) : 2 ≤ P.verts.length := by
  rcases P with ⟨⟨l,hn,hc⟩,hd⟩
  cases l with
  | nil => exact (hn rfl).elim
  | cons x l =>
    cases l with
    | nil => exact (h rfl).elim
    | cons y l => simp

private theorem Passage.simple [Fintype V] {A : Set V} {x y : V} (ne : x ≠ y)
    (p : Passage D A x y) : ∃ P : DirPath D, P.start = x ∧ P.finish = y ∧
      2 ≤ P.verts.length ∧ ∀ v ∈ P.verts.tail.dropLast, v ∈ A := by
  classical
  obtain ⟨l, ch, hA⟩ := p
  let X := Finset.univ.filter (fun v : V ↦ v ≠ x ∧ v ≠ y ∧ v ∉ A)
  let walk : DirWalk D := ⟨x :: (l ++ [y]), by simp, ch⟩
  have ok : walk.Avoids X := by
    intro v hv
    change v ∈ x :: (l ++ [y]) at hv
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    exact fun hx hy ha ↦ (hv.resolve_left hx).elim (fun hl ↦ ha (hA v hl)) hy
  obtain ⟨P,hx,hy,safe⟩ := walkAvoiding_simple (D := D) (X := X) (s := x) (t := y)
    ⟨walk,rfl,by simp [walk, DirWalk.finish],ok⟩
  have len := length_of_ne (P := P) (by rwa [hx,hy])
  refine ⟨P,hx,hy,len,?_⟩
  intro v hv
  have nd := P.nodup
  have fr := path_frame P len
  rw [fr, hx, hy, List.nodup_cons, List.nodup_append] at nd
  have mem : v ∈ P.verts := by
    rw [fr]
    exact .tail _ (List.mem_append_left _ hv)
  have diff₁ : v ≠ x := fun eq ↦ nd.1 (List.mem_append_left _ (eq ▸ hv))
  have diff₂ : v ≠ y := fun eq ↦ nd.2.2.2 v hv _ (List.mem_singleton.mpr eq) rfl
  by_contra bad
  exact safe _ mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,diff₁,diff₂,bad⟩)

private theorem subdivide [Fintype V] (root : U ↪ V) (irr : ∀ a, ¬ G.Adj a a)
    (inside : U → U → Set V)
    (avoids : ∀ {a b c}, root c ∉ inside a b)
    (unique : ∀ {x a b c d}, x ∈ inside a b → x ∈ inside c d → (a,b) = (c,d))
    (route : ∀ {a b}, G.Adj a b → Passage D (inside a b) (root a) (root b)) :
    Nonempty (Subdivision G D) := by
  have paths (a b : U) (e : G.Adj a b) := (route e).simple ((show root a ≠ root b from fun eq ↦ irr b (root.injective eq ▸ e)))
  choose P hx hy len within using paths
  exact ⟨{ branch := root, arcPath := fun {a b} e ↦ P a b e
           endpoints := fun e ↦ ⟨hx _ _ e,hy _ _ e⟩, positiveLength := fun e ↦ len _ _ e
           avoidsBranch := fun e _ hv ↦ avoids (within _ _ e _ hv)
           disjointInteriors := fun e f ne _ hv hw ↦ ne (unique (within _ _ e _ hv) (within _ _ f _ hw)) }⟩

/-- A vertex of the contracted graph gains a new predecessor in its fiber.
All outgoing arcs still depart from the old representative. -/
structure Expansion (H : Digraph W) (D : Digraph V) where
  base : W ↪ V
  merged : W
  extra : V
  fresh : ∀ x, extra ≠ base x
  join : D.Adj extra (base merged)
  edge : ∀ {x y}, H.Adj x y → D.Adj (base x) (base y) ∨
    (y = merged ∧ D.Adj (base x) extra)

namespace Expansion

variable (E : Expansion H D)

private noncomputable def arrive (E : Expansion H D) (x y : W) : V := by
  classical exact if D.Adj (E.base x) (E.base y) then E.base y else E.extra

private theorem arrival {x y : W} (h : H.Adj x y) :
    D.Adj (E.base x) (E.arrive x y) ∧
      (E.arrive x y = E.base y ∨ (y = E.merged ∧ E.arrive x y = E.extra)) := by
  classical
  unfold arrive
  split
  next d => exact ⟨d, Or.inl rfl⟩
  next d =>
    obtain ⟨hm,he⟩ := (E.edge h).resolve_left d
    exact ⟨he, Or.inr ⟨hm,rfl⟩⟩

private abbrev pre (x : W) (l : List W) : W := (x :: l).getLast (List.cons_ne_nil _ _)

private theorem liftWalk {x y : W} {l : List W} {A : Set V}
    (ch : (x :: (l ++ [y])).IsChain H.Adj)
    (own : ∀ z ∈ l, E.base z ∈ A ∧ (z = E.merged → E.extra ∈ A)) :
    Passage D A (E.base x) (E.arrive (pre x l) y) := by
  induction l generalizing x with
  | nil => exact Passage.arc (E.arrival (List.rel_of_isChain_cons_cons ch)).1
  | cons z l ih =>
    have tail := ih (List.IsChain.tail ch) (fun v hv ↦ own v (.tail _ hv))
    have hz := own z (.head _)
    have ⟨arc, toZ⟩ := E.arrival (List.rel_of_isChain_cons_cons ch)
    rcases toZ with h | ⟨hm,h⟩
    · rw [h] at arc
      exact tail.prepend arc hz.1
    · rw [h] at arc
      exact (tail.prepend (hm ▸ E.join) hz.1).prepend arc (hz.2 hm)

private def Over (v : V) (z : W) : Prop := v = E.base z ∨ z = E.merged ∧ v = E.extra

private theorem over_unique {v : V} {x y : W} (hx : E.Over v x) (hy : E.Over v y) : x = y := by
  rcases hx with rfl | ⟨rfl,rfl⟩
  · rcases hy with h | ⟨_,h⟩
    · exact E.base.injective h
    · exact (E.fresh _ h.symm).elim
  · exact (hy.resolve_left (E.fresh _)).1.symm

variable (S : Subdivision G H)

private abbrev middle {a b : U} (e : G.Adj a b) := (S.arcPath e).verts.tail.dropLast
private abbrev predecessor {a b : U} (e : G.Adj a b) := pre (S.branch a) (middle S e)

private theorem original_chain {a b : U} (e : G.Adj a b) :
    (S.branch a :: (middle S e ++ [S.branch b])).IsChain H.Adj := by
  have ch := (S.arcPath e).chain
  rwa [path_frame _ (S.positiveLength e), (S.endpoints e).1, (S.endpoints e).2] at ch

private theorem incoming_edge {a b : U} (e : G.Adj a b) :
    H.Adj (predecessor S e) (S.branch b) := by
  have ch : ((S.branch a :: middle S e) ++ [S.branch b]).IsChain H.Adj := original_chain S e
  exact ch.rel_getLast_head_of_append (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private def Needs (a b : U) : Prop :=
  ∃ e : G.Adj a b, E.arrive (predecessor S e) (S.branch b) = E.extra

/-- Move a branching junction to the new vertex precisely when two incoming
paths are forced to arrive there. -/
private def Moved (b : U) : Prop := ∃ a c, a ≠ c ∧ E.Needs S a b ∧ E.Needs S c b

private theorem needs_merged {a b : U} (h : E.Needs S a b) : S.branch b = E.merged := by
  obtain ⟨e,he⟩ := h
  rcases (E.arrival (incoming_edge S e)).2 with h | ⟨hm,_⟩
  · exact (E.fresh _ (he.symm.trans h)).elim
  · exact hm

private theorem moved_merged {b : U} (h : E.Moved S b) : S.branch b = E.merged := by
  obtain ⟨_,_,_,ha,_⟩ := h
  exact E.needs_merged S ha

private noncomputable def root (E : Expansion H D) (S : Subdivision G H) (a : U) : V := by
  classical exact if E.Moved S a then E.extra else E.base (S.branch a)

private theorem root_over (a : U) : E.Over (E.root S a) (S.branch a) := by
  classical
  unfold root
  split
  next h => exact Or.inr ⟨E.moved_merged S h,rfl⟩
  next => exact Or.inl rfl

private def Interior (a b : U) (x : W) : Prop := ∃ e : G.Adj a b, x ∈ middle S e

private def Port (a b c : U) (v : V) : Prop :=
  (c = a ∧ E.Moved S a ∧ G.Adj a b ∧ v = E.base (S.branch a)) ∨
  (c = b ∧ ¬ E.Moved S b ∧ E.Needs S a b ∧ v = E.extra)

private theorem port_over {a b c : U} {v : V} (h : E.Port S a b c v) :
    E.Over v (S.branch c) := by
  rcases h with ⟨rfl,_,_,rfl⟩ | ⟨rfl,_,need,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨E.needs_merged S need,rfl⟩

private theorem port_ne {a b c : U} {v : V} (h : E.Port S a b c v) : v ≠ E.root S c := by
  classical
  rcases h with ⟨rfl,hm,_,rfl⟩ | ⟨rfl,hm,_,rfl⟩ <;> simp [root,hm,E.fresh,Ne.symm (E.fresh _)]

private def owned (a b : U) : Set V := {v |
  (∃ z, Interior S a b z ∧ E.Over v z) ∨ ∃ c, E.Port S a b c v}

private theorem owned_avoids {a b c : U} : E.root S c ∉ E.owned S a b := by
  rintro (⟨z,⟨e,he⟩,hz⟩ | ⟨d,hd⟩)
  · exact S.avoidsBranch e c (E.over_unique (E.root_over S c) hz ▸ he)
  · have eq := S.branch.injective (E.over_unique (E.root_over S c) (E.port_over S hd))
    subst d
    exact E.port_ne S hd rfl

/-- The incoming degree is at most two. Two inputs force at most one output. -/
private structure InputBound (G : Digraph U) : Prop where
  two : ∀ {a b c d}, G.Adj a d → G.Adj b d → a ≠ b → G.Adj c d → c = a ∨ c = b
  fork : ∀ {a b c d f}, G.Adj a c → G.Adj b c → a ≠ b → G.Adj c d → G.Adj c f → d = f

private theorem all_need (bound : InputBound G) {a b : U} (e : G.Adj a b) (hm : E.Moved S b) :
    E.Needs S a b := by
  obtain ⟨i,j,ne,hi,hj⟩ := hm
  rcases bound.two hi.choose hj.choose ne e with rfl | rfl <;> assumption

private theorem port_unique (bound : InputBound G) {v : V} {a b c d k : U}
    (h : E.Port S a b k v) (h' : E.Port S c d k v) : (a,b) = (c,d) := by
  rcases h with ⟨rfl, hm, e,_⟩ | ⟨rfl, hn, need,_⟩
  · rcases h' with ⟨rfl,_,f,_⟩ | ⟨rfl,h',_,_⟩
    · obtain ⟨i,j,ne,hi,hj⟩ := hm
      exact congrArg _ (bound.fork hi.choose hj.choose ne e f)
    · contradiction
  · rcases h' with ⟨rfl,h',_,_⟩ | ⟨rfl,_,need',_⟩
    · contradiction
    · by_contra hne
      exact hn ⟨_,_,fun eq ↦ hne (congrArg (fun t ↦ (t,_)) eq),need,need'⟩

private theorem owned_unique (bound : InputBound G) {v : V} {a b c d : U}
    (h : v ∈ E.owned S a b) (h' : v ∈ E.owned S c d) : (a,b) = (c,d) := by
  rcases h with ⟨x,⟨e,he⟩,hx⟩ | ⟨k,hk⟩ <;> rcases h' with ⟨y,⟨f,hf⟩,hy⟩ | ⟨j,hj⟩
  · by_contra ne
    exact S.disjointInteriors e f ne he (E.over_unique hx hy ▸ hf)
  · exact (S.avoidsBranch e j (E.over_unique hx (E.port_over S hj) ▸ he)).elim
  · exact (S.avoidsBranch f k (E.over_unique hy (E.port_over S hk) ▸ hf)).elim
  · have eq := S.branch.injective (E.over_unique (E.port_over S hk) (E.port_over S hj))
    subst j
    exact E.port_unique S bound hk hj

private theorem route (bound : InputBound G) {a b : U} (e : G.Adj a b) :
    Passage D (E.owned S a b) (E.root S a) (E.root S b) := by
  classical
  have walk := E.liftWalk (A := E.owned S a b) (original_chain S e)
    (fun z hz ↦ ⟨Or.inl ⟨z,⟨e,hz⟩,Or.inl rfl⟩, fun eq ↦ Or.inl ⟨z,⟨e,hz⟩,Or.inr ⟨eq,rfl⟩⟩⟩)
  have endWalk : Passage D (E.owned S a b) (E.base (S.branch a)) (E.root S b) := by
    by_cases hm : E.Moved S b
    · obtain ⟨_,he⟩ := E.all_need S bound e hm
      simpa only [root,ite_eq_left hm, ← he] using walk
    · rw [root,ite_eq_right hm]
      rcases (E.arrival (incoming_edge S e)).2 with base | ⟨merge,extra⟩
      · exact base ▸ walk
      · have toExtra : Passage D (E.owned S a b) (E.base (S.branch a)) E.extra := extra ▸ walk
        exact toExtra.extend (Or.inr ⟨b, Or.inr ⟨rfl,hm,⟨e,extra⟩,rfl⟩⟩) (merge ▸ E.join)
  by_cases hm : E.Moved S a
  · rw [root,ite_eq_left hm]
    exact endWalk.prepend (E.moved_merged S hm ▸ E.join) (Or.inr ⟨a, Or.inl ⟨rfl,hm,e,rfl⟩⟩)
  · simpa only [root,ite_eq_right hm] using endWalk

private theorem liftSubdivision (E : Expansion H D) (S : Subdivision G H) [Fintype V] (bound : InputBound G) (irr : ∀ a, ¬ G.Adj a a) :
    Nonempty (Subdivision G D) := by
  let root : U ↪ V := ⟨E.root S,fun a b h ↦ S.branch.injective
    (E.over_unique (E.root_over S a) (h ▸ E.root_over S b))⟩
  exact subdivide root irr (E.owned S) (E.owned_avoids S) (E.owned_unique S bound) (E.route S bound)

end Expansion

private def opposite (D : Digraph V) : Digraph V := ⟨fun x y ↦ D.Adj y x⟩

private def reversePath (P : DirPath D) : DirPath (opposite D) where
  verts := P.verts.reverse
  nonempty := by simpa using P.nonempty
  chain := List.isChain_reverse.mpr P.chain
  nodup := by simpa using P.nodup

private theorem reverse_data (P : DirPath D) (len : 2 ≤ P.verts.length) :
    (reversePath P).start = P.finish ∧ (reversePath P).finish = P.start ∧
    (reversePath P).verts.tail.dropLast = P.verts.tail.dropLast.reverse := by
  have h := congrArg List.reverse (path_frame P len)
  simp only [List.reverse_cons, List.reverse_append] at h
  change P.verts.reverse.head _ = P.finish ∧ P.verts.reverse.getLast _ = P.start ∧
    P.verts.reverse.tail.dropLast = _
  simp [h]

private def reverseSubdivision (S : Subdivision G D) : Subdivision (opposite G) (opposite D) where
  branch := S.branch
  arcPath e := reversePath (S.arcPath e)
  endpoints e := ⟨(reverse_data _ (S.positiveLength e)).1.trans (S.endpoints e).2,
    (reverse_data _ (S.positiveLength e)).2.1.trans (S.endpoints e).1⟩
  positiveLength e := by simpa [reversePath] using S.positiveLength e
  avoidsBranch := by
    intro a b e c
    rw [(reverse_data _ (S.positiveLength e)).2.2,List.mem_reverse]
    exact S.avoidsBranch e c
  disjointInteriors := by
    intro a b c d e f ne v hv hw
    rw [(reverse_data _ (S.positiveLength e)).2.2,List.mem_reverse] at hv
    rw [(reverse_data _ (S.positiveLength f)).2.2,List.mem_reverse] at hw
    exact S.disjointInteriors e f (fun eq ↦ ne (congrArg Prod.swap eq)) hv hw

private def Ring {q : ℕ} (x y : Cross q) : Prop :=
  x.1 = y.1 ∧ y.2.val = (x.2.val+1)%(2*q)

private def Spoke {q : ℕ} (x y : Cross q) : Prop :=
  x.2 = y.2 ∧ ((x.2.val%2=0 ∧ x.1.val+1=y.1.val) ∨ (x.2.val%2=1 ∧ y.1.val+1=x.1.val))

private def Split {q : ℕ} (x y : WallVert q) : Prop := x.1=y.1 ∧ x.2.val+1 = y.2.val

private def External {q : ℕ} (R : Cross q → Cross q → Prop) (x y : WallVert q) : Prop :=
  R x.1 y.1 ∧ x = outNail x.1 ∧ y = inNail y.1

private def ForwardUnique {T : Type*} (R : T → T → Prop) := ∀ {x y z}, R x y → R x z → y = z
private def BackUnique {T : Type*} (R : T → T → Prop) := ∀ {x y z}, R x z → R y z → x = y

private theorem ext_nails {q} {x y : WallVert q} (c : x.1=y.1) (h : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨a,i⟩; rcases y with ⟨b,j⟩
  cases c
  exact congrArg _ (Fin.ext h)

private theorem split_unique {q} : ForwardUnique (@Split q) ∧ BackUnique (@Split q) := by
  constructor
  · intro x y z h k
    exact ext_nails (h.1.symm.trans k.1) (h.2.symm.trans k.2)
  · intro x y z h k
    exact ext_nails (h.1.trans k.1.symm) (by have := h.2; have := k.2; omega)

private theorem ring_unique {q} : ForwardUnique (@Ring q) ∧ BackUnique (@Ring q) := by
  constructor
  · intro x y z h k
    exact Prod.ext (h.1.symm.trans k.1) (Fin.ext (h.2.trans k.2.symm))
  · intro x y z h k
    refine Prod.ext (h.1.trans k.1.symm) (Fin.ext ?_)
    rcases ringCases x.2.isLt h.2 with ⟨_,a⟩ | ⟨a,b⟩ <;>
      rcases ringCases y.2.isLt k.2 with ⟨_,a'⟩ | ⟨a',b'⟩ <;> omega

private theorem spoke_unique {q} : ForwardUnique (@Spoke q) ∧ BackUnique (@Spoke q) := by
  constructor
  · intro x y z h k
    refine Prod.ext (Fin.ext ?_) (h.1.symm.trans k.1)
    rcases h.2 with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases k.2 with ⟨c,d⟩ | ⟨c,d⟩ <;> omega
  · intro x y z h k
    refine Prod.ext (Fin.ext ?_) (h.1.trans k.1.symm)
    have eq := congrArg Fin.val (h.1.trans k.1.symm)
    rcases h.2 with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases k.2 with ⟨c,d⟩ | ⟨c,d⟩ <;> omega

private theorem external_unique {q} {R : Cross q → Cross q → Prop}
    (h : ForwardUnique R ∧ BackUnique R) : ForwardUnique (External R) ∧ BackUnique (External R) := by
  constructor
  · intro x y z e f
    exact e.2.2.trans ((congrArg inNail (h.1 e.1 f.1)).trans f.2.2.symm)
  · intro x y z e f
    exact e.2.1.trans ((congrArg outNail (h.2 e.1 f.1)).trans f.2.1.symm)

private theorem split_out {q} {R : Cross q → Cross q → Prop} {x y z} (s : Split x y)
    (e : External R x z) : False := by
  have high := congrArg (fun v : WallVert q ↦ v.2.val) e.2.1
  change x.2.val = lastHalf x.1.1 at high
  have eq := congrArg (fun c : Cross q ↦ lastHalf c.1) s.1
  have := y.2.isLt
  have := s.2
  omega

private theorem split_in {q} {R : Cross q → Cross q → Prop} {x y z} (s : Split x y)
    (e : External R z y) : False := by
  have low := congrArg (fun v : WallVert q ↦ v.2.val) e.2.2
  change y.2.val = 0 at low
  have := s.2
  omega

private abbrev Rim {q} (x y : WallVert q) := Split x y ∨ External Ring x y

private theorem rim_unique {q} : ForwardUnique (@Rim q) ∧ BackUnique (@Rim q) := by
  constructor
  · rintro x y z (h|h) (k|k)
    · exact split_unique.1 h k
    · exact (split_out h k).elim
    · exact (split_out k h).elim
    · exact (external_unique ring_unique).1 h k
  · rintro x y z (h|h) (k|k)
    · exact split_unique.2 h k
    · exact (split_in h k).elim
    · exact (split_in k h).elim
    · exact (external_unique ring_unique).2 h k

private theorem radial_ends {q} {x y z : WallVert q} (e : External Spoke x y)
    (f : External Spoke y z) : False := by
  have lo := congrArg (fun v : WallVert q ↦ v.2.val) e.2.2
  have hi := congrArg (fun v : WallVert q ↦ v.2.val) f.2.1
  change y.2.val = 0 at lo
  change y.2.val = lastHalf y.1.1 at hi
  have cy := congrArg Fin.val e.1.1
  have hz := z.1.1.isLt
  have hx := x.1.1.isLt
  unfold lastHalf at hi
  rcases e.1.2 with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases f.1.2 with ⟨c,d⟩ | ⟨c,d⟩ <;>
    split at hi <;> omega

private theorem rim_or_radial {q} {x y : WallVert q} (e : (CylindricalWall q).Adj x y) :
    Rim x y ∨ External Spoke x y := by
  rcases e with s | ⟨r|t,h,k⟩
  · exact Or.inl (Or.inl s)
  · exact Or.inl (Or.inr ⟨r,h,k⟩)
  · exact Or.inr ⟨t,h,k⟩

private theorem degree_of_matches {G : Digraph U} {R T : U → U → Prop}
    (split : ∀ {x y}, G.Adj x y → R x y ∨ T x y)
    (rin : BackUnique R) (tin : BackUnique T) (rout : ForwardUnique R)
    (stop : ∀ {x y z}, T x y → T y z → False) : Expansion.InputBound G where
  two := by
    intro a b c d ea eb ne ec
    rcases split ea with ha|ha <;> rcases split eb with hb|hb
    · exact (ne (rin ha hb)).elim
    · exact (split ec).imp (fun h ↦ rin h ha) (fun h ↦ tin h hb)
    · exact (split ec).symm.imp (fun h ↦ tin h ha) (fun h ↦ rin h hb)
    · exact (ne (tin ha hb)).elim
  fork := by
    intro a b c d f ea eb ne ed ef
    have radial : ∃ x, T x c := by
      rcases split ea with ha|ha <;> rcases split eb with hb|hb
      · exact (ne (rin ha hb)).elim
      · exact ⟨_,hb⟩
      · exact ⟨_,ha⟩
      · exact ⟨_,ha⟩
    exact rout ((split ed).resolve_right (stop radial.choose_spec))
      ((split ef).resolve_right (stop radial.choose_spec))

private theorem wall_degree (q : ℕ) : Expansion.InputBound (CylindricalWall q) ∧
    Expansion.InputBound (opposite (CylindricalWall q)) :=
  ⟨degree_of_matches (fun h ↦ rim_or_radial h) rim_unique.2 (external_unique spoke_unique).2
      rim_unique.1 (fun e f ↦ radial_ends e f),
   degree_of_matches (R := fun x y ↦ Rim y x) (T := fun x y ↦ External Spoke y x)
      (fun h ↦ rim_or_radial h) (fun h k ↦ rim_unique.1 h k)
      (fun h k ↦ (external_unique spoke_unique).1 h k) (fun h k ↦ rim_unique.2 h k)
      (fun e f ↦ radial_ends f e)⟩

private def forwardExpansion (b : ButterflyStep D)
    (uniq : ∀ w, D.Adj b.tail w → w = b.head) : Expansion b.contract D where
  base := ⟨Subtype.val, Subtype.val_injective⟩
  merged := ⟨b.head, b.distinct.symm⟩
  extra := b.tail
  fresh x := x.property.symm
  join := b.arc
  edge := by
    intro x y h
    rcases h.2 with e | ⟨eq,e⟩ | ⟨eq,e⟩
    · exact Or.inl e
    · exact (h.1 (Subtype.ext (eq.trans (uniq _ e).symm))).elim
    · exact Or.inr ⟨Subtype.ext eq,e⟩

private noncomputable def backwardExpansion (b : ButterflyStep D)
    (uniq : ∀ w, D.Adj w b.head → w = b.tail) : Expansion (opposite b.contract) (opposite D) := by
  classical
  let base (x : {v : V // v ≠ b.tail}) := if x.val = b.head then b.tail else x.val
  have fresh (x) : b.head ≠ base x := by
    dsimp [base]
    split <;> first | exact b.distinct.symm | exact Ne.symm ‹_›
  refine { base := ⟨base,?_⟩, merged := ⟨b.head,b.distinct.symm⟩, extra := b.head,
           fresh := fresh, join := ?_, edge := ?_ }
  · intro x y eq
    apply Subtype.ext
    by_cases hx : x.val = b.head <;> by_cases hy : y.val = b.head <;>
      simp only [base,hx,hy,ite_true,ite_false] at eq
    · exact hx.trans hy.symm
    · exact (y.property eq.symm).elim
    · exact (x.property eq).elim
    · exact eq
  · change D.Adj (if b.head = b.head then b.tail else b.head) b.head
    simpa using b.arc
  · intro x y h
    change b.contract.Adj y x at h
    change D.Adj (base y) (base x) ∨ (y = ⟨b.head,_⟩ ∧ D.Adj b.head (base x))
    by_cases hx : x.val = b.head
    · have hy : y.val ≠ b.head := fun hy ↦ h.1 (Subtype.ext (hy.trans hx.symm))
      left
      rw [show base y = y.val by simp [base,hy], show base x = b.tail by simp [base,hx]]
      rcases h.2 with e | ⟨eq,_⟩ | ⟨_,e⟩
      · exact (y.property (uniq _ (hx ▸ e))).elim
      · exact (hy eq).elim
      · exact e
    · rw [show base x = x.val by simp [base,hx]]
      by_cases hy : y.val = b.head
      · rw [show base y = b.tail by simp [base,hy]]
        rcases h.2 with e | ⟨_,e⟩ | ⟨eq,_⟩
        · exact Or.inr ⟨Subtype.ext hy,hy ▸ e⟩
        · exact Or.inl e
        · exact (hx eq).elim
      · rw [show base y = y.val by simp [base,hy]]
        rcases h.2 with e | ⟨eq,_⟩ | ⟨eq,_⟩
        · exact Or.inl e
        · exact (hy eq).elim
        · exact (hx eq).elim

/-- A wall subdivision lifts through a single identification, in either degree case. -/
theorem liftWall [Fintype V] {q : ℕ} (b : ButterflyStep D)
    (S : WallSubdivision b.contract q) : Nonempty (WallSubdivision D q) := by
  rcases b.degree with out | inp
  · exact (forwardExpansion b out).liftSubdivision S (wall_degree q).1 (fun _ h ↦ (wall_ne h) rfl)
  · have lifted := (backwardExpansion b inp).liftSubdivision (reverseSubdivision S)
      (wall_degree q).2 (fun _ h ↦ (wall_ne h) rfl)
    exact lifted.elim fun T ↦ ⟨reverseSubdivision T⟩

private def mapPath (f : W ↪ V) (mapArc : ∀ {a b}, H.Adj a b → D.Adj (f a) (f b))
    (P : DirPath H) : DirPath D where
  verts := P.verts.map f
  nonempty := by simpa using P.nonempty
  chain := (List.isChain_map f).mpr (P.chain.imp fun _ _ h ↦ mapArc h)
  nodup := P.nodup.map f.injective

/-- An embedding of the host preserving arcs carries all subdivision paths with it. -/
def Subdivision.map (S : Subdivision G H) (f : W ↪ V)
    (mapArc : ∀ {a b}, H.Adj a b → D.Adj (f a) (f b)) : Subdivision G D where
  branch := S.branch.trans f
  arcPath e := mapPath f mapArc (S.arcPath e)
  endpoints := by
    intro a b e
    simpa [mapPath, DirPath.start, DirPath.finish, DirWalk.start, DirWalk.finish] using
      And.intro (congrArg f (S.endpoints e).1) (congrArg f (S.endpoints e).2)
  positiveLength e := by simpa [mapPath] using S.positiveLength e
  avoidsBranch := by
    intro a b e c
    change f (S.branch c) ∉ ((S.arcPath e).verts.map f).tail.dropLast
    rw [← List.map_tail, ← List.map_dropLast]
    exact fun h ↦ (List.mem_map.mp h).elim fun z ⟨hz,eq⟩ ↦
      S.avoidsBranch e c (f.injective eq ▸ hz)
  disjointInteriors := by
    intro a b c d e g ne z hz hw
    simp only [mapPath,← List.map_tail,← List.map_dropLast,List.mem_map] at hz hw
    obtain ⟨u,hu,rfl⟩ := hz
    obtain ⟨v,hv,eq⟩ := hw
    exact S.disjointInteriors e g ne hu (f.injective eq ▸ hv)

private theorem liftSequence {q : ℕ} {V : Type v} {D : Digraph V}
    (h : ButterflyContractsTo (CylindricalGrid (2*q)) D) [Finite V] :
    Nonempty (WallSubdivision D q) := by
  classical
  revert ‹Finite V›
  induction h with
  | iso e =>
    intro _
    exact ⟨(doubledGridWall q).map e.symm.toEquiv.toEmbedding (fun h ↦ e.symm.map_rel_iff.mpr h)⟩
  | @step X G b h ih =>
    intro _
    let _ : Fintype X := Fintype.ofFinite X
    exact ih.elim (liftWall b)

/-- Lift from the final grid isomorphism through all contractions and into the host. -/
theorem wallOfDoubledMinor [Finite V] {q : ℕ} (h : HasButterflyMinor D (CylindricalGrid (2*q))) :
    Nonempty (WallSubdivision D q) := by
  obtain ⟨A,G,sub,h⟩ := h
  obtain ⟨S⟩ := liftSequence h
  exact ⟨S.map ⟨Subtype.val,Subtype.val_injective⟩ (fun h ↦ sub _ _ h)⟩

end GroupOptimization.LinkageWall
