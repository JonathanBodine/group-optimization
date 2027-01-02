-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.TwoPathsSearchWalk
public import GraphMinor.HP25.Sec5Search
import GraphMinor.Compute.TwoPathsChild

/-!
# The search as a function

The extraction of Section 5.3 of Humeau and Pous searches for walks with inner vertices in a given
set ("$X$-searches", proof of Proposition 5.9, page 23). On the Word RAM such a search is
`searchProg` (`TwoPathsSearch.lean`), a breadth-first search over the adjacency lists, followed by
`traceProg` (`TwoPathsSearchWalk.lean`), which writes the walk it found.

This file turns that search into a function `bfsFind G gs ge gent allowed u v : Option (G.Walk u v)`
of the stored adjacency lists `gs`, `ge`, `gent` (arrays `40`, `41`, `42`):
* `bfsProg` is the search of a walk from `u` (register `rWU`) to `v` (register `rWV`) whose inner
  vertices lie in `allowed`. The caller writes the labels `bfsLabel allowed u v` into `aLab`: `v`
  is the target, `u` and the vertices of `allowed` are free, and all others are forbidden. The
  program first clears its scratch registers and arrays, then runs `searchProg` from `u`, then
  traces the walk to the vertex from which `v` was seen. It sets `rWFound` to `1` and writes into
  `aWalk` the walk without its last vertex `v`, or sets `rWFound` to `0`.
* `bfsFind` runs `bfsProg` with the interpreter `Cmd.run` from a fixed state that holds only the
  graph, the labels and `u`, `v`, and turns the result into a walk of `G` (`walkOfVals`).

Proved here, for arrays that store adjacency lists of `G` (`AdjArrays`):
* `bfsFind_support`: soundness, every vertex of the walk is `u`, `v` or in `allowed`;
* `bfsFind_isPath`: the walk is a path;
* `bfsFind_isSome`: completeness, it returns a walk whenever there is a walk from `u` to `v` whose
  inner vertices lie in `allowed`;
* `bfsFind_isWalkSearch`: the three together, as `HP25.IsWalkSearch G (bfsFind G gs ge gent)`;
* `bfsProg_find`: from every state that holds the graph, the labels, `u` and `v`, `bfsProg`
  writes the result of `bfsFind` in at most `150 + 50 N + 29 M` steps (`M` the number of
  adjacency entries), and changes only its scratch registers and arrays and the labels. The two
  runs agree because `bfsProg` clears its scratch space first and then reads only the input and
  the scratch space (`bfsProg_agree`, by `Exec.congr_used`).

Then the search becomes an instance of `HP25.WalkSearch (Fin N)`, built from the lists of one run
(`bfsSearch`): `bfsSearch_lawful` and `bfsProg_bfsSearch`.
-/

@[expose] public section

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph

/-! ### The program -/

/-- Register holding the start `u` of the searched walk. -/
abbrev rWU : Reg := 74
/-- Register holding the end `v` of the searched walk. -/
abbrev rWV : Reg := 75
/-- Register set to `1` when a walk was found, and to `0` otherwise. -/
abbrev rWFound : Reg := 76
/-- Array receiving the walk found, without its last vertex. -/
abbrev aWalk : Arr := 64

/-- Set the arrays `as` to `[]`. -/
def clearArrsProg : List Arr → Cmd
  | a :: as => .seq (.alloc a (.const 0)) (clearArrsProg as)
  | [] => .skip

/-- Set the registers `rs` to `0` and the arrays `as` to `[]`. Both definitions recurse on one
list, so that the kernel can run them. -/
def clearProg : List Reg → List Arr → Cmd
  | r :: rs, as => .seq (.assign r (.const 0)) (clearProg rs as)
  | [], as => clearArrsProg as

/-- The scratch registers of `bfsCore`. -/
def bfsScratchRegs : List Reg := List.range' 60 14 ++ [rWFound]

/-- The scratch arrays of `bfsCore`. -/
def bfsScratchArrs : List Arr := [aPar, aQue, aSrc, aWalk]

/-- The search of a walk from `rWU` to `rWV`, once the scratch space is clear. -/
def bfsCore : Cmd :=
  .ite (.op .eq (.reg rWU) (.reg rWV))
    (.seq (.assign rWFound (.const 1)) (.alloc aWalk (.const 0)))
    (.seq (.alloc aSrc (.const 1))
      (.seq (.write aSrc (.const 0) (.reg rWU))
        (.seq (searchProg 40 41 42)
          (.ite (.op .lt (.reg rHit) (.reg 40))
            (.seq (traceProg aWalk rHitPar) (.assign rWFound (.const 1)))
            (.assign rWFound (.const 0))))))

/-- The search of a walk from `rWU` to `rWV` through the free vertices of `aLab`. -/
def bfsProg : Cmd :=
  .seq (clearProg bfsScratchRegs bfsScratchArrs) bfsCore

/-! ### The model -/

/-- The labels of a search for a walk from `u` to `v` with inner vertices in `allowed`: `v` is the
target (`3`), `u` and the vertices of `allowed` are free (`0`), all others are forbidden (`2`). -/
def bfsLabel {N : ℕ} (allowed : List (Fin N)) (u v : Fin N) (x : Fin N) : ℕ :=
  if x = v then 3 else if x = u ∨ x ∈ allowed then 0 else 2

/-- The walk of `G` from `u` to `v` with vertex list `l`, if there is one. -/
def walkOfVals {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (u v : Fin N) → List ℕ → Option (G.Walk u v)
  | _, _, [] => none
  | u, v, [x] => if h : x = u.1 ∧ u = v then some (h.2 ▸ Walk.nil) else none
  | u, v, x :: y :: rest =>
    if h : x = u.1 ∧ y < N then
      if ha : G.Adj u ⟨y, h.2⟩ then
        (walkOfVals G ⟨y, h.2⟩ v (y :: rest)).map (Walk.cons ha)
      else none
    else none

end GraphMinor.Compute.TwoPaths

end

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph

public section

variable {N : ℕ}

/-- `walkOfVals` recovers every walk from its vertex list. -/
theorem walkOfVals_support (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∀ {u v : Fin N} (W : G.Walk u v), walkOfVals G u v (W.support.map Fin.val) = some W
  | _, _, .nil => by simp [walkOfVals]
  | u, v, .cons (v := y) ha p => by
    have ih := walkOfVals_support G p
    rw [Walk.support_cons, List.map_cons]
    obtain ⟨T, hT⟩ : ∃ T, p.support = y :: T := ⟨p.support.tail, p.cons_tail_support.symm⟩
    rw [hT, List.map_cons] at ih ⊢
    simp only [walkOfVals, Fin.eta, ha, true_and, dite_true, y.2, ih, Option.map_some]

/-- A walk read by `walkOfVals` has the vertex list it was read from. -/
theorem walkOfVals_vals (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∀ {u v : Fin N} (L : List ℕ) {p : G.Walk u v}, walkOfVals G u v L = some p →
      p.support.map Fin.val = L
  | _, _, [], _, h => by simp [walkOfVals] at h
  | u, v, [x], p, h => by
    unfold walkOfVals at h
    split_ifs at h with hx
    obtain ⟨hxu, rfl⟩ := hx
    cases h
    simp [hxu]
  | u, v, x :: y :: rest, p, h => by
    unfold walkOfVals at h
    split_ifs at h with h1 h2
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Walk.support_cons, List.map_cons, walkOfVals_vals G _ hq, h1.1]

/-! ### Clearing the scratch space -/

theorem clearProg_exec {w : ℕ} :
    ∀ (rs : List Reg) (as : List Arr) (s : State), ∃ s' t, Exec w (clearProg rs as) s s' t ∧
      t ≤ 3 * (rs.length + as.length) + 1 ∧
      (∀ r, s'.regs r = if r ∈ rs then 0 else s.regs r) ∧
      (∀ a, s'.arrs a = if a ∈ as then [] else s.arrs a)
  | r :: rs, as, s => by
    obtain ⟨s', t, hex, ht, hr, ha⟩ := clearProg_exec rs as (s.setReg r 0)
    refine ⟨s', _, by rw [clearProg]; exact .seq (.assign (const_eval' (Nat.two_pow_pos w))) hex,
      ?_, fun x => ?_, fun a => ?_⟩
    · simp only [Expr.cost, List.length_cons]; omega
    · rw [hr x]; by_cases h : x = r <;> by_cases h' : x ∈ rs <;> simp [h, h']
    · rw [ha a]; simp
  | [], a :: as, s => by
    obtain ⟨s', t, hex, ht, hr, ha⟩ := clearProg_exec [] as (s.setArr a (List.replicate 0 0))
    refine ⟨s', _, by
        rw [clearProg, clearArrsProg]; exact .seq (.alloc (const_eval' (Nat.two_pow_pos w))) hex,
      ?_, fun x => ?_, fun x => ?_⟩
    · simp only [Expr.cost, List.length_cons, List.length_nil] at ht ⊢; omega
    · rw [hr x]; simp
    · rw [ha x]; by_cases h : x = a <;> by_cases h' : x ∈ as <;> simp [h, h']
  | [], [], s => ⟨s, 1, by rw [clearProg, clearArrsProg]; exact .skip s, by simp, by simp, by simp⟩

/-! ### What one search does -/

/-- The input of `bfsProg`: the graph with adjacency lists `lists`, the number of vertices, the
labels `bfsLabel allowed u v`, and `u`, `v`. -/
structure BfsInput (G : SimpleGraph (Fin N)) (lists : Fin N → List ℕ) (allowed : List (Fin N))
    (u v : Fin N) (s : State) : Prop where
  n : s.regs 40 = N
  ru : s.regs rWU = u.1
  rv : s.regs rWV = v.1
  adj : IsAdjList G 40 41 42 lists s
  lab : s.arrs aLab = List.ofFn (bfsLabel allowed u v)

theorem bfsLabel_le (allowed : List (Fin N)) (u v x : Fin N) : bfsLabel allowed u v x ≤ 3 := by
  unfold bfsLabel; split_ifs <;> omega

theorem bfsLabel_eq_three {allowed : List (Fin N)} {u v x : Fin N} :
    bfsLabel allowed u v x = 3 ↔ x = v := by
  unfold bfsLabel; split_ifs <;> simp_all

theorem bfsLabel_eq_zero {allowed : List (Fin N)} {u v x : Fin N} (h : bfsLabel allowed u v x = 0) :
    x ≠ v ∧ (x = u ∨ x ∈ allowed) := by
  unfold bfsLabel at h; split_ifs at h with h1 h2 <;> simp_all

theorem totalAdjEntries_le {G : SimpleGraph (Fin N)} {lists : Fin N → List ℕ}
    (h : IsAdjListFamily G lists) : totalAdjEntries lists ≤ N * N := by
  unfold totalAdjEntries
  calc ∑ u : Fin N, (lists u).length ≤ ∑ _u : Fin N, N :=
        Finset.sum_le_sum fun u _ => (h u).2.2.1
    _ = N * N := by simp

/-- The result of `bfsCore`: the trivial walk when `u = v`; otherwise either a path `W` from `u` to
a vertex `x` next to `v` whose vertices are all free, or no walk from `u` to `v` with inner
vertices in `allowed` at all. -/
def BfsResult (G : SimpleGraph (Fin N)) (allowed : List (Fin N)) (u v : Fin N) (s : State) :
    Prop :=
  (u = v ∧ s.regs rWFound = 1 ∧ s.arrs aWalk = []) ∨
  (u ≠ v ∧ s.regs rWFound = 1 ∧ ∃ (x : Fin N) (W : G.Walk u x), G.Adj x v ∧ W.IsPath ∧
    (∀ y ∈ W.support, bfsLabel allowed u v y = 0) ∧ s.arrs aWalk = W.support.map Fin.val) ∨
  (u ≠ v ∧ s.regs rWFound = 0 ∧
    ∀ W : G.Walk u v, ¬ ∀ y ∈ W.support, y ≠ u → y ≠ v → y ∈ allowed)

theorem not_walk_of_noHit {G : SimpleGraph (Fin N)} {allowed : List (Fin N)} {u v : Fin N}
    (huv : u ≠ v) (items : List ℕ)
    (hreach : ∀ {y : Fin N} (W : G.Walk u y), (∀ z ∈ W.support, bfsLabel allowed u v z = 0) →
      y.1 ∈ items)
    (hno : ∀ {y z : Fin N}, y.1 ∈ items → G.Adj y z → bfsLabel allowed u v z ≠ 3) :
    ∀ W : G.Walk u v, ¬ ∀ y ∈ W.support, y ≠ u → y ≠ v → y ∈ allowed := by
  classical
  intro W hW
  set P := W.bypass
  have hP : P.reverse.IsPath := W.bypass_isPath.reverse
  cases hPr : P.reverse with
  | nil => exact huv rfl
  | @cons _ y _ hadj Q =>
    have hnd : (v :: Q.support).Nodup := by
      have := hP.support_nodup; rw [hPr, Walk.support_cons] at this; exact this
    have hQ : ∀ z ∈ Q.reverse.support, bfsLabel allowed u v z = 0 := by
      intro z hz
      rw [Walk.support_reverse, List.mem_reverse] at hz
      have hzv : z ≠ v := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hz)
      have hzP : z ∈ P.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse, hPr, Walk.support_cons]
        exact List.mem_cons_of_mem _ hz
      have hzW := W.support_bypass_subset_support hzP
      unfold bfsLabel
      by_cases hzu : z = u
      · simp [hzu, huv]
      · simp [hzv, hW z hzW hzu hzv]
    exact hno (hreach Q.reverse hQ) hadj.symm (bfsLabel_eq_three.mpr rfl)

/-- **One search.** From a state with the input of `bfsProg`, the program runs in at most
`150 + 50 N + 29 M` steps, changes only its scratch registers and arrays, and ends with
`BfsResult`. -/
theorem bfsProg_result {w : ℕ} {G : SimpleGraph (Fin N)} {lists : Fin N → List ℕ}
    {allowed : List (Fin N)} {u v : Fin N} {s : State} (hin : BfsInput G lists allowed u v s)
    (hw : N + 4 < 2 ^ w) (hent : (s.arrs 42).length < 2 ^ w) :
    ∃ s' t, Exec w bfsProg s s' t ∧ t ≤ 150 + 50 * N + 29 * totalAdjEntries lists ∧
      (∀ r, r ∉ bfsScratchRegs → s'.regs r = s.regs r) ∧
      (∀ a, a ∉ bfsScratchArrs → a ≠ aLab → s'.arrs a = s.arrs a) ∧
      BfsResult G allowed u v s' := by
  have hw1 : 1 < 2 ^ w := by omega
  have hnw : N < 2 ^ w := by omega
  obtain ⟨s₁, t₁, hex₁, ht₁, hr₁, ha₁⟩ := clearProg_exec (w := w) bfsScratchRegs bfsScratchArrs s
  have hk : ∀ r, r ∉ bfsScratchRegs → s₁.regs r = s.regs r := fun r h => by simp only [hr₁ r, h, ↓reduceIte]
  have hka : ∀ a, a ∉ bfsScratchArrs → s₁.arrs a = s.arrs a := fun a h => by simp only [ha₁ a, h, ↓reduceIte]
  have hu₁ : s₁.regs rWU = u.1 := by rw [hk _ (by decide)]; exact hin.ru
  have hv₁ : s₁.regs rWV = v.1 := by rw [hk _ (by decide)]; exact hin.rv
  have h40₁ : s₁.regs 40 = N := by rw [hk _ (by decide)]; exact hin.n
  have hadj₁ : IsAdjList G 40 41 42 lists s₁ :=
    hin.adj.of_arrs_eq (hka _ (by decide)) (hka _ (by decide)) (hka _ (by decide))
  have hlab₁ : s₁.arrs aLab = List.ofFn (bfsLabel allowed u v) := by
    rw [hka _ (by decide)]; exact hin.lab
  have hcl : (3 * (bfsScratchRegs.length + bfsScratchArrs.length) + 1) = 58 := by decide
  have hcond : (Expr.op .eq (.reg rWU) (.reg rWV)).eval w s₁ = some (if u.1 = v.1 then 1 else 0) :=
    eq_eval (reg_eval hu₁ (by have := u.2; omega)) (reg_eval hv₁ (by have := v.2; omega)) hw1
  have hM := totalAdjEntries_le hin.adj.2
  by_cases huv : u = v
  · -- the trivial walk
    subst huv
    simp only [↓reduceIte] at hcond
    set s₂ := s₁.setReg rWFound 1
    refine ⟨s₂.setArr aWalk (List.replicate 0 0), _, .seq hex₁ (.ite_true hcond one_ne_zero
      (.seq (.assign (const_eval' hw1)) (.alloc (const_eval' (by omega))))), ?_, ?_, ?_, ?_⟩
    · simp only [Expr.cost]; omega
    · intro r hr
      have : r ≠ rWFound := fun h => hr (by simp [h, bfsScratchRegs])
      simp [s₂, this, hk r hr]
    · intro a ha _
      have : a ≠ aWalk := fun h => ha (by simp [h, bfsScratchArrs])
      simp [s₂, this, hka a ha]
    · exact Or.inl ⟨rfl, by simp [s₂], by simp⟩
  · have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    simp only [hne, ↓reduceIte] at hcond
    -- the source `u`
    set s₂ := (s₁.setArr aSrc (List.replicate 1 0)).writeArr aSrc 0 u.1
    have hex₂a : Exec w (.alloc aSrc (.const 1)) s₁ (s₁.setArr aSrc (List.replicate 1 0))
        (1 + 1) := .alloc (const_eval' hw1)
    have hex₂b : Exec w (.write aSrc (.const 0) (.reg rWU)) (s₁.setArr aSrc (List.replicate 1 0))
        s₂ (1 + 1 + 1) :=
      .write (const_eval' (by omega)) (reg_eval (by simp [hu₁]) (by have := u.2; omega))
        (by simp)
    have hsrc₂ : s₂.arrs aSrc = [u.1] := by simp [s₂]
    have hadj₂ : IsAdjList G 40 41 42 lists s₂ :=
      hadj₁.of_arrs_eq (by simp [s₂]) (by simp [s₂]) (by simp [s₂])
    have hent₂ : (s₂.arrs 42).length < 2 ^ w := by
      simp only [s₂, State.writeArr_arrs_ne _ _ _ (show (42 : ℕ) ≠ aSrc by decide),
        State.setArr_arrs_ne _ _ (show (42 : ℕ) ≠ aSrc by decide)]
      rw [hka _ (by decide)]; exact hent
    obtain ⟨s₃, t₃, items, hex₃, ht₃, hS⟩ := searchProg_exec G lists 40 41 42 (by decide)
      (by decide) (by decide) (bfsLabel allowed u v) (bfsLabel_le allowed u v) [u.1]
      (by simp) s₂ hadj₂ hent₂ (by simp [s₂, h40₁]) (by omega) hnw (by rw [List.length_singleton]; exact hw1)
      (by simp [s₂, hlab₁]) hsrc₂
    have h40₃ : s₃.regs 40 = N := by rw [hS.frame.1 40 (Or.inl (by norm_num))]; simp [s₂, h40₁]
    have hfr₃r : ∀ r, r ∉ bfsScratchRegs → s₃.regs r = s.regs r := by
      intro r hr
      have : r < 60 ∨ 71 ≤ r := by
        rcases Nat.lt_or_ge r 60 with h | h
        · exact Or.inl h
        rcases Nat.lt_or_ge r 71 with h' | h'
        · exact absurd (by interval_cases r <;> decide) hr
        · exact Or.inr h'
      rw [hS.frame.1 r this]; simp [s₂, hk r hr]
    have hfr₃a : ∀ a, a ∉ bfsScratchArrs → a ≠ aLab → s₃.arrs a = s.arrs a := by
      intro a ha hl
      have h1 : a ≠ aPar := fun h => ha (by simp [h, bfsScratchArrs])
      have h2 : a ≠ aQue := fun h => ha (by simp [h, bfsScratchArrs])
      have h3 : a ≠ aSrc := fun h => ha (by simp [h, bfsScratchArrs])
      rw [hS.frame.2 a hl h1 h2]; simp [s₂, h3, hka a ha]
    have hreach : ∀ {y : Fin N} (W : G.Walk u y), (∀ z ∈ W.support, bfsLabel allowed u v z = 0) →
        y.1 ∈ items := fun W hW => hS.mem_of_walk (by simp) W hW
    obtain ⟨p, hpar, hp⟩ := hS.par
    have hlt : (Expr.op .lt (.reg rHit) (.reg 40)).eval w s₃ =
        some (if s₃.regs rHit < N then 1 else 0) := by
      have hhit : s₃.regs rHit ≤ N := by
        rcases hS.hit with ⟨h, -⟩ | ⟨v', -, h, -⟩
        · omega
        · have := v'.2; omega
      exact lt_eval (reg_eval rfl (by omega)) (reg_eval h40₃ hnw) hw1
    by_cases hh : s₃.regs rHit < N
    · -- a target was seen: trace the walk
      simp only [hh, ↓reduceIte] at hlt
      obtain ⟨v', x, hv', hx, hlv, hxi, hxv⟩ := hS.hit_of_ne (by omega)
      have hvv : v' = v := bfsLabel_eq_three.mp hlv
      subst hvv
      obtain ⟨s₄, t₄, r, W, hex₄, ht₄, hW, hr, hWi, -, hout, hreg₄, harr₄⟩ :=
        traceProg_exec hp hnw aWalk (by decide) rHitPar (by decide) (by decide) s₃ x hxi hx
          h40₃ hpar
      have hru : r = u := by simpa [Fin.ext_iff] using hr
      subst hru
      refine ⟨s₄.setReg rWFound 1, _, .seq hex₁ (.ite_false hcond (.seq hex₂a (.seq hex₂b
        (.seq hex₃ (.ite_true hlt one_ne_zero (.seq hex₄ (.assign (const_eval' hw1)))))))),
        ?_, ?_, ?_, ?_⟩
      · simp only [Expr.cost, List.length_singleton] at ht₃ ⊢; omega
      · intro r hr
        have h1 : r ≠ rWFound := fun h => hr (by simp [h, bfsScratchRegs])
        have h2 : r ≠ rCur := by rintro rfl; exact hr (by decide)
        have h3 : r ≠ rCnt := by rintro rfl; exact hr (by decide)
        simp [h1, hreg₄ r h2 h3, hfr₃r r hr]
      · intro a ha hl
        have h1 : a ≠ aWalk := fun h => ha (by simp [h, bfsScratchArrs])
        simp [harr₄ a h1, hfr₃a a ha hl]
      · refine Or.inr (Or.inl ⟨huv, by simp, x, W, hxv, hW, fun y hy => hS.free y (hWi y hy),
          by simp [hout]⟩)
    · -- no target was seen
      simp only [hh, ↓reduceIte] at hlt
      have hnoh : s₃.regs rHit = N := by
        rcases hS.hit with ⟨h, -⟩ | ⟨v', -, h, -⟩
        · exact h
        · exact absurd (h ▸ v'.2) hh
      refine ⟨s₃.setReg rWFound 0, _, .seq hex₁ (.ite_false hcond (.seq hex₂a (.seq hex₂b
        (.seq hex₃ (.ite_false hlt (.assign (const_eval' (by omega)))))))), ?_, ?_, ?_, ?_⟩
      · simp only [Expr.cost, List.length_singleton] at ht₃ ⊢; omega
      · intro r hr
        have h1 : r ≠ rWFound := fun h => hr (by simp [h, bfsScratchRegs])
        simp [h1, hfr₃r r hr]
      · intro a ha hl; simp [hfr₃a a ha hl]
      · exact Or.inr (Or.inr ⟨huv, by simp, not_walk_of_noHit huv items hreach
          (fun hy hadj => hS.noHit hnoh hy hadj)⟩)

/-! ### Runs from two states that agree where the program looks -/

/-! ### The model run -/

/-- What a result of `bfsCore` says about the walk read from it: when the flag is `1`, the vertex
list is that of a path from `u` to `v` whose vertices are `u`, `v`, or in `allowed`; when the flag
is `0`, no walk from `u` to `v` has all its inner vertices in `allowed`. -/
theorem BfsResult.vals {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {allowed : List (Fin N)}
    {u v : Fin N} {m : State} (h : BfsResult G allowed u v m) :
    (m.regs rWFound = 1 ∧ ∃ p : G.Walk u v, walkOfVals G u v (m.arrs aWalk ++ [v.1]) = some p ∧
      p.IsPath ∧ ∀ x ∈ p.support, x = u ∨ x = v ∨ x ∈ allowed) ∨
    (m.regs rWFound = 0 ∧ ∀ W : G.Walk u v, ¬ ∀ y ∈ W.support, y ≠ u → y ≠ v → y ∈ allowed) := by
  rcases h with ⟨rfl, hf, hw⟩ | ⟨-, hf, x, W, hxv, hW, hlab, hw⟩ | ⟨-, hf, hno⟩
  · refine Or.inl ⟨hf, Walk.nil, ?_, Walk.IsPath.nil, by simp⟩
    rw [hw, List.nil_append]
    exact walkOfVals_support G (Walk.nil : G.Walk u u)
  · refine Or.inl ⟨hf, W.concat hxv, ?_, hW.concat (fun hv => ?_) hxv, fun y hy => ?_⟩
    · rw [hw, ← walkOfVals_support G (W.concat hxv), Walk.support_concat,
        List.map_append, List.map_singleton]
    · have := hlab v hv
      rw [show bfsLabel allowed u v v = 3 from bfsLabel_eq_three.mpr rfl] at this
      exact absurd this (by norm_num)
    · rw [Walk.support_concat, List.mem_append,
        List.mem_singleton] at hy
      rcases hy with hy | rfl
      · rcases (bfsLabel_eq_zero (hlab y hy)).2 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl rfl)
  · exact Or.inr ⟨hf, hno⟩

/-! ### The three properties of the model -/


/-! ### The search as a `WalkSearch` instance

The class `HP25.WalkSearch (Fin N)` asks for one search for every graph on `Fin N`. The walk that
`bfsProg` finds depends on the order of the adjacency lists, so the instance is built from the
lists `lists` of one run. For a graph `G`, it scans the neighbours of `x` in the order of
`lists x`, keeps those that are `G`-neighbours, and then takes the other `G`-neighbours of `x` in
increasing order (`nbrOrder`). When `lists` are the adjacency lists of `G`, this order is
`lists` itself (`nbrOrder_eq`). -/

end

end GraphMinor.Compute.TwoPaths
