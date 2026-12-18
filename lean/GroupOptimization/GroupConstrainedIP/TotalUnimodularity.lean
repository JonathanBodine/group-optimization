import GroupOptimization.GroupConstrainedIP.BoundedDisplacements
import GroupOptimization.GroupConstrainedIP.SignedDecomposition

/-!
# Theorem 1.1. TU optimization with a label constraint

Corollary 2.4 reduces the problem to a centered instance. After Theorem 5.1
constructs the tree, each round computes the tables whose children are ready.
We follow the choices from Claim 5.B as soon as a row is computed, so reading
the target row at the root recovers the optimizer directly. Claim 5.A ensures
that the trace bounds retain an optimum. Corollary 2.4 then lifts the answer.
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP Certificates

open GroupSFM.Machine Polyhedra IP Assembly Ports ResiduePatterns Certificates
open scoped Classical

local notation "Scale" => TableProgram.Scale
local notation "Bound" => TableProgram.Bound
local notation "Prog" => TableProgram.Prog

/-- The flag records whether a node has a completed table. Each completed row
stores an attaining vector on the original columns, padded by zero outside its branch. -/
private structure tuOptimization_aux_Cell (I : Center.Data) where
  ready : Bool
  tab : Table I.L.G
  pt : Fin tab.size → Vec ℤ I.n

local notation "Cell" => tuOptimization_aux_Cell

private def tuOptimization_aux_blank (I : Center.Data) : Cell I :=
  ⟨false,⟨1,fun _ ↦ ⟨0,0,0⟩,by decide,fun _ ↦ by simp [W],
    fun _ _ _ ↦ Subsingleton.elim ..⟩,fun _ ↦ 0⟩

private def tuOptimization_aux_keys {I : Center.Data} (T : Table I.L.G) :=
  Value.vec T.size fun i ↦ .pair (.integerVector (T.row i).q) (.groupIndex I.L.e (T.row i).h)

private def tuOptimization_aux_cell {I : Center.Data} (D : Cell I) :=
  Value.pair (.bit D.ready) (.pair (tuOptimization_aux_keys (I := I) D.tab)
    (.vec D.tab.size fun i ↦ .integerVector (D.pt i)))

private def tuOptimization_aux_state {I : Center.Data} {b : ℕ} (s : Fin b → Cell I) :=
  Value.vec b fun u ↦ tuOptimization_aux_cell (s u)

local notation "blank" => tuOptimization_aux_blank
local notation "cell" => tuOptimization_aux_cell
local notation "state" => tuOptimization_aux_state

variable {I : Center.Data} {b k : ℕ} {S : SignedTree I.n b k} {u : Fin b}

private def tuOptimization_aux_Good (S : SignedTree I.n b k) (u : Fin b) (D : Cell I) :=
  SubtreeTable I S u D.tab ∧ ∀ i, ∃ x,
    SubtreeEntry I S u (D.tab.row i).q (D.tab.row i).h (D.tab.row i).c x ∧
    x ∘ Sum.inl = D.pt i

local notation "Good" => tuOptimization_aux_Good

private def tuOptimization_aux_Healthy (S : SignedTree I.n b k) (t : ℕ) (s : Fin b → Cell I) :=
  ∀ u, ((s u).ready = true ∧ Good S u (s u) ∨ s u = blank I) ∧
    ((branchAt S u).card ≤ t → (s u).ready = true)

private def tuOptimization_aux_Ready (S : SignedTree I.n b k) (s : Fin b → Cell I) (u : Fin b) :=
  ∀ j, S.tree.parent j = u → (s (S.tree.child j)).ready = true

local notation "Healthy" => tuOptimization_aux_Healthy
local notation "Ready" => tuOptimization_aux_Ready

private theorem tuOptimization_aux_read {t : ℕ} {s : Fin b → Cell I}
    (h : Healthy S t s) (r : (s u).ready = true) : Good S u (s u) := by
  rcases (h u).1 with ⟨_,g⟩ | e
  · exact g
  rw [e] at r
  contradiction

private theorem tuOptimization_aux_ready {t : ℕ} {s : Fin b → Cell I}
    (h : Healthy S t s) (le : (branchAt S u).card ≤ t+1) : Ready S s u := by
  rintro j rfl
  exact (h _).2 (Nat.le_of_succ_le_succ ((S.tree.smaller j).trans_le le))

/-- A selected row can use a different minimizing witness from the one in the
parent's existence certificate. Replace all the child witnesses at once.
Their changes have zero label and cost, and vanish on the cut traces. -/
private theorem tuOptimization_aux_substitute (V : S.Valid)
    {q : Triple} {h : I.L.G} {c : ℚ} {x : Coordinates I.n k → ℤ}
    (hx : SubtreeEntry I S u q h c x) (z : Fin k → Coordinates I.n k → ℤ)
    (hz : ∀ j, S.tree.parent j = u → ∃ q' h' c',
      SubtreeEntry I S (S.tree.child j) q' h' c' (childRestriction S j x) ∧
      SubtreeEntry I S (S.tree.child j) q' h' c' (z j)) :
    ∃ w, SubtreeEntry I S u q h c w ∧
      (∀ a, (S.pos u a).isSome → w (.inl a) = x (.inl a)) ∧
      ∀ j, S.tree.parent j = u → ∀ v ∈ S.tree.branch j, ∀ a ∈ scope S {v}, w a = z j a := by
  let d := fun j ↦ if S.tree.parent j = u then z j - childRestriction S j x else 0
  let w := x + ∑ j, d j
  have outside (j) (a) (ha : a ∉ scope S (branchAt S (S.tree.child j))) : d j a = 0 := by
    unfold d
    split
    next e =>
      obtain ⟨_,_,_,_,r⟩ := hz j e
      simp only [Pi.sub_apply,r.1.2.1 a ha,childRestriction,ite_eq_right ha,sub_zero]
    rfl
  have away (j) (v) (hv : v ∉ S.tree.branch j) (a) (ha : a ∈ scope S {v}) :
      d j a = 0 := by
    by_cases hb : a ∈ scope S (branchAt S (S.tree.child j))
    · obtain ⟨i,rfl⟩ := branchCoordinate V hv ha hb
      unfold d
      split
      next e =>
        obtain ⟨_,_,_,r,t⟩ := hz j e
        exact sub_eq_zero.mpr ((t.2.1.2 j rfl i).symm.trans (r.2.1.2 j rfl i))
      rfl
    exact outside j a hb
  have home (a) (ha : a ∈ scope S {u}) : w a = x a := by
    rw [show w a = x a + ∑ j, d j a by simp [w,Finset.sum_apply]]
    rw [Finset.sum_eq_zero,add_zero]
    intro j _
    by_cases he : S.tree.parent j = u
    · exact away j u (he ▸ S.tree.outside j) a ha
    simp [d,he]
  have below (j) (p : S.tree.parent j = u) (v) (hv : v ∈ S.tree.branch j)
      (a) (ha : a ∈ scope S {v}) : w a = z j a := by
    have hb : a ∈ scope S (branchAt S (S.tree.child j)) :=
      Traces.belongs ha (by
        change v ∈ S.tree.down _
        rwa [S.tree.child_down])
    rw [show w a = x a + ∑ j, d j a by simp [w,Finset.sum_apply],
      Finset.sum_eq_single j]
    · simp [d,p,childRestriction,hb]
    · intro i _ ne
      by_cases e : S.tree.parent i = u
      · exact away i v (fun hi ↦ Finset.disjoint_left.mp
          (S.tree.siblings (e.trans p.symm) ne) hi hv) a ha
      simp [d,e]
    simp
  have off (a) (ha : a ∉ scope S (branchAt S u)) : w a = 0 := by
    simp only [w,Pi.add_apply,Finset.sum_apply,hx.1.2.1 a ha,zero_add]
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : S.tree.parent j = u
    · apply outside
      rintro ⟨v,hv,h⟩
      change v ∈ S.tree.down _ at hv
      rw [S.tree.child_down] at hv
      exact ha ⟨v,e ▸ S.tree.subtree j hv,h⟩
    simp [d,e]
  have same {A : Type} [AddCommGroup A] (a : Vec A I.n)
      (he : ∀ j, S.tree.parent j = u →
        evaluate a (z j ∘ Sum.inl) = evaluate a (childRestriction S j x ∘ Sum.inl)) :
      evaluate a (w ∘ Sum.inl) = evaluate a (x ∘ Sum.inl) := by
    let f := Traces.takeValue (k := k) a
    change f (x + ∑ j, d j) = f x
    rw [map_add,map_sum,Finset.sum_eq_zero,add_zero]
    intro j _
    unfold d
    split
    · next e => rw [map_sub,sub_eq_zero]; exact he j e
    exact map_zero _
  refine ⟨w,⟨⟨?_,off,?_,?_⟩,⟨hx.2.1.1,?_⟩,?_,?_⟩,
    fun a ha ↦ home _ ((Traces.loc _ _).mpr ha),below⟩
  · intro v hv
    by_cases eq : v = u
    · subst v
      exact Traces.congrLocal V (Traces.single hx.1.1 hv) home u (by simp)
    obtain ⟨j,p,hv'⟩ := S.tree.split hv eq
    obtain ⟨_,_,_,_,r⟩ := hz j p
    have h' : v ∈ branchAt S (S.tree.child j) := by
      change v ∈ S.tree.down _
      rwa [S.tree.child_down]
    exact Traces.congrLocal V (Traces.single r.1.1 h') (below j p v hv') v (by simp)
  · have point (a : Fin I.n) :
        ∃ y : Vec ℤ I.n, Within I.sys.lower I.sys.upper y ∧ w (.inl a) = y a := by
      by_cases ha : Sum.inl a ∈ scope S (branchAt S u)
      · obtain ⟨v,hv,ha⟩ := ha
        by_cases eq : v = u
        · subst v
          exact ⟨_,hx.1.2.2.1,home _ ((Traces.loc _ _).mpr ha)⟩
        obtain ⟨j,p,hv'⟩ := S.tree.split hv eq
        obtain ⟨_,_,_,_,r⟩ := hz j p
        exact ⟨_,r.1.2.2.1,below j p v hv' _ ((Traces.loc _ _).mpr ha)⟩
      exact ⟨_,hx.1.2.2.1,(off _ ha).trans (hx.1.2.1 _ ha).symm⟩
    constructor <;> intro a l hl <;> obtain ⟨y,hy,e⟩ := point a <;>
      simp only [Function.comp_apply,e]
    · exact hy.1 _ _ hl
    exact hy.2 _ _ hl
  · intro g i
    by_cases ha : Sum.inr (g,i) ∈ scope S (branchAt S u)
    · obtain ⟨v,hv,ha⟩ := ha
      by_cases eq : v = u
      · subst v
        rw [home _ ((Traces.loc _ _).mpr ha)]
        exact hx.1.2.2.2 _ _
      obtain ⟨j,p,hv'⟩ := S.tree.split hv eq
      obtain ⟨_,_,_,_,r⟩ := hz j p
      rw [below j p v hv' _ ((Traces.loc _ _).mpr ha)]
      exact r.1.2.2.2 _ _
    simp [off _ ha]
  · intro j hj i
    exact (hx.2.1.2 j hj i).trans (home (.inr (j,i)) ((Traces.loc _ _).mpr (Or.inr hj))).symm
  · refine (same I.L.γ ?_).trans hx.2.2.1
    intro j p
    obtain ⟨_,_,_,r,t⟩ := hz j p
    exact t.2.2.1.trans r.2.2.1.symm
  · refine (same I.c.val ?_).trans hx.2.2.2
    intro j p
    obtain ⟨_,_,_,r,t⟩ := hz j p
    exact t.2.2.2.trans r.2.2.2.symm

private def tuOptimization_aux_tables (S : SignedTree I.n b k) (s : Fin b → Cell I) :=
  fun j ↦ (s (S.tree.child j)).tab

local notation "tabs" => tuOptimization_aux_tables

private def tuOptimization_aux_index {G : Type} (T : Table G) (r : Option (Fin T.size)) :=
  r.getD ⟨0,T.nonempty⟩

private def tuOptimization_aux_piece (S : SignedTree I.n b k) (s : Fin b → Cell I)
    (u : Fin b) (idx : ∀ j, Option (Fin (tabs S s j).size)) (a : Fin I.n) (j : Fin k) :=
  if S.tree.parent j = u then
    (s (S.tree.child j)).pt (tuOptimization_aux_index (tabs S s j) (idx j)) a else 0

private def tuOptimization_aux_paste (S : SignedTree I.n b k) (s : Fin b → Cell I)
    (u : Fin b) (y : Vec ℤ (S.cols u)) (idx : ∀ j, Option (Fin (tabs S s j).size)) :=
  fun a ↦ ((S.pos u a).map y).getD 0 + ∑ j, tuOptimization_aux_piece S s u idx a j

/-- Read the local coordinates and sum the child vectors selected by the stored
indices. Unique ownership makes at most one summand relevant at each column. -/
private theorem tuOptimization_aux_pasted {s : Fin b → Cell I}
    (V : S.Valid) (g : ∀ j, S.tree.parent j = u → Good S (S.tree.child j) (s (S.tree.child j)))
    {row : Entry I.L.G} {y : Vec ℤ (S.cols u)} {idx : ∀ j, Option (Fin (tabs S s j).size)}
    (r : AttainsRow I S u (tabs S s) row y idx) :
    ∃ w, SubtreeEntry I S u row.q row.h row.c w ∧
      w ∘ Sum.inl = tuOptimization_aux_paste S s u y idx := by
  obtain ⟨x,hx,_,here,_,child⟩ := r
  let l := fun j ↦ tuOptimization_aux_index (tabs S s j) (idx j)
  have ex (j : Fin k) : ∃ z, S.tree.parent j = u →
      let t := (tabs S s j).row (l j)
      AttainsChildEntry I S j x t ∧ SubtreeEntry I S (S.tree.child j) t.q t.h t.c z ∧
      z ∘ Sum.inl = (s (S.tree.child j)).pt (l j) := by
    by_cases p : S.tree.parent j = u
    · obtain ⟨i,hi,e⟩ := child j p
      obtain ⟨z,hz⟩ := (g j p).2 (l j)
      exact ⟨z,fun _ ↦ ⟨by simpa [l,tuOptimization_aux_index,hi] using e,hz⟩⟩
    exact ⟨0,fun h ↦ (p h).elim⟩
  choose z hz using ex
  obtain ⟨w,hw,home,below⟩ := tuOptimization_aux_substitute V hx z
    (fun j p ↦ ⟨_,_,_,(hz j p).1,(hz j p).2.1⟩)
  refine ⟨w,hw,funext fun a ↦ ?_⟩
  obtain ⟨v,hv,unique⟩ := V.owns a
  have zero (j) (hn : v ∉ S.tree.branch j) : tuOptimization_aux_piece S s u idx a j = 0 := by
    unfold tuOptimization_aux_piece
    split
    next p =>
      change (s (S.tree.child j)).pt (l j) a = _
      rw [← (hz j p).2.2,Function.comp_apply]
      apply (hz j p).2.1.1.2.1
      rintro ⟨v',h',hv'⟩
      change v' ∈ S.tree.down _ at h'
      rw [S.tree.child_down,unique v' hv'] at h'
      contradiction
    rfl
  simp only [Function.comp_apply,tuOptimization_aux_paste]
  by_cases eq : v = u
  · subst v
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp hv
    rw [home a hv,← here a i hi,hi,Finset.sum_eq_zero]
    · simp
    intro j _
    by_cases p : S.tree.parent j = u
    · exact zero j (p ▸ S.tree.outside j)
    simp [tuOptimization_aux_piece,p]
  have no : S.pos u a = none := Option.not_isSome_iff_eq_none.mp fun h ↦ eq (unique _ h).symm
  simp only [no,Option.map_none,Option.getD_none,zero_add]
  by_cases mem : v ∈ branchAt S u
  · obtain ⟨j,p,hj⟩ := S.tree.split mem eq
    rw [Finset.sum_eq_single j]
    · rw [below j p v hj (.inl a) ((Traces.loc _ _).mpr hv)]
      exact (congrFun (hz j p).2.2 a).trans (ite_eq_left p).symm
    · intro i _ ne
      by_cases e : S.tree.parent i = u
      · exact zero i fun hi ↦ Finset.disjoint_left.mp
          (S.tree.siblings (e.trans p.symm) ne) hi hj
      simp [tuOptimization_aux_piece,e]
    simp
  rw [Finset.sum_eq_zero]
  · apply hw.1.2.1
    rintro ⟨v',h',hv'⟩
    exact mem ((unique v' hv') ▸ h')
  intro j _
  by_cases p : S.tree.parent j = u
  · exact zero j fun h ↦ mem (p ▸ S.tree.subtree j h)
  simp [tuOptimization_aux_piece,p]

/-- A child price is recomputed from its stored witness, using the same
common denominator at every depth. -/
private def tuOptimization_aux_prices (D : Cell I) : Fractions D.tab.size :=
  ⟨fun i ↦ clearVec I.c ⬝ᵥ D.pt i,fun _ ↦ factor I.c,fun _ ↦ positive I.c⟩

local notation "prices" => tuOptimization_aux_prices

private theorem tuOptimization_aux_price {D : Cell I} (h : Good S u D) (i : Fin D.tab.size) :
    (prices D).val i = (D.tab.row i).c := by
  obtain ⟨x,e,hx⟩ := h.2 i
  change ((clearVec I.c ⬝ᵥ D.pt i : ℤ) : ℚ) / (factor I.c : ℚ) = _
  rw [← e.2.2.2,hx,evaluate_eq_dot,div_eq_iff (posQ I.c).ne',mul_comm _ (factor I.c : ℚ)]
  have f := (Int.castRingHom ℚ).map_dotProduct (clearVec I.c) (D.pt i)
  change ((clearVec I.c ⬝ᵥ D.pt i : ℤ) : ℚ) = intVec ℚ (clearVec I.c) ⬝ᵥ _ at f
  rw [f,cleared,smul_dotProduct,smul_eq_mul]
  rfl

private def tuOptimization_aux_query (S : SignedTree I.n b k) (s : Fin b → Cell I) (u : Fin b) :=
  childTableInput I S u (tabs S s) fun j ↦ prices (s (S.tree.child j))

private def tuOptimization_aux_output (S : SignedTree I.n b k) (s : Fin b → Cell I)
    (u : Fin b) (T : Table I.L.G) (y : Fin T.size → Vec ℤ (S.cols u))
    (idx : Fin T.size → ∀ j, Option (Fin (tabs S s j).size)) : Cell I :=
  ⟨true,T,fun i ↦ tuOptimization_aux_paste S s u (y i) (idx i)⟩

local notation "query" => tuOptimization_aux_query
local notation "resultCell" => tuOptimization_aux_output

/-! ### Programs for a single node -/

section

variable {Ω : Type 1} {E : Env Ω} {A : Ω → Center.Data}
    {b k : Ω → ℕ} {D : ∀ i, SignedTree (A i).n (b i) (k i)}
    {s : ∀ i, Fin (b i) → Cell (A i)} {v : ∀ i, Fin (b i)}

private theorem tuOptimization_aux_emptyCode (a : SP E (fun i ↦ (A i).input)) :
    SP E (fun i ↦ cell (blank (A i))) := by
  have z := (Run.labellingGroup a.fst).fst
  have t := ((Run.const E 3).zeroHeights).both z
  have x := a.snd.snd.snd.snd.snd.fst.len.zeroHeights
  exact (Run.no E).both (((Run.one E).vec fun _ l _ ↦ t.pull l).both
    ((Run.one E).vec fun _ l _ ↦ x.pull l))

private theorem tuOptimization_aux_testCode (d : SP E (fun i ↦ (D i).encode))
    (r : SP E (fun i ↦ state (s i))) (p : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (Ready (D i) (s i) (v i)))) := by
  refine (d.fst.snd.len.all (R := fun i j ↦ (D i).tree.parent j = v i →
    (s i ((D i).tree.child j)).ready = true) ?_).iff fun _ ↦ Iff.rfl
  intro F l hj
  have edge := (d.fst.snd.pull l).get (i := fun i ↦ i.2) hj
  exact (edge.fst.eqFin (i := fun i : Steps k ↦ (D i.1).tree.parent i.2) (j := fun i ↦ v i.1)
    (p.pull l)).imp ((r.pull l).get edge.snd).fst.holds

private theorem tuOptimization_aux_menuCode {c : ∀ i, Cell (A i)}
    (a : SP E (fun i ↦ (A i).input)) (h : SP E (fun i ↦ cell (c i))) :
    SP E (fun i ↦ menu (A i).L.e (c i).tab (prices (c i))) := by
  have cost := a.snd.snd.snd.snd.snd
  have x := h.snd.snd
  refine h.snd.fst.both (Run.both (P := fun _ _ ↦ True) ?_
    (x.len.vector fun _ l _ ↦ (factors cost).pull l))
  refine x.len.vector fun _ l hj ↦ ?_
  exact (((clearProgram cost).pull l).dot ((x.pull l).get (i := fun i ↦ i.2) hj)).congr
    fun i ↦ congrArg Value.rat
      ((Int.castRingHom ℚ).map_dotProduct (clearVec (A i.1).c) ((c i.1).pt i.2)).symm

private theorem tuOptimization_aux_queryCode (a : SP E (fun i ↦ (A i).input))
    (d : SP E (fun i ↦ (D i).encode)) (r : SP E (fun i ↦ state (s i)))
    (p : SP E (fun i ↦ .idx (v i).val)) : SP E (fun i ↦ query (D i) (s i) (v i)) := by
  refine a.both (d.both (p.both (d.fst.snd.len.vec ?_)))
  intro F l hj
  have edge := (d.fst.snd.pull l).get (i := fun i ↦ i.2) hj
  have test := edge.fst.eqFin (i := fun i : Steps k ↦ (D i.1).tree.parent i.2) (j := fun i ↦ v i.1) (p.pull l)
  exact test.ite (tuOptimization_aux_menuCode (a.pull l) ((r.pull l).get edge.snd)) (Run.no F)

private theorem tuOptimization_aux_localCode {n : Ω → ℕ}
    {y : ∀ i, Vec ℤ (n i)} {o : ∀ i, Option (Fin (n i))}
    (hy : SP E (fun i ↦ .integerVector (y i))) (ho : SP E (fun i ↦ .occurrence (o i))) :
    SP E (fun i ↦ .rat ((((o i).map (y i)).getD 0 : ℤ) : ℚ)) := by
  apply ho.fst.holds.branchOn
  · intro F l
    let j := fun i : {i // (o i).isSome = true} ↦ (o i.val).get i.2
    have hj : SP F (fun i ↦ .idx (j i).val) :=
      (ho.snd.pull l).congr fun i ↦ by
        rw [← Option.some_get i.2]
        rfl
    refine ((hy.pull l).entry (j := j) hj).congr fun i ↦ ?_
    rw [← Option.some_get i.2]
    rfl
  intro F l
  exact (Run.zeroQ F).congr fun i ↦ by simp [Option.not_isSome_iff_eq_none.mp i.2]

private theorem tuOptimization_aux_pieceCode
    {idx : ∀ i j, Option (Fin (tabs (D i) (s i) j).size)}
    {a : ∀ i, Fin (A i).n} {j : ∀ i, Fin (k i)}
    (d : SP E (fun i ↦ (D i).encode)) (r : SP E (fun i ↦ state (s i)))
    (p : SP E (fun i ↦ .idx (v i).val)) (ha : SP E (fun i ↦ .idx (a i).val))
    (hj : SP E (fun i ↦ .idx (j i).val))
    (hi : SP E (fun i ↦ .vec (k i) fun g ↦ .occurrence (idx i g))) :
    SP E (fun i ↦ .rat (tuOptimization_aux_piece (D i) (s i) (v i) (idx i) (a i) (j i) : ℚ)) := by
  have e := d.fst.snd.get hj
  have test := e.fst.eqFin (i := fun i ↦ (D i).tree.parent (j i)) p
  let l := fun i ↦ tuOptimization_aux_index (tabs (D i) (s i) (j i)) (idx i (j i))
  have hl : SP E (fun i ↦ .idx (l i).val) := by
    refine (hi.get hj).snd.congr fun i ↦ ?_
    simp only [l,tuOptimization_aux_index]
    cases idx i (j i) <;> rfl
  have x := (((r.get e.snd).snd.snd.get (i := l) hl).entry ha)
  exact (test.iteQ x (Run.zeroQ E)).congr fun i ↦ by
    simp only [tuOptimization_aux_piece,l]
    split <;> simp

private theorem tuOptimization_aux_pasteCode
    {y : ∀ i, Vec ℤ ((D i).cols (v i))}
    {idx : ∀ i j, Option (Fin (tabs (D i) (s i) j).size)}
    (d : SP E (fun i ↦ (D i).encode)) (r : SP E (fun i ↦ state (s i)))
    (p : SP E (fun i ↦ .idx (v i).val))
    (hy : SP E (fun i ↦ .integerVector (y i)))
    (hi : SP E (fun i ↦ .vec (k i) fun j ↦ .occurrence (idx i j))) :
    SP E (fun i ↦ .integerVector (tuOptimization_aux_paste (D i) (s i) (v i) (y i) (idx i))) := by
  have pos := (d.snd.get p).snd.snd.fst
  refine pos.len.vector fun F l ha ↦ ?_
  have here := tuOptimization_aux_localCode (hy.pull l) ((pos.pull l).get (i := fun i ↦ i.2) ha)
  have below := (hi.len.pull l).sumQ
    (x := fun i j ↦ (tuOptimization_aux_piece (D i.1) (s i.1) (v i.1) (idx i.1) i.2 j : ℚ))
    (fun _ t hj ↦ tuOptimization_aux_pieceCode (j := fun i ↦ i.2) (a := fun i ↦ i.1.2)
      (d.pull (t.trans l)) (r.pull (t.trans l)) (p.pull (t.trans l)) (ha.pull t)
      hj (hi.pull (t.trans l)))
  exact (here.addQ below).congr fun i ↦ by simp [tuOptimization_aux_paste]

private theorem tuOptimization_aux_outputCode {T : ∀ i, Table (A i).L.G}
    {c : ∀ i, Fractions (T i).size}
    {y : ∀ i, Fin (T i).size → Vec ℤ ((D i).cols (v i))}
    {idx : ∀ i, Fin (T i).size → ∀ j, Option (Fin (tabs (D i) (s i) j).size)}
    (d : SP E (fun i ↦ (D i).encode)) (r : SP E (fun i ↦ state (s i)))
    (p : SP E (fun i ↦ .idx (v i).val))
    (h : SP E (fun i ↦ tableWithChoices (A i) (D i) (v i) (tabs (D i) (s i))
      (T i) (c i) (y i) (idx i))) :
    SP E (fun i ↦ cell (resultCell (D i) (s i) (v i) (T i) (y i) (idx i))) := by
  refine (Run.yes E).both (h.fst.fst.both (h.snd.len.vec ?_))
  intro F l hj
  have row := (h.snd.pull l).get (i := fun i ↦ i.2) hj
  exact tuOptimization_aux_pasteCode (d.pull l) (r.pull l) (p.pull l) row.fst row.snd

end

/-! ### Storage between rounds -/

private theorem tuOptimization_aux_small {t : ℕ} {s : Fin b → Cell I}
    (H : CenteredTree I S) (h : Healthy S t s) (v : Fin b) (i : Fin (s v).tab.size) :
    (∀ a, ((s v).pt i a).natAbs ≤ I.L.m) ∧ ∀ a, (((s v).tab.row i).q a).natAbs ≤ I.L.m := by
  rcases (h v).1 with ⟨_,g⟩ | e
  · obtain ⟨x,hx,ep⟩ := g.2 i
    constructor
    · intro a
      obtain ⟨l,r,hl,hr,pl,_,_,pr⟩ := H.2.1.2.2 a
      have hl' := hx.1.2.2.1.1 a l hl
      have hr' := hx.1.2.2.1.2 a r hr
      have m : Fintype.card I.L.G = I.L.m :=
        (Fintype.card_congr I.L.e.symm).trans (Fintype.card_fin _)
      change -Instance.radius I.L.G ≤ l at pl
      change r ≤ Instance.radius I.L.G at pr
      rw [Instance.radius,m] at pl pr
      rw [ep] at hl' hr'
      omega
    intro a
    by_cases hv : v = S.tree.root
    · rw [hx.2.1.1 hv]
      simp
    obtain ⟨j,hj⟩ := S.tree.incoming hv
    rw [hx.2.1.2 j hj a]
    exact (hx.1.2.2.2 j a).trans (Nat.sub_le ..)
  revert i
  rw [e]
  intro i
  exact ⟨fun _ ↦ Nat.zero_le _,fun _ ↦ Nat.zero_le _⟩

/-- Bounding all three trace coordinates separately suffices for storage. -/
private theorem tuOptimization_aux_card {G : Type} {m : ℕ} (e : Fin m ≃ G) (T : Table G)
    (h : ∀ i a, ((T.row i).q a).natAbs ≤ m) : T.size ≤ (m+m+1)^3 * m := by
  let f : Fin T.size → (Fin 3 → Fin (m+m+1)) × Fin m := fun i ↦
    ⟨fun a ↦ ⟨((T.row i).q a + ↑m).toNat,by have := h i a; omega⟩,e.symm (T.row i).h⟩
  have inj : Function.Injective f := by
    intro i j hij
    apply T.distinct
    refine Prod.ext (funext fun a ↦ ?_) (e.symm.injective (congrArg Prod.snd hij))
    have he := congrArg (fun r ↦ (r.1 a).val) hij
    dsimp [f] at he ⊢
    have := h i a
    have := h j a
    omega
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

private theorem tuOptimization_aux_vecWords {n d : ℕ} {f : Fin n → Value}
    (h : ∀ i, (f i).words ≤ d) :
    (Value.vec n f).words ≤ n*d+n+1 := by
  rw [Value.words]
  have h' := Finset.sum_le_sum (s := Finset.univ) (f := fun i ↦ (f i).words)
    (g := fun _ ↦ d) fun i _ ↦ h i
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
    Nat.add_le_add_right (Nat.add_le_add_right h' n) 1

private theorem tuOptimization_aux_widthZ (z : ℤ) {m} (h : z.natAbs ≤ m) :
    RationalTape.ratSize (z : ℚ) ≤ m+2 := by
  have hn : z.natAbs.size ≤ m := Nat.size_le.mpr (lt_of_le_of_lt h Nat.lt_two_pow_self)
  simp only [RationalTape.ratSize,Rat.num_intCast,Rat.den_intCast,Nat.size_one]
  omega

private theorem tuOptimization_aux_storage {t : ℕ} {s : Fin b → Cell I}
    (H : CenteredTree I S) (h : Healthy S t s) :
    let m := I.L.m
    let l := (m+m+1)^3*m
    (state s).words ≤ b * (l * (m+8) + l + 1 + (l * (I.n+I.n+1) + l + 1) + 4) + b + 1 ∧
    (state s).width ≤ m+2 := by
  let l := (I.L.m+I.L.m+1)^3*I.L.m
  constructor
  · apply tuOptimization_aux_vecWords
    intro v
    have n : (s v).tab.size ≤ l :=
      tuOptimization_aux_card I.L.e _ fun i ↦ (tuOptimization_aux_small H h v i).2
    have g : (tuOptimization_aux_keys (I := I) (s v).tab).words ≤ l*(I.L.m+8)+l+1 := by
      refine le_trans (tuOptimization_aux_vecWords (d := I.L.m + 8) ?_) ?_
      · intro i
        have := (I.L.e.symm ((s v).tab.row i).h).isLt
        simp only [Value.words,Value.integerVector,Value.rats_words,Value.groupIndex]
        omega
      gcongr
    have r : (Value.vec (s v).tab.size fun i ↦ .integerVector ((s v).pt i)).words ≤
        l*(I.n+I.n+1)+l+1 := by
      refine le_trans (tuOptimization_aux_vecWords (d := I.n + I.n + 1) ?_) ?_
      · intro i
        simp [Value.integerVector]
      gcongr
    simp only [tuOptimization_aux_cell,Value.words] at r ⊢
    dsimp [l] at *
    omega
  change Finset.univ.sup (fun v ↦ (cell (s v)).width) ≤ _
  refine Finset.sup_le fun v _ ↦ max_le (Nat.zero_le _) (max_le ?_ ?_)
  · simp only [tuOptimization_aux_keys,Value.width,Value.groupIndex]
    exact Finset.sup_le fun i _ ↦ max_le (Value.rats_width fun a ↦
      tuOptimization_aux_widthZ _ ((tuOptimization_aux_small H h v i).2 a)) (Nat.zero_le _)
  rw [Value.width]
  exact Finset.sup_le fun i _ ↦ Value.rats_width fun a ↦
    tuOptimization_aux_widthZ _ ((tuOptimization_aux_small H h v i).1 a)

/-! ### Calling the table routine and iterating it -/

private def tuOptimization_aux_Updates {Ω : Type 1} (B : Scale Ω) (A : Ω → Center.Data) :=
  ∃ (q : ICode) (d e : ℕ → ℕ) (C : Ω → ℕ), Computable d ∧ Computable e ∧ Bound B.m B.t C ∧
    ∀ (i : Ω) {b k : ℕ} (D : SignedTree (A i).n b k) (v : Fin b) (s : Fin b → Cell (A i)),
      CenteredTree (A i) D →
      (∀ j, D.tree.parent j = v → Good D (D.tree.child j) (s (D.tree.child j))) →
      Runs q (d (B.m i)) (e (B.m i)) (query D s v).words (query D s v)
        (AttainingTable (A i) D v (tabs D s)) (C i)

local notation "Updates" => tuOptimization_aux_Updates

private theorem tuOptimization_aux_Updates.pull {Ω Δ : Type 1} {B : Scale Ω}
    {A : Ω → Center.Data} (h : Updates B A) (f : Δ → Ω) :
    Updates (B.pull f) (fun i ↦ A (f i)) := by
  obtain ⟨q,d,e,C,hd,he,hc,run⟩ := h
  exact ⟨q,d,e,fun i ↦ C (f i),hd,he,hc.pull f,fun i ↦ run (f i)⟩

section

variable {Ω : Type 1} {B : Scale Ω} {A : Ω → Center.Data} {x : Ω → Value}
    {b k t : Ω → ℕ} {D : ∀ i, SignedTree (A i).n (b i) (k i)}
    {s : ∀ i, Fin (b i) → Cell (A i)} {v : ∀ i, Fin (b i)}

/-- Call Claim 5.B on the actual child tables and retain a witness for every row. -/
private theorem tuOptimization_aux_active (alg : Updates B A)
    (H : ∀ i, CenteredTree (A i) (D i))
    (g : ∀ i j, (D i).tree.parent j = v i →
      Good (D i) ((D i).tree.child j) (s i ((D i).tree.child j)))
    (a : Prog B x (fun i ↦ (A i).input)) (d : Prog B x (fun i ↦ (D i).encode))
    (r : Prog B x (fun i ↦ state (s i))) (p : Prog B x (fun i ↦ .idx (v i).val)) :
    ∃ f : ∀ i, Cell (A i), Prog B x (fun i ↦ cell (f i)) ∧
      ∀ i, (f i).ready = true ∧ Good (D i) (v i) (f i) := by
  have pack := a.pair (d.pair (r.pair p))
  have prep : Prog B x (fun i ↦ query (D i) (s i) (v i)) :=
    pack.process (fun i ↦ (H i).1) fun _ z w ↦
      tuOptimization_aux_queryCode z w.fst w.snd.fst w.snd.snd
  obtain ⟨q,time,bits,C,ht,hw,hc,run⟩ := alg
  obtain ⟨out,ho,vo⟩ := prep.call ht hw hc prep.words
    (fun i ↦ run i (D i) (v i) (s i) (H i) (g i))
  choose T c y idx hT _ eq att using vo
  refine ⟨fun i ↦ resultCell (D i) (s i) (v i) (T i) (y i) (idx i),?_,
    fun i ↦ ⟨rfl,hT i,fun j ↦ tuOptimization_aux_pasted (H i).2.2.2.1 (g i) (att i j).2⟩⟩
  apply (a.pair (d.pair (r.pair (p.pair (ho.congr eq))))).process (fun i ↦ (H i).1)
  intro E _ h
  exact tuOptimization_aux_outputCode h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd

private def tuOptimization_aux_valid {b' k' : ℕ} (D : SignedTree I.n b' k') (v : Fin b')
    (t : ℕ) (c : Cell I) :=
  ((c.ready = true ∧ Good D v c) ∨ c = blank I) ∧
    ((branchAt D v).card ≤ t → c.ready = true)

private theorem tuOptimization_aux_node (alg : Updates B A)
    (H : ∀ i, CenteredTree (A i) (D i)) (h : ∀ i, Healthy (D i) (t i) (s i))
    (a : Prog B x (fun i ↦ (A i).input)) (d : Prog B x (fun i ↦ (D i).encode))
    (r : Prog B x (fun i ↦ state (s i))) (p : Prog B x (fun i ↦ .idx (v i).val)) :
    ∃ f : ∀ i, Cell (A i), Prog B x (fun i ↦ cell (f i)) ∧
      ∀ i, tuOptimization_aux_valid (D i) (v i) (t i+1) (f i) := by
  let P := fun i ↦ Ready (D i) (s i) (v i)
  have test : Prog B x (fun i ↦ .bit (decide (P i))) :=
    (a.pair (d.pair (r.pair p))).process (fun i ↦ (H i).1) fun _ _ w ↦
      tuOptimization_aux_testCode w.fst w.snd.fst w.snd.snd
  apply test.byCases (X := fun i ↦ Cell (A i)) (enc := fun _ ↦ cell)
    (ok := fun i ↦ tuOptimization_aux_valid (D i) (v i) (t i+1))
  · let π := (Subtype.val : Subtype P → Ω)
    obtain ⟨f,hf,vf⟩ := tuOptimization_aux_active (alg.pull π) (D := fun i ↦ D (π i))
      (v := fun i ↦ v (π i)) (s := fun i ↦ s (π i)) (fun i ↦ H (π i))
      (fun i j hj ↦ tuOptimization_aux_read (h (π i)) (i.property j hj))
      (a.pull π) (d.pull π) (r.pull π) (p.pull π)
    exact ⟨f,hf,fun i ↦ ⟨.inl (vf i),fun _ ↦ (vf i).1⟩⟩
  have empty : Prog B x (fun i ↦ cell (blank (A i))) :=
    (a.pair a).process (fun i ↦ (H i).1) fun _ z _ ↦ tuOptimization_aux_emptyCode z
  exact ⟨fun i ↦ blank (A i.val),empty.pull Subtype.val,
    fun i ↦ ⟨.inr rfl,fun le ↦ (i.2 (tuOptimization_aux_ready (h i.val) le)).elim⟩⟩

private theorem tuOptimization_aux_round (alg : Updates B A)
    (H : ∀ i, CenteredTree (A i) (D i)) (h : ∀ i, Healthy (D i) (t i) (s i))
    (a : Prog B x (fun i ↦ (A i).input)) (d : Prog B x (fun i ↦ (D i).encode))
    (r : Prog B x (fun i ↦ state (s i))) (count : Prog B x (fun i ↦ .idx (b i)))
    (same : Prog B x x) :
    ∃ f : ∀ i, Fin (b i) → Cell (A i), Prog B x (fun i ↦ state (f i)) ∧
      ∀ i, Healthy (D i) (t i+1) (f i) := by
  let π := (Sigma.fst : Steps b → Ω)
  let z := fun i : Steps b ↦ Value.pair (x i.1) (.idx i.2.val)
  have sw : Bound (B.pull π).m (B.pull π).t fun i ↦ (z i).words :=
    ((same.words.pull π).add ((count.idx.pull π).mono
      (x := fun i : Steps b ↦ (Value.idx i.2.val).words) fun i ↦ i.2.isLt)).add (.const 1)
  have sb : Bound (B.pull π).m (B.pull π).w fun i ↦ (z i).width :=
    (same.width.pull π).max (.const 0)
  have arg : Prog (B.pull π) z z := TableProgram.Prog.act sw sb (Act.arg _ rfl)
  obtain ⟨f,hf,vf⟩ := tuOptimization_aux_node (alg.pull π) (D := fun i ↦ D i.1)
    (v := fun i ↦ i.2) (s := fun i ↦ s i.1) (fun i ↦ H i.1) (fun i ↦ h i.1)
    (arg.fst.comp (a.pull π)) (arg.fst.comp (d.pull π)) (arg.fst.comp (r.pull π)) arg.snd
  exact ⟨fun i v ↦ f ⟨i,v⟩,count.tab (f := fun i v ↦ cell (f ⟨i,v⟩)) hf,
    fun i v ↦ vf ⟨i,v⟩⟩

private abbrev tuOptimization_aux_Stage (A : Ω → Center.Data)
    (D : ∀ i, SignedTree (A i).n (b i) (k i)) :=
  (i : Ω) × (j : Fin (b i)) × {s : Fin (b i) → Cell (A i) // Healthy (D i) j.val s}

local notation "Stage" => tuOptimization_aux_Stage

private def tuOptimization_aux_frame (A : Ω → Center.Data)
    (D : ∀ i, SignedTree (A i).n (b i) (k i)) (x : Ω → Value) (j : Stage A D) :=
  Value.pair (x j.1) (.pair (.idx j.2.1.val) (state j.2.2.1))

private theorem tuOptimization_aux_countBound
    {m n : Ω → ℕ} (hm : Bound B.m B.t m) (hn : Bound B.m B.t n) (hb : Bound B.m B.t b) :
    Bound B.m B.t fun i ↦
      let l := (m i + m i + 1)^3 * m i
      b i * (l * (m i+8) + l + 1 + (l * (n i+n i+1) + l + 1) + 4) + b i + 1 := by
  have l := (((hm.add hm).add (.const 1)).pow (.const 3)).mul hm
  have keys := ((l.mul (hm.add (.const 8))).add l).add (.const 1)
  have pts := ((l.mul ((hn.add hn).add (.const 1))).add l).add (.const 1)
  exact ((hb.mul ((keys.add pts).add (.const 4))).add hb).add (.const 1)

private theorem tuOptimization_aux_loopArg {z : Ω → Value}
    (same : Prog B x x) (ht : Bound B.m B.t (fun i ↦ (z i).words))
    (hw : Bound B.m B.w (fun i ↦ (z i).width)) (hj : Bound B.m B.t t) :
    let src := fun i ↦ Value.pair (x i) (.pair (.idx (t i)) (z i))
    Prog B src src := by
  apply TableProgram.Prog.act
  · simp only [Value.words]
    exact (same.words.add (((hj.add (.const 1)).add ht).add (.const 1))).add (.const 1)
  · simp only [Value.width]
    exact same.width.max ((TableProgram.Bound.const 0).max hw)
  exact Act.arg _ rfl

private theorem tuOptimization_aux_storedBounds (H : ∀ i, CenteredTree (A i) (D i))
    (size : Bound B.m B.t (fun i ↦ (A i).size)) (hn : Bound B.m B.t b)
    (h : ∀ i, Healthy (D i) (t i) (s i)) :
    Bound B.m B.t (fun i ↦ (state (s i)).words) ∧
    Bound B.m B.w (fun i ↦ (state (s i)).width) := by
  have m : Bound B.m B.t (fun i ↦ (A i).L.m) := size.mono fun i ↦ Nat.le_add_left ..
  have n : Bound B.m B.t (fun i ↦ (A i).n) :=
    size.mono fun i ↦ by unfold Center.Data.size; omega
  exact ⟨(tuOptimization_aux_countBound (B := B) m n hn).mono
    fun i ↦ (tuOptimization_aux_storage (H i) (h i)).1, ((m.bits (B := B)).add (.const 2)).mono
    fun i ↦ (tuOptimization_aux_storage (H i) (h i)).2⟩

private theorem tuOptimization_aux_frameCode (H : ∀ i, CenteredTree (A i) (D i))
    (size : Bound B.m B.t (fun i ↦ (A i).size)) (hn : Bound B.m B.t b)
    (same : Prog B x x) :
    Prog (B.pull Sigma.fst) (tuOptimization_aux_frame A D x) (tuOptimization_aux_frame A D x) := by
  let π := (Sigma.fst : Stage A D → Ω)
  have store := tuOptimization_aux_storedBounds (B := B.pull π)
    (A := fun j ↦ A j.1) (D := fun j ↦ D j.1) (s := fun j ↦ j.2.2.1)
    (t := fun j ↦ j.2.1.val) (fun j ↦ H j.1) (size.pull π) (hn.pull π) (fun j ↦ j.2.2.2)
  exact tuOptimization_aux_loopArg (z := fun j : Stage A D ↦ state j.2.2.1)
    (t := fun j : Stage A D ↦ j.2.1.val) (same.pull π) store.1 store.2
    ((hn.pull π).mono fun j ↦ j.2.1.isLt.le)

private theorem tuOptimization_aux_init (H : ∀ i, CenteredTree (A i) (D i))
    (a : Prog B x (fun i ↦ (A i).input)) (d : Prog B x (fun i ↦ (D i).encode)) :
    Prog B x (fun i ↦ state (fun _ : Fin (b i) ↦ blank (A i))) :=
  (a.pair d).process (fun i ↦ (H i).1) fun _ z w ↦
    w.snd.len.vec fun _ l _ ↦ (tuOptimization_aux_emptyCode z).pull l

private theorem tuOptimization_aux_start {b' k' : ℕ} (D : SignedTree I.n b' k') :
    Healthy D 0 (fun _ ↦ blank I) := by
  intro v
  have h : 0 < (branchAt D v).card := Finset.card_pos.mpr ⟨v,D.tree.self_down v⟩
  exact ⟨.inr rfl,fun e ↦ (not_le.mpr h e).elim⟩

private def tuOptimization_aux_path (A : Ω → Center.Data)
    (D : ∀ i, SignedTree (A i).n (b i) (k i))
    (f : ∀ j : Stage A D, Fin (b j.1) → Cell (A j.1))
    (h : ∀ j, Healthy (D j.1) (j.2.1.val+1) (f j)) (i : Ω) :
    (t : ℕ) → t ≤ b i → {s : Fin (b i) → Cell (A i) // Healthy (D i) t s}
  | 0, _ => ⟨fun _ ↦ blank _,tuOptimization_aux_start _⟩
  | t+1, ht =>
    let j : Stage A D := ⟨i,⟨t,ht⟩,tuOptimization_aux_path A D f h i t (Nat.le_of_succ_le ht)⟩
    ⟨f j,h j⟩

/-- Each round fills every node whose children are available. Subtree size
is a strict descent along each edge, so b rounds suffice. -/
private theorem tuOptimization_aux_iterate (alg : Updates B A)
    (H : ∀ i, CenteredTree (A i) (D i)) (size : Bound B.m B.t (fun i ↦ (A i).size))
    (a : Prog B x (fun i ↦ (A i).input)) (d : Prog B x (fun i ↦ (D i).encode))
    (same : Prog B x x) :
    ∃ f : ∀ i, Fin (b i) → Cell (A i), Prog B x (fun i ↦ state (f i)) ∧
      ∀ i, Healthy (D i) (b i) (f i) := by
  have count : Prog B x (fun i ↦ .idx (b i)) :=
    (a.pair d).process (fun i ↦ (H i).1) fun _ _ w ↦ w.snd.len
  let π := (Sigma.fst : Stage A D → Ω)
  have arg := tuOptimization_aux_frameCode H size count.idx same
  obtain ⟨f,hf,vf⟩ := tuOptimization_aux_round (alg.pull π)
    (D := fun j ↦ D j.1) (t := fun j ↦ j.2.1.val) (s := fun j ↦ j.2.2.1)
    (fun j ↦ H j.1) (fun j ↦ j.2.2.2)
    (arg.fst.comp (a.pull π)) (arg.fst.comp (d.pull π)) arg.snd.snd
    (arg.fst.comp (count.pull π)) arg
  let path := tuOptimization_aux_path A D f vf
  let val := fun i t ↦ if ht : t ≤ b i then state (path i t ht).val else Value.bit false
  have init : Prog B x (fun i ↦ val i 0) :=
    (tuOptimization_aux_init H a d).congr fun i ↦ by simp [val,path,tuOptimization_aux_path]
  let atStep := fun j : Steps b ↦ (⟨j.1,j.2,path j.1 j.2.val j.2.isLt.le⟩ : Stage A D)
  have body : Prog (B.pull Sigma.fst)
      (fun j : Steps b ↦ .pair (x j.1) (.pair (.idx j.2.val) (val j.1 j.2.val)))
      (fun j ↦ val j.1 (j.2.val+1)) := by
    have h := hf.pull atStep
    have src (j : Steps b) : val j.1 j.2.val = state (atStep j).2.2.1 := dite_eq_left j.2.isLt.le
    simp only [src]
    refine h.congr fun j ↦ ?_
    dsimp only [val]
    rw [dite_eq_left (show j.2.val + 1 ≤ b j.1 from j.2.isLt)]
    rfl
  exact ⟨fun i ↦ (path i _ le_rfl).val,
    (count.loop (f := val) init body).congr fun i ↦ dite_eq_left le_rfl,
    fun i ↦ (path i _ le_rfl).property⟩

end

/-! ### Reading the root -/

private def tuOptimization_aux_answer (c : Cell I) : Answer I.n :=
  if h : ∃ i, (c.tab.row i).h = I.L.r then .optimal (c.pt (pick h)) else .infeasible

private theorem tuOptimization_aux_feasible (H : CenteredTree I S)
    {q : Triple} {a : ℚ} {x : Coordinates I.n k → ℤ}
    (h : SubtreeEntry I S S.tree.root q I.L.r a x) : I.problem.Feasible (x ∘ Sum.inl) := by
  have eq : branchAt S S.tree.root = Finset.univ := S.tree.root_down
  have f := h.1.1
  rw [eq] at f
  exact ⟨⟨((H.2.2.2.2.1 _).mpr (Traces.original f)).trans H.2.1.1.symm,h.1.2.2.1⟩,h.2.2.1⟩

/-- Claim 5.A supplies a restricted optimum whenever the target is attainable.
Thus a missing target row at the root certifies infeasibility. -/
private theorem tuOptimization_aux_root (H : CenteredTree I S) {c : Cell I}
    (hc : Good S S.tree.root c) : I.problem.Correct (tuOptimization_aux_answer c) := by
  have best (v) (hv : I.problem.Feasible v) : ∃ a, c.tab.offers 0 I.L.r a ∧
      a ≤ evaluate I.c.val v := by
    obtain ⟨y,hy,hz,ht⟩ := simultaneousProximity I S H ⟨v,hv⟩
    let a := evaluate I.c.val (y ∘ Sum.inl)
    refine ⟨a,(hc.1 _ _ _).mpr ⟨⟨y,?_,⟨fun _ ↦ rfl,?_⟩,hz.1.2,rfl⟩,?_⟩,hz.2 v hv⟩
    · have eq : branchAt S S.tree.root = Finset.univ := S.tree.root_down
      unfold SubtreeSolution
      rw [eq]
      exact ⟨hy,fun i hi ↦ (hi (Traces.whole H.2.2.2.1 i)).elim,hz.1.1.2,ht⟩
    · exact fun j e ↦ (S.tree.not_root j e).elim
    intro b x hx
    exact (hz.2 _ (tuOptimization_aux_feasible H hx)).trans hx.2.2.2.le
  unfold tuOptimization_aux_answer
  split
  next h =>
    let i := pick h
    obtain ⟨x,hx,e⟩ := hc.2 i
    have hi : (c.tab.row i).h = I.L.r := pick_spec h
    have hq := hx.2.1.1 rfl
    rw [hi] at hx
    refine ⟨e ▸ tuOptimization_aux_feasible H hx,?_⟩
    intro v hv
    obtain ⟨a,⟨j,hj⟩,le⟩ := best v hv
    have same : i = j := c.tab.distinct (by simp only [hj,hi,hq])
    have cost := hx.2.2.2
    rw [e,same,hj] at cost
    rw [← same] at cost
    exact cost.le.trans le
  next h =>
    intro v hv
    obtain ⟨a,⟨i,hi⟩,_⟩ := best v hv
    exact h ⟨i,by rw [hi]⟩

private theorem tuOptimization_aux_answerCode {Ω : Type 1} {E : Env Ω} {A : Ω → Center.Data}
    {c : ∀ i, Cell (A i)} (a : SP E (fun i ↦ (A i).input)) (r : SP E (fun i ↦ cell (c i))) :
    SP E (fun i ↦ .ipAnswer (tuOptimization_aux_answer (c i))) := by
  let R := fun i j ↦ ((c i).tab.row j).h = (A i).L.r
  have rows := r.snd.fst
  have tests : SP E (fun i ↦ .vec (c i).tab.size fun j ↦ .bit (decide (R i j))) := by
    refine rows.len.vec fun _ l hj ↦ ?_
    exact (((rows.pull l).get (i := fun i ↦ i.2) hj).snd.eq
      (a.fst.snd.snd.pull l)).iff fun i ↦ by simp [R,← Fin.ext_iff]
  have existsRow := rows.len.any (R := R) fun _ l hj ↦ (tests.pull l).get (i := fun i ↦ i.2) hj
  apply existsRow.branchOn
  · intro F l
    have j := (rows.len.pull l).selectIndex (R := fun i ↦ R i.val) (fun i ↦ i.2)
      fun _ f hj ↦ (tests.pull (f.trans l)).get (i := fun i ↦ i.2) hj
    have v := (r.snd.snd.pull l).get (i := fun i ↦ pick i.2) j
    exact ((Run.yes F).both ((Run.no F).both v)).congr fun i ↦ by
      rw [tuOptimization_aux_answer,dite_eq_left i.2]; rfl
  intro F _
  exact ((Run.no F).both (Run.no F)).congr fun i ↦ by
    rw [tuOptimization_aux_answer,dite_eq_right i.2]; rfl

section
variable {Ω : Type 1} {B : Scale Ω} {A : Ω → Center.Data}

private theorem tuOptimization_aux_positive (alg : Updates B A)
    (hc : ∀ i, (A i).problem.Centered) (hu : ∀ i, TotallyUnimodular (A i).sys.T)
    (hn : ∀ i, 0 < (A i).n)
    (size : Bound B.m B.t (fun i ↦ (A i).size))
    (a : Prog B (fun i ↦ (A i).input) (fun i ↦ (A i).input)) :
    ∃ y : ∀ i, Answer (A i).n, Prog B (fun i ↦ (A i).input) (fun i ↦ .ipAnswer (y i)) ∧
      ∀ i, (A i).problem.Correct (y i) := by
  obtain ⟨code,d,e,_,run⟩ := signedDecomposition
  choose b k D t exec _ time bits _ _ good ker real using
    fun i ↦ run _ _ (A i).sys.T (hn i) (hu i)
  have H (i) : CenteredTree (A i) (D i) := ⟨hn i,hc i,hu i,good i,ker i,real i⟩
  have arg : Prog B (fun i ↦ (A i).input)
      (fun i ↦ .pair (.idx (A i).n) (.integerMatrix (A i).sys.T)) := by
    apply a.after
    have z := Act.arg (make (fun i ↦ (A i).input.words) (fun i ↦ (A i).input) Small.base) rfl
    exact z.snd.snd.snd.snd.snd.fst.len.pair z.snd.fst
  have dim : Bound B.m B.t (fun i ↦ (A i).p + (A i).n + 2) :=
    (size.add (.const 2)).mono fun i ↦ by unfold Center.Data.size; omega
  have tree : Prog B (fun i ↦ (A i).input) (fun i ↦ (D i).encode) :=
    arg.comp ⟨code,t,exec,(dim.pow (.const d)).mono time,((dim.bits (B := B)).pow (.const e)).mono bits⟩
  obtain ⟨s,hs,h⟩ := tuOptimization_aux_iterate alg H size a tree a
  have root (i) : Good (D i) (D i).tree.root (s i (D i).tree.root) :=
    tuOptimization_aux_read (h i) ((h i _).2 (by
      simpa using Finset.card_le_univ (branchAt (D i) (D i).tree.root)))
  refine ⟨fun i ↦ tuOptimization_aux_answer (s i (D i).tree.root),?_,
    fun i ↦ tuOptimization_aux_root (H i) (root i)⟩
  exact (a.pair (tree.pair hs)).process hn fun _ z w ↦
    tuOptimization_aux_answerCode z (w.snd.get w.fst.fst.fst)

private def tuOptimization_aux_emptyAnswer (I : Center.Data) : Answer I.n :=
  if (0 : I.L.G) = I.L.r then .optimal I.c.num else .infeasible

private theorem tuOptimization_aux_emptyCorrect (hc : I.problem.Centered) (hn : I.n = 0) :
    I.problem.Correct (tuOptimization_aux_emptyAnswer I) := by
  have eq (v : Vec ℤ I.n) : v = 0 := funext fun j ↦ by have := j.isLt; omega
  have label (v : Vec ℤ I.n) : evaluate I.L.γ v = 0 := by rw [eq v]; simp [evaluate]
  unfold tuOptimization_aux_emptyAnswer
  split
  next h =>
    exact ⟨⟨by rw [eq I.c.num]; exact hc.2.1.1,(label _).trans h⟩,fun v _ ↦ by rw [eq v,eq I.c.num]⟩
  next h => exact fun v hv ↦ h ((label v).symm.trans hv.2)

private theorem tuOptimization_aux_zeroCode (a : Prog B (fun i ↦ (A i).input)
    (fun i ↦ (A i).input)) : Prog B (fun i ↦ (A i).input)
      (fun i ↦ .ipAnswer (tuOptimization_aux_emptyAnswer (A i))) := by
  apply a.after
  let src := fun i ↦ (A i).input
  let E := make (fun i ↦ (src i).words) src Small.base
  have h : Seed.SP E src := Seed.Run.arg _
  have label : Seed.SP E (fun i ↦ .bit (decide ((0 : (A i).L.G) = (A i).L.r))) :=
    ((Seed.labellingGroup h.fst).fst.eq h.fst.snd.snd).iff fun _ ↦ by simp [← Fin.ext_iff]
  have opt := (Seed.Run.yes E).both ((Seed.Run.no E).both h.snd.snd.snd.snd.snd.fst)
  have fail := (Seed.Run.no E).both (Seed.Run.no E)
  have out : Seed.SP E (fun i ↦ .ipAnswer (tuOptimization_aux_emptyAnswer (A i))) := by
    refine (label.ite opt fail).congr fun i ↦ ?_
    unfold tuOptimization_aux_emptyAnswer
    split <;> rfl
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨_,tab⟩ := arg.fst.fst
  obtain ⟨_,same⟩ := arg
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun i ↦ ((A i).L.e.symm 0).pos) pad.out)
  obtain ⟨_,run⟩ := Seed.Integral.discrete (fun _ ↦ rfl) out
  exact ⟨_,((init.comp init.out.first).pair same).comp run⟩

private theorem tuOptimization_aux_centered (alg : Updates B A)
    (hc : ∀ i, (A i).problem.Centered) (hu : ∀ i, TotallyUnimodular (A i).sys.T)
    (size : Bound B.m B.t (fun i ↦ (A i).size))
    {src : Ω → Value} (a : Prog B src (fun i ↦ (A i).input)) :
    ∃ y : ∀ i, Answer (A i).n, Prog B src (fun i ↦ .ipAnswer (y i)) ∧
      ∀ i, (A i).problem.Correct (y i) := by
  have arg : Prog B (fun i ↦ (A i).input) (fun i ↦ (A i).input) :=
    TableProgram.Prog.act a.words a.width (Act.arg _ rfl)
  have test : Prog B src (fun i ↦ .bit (decide ((A i).n = 0))) :=
    a.after (Act.arg _ rfl).snd.snd.snd.snd.snd.fst.len.empty
  apply test.byCases (X := fun i ↦ Answer (A i).n) (enc := fun _ ↦ Value.ipAnswer)
    (ok := fun i ↦ (A i).problem.Correct)
  · exact ⟨fun i ↦ tuOptimization_aux_emptyAnswer (A i.val),
      (a.comp (tuOptimization_aux_zeroCode arg)).pull Subtype.val,
      fun i ↦ tuOptimization_aux_emptyCorrect (hc _) i.2⟩
  let π := (Subtype.val : {i // ¬ (A i).n = 0} → Ω)
  obtain ⟨y,p,v⟩ := tuOptimization_aux_positive (alg.pull π) (fun i ↦ hc (π i))
    (fun i ↦ hu (π i)) (fun i ↦ Nat.pos_of_ne_zero i.2) (size.pull π) (arg.pull π)
  exact ⟨y,(a.pull π).comp p,v⟩

end

/-! ### Translation and recovery -/

private def tuOptimization_aux_memory {n : ℕ} (keep : Bool) (x r : Vec ℤ n) :=
  Value.pair (.bit keep) (.pair (.integerVector x) (.integerVector r))

local notation "memData" => tuOptimization_aux_memory

private def tuOptimization_aux_success (I : Center.Data) (post : ICode) (d e C : ℕ)
    (z : Value) :=
  ∃ (keep : Bool) (x r : Vec ℤ I.n) (c : Fractions I.n),
    let J := displacementQuery I x c
    z = withResult (.pair (memData keep x r) J.input) ∧ J.problem.Centered ∧
    ∀ a, J.problem.Correct a →
      let data := Value.pair I.input (.pair (memData keep x r) (.ipAnswer a))
      Solves post d e data.words data I.problem.Correct C

private theorem tuOptimization_aux_translation {post : ICode} {d e C : ℕ} {z : Value}
    (h : TranslatedDisplacements I post d e C z) :
    (z = noResult ∧ I.problem.Correct .infeasible) ∨
    tuOptimization_aux_success I post d e C z := by
  rcases h with ⟨e,_,v⟩ | ⟨keep,x,r,c,_,e,cent,_,_,out⟩
  · exact .inl ⟨e,v⟩
  refine .inr ⟨keep,x,r,c,e,cent,fun a ha ↦ ?_⟩
  obtain ⟨t,w,exec,silent,time,bits,b,eq,ok,_⟩ := out a ha
  exact ⟨t,w,exec,silent,time,bits,b,eq,ok⟩

private def tuOptimization_aux_payload : Value → Value
  | .pair _ y => y
  | _ => .bit false

private theorem tuOptimization_aux_tag {post : ICode} {d e C : ℕ} {z : Value}
    (h : TranslatedDisplacements I post d e C z) :
    z = .pair (.bit (decide (z ≠ noResult))) (tuOptimization_aux_payload z) := by
  rcases tuOptimization_aux_translation h with ⟨rfl,_⟩ | ⟨_,_,_,_,rfl,_⟩
  · simp [noResult,tuOptimization_aux_payload]
  simp [withResult,noResult,tuOptimization_aux_payload]

section

variable {Ω : Type 1} {B : Scale Ω} {A : Ω → Center.Data} {C : Ω → ℕ}
  {d e : ℕ → ℕ} {post : ICode} {z : Ω → Value}

private theorem tuOptimization_aux_recover
    (hd : Computable d) (he : Computable e) (hc : Bound B.m B.t C)
    (size : Bound B.m B.t (fun i ↦ (A i).size)) (hu : ∀ i, TotallyUnimodular (A i).sys.T)
    (alg : ∀ (x : ∀ i, Vec ℤ (A i).n) (c : ∀ i, Fractions (A i).n),
      Updates B (fun i ↦ displacementQuery (A i) (x i) (c i)))
    (arg : Prog B (fun i ↦ (A i).input) (fun i ↦ (A i).input))
    (pre : Prog B (fun i ↦ (A i).input) z)
    (v : ∀ i, tuOptimization_aux_success (A i) post (d (B.m i)) (e (B.m i)) (C i) (z i)) :
    ∃ y : ∀ i, Answer (A i).n, Prog B (fun i ↦ (A i).input) (fun i ↦ .ipAnswer (y i)) ∧
      ∀ i, (A i).problem.Correct (y i) := by
  choose keep x r c eq cent valid using v
  have prep := (pre.congr eq).snd
  obtain ⟨a,pa,va⟩ := tuOptimization_aux_centered (alg x c) cent hu size prep.snd
  have req := arg.pair (prep.fst.pair pa)
  obtain ⟨out,code,ok⟩ := req.call hd he hc req.words (fun i ↦ valid i (a i) (va i))
  choose y same correct using ok
  exact ⟨y,code.congr same,correct⟩

private theorem tuOptimization_aux_combine
    (hd : Computable d) (he : Computable e) (hc : Bound B.m B.t C)
    (size : Bound B.m B.t (fun i ↦ (A i).size)) (hu : ∀ i, TotallyUnimodular (A i).sys.T)
    (alg : ∀ (Δ : Type 1) (π : Δ → Ω) (x : ∀ i, Vec ℤ (A (π i)).n)
      (c : ∀ i, Fractions (A (π i)).n),
      Updates (B.pull π) (fun i ↦ displacementQuery (A (π i)) (x i) (c i)))
    (arg : Prog B (fun i ↦ (A i).input) (fun i ↦ (A i).input))
    (pre : Prog B (fun i ↦ (A i).input) z)
    (v : ∀ i, TranslatedDisplacements (A i) post (d (B.m i)) (e (B.m i)) (C i) (z i)) :
    ∃ y : ∀ i, Answer (A i).n, Prog B (fun i ↦ (A i).input) (fun i ↦ .ipAnswer (y i)) ∧
      ∀ i, (A i).problem.Correct (y i) := by
  have test := (pre.congr (fun i ↦ tuOptimization_aux_tag (v i))).fst
  apply test.byCases (X := fun i ↦ Answer (A i).n) (enc := fun _ ↦ Value.ipAnswer)
    (ok := fun i ↦ (A i).problem.Correct)
  · let π := (Subtype.val : {i // z i ≠ noResult} → Ω)
    exact tuOptimization_aux_recover hd he (hc.pull π) (size.pull π) (fun i ↦ hu (π i))
      (alg _ π) (arg.pull π) (pre.pull π) fun i ↦
        (tuOptimization_aux_translation (v (π i))).resolve_left fun f ↦ i.2 f.1
  let π := (Subtype.val : {i // ¬z i ≠ noResult} → Ω)
  refine ⟨fun _ ↦ .infeasible,(pre.pull π).congr (fun i ↦ not_not.mp i.2),?_⟩
  intro i
  rcases tuOptimization_aux_translation (v (π i)) with ⟨_,h⟩|⟨_,_,_,_,eq,_⟩
  · exact h
  have hn : z (π i) = noResult := not_not.mp i.2
  simp [eq,withResult,noResult] at hn

end

/-! ### A single program for all groups -/

private structure tuOptimization_aux_Group where
  G : Type
  add : AddCommGroup G
  fin : Fintype G

attribute [local instance] tuOptimization_aux_Group.add tuOptimization_aux_Group.fin

private structure tuOptimization_aux_Input where
  F : tuOptimization_aux_Group
  I : Center.Data
  iso : I.L.G ≃+ F.G
  tu : TotallyUnimodular I.sys.T

private def tuOptimization_aux_scale (K : tuOptimization_aux_Group → ℕ) :
    Scale tuOptimization_aux_Input where
  m i := i.I.L.m
  t i := K i.F + i.I.size
  w i := K i.F + i.I.size + i.I.input.width
  le _ := Nat.le_add_right ..

private def tuOptimization_aux_src (i : tuOptimization_aux_Input) := i.I.input

private theorem tuOptimization_aux_inputCode (K : tuOptimization_aux_Group → ℕ) :
    Prog (tuOptimization_aux_scale K) tuOptimization_aux_src tuOptimization_aux_src := by
  let B := tuOptimization_aux_scale K
  have size : Bound B.m B.t (fun i ↦ i.I.size) :=
    TableProgram.Bound.base.mono fun i ↦ Nat.le_add_left ..
  obtain ⟨d,h⟩ := Displacement.words.bound
  apply TableProgram.Prog.act
  · exact ((size.add (.const 2)).pow (.const d)).mono fun i ↦ h ⟨i.I,i.tu⟩
  · exact TableProgram.Bound.base.mono fun i ↦ Nat.le_add_left ..
  exact Act.arg _ rfl

private theorem tuOptimization_aux_assemble :
    ∃ (K : tuOptimization_aux_Group → ℕ) (y : ∀ i : tuOptimization_aux_Input, Answer i.I.n),
      Prog (tuOptimization_aux_scale K) tuOptimization_aux_src (fun i ↦ .ipAnswer (y i)) ∧
      ∀ i : tuOptimization_aux_Input, i.I.problem.Correct (y i) := by
  obtain ⟨pre,post,d,e,hd,he,reduce⟩ := boundedDisplacements
  obtain ⟨table,dt,et,hdt,het,update⟩ := tableComputation
  choose C prep using fun F : tuOptimization_aux_Group ↦ reduce F.G
  choose L localRun using fun F : tuOptimization_aux_Group ↦ update F.G
  let K := fun F ↦ C F + L F
  let B := tuOptimization_aux_scale K
  have size : Bound B.m B.t (fun i ↦ i.I.size) :=
    TableProgram.Bound.base.mono fun i ↦ Nat.le_add_left ..
  have coeff : Bound B.m B.t (fun i ↦ C i.F) :=
    TableProgram.Bound.base.mono fun i ↦ (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have tables : Bound B.m B.t (fun i ↦ L i.F) :=
    TableProgram.Bound.base.mono fun i ↦ (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have arg := tuOptimization_aux_inputCode K
  obtain ⟨z,p,h⟩ := arg.call hd he coeff size (fun i ↦ prep i.F i.I i.iso i.tu)
  refine ⟨K,tuOptimization_aux_combine (A := fun i ↦ i.I) (B := B) hd he coeff size
    (fun i ↦ i.tu) ?_ arg p h⟩
  intro Δ π x c
  refine ⟨table,dt,et,fun i ↦ L (π i).F,hdt,het,tables.pull π,?_⟩
  intro i b k S u s center g
  exact localRun (π i).F b k (displacementQuery (π i).I (x i) (c i)) S u (π i).iso
    center (tabs S s) (fun j ↦ prices (s (S.tree.child j))) fun j hj ↦
      ⟨(g j hj).1,tuOptimization_aux_price (g j hj)⟩

/-- Move the fixed group allowance out of the base without changing the degree. -/
private theorem tuOptimization_aux_coefficient {K r d t : ℕ} (h : t ≤ (K+r+2)^d) :
    t ≤ (K+1)^d * (r+2)^d := by
  rw [← mul_pow]
  exact h.trans (Nat.pow_le_pow_left (by nlinarith) _)

/-- Theorem 1.1 (TU optimization with a label constraint).
One deterministic program reads the group table and solves (1.1) in strongly polynomial
time for fixed G. The time and register-size degrees are computable functions of |G|.
Report infeasibility, return a minimizer, or give a feasible x and an integral d of negative
cost and zero label with x + td feasible for every integer t ≥ 0. -/
theorem tuOptimization :
    ∃ (p : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ, ∀ I : Center.Data,
        (I.L.G ≃+ G) → TotallyUnimodular I.sys.T →
        -- The numbering in I.L supplies the addition table. The isomorphism is only a hypothesis.
        Solves p (d I.L.m) (e I.L.m) I.size I.input I.problem.Correct C := by
  obtain ⟨K,y,⟨p,t,run,⟨d,hd,ht⟩,⟨e,he,hw⟩⟩,valid⟩ := tuOptimization_aux_assemble
  refine ⟨p,d,e,hd,he,?_⟩
  intro G add fin
  let F : tuOptimization_aux_Group := ⟨G,add,fin⟩
  let a := (K F + 1)^d (Fintype.card G)
  let b := (K F + 1)^e (Fintype.card G)
  refine ⟨a+b,?_⟩
  intro I iso tu
  let i : tuOptimization_aux_Input := ⟨F,I,iso,tu⟩
  have m : I.L.m = Fintype.card G :=
    (Fintype.card_fin _).symm.trans (Fintype.card_congr (I.L.e.trans iso.toEquiv))
  refine ⟨t i,_,run i,(Seed.Integral.noCalls (run i)).1,?_,?_,y i,rfl,valid i⟩
  · have h : (t i).time ≤ (K F + I.size + 2)^d I.L.m := ht i
    rw [m] at h ⊢
    exact (tuOptimization_aux_coefficient h).trans (Nat.mul_le_mul_right _ (Nat.le_add_right a b))
  have h : (t i).bits ≤ (K F + I.size + I.input.width + 2)^e I.L.m := hw i
  rw [m,add_assoc (K F) I.size I.input.width] at h
  rw [m]
  exact (tuOptimization_aux_coefficient h).trans (Nat.mul_le_mul_right _ (Nat.le_add_left b a))

end GroupConstrainedIP

end GroupOptimization
