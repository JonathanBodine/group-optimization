import GroupOptimization.CongruencySubmodular.Flow.Unit
import GroupOptimization.Minimization.NetworkProgram
import GroupOptimization.Minimization.Seed.Counter
import GroupOptimization.Minimization.Seed.Silent
import GroupOptimization.Minimization.Seed.Simulation

/-!
# Section 5. Cuts and closures
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupSFM GroupSFM.Machine

open Cuts

structure minimumCutWithRequirements_aux_Input where
  n : ℕ
  arcs : List (Arc n)
  w : Fin n → ℚ
  D : Description n

namespace minimumCutWithRequirements_aux_Input

variable (I : minimumCutWithRequirements_aux_Input)

def s := (Fin.last I.n).castSucc
def t := Fin.last (I.n + 1)
def dim := I.n + I.arcs.length + I.D.arcs.length
def data := Value.pair (.idx (I.n + 2)) (.pair (weightedGraph I.arcs I.w) I.D.input)
def W : Cut.Weighted I.n :=
  ⟨I.arcs.map (fun a ↦ ((a.u, a.v), a.capacity)), I.w, by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.nonneg⟩
def d : Presentation (Fin I.n) := ⟨false, I.D.required, I.D.excluded, I.D.arcs⟩
def N := I.W.network I.d ∅ ∅

def given (a : Arc I.n) : Arc (I.n + 2) := ⟨original a.u, original a.v, a.capacity, a.nonneg⟩
def imp (a : Fin I.n × Fin I.n) : Arc (I.n + 2) :=
  ⟨original a.1, original a.2, I.W.limit, I.W.limit_pos.le⟩
def fromS (v : Fin I.n) : Arc (I.n + 2) :=
  ⟨I.s, original v, I.N.source v, I.N.source_nonneg v⟩
def toT (v : Fin I.n) : Arc (I.n + 2) :=
  ⟨original v, I.t, I.N.sink v, I.N.sink_nonneg v⟩
/-- Combine parallel weight and requirement arcs at each terminal. Zero capacities
keep the two terminal lists in vertex order even when no arc is needed. -/
def net := I.arcs.map I.given ++ I.D.arcs.map I.imp ++
  (List.finRange I.n).map I.fromS ++ (List.finRange I.n).map I.toT
def req := cutRequest I.net I.s I.t

theorem minimumCutWithRequirements_aux_augmented : Augmented I.arcs I.D I.s I.t I.net := by
  refine ⟨I.D.arcs.map I.imp ++ (List.finRange I.n).map I.fromS ++
    (List.finRange I.n).map I.toT, by simp [net, given], by simp; omega, ?_⟩
  intro a ha
  simp only [List.mem_append, List.mem_map] at ha
  rcases ha with ((⟨e, he, rfl⟩ | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩)
  · exact .inr ⟨e, he, rfl⟩
  · exact .inl ⟨v, .inl rfl⟩
  · exact .inl ⟨v, .inr rfl⟩

def side (X : Finset (Fin I.n)) := insert I.s (X.image original)

theorem minimumCutWithRequirements_aux_mem (X : Finset (Fin I.n)) (v : Fin I.n) :
    original v ∈ I.side X ↔ v ∈ X := by
  have h : original v ≠ I.s := by simp [original, s]
  have hi : Function.Injective (@original I.n) := fun a b e ↦ Fin.ext (congrArg (@Fin.val (I.n + 2)) e)
  simp [side, h, hi.eq_iff]

theorem minimumCutWithRequirements_aux_out (X : Finset (Fin I.n)) : I.t ∉ I.side X := by
  simp [t, side, s, original, Fin.ext_iff]
  intro x _; omega

theorem minimumCutWithRequirements_aux_capacity (X : Finset (Fin I.n)) :
    leaving I.net (I.side X) = I.N.capacity X := by
  have hs : I.s ∈ I.side X := Finset.mem_insert_self ..
  have ht := I.minimumCutWithRequirements_aux_out X
  have hd : I.N.direct = 0 := rfl
  have ha : I.N.arcs = I.W.arcs ++ Cut.implications I.d I.W.limit := rfl
  rw [Cut.Network.capacity, hd, ha, add_zero]
  simp only [net, leaving, List.map_append, List.map_map, List.sum_append,
    Function.comp_def, given, imp, fromS, toT, I.minimumCutWithRequirements_aux_mem, hs, ht, not_false_eq_true,
    true_and, and_true, Cut.leaving, Cut.price,
    Cut.implications, d, W]
  simp only [← List.ofFn_eq_map, List.sum_ofFn]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ X <;> simp [hv]

theorem minimumCutWithRequirements_aux_integral (ha : ∀ a ∈ I.arcs, a.capacity.den = 1)
    (hw : ∀ v, (I.w v).den = 1) : ∀ a ∈ I.net, a.capacity.den = 1 := by
  let R := (Int.castRingHom ℚ).range
  have iff (x : ℚ) : x ∈ R ↔ x.den = 1 := by
    constructor
    · rintro ⟨a, rfl⟩
      exact Rat.den_intCast a
    · intro h
      exact ⟨x.num, Rat.intCast_num_of_den_eq_one h⟩
  have hv (v) := (iff _).mpr (hw v)
  have lim : I.W.limit ∈ R := by
    apply R.add_mem _ R.one_mem
    apply R.add_mem
    · apply R.list_sum_mem
      intro x hx
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hx
      obtain ⟨a, hb, rfl⟩ := List.mem_map.mp ha'
      exact (iff _).mpr (ha _ hb)
    · apply R.sum_mem
      intro v _
      change |I.w v| ∈ R
      rcases le_total 0 (I.w v) with h | h
      · rw [abs_of_nonneg h]; exact hv v
      · rw [abs_of_nonpos h]; exact R.neg_mem (hv v)
  have fee (x : ℚ) (hx : x ∈ R) (p : Prop) [Decidable p] :
      max x 0 + (if p then I.W.limit else 0) ∈ R := by
    apply R.add_mem
    · rcases le_total 0 x with h | h
      · rwa [max_eq_left h]
      · rw [max_eq_right h]; exact R.zero_mem
    · split
      · exact lim
      · exact R.zero_mem
  intro a h
  simp only [net, List.mem_append, List.mem_map] at h
  rcases h with (((⟨e, he, rfl⟩ | ⟨e, _, rfl⟩) | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩)
  · exact ha _ he
  · exact (iff _).mp lim
  · exact (iff _).mp (fee _ (hv v) (v ∈ I.d.required ∪ ∅))
  · exact (iff _).mp (fee _ (R.neg_mem (hv v)) (v ∈ I.d.excluded ∪ ∅))

theorem minimumCutWithRequirements_aux_rep : Represents I.arcs I.w I.D I.s I.net := by
  have hf : pin I.d.family ∅ ∅ = I.D.family := by
    ext X
    simp [d, pin, Presentation.Closed, Description.family]
  have hc : I.W.cost = objective I.arcs I.w := by
    funext X
    simp [Cut.Weighted.cost, W, Cut.leaving, Cut.price, objective, leaving, Function.comp_def]
  have hl : I.W.limit = separatingCapacity I.arcs I.w := by
    simp [W, Cut.Weighted.limit, separatingCapacity, Function.comp_def]
  refine ⟨fun X ↦ ?_, I.minimumCutWithRequirements_aux_integral⟩
  have he : leaving I.net (insert I.s (X.image original)) = I.N.capacity X :=
    I.minimumCutWithRequirements_aux_capacity X
  have h : I.N.capacity X < I.W.limit ↔ X ∈ I.D.family := by
    rw [← hf]; exact I.W.feasible_iff
  dsimp only
  rw [he, ← hl, ← hc]
  exact ⟨fun hx ↦ ⟨I.W.capacity_feasible (by rwa [hf]), h.mpr hx⟩,
    fun hx ↦ le_of_not_gt (mt h.mp hx)⟩

def answer (Y : Finset (Fin (I.n + 2))) :=
  if restriction Y ∈ I.D.family then some (restriction Y) else none

theorem minimumCutWithRequirements_aux_select (Y : Finset (Fin (I.n + 2)))
    (h : MinimumSourceSide I.net I.s I.t Y) :
    Selection I.D.family (objective I.arcs I.w) (I.answer Y) := by
  have he : I.side (restriction Y) = Y := by
    ext v
    refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) v
    · exact iff_of_false (I.minimumCutWithRequirements_aux_out _) h.2.1
    · exact iff_of_true (Finset.mem_insert_self ..) h.1
    · exact (I.minimumCutWithRequirements_aux_mem _ i).trans (by
        rw [restriction, Finset.mem_filter]
        exact and_iff_right (Finset.mem_univ _))
  have low (X) : leaving I.net (I.side (restriction Y)) ≤ leaving I.net (I.side X) := by
    rw [he]
    exact h.2.2 _ (Finset.mem_insert_self ..) (I.minimumCutWithRequirements_aux_out X)
  have rep := I.minimumCutWithRequirements_aux_rep.1
  unfold answer
  split
  next hx =>
    refine ⟨hx, fun X hX ↦ ?_⟩
    have hh := low X
    unfold side at hh
    rw [((rep _).1 hx).1, ((rep _).1 hX).1] at hh
    exact le_of_add_le_add_right hh
  next hx =>
    exact Finset.eq_empty_of_forall_notMem fun X hX ↦
      not_lt_of_ge ((rep _).2 hx) ((low X).trans_lt ((rep X).1 hX).2)

end minimumCutWithRequirements_aux_Input

/-! ### The binary case

In the absence of nonzero input registers we use unit-capacity flow.
A label records the residual orientations after augmenting up to a vertex.
-/

namespace Cuts.UnitFlow

open Cuts.UnitFlow.Graph
attribute [local simp] mem_seen

def graphData {n k : ℕ} (A : Graph n k) : Value :=
  .vec k fun i ↦ .pair (.endpoints (A.a i, A.b i)) (.bit (A.on i))

def labelData {n k : ℕ} (L : Labels n k) : Value :=
  .vec n fun v ↦ .pair (.bit (L v).1) (.mask (L v).2)

variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ}
  {A : ∀ u, Graph (n u) (k u)} {L : ∀ u, Labels (n u) (k u)}
  {F : ∀ u, Flags (k u)} {s t : ∀ u, Fin (n u)} {i : ∀ u, Fin (k u)}

theorem residual (ha : Seed.SP E fun u ↦ graphData (A u))
    (hf : Seed.SP E fun u ↦ .mask (F u)) (hi : Seed.SP E fun u ↦ .idx (i u).val) :
    (Seed.SP E fun u ↦ .idx ((A u).tail (F u) (i u)).val) ∧
    (Seed.SP E fun u ↦ .idx ((A u).head (F u) (i u)).val) := by
  have e := ha.get (i := i) hi
  have b := hf.mem (i := i) hi
  constructor
  · exact (b.ite e.fst.snd e.fst.fst).congr fun u ↦ by unfold tail; split <;> rfl
  · exact (b.ite e.fst.fst e.fst.snd).congr fun u ↦ by unfold head; split <;> rfl

theorem liveBit (ha : Seed.SP E fun u ↦ graphData (A u))
    (hf : Seed.SP E fun u ↦ .mask (F u)) (hl : Seed.SP E fun u ↦ labelData (L u))
    (hi : Seed.SP E fun u ↦ .idx (i u).val) :
    Seed.SP E fun u ↦ .bit (decide ((A u).live (F u) (L u) (i u))) := by
  obtain ⟨a, b⟩ := residual ha hf hi
  have x := (hl.get (i := fun u ↦ (A u).tail (F u) (i u)) a).fst.holds
  have y := (hl.get (i := fun u ↦ (A u).head (F u) (i u)) b).fst.holds
  exact ((ha.get (i := i) hi).snd.holds.conj (x.conj y.neg)).iff fun u ↦ by simp [live]

theorem extendLabels (ha : Seed.SP E fun u ↦ graphData (A u))
    (hf : Seed.SP E fun u ↦ .mask (F u)) (hl : Seed.SP E fun u ↦ labelData (L u))
    (hi : Seed.SP E fun u ↦ .idx (i u).val) :
    Seed.SP E fun u ↦ labelData ((A u).extend (F u) (L u) (i u)) := by
  obtain ⟨a, b⟩ := residual ha hf hi
  have x := (hl.get (i := fun u ↦ (A u).tail (F u) (i u)) a).snd
  have y := (x.mem (i := i) hi).ite (x.erase (i := i) hi) (x.insert (i := i) hi)
  have z : Seed.SP E (fun u ↦ .pair (.bit true)
      (.mask (flip (L u ((A u).tail (F u) (i u))).2 (i u)))) :=
    (Seed.Run.yes E).both (y.congr fun u ↦ by unfold flip; split <;> rfl)
  refine hl.len.vec fun D l hv ↦ ?_
  have test := hv.eqFin (n := fun v : Steps n ↦ n v.1) (i := fun v ↦ v.2)
    (j := fun v ↦ (A v.1).head (F v.1) (i v.1)) (b.pull l)
  exact (test.ite (z.pull l) ((hl.pull l).get (i := fun v ↦ v.2) hv)).congr fun v ↦ by
    unfold extend; split <;> rfl

theorem stepLabels (ha : Seed.SP E fun u ↦ graphData (A u))
    (hf : Seed.SP E fun u ↦ .mask (F u)) (hl : Seed.SP E fun u ↦ labelData (L u)) :
    Seed.SP E fun u ↦ labelData ((A u).step (F u) (L u)) := by
  let R := fun u ↦ (A u).live (F u) (L u)
  let C := fun u ↦ ∃ i, R u i
  have test := hf.len.any (R := R) fun _ l hi ↦
    liveBit (i := fun i ↦ i.2) (ha.pull l) (hf.pull l) (hl.pull l) hi
  apply test.branch
  · have l := Seed.liftOn E C
    have idx := (hf.pull l).len.selectIndex (R := fun u ↦ R u.1) (fun u ↦ u.2)
      fun _ r hi ↦ liveBit (i := fun i ↦ i.2) (ha.pull (r.trans l))
        (hf.pull (r.trans l)) (hl.pull (r.trans l)) hi
    exact (extendLabels (i := fun u ↦ Machine.pick u.2) (ha.pull l) (hf.pull l)
      (hl.pull l) idx).congr fun u ↦ by rw [step, dite_eq_left u.2]
  · exact (hl.pull (Seed.liftOn E fun u ↦ ¬ C u)).congr fun u ↦ by
      rw [step, dite_eq_right u.2]

theorem searchLabels (hn : Seed.SP E fun u ↦ .idx (n u))
    (ha : Seed.SP E fun u ↦ graphData (A u)) (hf : Seed.SP E fun u ↦ .mask (F u))
    (hs : Seed.SP E fun u ↦ .idx (s u).val) :
    Seed.SP E fun u ↦ labelData ((A u).search (F u) (s u) (n u)) := by
  let state := fun u j ↦ labelData ((A u).search (F u) (s u) j)
  have store : Seed.Storage E n state (fun _ _ _ ↦ True) := by
    constructor
    · have a := hn.idx_time
      have b := hf.len.idx_time
      simp only [state, labelData, Value.words, Value.mask_words, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (((a.mul (((Small.const 1).add ((b.add b).add (.const 1))).add
        (.const 1))).add a).add (.const 1)).pull Sigma.fst
    · simp [state, labelData, Value.width, Value.mask_width]
      exact (Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ le_rfl
  refine hn.fold (s := state) ?_ store ?_
  · refine hn.vec fun D l hv ↦ ?_
    exact (hv.eqFin (hs.pull l)).both (hf.pull l)
  · intro D l _ h
    exact stepLabels (E := D)
      (L := fun j ↦ (A j.1).search (F j.1) (s j.1) j.2.val)
      (ha.pull l) (hf.pull l) h

theorem solveUnit (hn : Seed.SP E fun u ↦ .idx (n u))
    (ha : Seed.SP E fun u ↦ graphData (A u)) (hs : Seed.SP E fun u ↦ .idx (s u).val)
    (ht : Seed.SP E fun u ↦ .idx (t u).val) :
    Seed.SP E fun u ↦ .mask ((A u).solve (s u) (t u)) := by
  let it := fun u ↦ (A u).iterate (s u) (t u)
  have flags : Seed.SP E (fun u ↦ .mask (it u (k u))) := by
    refine ha.len.fold (s := fun u j ↦ .mask (it u j)) ha.len.empty
      (.masks ha.len.idx_time) ?_
    intro D l _ h
    have search := searchLabels (hn.pull l) (ha.pull l) h (hs.pull l)
    have atT := search.get (i := fun j ↦ t j.1) (ht.pull l)
    refine (atT.fst.holds.ite atT.snd h).congr fun j ↦ ?_
    simp only [it, iterate, nextFlags, reach, mem_seen]
    split <;> rfl
  have search := searchLabels hn ha flags hs
  refine hn.mask fun D l hv ↦ ?_
  exact ((search.pull l).get (i := fun v ↦ v.2) hv).fst.holds.iff fun _ ↦
    mem_seen.symm

end Cuts.UnitFlow

/-! ### The silent cut program -/

def minimumCutWithRequirements_aux_num {n : ℕ} (a : Arc n) :=
  Value.pair (.endpoints (a.u, a.v)) (.rat a.capacity)
def minimumCutWithRequirements_aux_bit {n : ℕ} (a : Arc n) :=
  Value.pair (.endpoints (a.u, a.v)) (.bit (decide (a.capacity = 1)))

namespace minimumCutWithRequirements_aux_Input

variable (I : minimumCutWithRequirements_aux_Input)

def binary := I.net.all fun a ↦ decide (a.capacity = 0 ∨ a.capacity = 1)
def entries :=
  if I.binary then Value.list minimumCutWithRequirements_aux_bit I.net else Value.list minimumCutWithRequirements_aux_num I.net

theorem minimumCutWithRequirements_aux_req :
    I.req = .pair (.idx (I.n + 2)) (.pair (.pair (.bit I.binary) I.entries)
      (.endpoints (I.s, I.t))) := rfl

theorem minimumCutWithRequirements_aux_binary_iff : I.binary = true ↔
    ∀ a ∈ I.net, a.capacity = 0 ∨ a.capacity = 1 := by
  simp [binary]

def unitGraph : Cuts.UnitFlow.Graph (I.n + 2) I.net.length :=
  ⟨fun i ↦ (I.net.get i).u, fun i ↦ (I.net.get i).v,
    fun i ↦ decide ((I.net.get i).capacity = 1)⟩

theorem minimumCutWithRequirements_aux_unitCost (h : I.binary = true) (X) :
    I.unitGraph.cap ∅ X = leaving I.net X := by
  let f := fun a : Arc (I.n + 2) ↦ if a.u ∈ X ∧ a.v ∉ X then a.capacity else 0
  have eq : leaving I.net X = ∑ i, f (I.net.get i) := by
    rw [← List.sum_ofFn, show (fun i ↦ f (I.net.get i)) = f ∘ I.net.get from rfl,
      ← List.map_ofFn, List.ofFn_get]
    rfl
  rw [eq]
  apply Finset.sum_congr rfl
  intro i _
  rcases I.minimumCutWithRequirements_aux_binary_iff.mp h _ (I.net.get_mem i) with he | he <;>
    simp only [List.get_eq_getElem] at he <;>
    simp [Cuts.UnitFlow.Graph.val, Cuts.UnitFlow.Graph.head,
      Cuts.UnitFlow.Graph.tail, unitGraph, f, he]

def edges : List (Cut.Edge (I.n + 2)) := I.net.map fun a ↦ ((a.u, a.v), a.capacity)

/-- Fixing the terminals commutes with intersection and union. Thus the ordinary
cube solver can minimize the capacity over all source sides. -/
def fixSide (X : Finset (Fin (I.n + 2))) := insert I.s (X.erase I.t)
def score (X) := Cut.leaving I.edges (I.fixSide X)

theorem minimumCutWithRequirements_aux_score (X) : I.score X = leaving I.net (I.fixSide X) := by
  simp [score, edges, Cut.leaving, Cut.price, leaving, Function.comp_def]

theorem minimumCutWithRequirements_aux_submodular (X Y) :
    I.score (X ∩ Y) + I.score (X ∪ Y) ≤ I.score X + I.score Y := by
  have hn : Cut.Nonnegative I.edges := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.nonneg
  have hi : I.fixSide (X ∩ Y) = I.fixSide X ∩ I.fixSide Y := by
    ext v; simp [fixSide]; tauto
  have hu : I.fixSide (X ∪ Y) = I.fixSide X ∪ I.fixSide Y := by
    ext v; simp [fixSide]; tauto
  unfold score
  rw [hi, hu]
  exact Cut.leaving_submodular hn _ _

def ratSide := I.fixSide (Schrijver.solve (I.n + 2) I.score)

def chosen := if I.binary then I.unitGraph.solve I.s I.t else I.ratSide

theorem minimumCutWithRequirements_aux_opt : MinimumSourceSide I.net I.s I.t I.chosen := by
  have ne : I.s ≠ I.t := by simp [s, t]
  unfold chosen
  split
  next h =>
    have hh := I.unitGraph.optimal I.s I.t ne
    exact ⟨hh.1, hh.2.1, fun Y hs ht ↦ by
      rw [← I.minimumCutWithRequirements_aux_unitCost h, ← I.minimumCutWithRequirements_aux_unitCost h]
      exact hh.2.2 Y hs ht⟩
  next =>
    refine ⟨Finset.mem_insert_self .., by simp [ratSide, fixSide, ne.symm], fun Y hs ht ↦ ?_⟩
    have h := Schrijver.correct _ I.score I.minimumCutWithRequirements_aux_submodular Y
    rw [I.minimumCutWithRequirements_aux_score, I.minimumCutWithRequirements_aux_score,
      show I.fixSide Y = Y by simp [fixSide, ht, hs]] at h
    exact h

end minimumCutWithRequirements_aux_Input

section
variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {J : Ω → minimumCutWithRequirements_aux_Input}
  {f : ∀ u, Fin (n u) → ℚ}

theorem minimumCutWithRequirements_aux_testNZ (h : Seed.SP E fun u ↦ .vec (n u) fun i ↦ .rat (f u i)) :
    Seed.SP E fun u ↦ .bit (decide (∃ i, f u i ≠ 0)) :=
  h.len.any (R := fun u i ↦ f u i ≠ 0) fun _ l hi ↦
    ((h.pull l).get (i := fun i ↦ i.2) hi).isZero.neg

theorem minimumCutWithRequirements_aux_getUnit (h : Seed.SP E fun u ↦ .vec (n u) fun i ↦ .rat (f u i))
    (nz : ∀ u, ∃ i, f u i ≠ 0) : Seed.SP E fun _ ↦ .rat 1 := by
  have index := h.len.selectIndex (R := fun u i ↦ f u i ≠ 0) nz fun _ l hi ↦
    ((h.pull l).get (i := fun i ↦ i.2) hi).isZero.neg
  have q := h.get (i := fun u ↦ Machine.pick (nz u)) index
  exact (q.divQ q fun u ↦ pick_spec (nz u)).congr fun u ↦ by rw [div_self (pick_spec (nz u))]

theorem minimumCutWithRequirements_aux_ratProgram (src : E.src = fun u ↦ (J u).req)
    (h : ∀ u, ¬ (J u).binary = true) :
    SP E fun u ↦ .mask (J u).ratSide := by
  have data := Run.arg E
  rw [src] at data
  have edges : SP E (fun u ↦ .list Value.edge (J u).edges) :=
    data.snd.fst.snd.congr fun u ↦ by
      change (J u).entries = _
      rw [minimumCutWithRequirements_aux_Input.entries, ite_eq_right (h u),
        minimumCutWithRequirements_aux_Input.edges, Value.list_map]
      rfl
  have ht : SP E (fun u ↦ .idx (J u).t.val) := data.snd.snd.snd
  have hs : SP E (fun u ↦ .idx (J u).s.val) := data.snd.snd.fst
  have hn : SP E (fun u ↦ .idx ((J u).n + 2)) := data.fst
  obtain ⟨_, ev⟩ := Evaluates.build (f := fun u ↦ (J u).score) hn
    fun l _ hx ↦ (edges.pull l).leaving ((hx.erase (ht.pull l)).insert (hs.pull l))
  have out := Schrijver.program hn ev fun u ↦ (J u).minimumCutWithRequirements_aux_submodular
  exact (out.erase ht).insert hs

theorem minimumCutWithRequirements_aux_cutProgram (src : E.src = fun u ↦ (J u).req) :
    Seed.SP E fun u ↦ .mask (J u).chosen := by
  have data := Seed.Run.arg E
  rw [src] at data
  have flag : Seed.SP E (fun u ↦ .bit (J u).binary) := data.snd.fst.fst
  have en : Seed.SP E (fun u ↦ (J u).entries) := data.snd.fst.snd
  have ht : Seed.SP E (fun u ↦ .idx (J u).t.val) := data.snd.snd.snd
  have hs : Seed.SP E (fun u ↦ .idx (J u).s.val) := data.snd.snd.fst
  have hn : Seed.SP E (fun u ↦ .idx ((J u).n + 2)) := data.fst
  apply flag.holds.branch
  · have l := Seed.liftOn E fun u ↦ (J u).binary = true
    have ha := (en.pull l).congr (y := fun u ↦ Cuts.UnitFlow.graphData (J u.1).unitGraph)
      fun u ↦ by rw [minimumCutWithRequirements_aux_Input.entries, ite_eq_left u.2]; rfl
    have run := Cuts.UnitFlow.solveUnit (hn.pull l) ha (hs.pull l) (ht.pull l)
    exact run.congr fun u ↦ by
      rw [minimumCutWithRequirements_aux_Input.chosen, ite_eq_left u.2]
  · let C := fun u ↦ ¬ (J u).binary = true
    have l := Seed.liftOn E C
    have ha := (en.pull l).congr (y := fun u ↦ Value.list minimumCutWithRequirements_aux_num (J u.1).net)
      fun u ↦ by rw [minimumCutWithRequirements_aux_Input.entries, ite_eq_right u.2]
    let f := fun u : {u // C u} ↦ fun i ↦ ((J u.1).net.get i).capacity
    have nz (u) : ∃ i, f u i ≠ 0 := by
      by_contra! he
      apply u.2
      apply (J u.1).minimumCutWithRequirements_aux_binary_iff.mpr
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
      exact .inl (he i)
    have unit := minimumCutWithRequirements_aux_getUnit (f := f) (ha.len.vec fun _ r i ↦
      ((ha.pull r).listGet (i := fun i ↦ i.2) i).snd) nz
    have run := minimumCutWithRequirements_aux_ratProgram (E := E.on C) (J := fun u ↦ J u.1)
      (congrArg (fun g (u : {u // C u}) ↦ g u.val) src) (fun u ↦ u.2)
    exact (Seed.start run (.refl _) unit).congr fun u ↦ by
      rw [minimumCutWithRequirements_aux_Input.chosen, ite_eq_right u.2]; rfl
end

/-! ### Constructing the request -/

namespace minimumCutWithRequirements_aux_Input

variable (I : minimumCutWithRequirements_aux_Input)

theorem minimumCutWithRequirements_aux_weighted : weightedGraph I.arcs I.w = .weighted I.W := by
  simp only [W, Value.weighted, Value.list_map]; rfl

theorem minimumCutWithRequirements_aux_zeroLimit (a : ∀ i, (I.arcs.get i).capacity = 0) (w : ∀ v, I.w v = 0) :
    I.W.limit = 1 := by
  have h : (I.arcs.map Arc.capacity).sum = 0 := by
    refine List.sum_eq_zero fun q hq ↦ ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    exact a i
  simp [W, Cut.Weighted.limit, Function.comp_def, h, w]

theorem minimumCutWithRequirements_aux_zeroBinary (a : ∀ i, (I.arcs.get i).capacity = 0) (w : ∀ v, I.w v = 0) :
    I.binary = true := by
  apply I.minimumCutWithRequirements_aux_binary_iff.mpr
  intro e he
  simp only [net, List.mem_append, List.mem_map] at he
  rcases he with (((⟨e, he, rfl⟩ | ⟨e, _, rfl⟩) | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩)
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    exact .inl (a i)
  · exact .inr (I.minimumCutWithRequirements_aux_zeroLimit a w)
  · simp only [fromS, N, Cut.Weighted.network, I.minimumCutWithRequirements_aux_zeroLimit a w,
      show I.W.weight v = 0 from w v]
    split <;> simp
  · simp only [toT, N, Cut.Weighted.network, I.minimumCutWithRequirements_aux_zeroLimit a w,
      show I.W.weight v = 0 from w v]
    split <;> simp

end minimumCutWithRequirements_aux_Input

section
variable {Ω : Type} {E : Env Ω} {J : Ω → minimumCutWithRequirements_aux_Input}

theorem minimumCutWithRequirements_aux_numericNet (data : SP E fun u ↦ (J u).data) :
    SP E fun u ↦ .list minimumCutWithRequirements_aux_num (J u).net := by
  have hw := data.snd.fst.congr (y := fun u ↦ .weighted (J u).W)
    fun u ↦ (J u).minimumCutWithRequirements_aux_weighted
  have hd : SP E (fun u ↦ .presentation (J u).d) := (Run.no E).both data.snd.snd
  have hn := hw.snd.len
  have lim := hw.limit
  have net : SP E (fun u ↦ .network (J u).N) := hw.network hd hn.empty hn.empty lim
  have orig : SP E (fun u ↦ .list minimumCutWithRequirements_aux_num ((J u).arcs.map (J u).given)) :=
    data.snd.fst.fst.congr fun u ↦ by rw [Value.list_map]; rfl
  have impl : SP E (fun u ↦ .list minimumCutWithRequirements_aux_num ((J u).D.arcs.map (J u).imp)) :=
    hd.snd.snd.listMap (B := fun u ↦ Arc ((J u).n + 2)) (d := fun _ ↦ minimumCutWithRequirements_aux_num)
      (f := fun u ↦ (J u).imp) fun _ l e ↦ e.both (lim.pull l)
  have pos := hn.finRange.listMap (B := fun u ↦ Arc ((J u).n + 2))
      (d := fun _ ↦ minimumCutWithRequirements_aux_num)
    (f := fun u ↦ (J u).fromS) fun _ l v ↦ ((hn.pull l).both v).both
      ((net.snd.fst.fst.pull l).entry v)
  have neg := hn.finRange.listMap (B := fun u ↦ Arc ((J u).n + 2))
      (d := fun _ ↦ minimumCutWithRequirements_aux_num)
    (f := fun u ↦ (J u).toT) fun D l v ↦ (v.both ((hn.pull l).add (.one D))).both
      ((net.snd.fst.snd.pull l).entry v)
  exact ((orig.append impl).append pos).append neg

theorem minimumCutWithRequirements_aux_numericReq (src : E.src = fun u ↦ (J u).data) :
    SP E fun u ↦ (J u).req := by
  have data := Run.arg E
  rw [src] at data
  have net := minimumCutWithRequirements_aux_numericNet data
  have test := net.len.all (R := fun u i ↦ ((J u).net.get i).capacity = 0 ∨
      ((J u).net.get i).capacity = 1) fun D l hi ↦ by
    have a := ((net.pull l).listGet (i := fun i ↦ i.2) hi).snd
    exact (a.eqQ (.zeroQ D)).disj (a.eqQ (.oneQ D))
  have flag : SP E (fun u ↦ .bit (decide ((J u).binary = true))) := by
    refine test.iff fun u ↦ ?_
    rw [(J u).minimumCutWithRequirements_aux_binary_iff]
    constructor
    · intro h a ha
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
      exact h i
    · exact fun h i ↦ h _ (List.get_mem _ i)
  have bits : SP E (fun u ↦ .list minimumCutWithRequirements_aux_bit (J u).net) := by
    refine net.len.vec fun D l hi ↦ ?_
    have a := (net.pull l).listGet (i := fun i ↦ i.2) hi
    exact a.fst.both (a.snd.eqQ (.oneQ D))
  have hn := data.snd.fst.snd.len
  have b := flag.congr (y := fun u ↦ .bit (J u).binary) (fun _ ↦ by simp)
  exact data.fst.both ((b.both (flag.ite bits net)).both (hn.both (hn.add (.one E))))

theorem minimumCutWithRequirements_aux_zeroReq (data : Seed.SP E fun u ↦ (J u).data)
    (a : ∀ u i, ((J u).arcs.get i).capacity = 0) (w : ∀ u v, (J u).w v = 0) :
    Seed.SP E fun u ↦ (J u).req := by
  have hn := data.snd.fst.snd.len
  have ha : Seed.SP E (fun u ↦ .list minimumCutWithRequirements_aux_num (J u).arcs) := data.snd.fst.fst
  have hd : Seed.SP E (fun u ↦ .list Value.arc (J u).D.arcs) := data.snd.snd.snd
  have orig : Seed.SP E (fun u ↦ .list minimumCutWithRequirements_aux_bit ((J u).arcs.map (J u).given)) := by
    refine ha.listMap (B := fun u ↦ Arc ((J u).n + 2)) (d := fun _ ↦ minimumCutWithRequirements_aux_bit)
      (f := fun u ↦ (J u).given) fun D l e ↦ e.fst.both ((Seed.Run.no D).congr ?_)
    intro i
    simp only [minimumCutWithRequirements_aux_Input.given, a]
    rfl
  have impl : Seed.SP E (fun u ↦ .list minimumCutWithRequirements_aux_bit ((J u).D.arcs.map (J u).imp)) := by
    refine hd.listMap (B := fun u ↦ Arc ((J u).n + 2)) (d := fun _ ↦ minimumCutWithRequirements_aux_bit)
      (f := fun u ↦ (J u).imp) fun D l e ↦ e.both ((Seed.Run.yes D).congr ?_)
    intro i
    simp [minimumCutWithRequirements_aux_Input.imp, (J i.1).minimumCutWithRequirements_aux_zeroLimit (a _) (w _)]
  have pos : Seed.SP E (fun u ↦
      .list minimumCutWithRequirements_aux_bit ((List.finRange (J u).n).map (J u).fromS)) := by
    refine hn.finRange.listMap (B := fun u ↦ Arc ((J u).n + 2))
      (d := fun _ ↦ minimumCutWithRequirements_aux_bit)
      (f := fun u ↦ (J u).fromS) fun D l v ↦ ((hn.pull l).both v).both (Q := fun _ _ ↦ True) ?_
    refine ((data.snd.snd.fst.fst.pull l).mem v).congr fun i ↦ ?_
    simp only [minimumCutWithRequirements_aux_Input.fromS, minimumCutWithRequirements_aux_Input.N,
      Cut.Weighted.network,
      (J i.1).minimumCutWithRequirements_aux_zeroLimit (a _) (w _), show (J i.1).W.weight = (J i.1).w from rfl, w]
    simp [minimumCutWithRequirements_aux_Input.d]
  have neg : Seed.SP E (fun u ↦
      .list minimumCutWithRequirements_aux_bit ((List.finRange (J u).n).map (J u).toT)) := by
    refine hn.finRange.listMap (B := fun u ↦ Arc ((J u).n + 2))
      (d := fun _ ↦ minimumCutWithRequirements_aux_bit)
      (f := fun u ↦ (J u).toT) fun D l v ↦ (v.both ((hn.pull l).add (.one D))).both (Q := fun _ _ ↦ True) ?_
    refine ((data.snd.snd.fst.snd.pull l).mem v).congr fun i ↦ ?_
    simp only [minimumCutWithRequirements_aux_Input.toT, minimumCutWithRequirements_aux_Input.N,
      Cut.Weighted.network,
      (J i.1).minimumCutWithRequirements_aux_zeroLimit (a _) (w _), show (J i.1).W.weight = (J i.1).w from rfl, w]
    simp [minimumCutWithRequirements_aux_Input.d]
  have bits := ((orig.append impl).append pos).append neg
  refine (data.fst.both (((Seed.Run.yes E).both bits).both (hn.both (hn.add (.one E))))).congr
    fun u ↦ ?_
  rw [(J u).minimumCutWithRequirements_aux_req, minimumCutWithRequirements_aux_Input.entries,
    (J u).minimumCutWithRequirements_aux_zeroBinary (a _) (w _)]
  rfl

/-- Divide any nonzero weight or capacity by itself to initialize rational arithmetic.
If both scans fail, the separating capacity is one and its bit suffices. -/
theorem minimumCutWithRequirements_aux_build (src : E.src = fun u ↦ (J u).data) :
    Seed.SP E fun u ↦ (J u).req := by
  have data := Seed.Run.arg E
  rw [src] at data
  have w : Seed.SP E (fun u ↦ .vec (J u).n fun i ↦ .rat ((J u).w i)) := data.snd.fst.snd
  have ha : Seed.SP E (fun u ↦ .list minimumCutWithRequirements_aux_num (J u).arcs) := data.snd.fst.fst
  let f := fun u i ↦ ((J u).arcs.get i).capacity
  have a : Seed.SP E (fun u ↦ .vec (J u).arcs.length fun i ↦ .rat (f u i)) :=
    ha.len.vec fun _ l hi ↦ ((ha.pull l).listGet (i := fun i ↦ i.2) hi).snd
  have num := minimumCutWithRequirements_aux_numericReq src
  apply (minimumCutWithRequirements_aux_testNZ w).branch
  · have l := Seed.liftOn E fun u ↦ ∃ i, (J u).w i ≠ 0
    have run := Seed.start num l (minimumCutWithRequirements_aux_getUnit (w.pull l) fun u ↦ u.2)
    exact run
  · let C := fun u ↦ ¬ ∃ i, (J u).w i ≠ 0
    have l := Seed.liftOn E C
    apply (minimumCutWithRequirements_aux_testNZ (a.pull l)).branch
    · have r := Seed.liftOn (E.on C) fun u ↦ ∃ i, f u.1 i ≠ 0
      have run := Seed.start num (r.trans l)
        (minimumCutWithRequirements_aux_getUnit (a.pull (r.trans l)) fun u ↦ u.2)
      exact run
    · have r := Seed.liftOn (E.on C) fun u ↦ ¬ ∃ i, f u.1 i ≠ 0
      exact minimumCutWithRequirements_aux_zeroReq (data.pull (r.trans l))
        (fun u i ↦ Classical.byContradiction fun h ↦ u.2 ⟨i, h⟩)
        (fun u i ↦ Classical.byContradiction fun h ↦ u.1.2 ⟨i, h⟩)
end

/-! ### Uniform bounds for silent computations on pairs -/

section
open Seed

def minimumCutWithRequirements_aux_prepare (p : Code) : Code :=
  .pair (.pair (countUnit p) (countUnit p)) (.pair left right)

def minimumCutWithRequirements_aux_countable (p : Code) (x : Value) : Prop :=
  ∀ N B, x.words ≤ N → x.width ≤ B →
    ∃ m, 0 < m ∧ m ≤ N ∧ Short silent N B x p (.idx m) 5

theorem minimumCutWithRequirements_aux_first {m : ℕ} {x : Value} (h : 0 < m) :
    minimumCutWithRequirements_aux_countable left (.pair (.idx m) x) := by
  intro N B hw hb
  simp only [Value.words] at hw
  refine ⟨m, h, by omega, Short.mono ?_ (show 1 ≤ 5 by decide)⟩
  exact Short.prim rfl (by simp only [Value.words]; omega) hb (Nat.zero_le _)

theorem minimumCutWithRequirements_aux_length {m : ℕ} {v : Fin m → Value} {x : Value} (h : 0 < m) :
    minimumCutWithRequirements_aux_countable (right.comp (.prim .len)) (.pair x (.vec m v)) := by
  intro N B hw hb
  simp only [Value.words] at hw
  have b : (Value.vec m v).width ≤ B := (le_max_right ..).trans hb
  have a : Short silent N B (.pair x (.vec m v)) right (.vec m v) 1 :=
    Short.prim rfl (by simp only [Value.words]; omega) hb b
  have l : Short silent N B (.vec m v) (.prim .len) (.idx m) 1 :=
    Short.prim rfl (by simp only [Value.words]; omega) b (Nat.zero_le _)
  exact ⟨m, h, by omega, (a.comp l).mono (by decide)⟩

theorem minimumCutWithRequirements_aux_prepareRun {x y : Value} {N B : ℕ} {p : Code}
    (hc : minimumCutWithRequirements_aux_countable p (.pair x y)) (hw : (x.pair y).words ≤ N)
    (hb : (x.pair y).width ≤ B) :
    Short silent N B (.pair x y) (minimumCutWithRequirements_aux_prepare p) (.pair (seed false) (.pair x y))
      (6*N+52) := by
  obtain ⟨m, hm, hN, he⟩ := hc N B hw hb
  have one := countUnit_short he hm hN hw hb
  have units := one.pair one (by simp [Value.words]) (Nat.zero_le _) (Nat.zero_le _)
  have hx : x.width ≤ B := (le_max_left ..).trans hb
  have hy : y.width ≤ B := (le_max_right ..).trans hb
  simp only [Value.words] at hw
  have a : Short silent N B (.pair x y) left x 1 :=
    Short.prim rfl (by simp only [Value.words]; omega) hb hx
  have b : Short silent N B (.pair x y) right y 1 :=
    Short.prim rfl (by simp only [Value.words]; omega) hb hy
  have body := a.pair b (by omega) hx hy
  exact (units.pair body (by simp only [Value.words]; omega) (by simp [Value.width]) hb).mono
    (by omega)

theorem minimumCutWithRequirements_aux_compile {Ω : Type} {E : Env Ω} {x y out : Ω → Value} {p : Code}
    (h : Seed.SP E out) (oracle : ∀ u, E.oracle u = silent)
    (pair : ∀ u, E.src u = .pair (x u) (y u))
    (hc : ∀ u, minimumCutWithRequirements_aux_countable p (E.src u)) :
    ∃ (q : Code) (t : Ω → Cost), (∀ u, Exec silent q (E.src u) (t u) (out u)) ∧
      Time E.N (fun u ↦ (t u).time) ∧ Small E.N E.pre (fun u ↦ (t u).bits) ∧
      Small E.N E.pre (fun u ↦ (out u).width) := by
  obtain ⟨q, a, he, fit, _⟩ := h
  have work : Time E.N (fun u ↦ unitCost (a u).time) :=
    (((Small.const 8).mul fit.time).add (.const 80)).pow 2
  have time : Time E.N (fun u ↦ (6*(a u).time + 52) * unitCost (a u).time +
      (a u).time * factor (a u).time + 1) :=
    (((((Small.const 6).mul fit.time).add (.const 52)).mul work).add
      (fit.time.mul ((Small.const 64).mul work))).add (.const 1)
  have run (u) : ∃ t, Exec silent (.comp (minimumCutWithRequirements_aux_prepare p) q) (E.src u) t (out u) ∧
      t.time ≤ (6*(a u).time + 52) * unitCost (a u).time + (a u).time * factor (a u).time + 1 ∧
      t.bits ≤ max (a u).bits 3 ∧ (a u).seen = 0 := by
    have hi := he u
    rw [oracle u] at hi
    obtain ⟨r, hr, rt, rb, rs⟩ := hi.simulate (le_max_right (a u).bits 3) le_rfl (le_max_left _ _)
    have pre : Short silent (a u).time (max (a u).bits 3) (E.src u) (minimumCutWithRequirements_aux_prepare p)
        (.pair (seed false) (E.src u)) (6*(a u).time+52) := by
      have count := hc u
      have size := hi.sized
      rw [pair u] at count size ⊢
      exact minimumCutWithRequirements_aux_prepareRun count size.2.1 (size.2.2.1.trans (le_max_left ..))
    obtain ⟨b, hb, bt, bb, _⟩ := pre
    exact ⟨_, .comp hb hr, Nat.add_le_add_right (Nat.add_le_add bt
      ((Nat.le_add_right ..).trans rt)) _, max_le bb rb, rs.symm.trans (noQueries hr).2⟩
  choose t exec tm bits seen using run
  have width : Small E.N E.pre (fun u ↦ (a u).bits) :=
    fit.bits.restrict fun u _ hu ↦ ⟨hu, by rw [seen]; exact Nat.zero_le _⟩
  exact ⟨_, t, exec, time.mono tm, (width.max (.const 3)).mono bits,
    width.mono fun u ↦ (he u).sized.2.2.2.2⟩
end

namespace minimumCutWithRequirements_aux_Input

def args (I : minimumCutWithRequirements_aux_Input) := Value.pair (weightedGraph I.arcs I.w) I.D.input
def pre (I : minimumCutWithRequirements_aux_Input) (B : ℕ) := I.data.width ≤ B

theorem minimumCutWithRequirements_aux_size : Time dim n := Small.base.mono fun I ↦ by unfold dim; omega

theorem minimumCutWithRequirements_aux_argsWords : Time dim fun I ↦ I.args.words := by
  have twice := minimumCutWithRequirements_aux_size.add minimumCutWithRequirements_aux_size
  have orig : Time dim fun I ↦ (graph I.arcs).words := by
    have count : Time dim (fun I ↦ I.arcs.length) :=
      Small.base.mono fun I ↦ by unfold dim; omega
    refine (((count.mul (twice.add (.const 5))).add count).add
      (.const 1)).mono fun I ↦ ?_
    apply Value.list_words (enc := @minimumCutWithRequirements_aux_num I.n)
    intro a _
    simp only [minimumCutWithRequirements_aux_num, Value.endpoints, Value.words]
    omega
  have impl : Time dim fun I ↦ (Value.ofList Value.endpoints I.D.arcs).words := by
    have count : Time dim (fun I ↦ I.D.arcs.length) :=
      Small.base.mono fun I ↦ by unfold dim; omega
    refine (((count.mul (twice.add (.const 3))).add count).add
      (.const 1)).mono fun I ↦ ?_
    apply Value.list_words (enc := @Value.endpoints I.n)
    intro a _
    simp only [Value.endpoints, Value.words]
    omega
  have line := (minimumCutWithRequirements_aux_size.add minimumCutWithRequirements_aux_size).add (.const 1)
  have wg : Time dim (fun I ↦ (weightedGraph I.arcs I.w).words) := by
    change Time dim fun I ↦ (graph I.arcs).words + (Value.rats I.w).words + 1
    simp only [Value.rats_words]
    exact (orig.add line).add (.const 1)
  have desc : Time dim (fun I ↦ I.D.input.words) := by
    simp only [Description.input, Value.words, Value.mask_words]
    exact ((((line.add line).add (.const 1)).add impl).add (.const 1))
  exact (wg.add desc).add (.const 1)

def inputEnv : Env minimumCutWithRequirements_aux_Input :=
  ⟨fun _ ↦ silent, dim, data, pre,
    (((minimumCutWithRequirements_aux_size.add (.const 2)).add (.const 1)).add
      minimumCutWithRequirements_aux_argsWords).add (.const 1),
    Small.budget fun _ _ h ↦ h⟩

theorem minimumCutWithRequirements_aux_argsWidth : Small dim pre fun I ↦ I.args.width :=
  Small.budget fun _ _ h ↦ (le_max_right ..).trans h

theorem minimumCutWithRequirements_aux_cap (I : minimumCutWithRequirements_aux_Input) (a) (ha : a ∈ I.net) :
    RationalTape.ratSize a.capacity ≤ max I.req.width 3 := by
  by_cases h : I.binary = true
  · apply le_trans _ (le_max_right ..)
    rcases I.minimumCutWithRequirements_aux_binary_iff.mp h a ha with e | e <;> rw [e] <;> decide
  · apply le_trans _ (le_max_left ..)
    have hb := (Value.list_mem (enc := minimumCutWithRequirements_aux_num) ha).2
    rw [I.minimumCutWithRequirements_aux_req, entries, ite_eq_right h]
    simp only [Value.width, minimumCutWithRequirements_aux_num] at hb ⊢
    omega

/-- The same recovery code is used for all ties, with no optimality assumption
on the mask needed to run the test. -/
abbrev Side := (I : minimumCutWithRequirements_aux_Input) × Finset (Fin (I.n + 2))
def back (r : Side) := Value.pair r.1.args (.mask r.2)

theorem minimumCutWithRequirements_aux_maskWords :
    Time (fun r : Side ↦ r.1.dim) fun r ↦ (Value.mask r.2).words := by
  simp only [Value.mask_words]
  have size := (minimumCutWithRequirements_aux_size.add (.const 2)).pull (fun r : Side ↦ r.1)
  exact (size.add size).add (.const 1)

theorem minimumCutWithRequirements_aux_maskWidth :
    Small (fun r : Side ↦ r.1.dim) (fun r ↦ r.1.pre) fun r ↦ (Value.mask r.2).width := by
  simp only [Value.mask_width]
  exact .const 0

def backEnv : Env Side :=
  ⟨fun _ ↦ silent, fun r ↦ r.1.dim, back, fun r ↦ r.1.pre,
    ((minimumCutWithRequirements_aux_argsWords.pull Sigma.fst).add
      minimumCutWithRequirements_aux_maskWords).add (.const 1),
    (minimumCutWithRequirements_aux_argsWidth.pull Sigma.fst).max minimumCutWithRequirements_aux_maskWidth⟩

theorem minimumCutWithRequirements_aux_recover : Seed.SP backEnv fun r ↦ .selection (r.1.answer r.2) := by
  have src : Seed.SP backEnv back := Seed.Run.arg _
  have d : Seed.SP backEnv (fun r ↦ r.1.D.input) := src.fst.snd
  have arcs : Seed.SP backEnv (fun r ↦ .list Value.arc r.1.D.arcs) := d.snd
  have x : Seed.SP backEnv (fun r ↦ .mask (restriction r.2)) := by
    refine d.fst.fst.len.mask fun _ l i ↦ ?_
    let idx := fun v : Steps (fun r : Side ↦ r.1.n) ↦ original v.2
    exact ((src.snd.pull l).mem (i := idx) i).iff fun v ↦ by
      rw [restriction, Finset.mem_filter]; simp [idx]
  have closed := arcs.len.all (R := fun r i ↦
      (r.1.D.arcs.get i).1 ∈ restriction r.2 → (r.1.D.arcs.get i).2 ∈ restriction r.2) fun _ l i ↦ by
    have e := (arcs.pull l).listGet (i := fun i ↦ i.2) i
    exact ((x.pull l).mem e.fst).imp ((x.pull l).mem e.snd)
  have ok : Seed.SP backEnv (fun r ↦ .bit (decide (restriction r.2 ∈ r.1.D.family))) := by
    refine ((d.fst.fst.subset x).conj ((x.disjoint d.fst.snd).conj closed)).iff fun r ↦ ?_
    simp only [Description.family, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · intro h e he
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
      exact h i
    · exact fun h i ↦ h _ (List.get_mem _ i)
  refine (ok.ite ((Seed.Run.yes _).both x) ((Seed.Run.no _).both x.len.empty)).congr fun r ↦ ?_
  unfold answer
  split <;> rfl

def total (r : Side) (a b c : Cost) :=
  let keep := Cost.step r.1.data r.1.args
  let solve := a.join { b with calls := 1 }
  (Cost.pair keep solve r.1.args (.mask r.2)).join c

theorem minimumCutWithRequirements_aux_totalTime
    {a b : minimumCutWithRequirements_aux_Input → Cost} {c : Side → Cost}
    (ha : Time dim fun I ↦ (a I).time) (hb : Time dim fun I ↦ (b I).time)
    (hc : Time backEnv.N fun r ↦ (c r).time) :
    Time backEnv.N fun r ↦ (total r (a r.1) (b r.1) (c r)).time := by
  have keep : Time dim (fun I ↦ (Cost.step I.data I.args).time) :=
    ((inputEnv.words.add minimumCutWithRequirements_aux_argsWords).add (.const 1)).pow 2
  have before := (keep.add ((ha.add hb).add (.const 1))).add (.const 1)
  have pair : Time backEnv.N (fun r ↦ (Cost.formPair r.1.args (.mask r.2)).time) :=
    ((((Small.const 1).add (minimumCutWithRequirements_aux_argsWords.pull Sigma.fst)).add
      minimumCutWithRequirements_aux_maskWords).add
      backEnv.words).pow 2
  exact (((before.pull Sigma.fst).add pair).add hc).add (.const 1)

theorem minimumCutWithRequirements_aux_totalBits
    {a b : minimumCutWithRequirements_aux_Input → Cost} {c : Side → Cost}
    (ha : Small dim pre fun I ↦ (a I).bits) (hb : Small dim pre fun I ↦ (b I).bits)
    (hc : Small backEnv.N backEnv.pre fun r ↦ (c r).bits) :
    Small backEnv.N backEnv.pre fun r ↦ (total r (a r.1) (b r.1) (c r)).bits := by
  have keep : Small dim pre (fun I ↦ (Cost.step I.data I.args).bits) :=
    inputEnv.width.max minimumCutWithRequirements_aux_argsWidth
  exact (((keep.max (ha.max hb)).pull Sigma.fst).max backEnv.width).max hc

def callCode (make recover : Code) : Code :=
  .comp (.pair (.prim .snd) (.comp make .ask)) recover

theorem minimumCutWithRequirements_aux_call {make recover : Code}
    {I : minimumCutWithRequirements_aux_Input} {Y : Finset (Fin (I.n+2))}
    {a b c : Cost} (ha : Exec silent make I.data a I.req)
    (hc : Exec silent recover (back ⟨I, Y⟩) c (.selection (I.answer Y)))
    {post : Cost → Value → Prop}
    (ok : post (total ⟨I, Y⟩ a b c) (.selection (I.answer Y))) :
    WithRequests (cutCall I.req b Y) (callCode make recover) I.data post := by
  simp only [callCode, WithRequests, RunSpec.comp, RunSpec.pair]
  refine ⟨_, I.args, Exec.prim rfl, ?_⟩
  apply Seed.quiet ha
  refine ⟨⟨_, _, rfl, rfl, rfl⟩, ?_⟩
  rintro a' y ⟨_, rfl, rfl⟩
  exact Seed.quiet hc _ ok

theorem minimumCutWithRequirements_aux_all :
    ∃ (p cut : Code) (c b : ℕ), ∀ I : minimumCutWithRequirements_aux_Input,
      (∀ a ∈ I.net, RationalTape.ratSize a.capacity ≤ (I.dim + I.data.width + 2)^b) ∧
      ∃ cost, CutRun cut I.net I.s I.t cost ∧
        ∀ Y : Finset (Fin (I.n + 2)), MinimumSourceSide I.net I.s I.t Y →
          WithRequests (cutCall I.req cost Y) p I.data fun t y ↦
          t.calls = 1 ∧ t.time ≤ (I.dim + 2)^c ∧ t.bits ≤ (I.dim + I.data.width + 2)^b ∧
            y = .selection (I.answer Y) ∧ Selection I.D.family (objective I.arcs I.w) (I.answer Y) := by
  have mk := minimumCutWithRequirements_aux_build (E := inputEnv) (J := id) rfl
  obtain ⟨make, a, ha, ta, ba, wa⟩ := minimumCutWithRequirements_aux_compile
    (x := fun I ↦ .idx (I.n + 2)) (y := args)
    (p := Seed.left) mk (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ minimumCutWithRequirements_aux_first (by omega))
  let cutEnv : Env minimumCutWithRequirements_aux_Input := ⟨fun _ ↦ silent, dim, req, pre, mk.words, wa⟩
  have solve := minimumCutWithRequirements_aux_cutProgram (E := cutEnv) (J := id) rfl
  obtain ⟨cut, b, hb, tb, bb, _⟩ := minimumCutWithRequirements_aux_compile (x := fun I ↦ .idx (I.n + 2))
    (y := fun I ↦ .pair (.pair (.bit I.binary) I.entries) (.endpoints (I.s, I.t)))
    (p := Seed.left) solve (fun _ ↦ rfl) minimumCutWithRequirements_aux_req
    (fun _ ↦ minimumCutWithRequirements_aux_first (by omega))
  obtain ⟨recover, c, hc, tc, bc, _⟩ := minimumCutWithRequirements_aux_compile (x := fun r ↦ r.1.args)
    (y := fun r ↦ .mask r.2) (p := Seed.right.comp (.prim .len))
    minimumCutWithRequirements_aux_recover (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ minimumCutWithRequirements_aux_length (by omega))
  obtain ⟨k, ht⟩ := (minimumCutWithRequirements_aux_totalTime (a := a) (b := b) (c := c) ta tb tc).bound
  have bits := minimumCutWithRequirements_aux_totalBits (a := a) (b := b) (c := c) ba bb bc
  obtain ⟨d, hw⟩ := bits.max ((wa.max (.const 3)).pull (fun r : Side ↦ r.1))
  refine ⟨callCode make recover, cut, k, d, fun I ↦
    ⟨?_, b I, ⟨I.chosen, hb I, I.minimumCutWithRequirements_aux_opt⟩,
    fun Y hY ↦ ?_⟩⟩
  · intro e he
    exact (I.minimumCutWithRequirements_aux_cap e he).trans
      ((le_max_right ..).trans (hw ⟨I, ∅⟩ I.data.width le_rfl))
  · apply minimumCutWithRequirements_aux_call (ha I) (hc ⟨I, Y⟩)
    refine ⟨?_, ht ⟨I, Y⟩, (le_max_left ..).trans (hw ⟨I, Y⟩ I.data.width le_rfl), rfl,
      I.minimumCutWithRequirements_aux_select Y hY⟩
    simp [total, Cost.pair, Cost.join, Cost.step, (Seed.noQueries (ha I)).1,
      (Seed.noQueries (hc ⟨I, Y⟩)).1]

end minimumCutWithRequirements_aux_Input
/-- Lemma 5.2 (Minimum cut with inclusions, exclusions, and implications).
One directed cut represents (5.1) up to a constant on every feasible side and
separates all violations. Integral data give integral capacities. Every minimum
source side yields an optimum or certifies infeasibility. The time and register
bounds include construction, minimum cut and recovery. -/
theorem minimumCutWithRequirements :
    ∃ (p cut : Code) (c b : ℕ), ∀ (n : ℕ) (arcs : List (Cuts.Arc n)) (w : Fin n → ℚ)
      (D : Description n),
      -- The input index is positive even when n = 0. Terminals have indices n and n+1.
      let x := Value.pair (.idx (n + 2)) (.pair (Cuts.weightedGraph arcs w) D.input)
      -- The two lists count capacitated arcs and implications separately.
      let s := 2 + n + arcs.length + D.arcs.length
      let source := (Fin.last n).castSucc
      let sink := Fin.last (n + 1)
      ∃ network, Cuts.Augmented arcs D source sink network ∧
        Cuts.Represents arcs w D source network ∧
        -- Bound mathematical capacities even when their encoding uses bits.
        (∀ a ∈ network, RationalTape.ratSize a.capacity ≤ (s + x.width) ^ b) ∧
        let request := Cuts.cutRequest network source sink
        ∃ cost, Cuts.CutRun cut network source sink cost ∧
          ∀ Y, Cuts.MinimumSourceSide network source sink Y →
            WithRequests (Cuts.cutCall request cost Y) p x fun t y ↦
              t.calls = 1 ∧ t.time ≤ s ^ c ∧ t.bits ≤ (s + x.width) ^ b ∧
              let X := Cuts.restriction Y
              -- The caller must test feasibility using D. This if specifies its output.
              let answer := if X ∈ D.family then some X else none
              y = .selection answer ∧ Selection D.family (Cuts.objective arcs w) answer := by
  obtain ⟨p, cut, c, b, h⟩ := minimumCutWithRequirements_aux_Input.minimumCutWithRequirements_aux_all
  refine ⟨p, cut, c, b, fun n arcs w D ↦ ?_⟩
  let I : minimumCutWithRequirements_aux_Input := ⟨n, arcs, w, D⟩
  obtain ⟨bound, cost, run, reply⟩ := h I
  intro x s source sink
  have hs : I.dim + 2 = s := by simp [I, minimumCutWithRequirements_aux_Input.dim, s]; omega
  have hb : I.dim + I.data.width + 2 = s + x.width := by
    change I.dim + x.width + 2 = _
    omega
  rw [hb] at bound
  refine ⟨I.net, I.minimumCutWithRequirements_aux_augmented, I.minimumCutWithRequirements_aux_rep,
    bound, cost, run, fun Y hY ↦ ?_⟩
  have hr := reply Y hY
  rw [hs, hb] at hr
  exact hr

end GroupOptimization.CongruencySubmodular
