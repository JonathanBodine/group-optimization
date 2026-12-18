import GroupOptimization.GroupConstrainedIP.ConfiningPackingGains
import GroupOptimization.GroupConstrainedIP.Lemmas.PackingsAndVertexLengths
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassTable
import Challenges.GroupConstrainedIP.NetworkData

/-!
# Theorem 8.1. Packings or vertex lengths
-/

noncomputable section

namespace GroupOptimization

namespace Toll

open GainGraphs Finset
open scoped Classical

universe u v w

variable {V : Type u} {E : Type v} {G : Type w} [AddCommGroup G]

/-- For every representative r in Theorem 8.1, some packing in S has gain in r + H. -/
def Full (D : GainMultidigraph V E G) (H : AddSubgroup G) (S : Finset E) :=
  ∀ r, ∃ P : CyclePacking D, P.totalGain - r ∈ H ∧ ∀ e ∈ uses P, e ∈ S

variable [Fintype V]

/-- Alternative (ii) of Theorem 8.1 charges repeated arcs repeatedly. Maximality of L is imposed
separately by IsCoatom. -/
def Lengths (D : GainMultidigraph V E G) (H : AddSubgroup G) (c : E → ℚ) (a : ℚ)
    (b : ℕ) (L : AddSubgroup G) (y : V → ℚ) : Prop :=
  H ≤ L ∧ L ≠ ⊤ ∧ ChargesWalks D c a b L y

end Toll

namespace NetworkOpt

/-- Theorem 8.1 supplies a directed multigraph, costs, scale and subgroup. -/
structure Test (G : Type*) [AddCommGroup G] (n e : ℕ) extends PricedGraph G n e where
  a : ℚ
  H : AddSubgroup G

end NetworkOpt

namespace GroupConstrainedIP

open GroupSFM.Machine NetworkOpt IP

/-- Theorem 8.1 appends the numerator and positive denominator of the scale and the mask of H to
the labelled graph. -/
def tollInput {G : Type} [AddCommGroup G] {n e k : ℕ} (g : Fin k ≃ G)
    (T : Test G n e) (u : ℤ) (v : ℕ) : Value :=
  .pair (.pricedGraph g T.toPricedGraph)
    (.pair (.pair (.rat u) (.rat v)) (subgroupInput g T.H))

/-- Theorem 8.1 (i). A false tag selects an arc mask. Count each selected arc once.
The field paired with the mask is unused. -/
def PackingReply {G : Type} [AddCommGroup G] {n e : ℕ} (T : Test G n e)
    (m factor : ℕ) (out : Value) : Prop :=
  ∃ S aux, out = .pair (.bit false) (.pair (.mask S) aux) ∧
    (∑ i ∈ S, T.price.val i) ≤ ((2^m * factor : ℕ) : ℚ) * T.a ∧ Toll.Full T.D T.H S

open GainGraphs PackingTransversals WallAccess Finset GroupSFM
open scoped Classical

/-! The two subroutines are integer programs. Keep the original program in each
call, with the arithmetic operations surrounding it compiled separately. -/

section
open Seed.Integral (Fits)
variable {Ω : Type 1} {E : Env Ω} {x : Ω → Value}

/-- A program with the discrete and rational units already prepared. -/
private def vertexLengths_aux_prog (E : Env Ω) (x : Ω → Value) :=
  ∃ p, Seed.Integral.Runs E.N E.pre (fun u ↦ .pair (Seed.seed true) (E.src u)) p x

private theorem vertexLengths_aux_from (hs : ∀ u, E.oracle u = silent) (h : SP E x) :
    vertexLengths_aux_prog E x := Seed.Integral.simulated (h.integer hs)

private def vertexLengths_aux_result (E : Env Ω) (P : Ω → Value → Prop) :=
  ∃ x, vertexLengths_aux_prog E x ∧ ∀ u, P u (x u)

private theorem vertexLengths_aux_branch {P : Ω → Value → Prop} {C : Ω → Prop} [DecidablePred C]
    (hs : ∀ u, E.oracle u = silent) (h : SP E (fun u ↦ .bit (decide (C u))))
    (yes : ∀ D : Env {u // C u}, Lift D E Subtype.val → vertexLengths_aux_result D (fun u ↦ P u.1))
    (no : ∀ D : Env {u // ¬ C u}, Lift D E Subtype.val → vertexLengths_aux_result D (fun u ↦ P u.1)) :
    vertexLengths_aux_result E P := by
  obtain ⟨a, ha, pa⟩ := yes _ (E.on_lift _)
  obtain ⟨b, hb, pb⟩ := no _ (E.on_lift _)
  let z := fun u ↦ if h : C u then a ⟨u,h⟩ else b ⟨u,h⟩
  obtain ⟨_, ht⟩ := vertexLengths_aux_from hs h
  refine ⟨z, Seed.Integral.split ht ?_ ?_, fun u ↦ ?_⟩
  · change vertexLengths_aux_prog (E.on C) (fun u ↦ z u.1)
    rwa [show (fun u : {u // C u} ↦ z u.1) = a by funext u; simp [z,u.2]]
  · change vertexLengths_aux_prog (E.on fun u ↦ ¬ C u) (fun u ↦ z u.1)
    rwa [show (fun u : {u // ¬ C u} ↦ z u.1) = b by funext u; simp [z,u.2]]
  · unfold z
    split
    · exact pa ⟨u,by assumption⟩
    · exact pb ⟨u,by assumption⟩

private theorem vertexLengths_aux_bind {P : Ω → Value → Prop} (hs : ∀ u, E.oracle u = silent)
    (h : vertexLengths_aux_prog E x)
    (body : ∀ D : Env Ω, Lift D E id → SP D x → vertexLengths_aux_result D P) :
    vertexLengths_aux_result E P := by
  obtain ⟨p, hp⟩ := h
  let D : Env Ω := ⟨E.oracle, E.N, fun u ↦ (E.src u).pair (x u), E.pre,
    (E.words.add hp.out.1).add (.const 1), E.width.max hp.out.2⟩
  have ha : SP D (fun u ↦ (E.src u).pair (x u)) := Run.arg D
  obtain ⟨y, ⟨q, hq⟩, hy⟩ := body D ⟨fun _ ↦ rfl, rfl, fun _ _ a ↦ a, ha.fst⟩ ha.snd
  obtain ⟨_, hr⟩ := vertexLengths_aux_from hs (Run.arg E)
  obtain ⟨_, hu⟩ := vertexLengths_aux_from hs ((Run.one E).both (Run.oneQ E))
  exact ⟨y, ⟨_, (hu.pair (hr.pair hp)).comp hq⟩, hy⟩

private theorem vertexLengths_aux_tab {n : Ω → ℕ} {P : Steps n → Value → Prop}
    (hs : ∀ u, E.oracle u = silent) (hn : SP E (fun u ↦ .idx (n u)))
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      vertexLengths_aux_result D P) :
    ∃ f : ∀ u, Fin (n u) → Value, vertexLengths_aux_prog E (fun u ↦ .vec (n u) (f u)) ∧
      ∀ u i, P ⟨u,i⟩ (f u i) := by
  have hi := hn.idx_time
  have hw : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    (hi.pull Sigma.fst).mono fun i ↦ i.2.isLt
  let D : Env (Steps n) := ⟨fun i ↦ E.oracle i.1, fun i ↦ E.N i.1,
    fun i ↦ .pair (E.src i.1) (.idx i.2.val), fun i ↦ E.pre i.1,
    ((E.words.pull Sigma.fst).add hw).add (.const 1), (E.width.pull Sigma.fst).max (.const 0)⟩
  have ha : SP D (fun i ↦ .pair (E.src i.1) (.idx i.2.val)) := Run.arg D
  obtain ⟨z', ⟨_, hb⟩, hP⟩ := body D ⟨fun _ ↦ rfl, rfl, fun _ _ a ↦ a, ha.fst⟩ ha.snd
  obtain ⟨_, hc⟩ := vertexLengths_aux_from hs hn
  let z := fun i : Steps n ↦ Value.pair (.pair (Seed.seed true) (E.src i.1)) (.idx i.2.val)
  have hz : Seed.Integral.Fits D.N D.pre z :=
    ⟨((((Small.const (Seed.seed true).words).add (E.words.pull Sigma.fst)).add
      (.const 1)).add hw).add (.const 1),
     ((Small.const (Seed.seed true).width).max (E.width.pull Sigma.fst)).max (.const 0)⟩
  have hu := hz.first.comp hz.first.out.first
  have hx := hz.first.comp hz.first.out.second
  obtain ⟨t, he, ht, hw'⟩ := (hu.pair (hx.pair hz.second)).comp hb
  obtain ⟨a, he', ht', hw''⟩ := hc
  have mt := Small.sum (f := fun u i ↦ (t ⟨u,i⟩).time) ht hi
  have mw := Small.sup (f := fun u i ↦ (t ⟨u,i⟩).bits) hw'
  refine ⟨fun u i ↦ z' ⟨u,i⟩, ?_, fun u i ↦ hP ⟨u,i⟩⟩
  exact ⟨_, fun u ↦ (a u).join (.many fun i ↦ t ⟨u,i⟩),
    fun u ↦ .tab (he' u) fun i ↦ he ⟨u,i⟩,
    (ht'.add (mt.add ((hi.add (.const 1)).pow 2))).add (.const 1), hw''.max mw⟩

private theorem vertexLengths_aux_call {p : ICode} {d b s : Ω → ℕ} {P : Ω → Value → Prop}
    (h : vertexLengths_aux_prog E x)
    (run : ∀ u, Runs p (d u) (b u) (s u) (x u) (P u))
    (ht : ∀ u, (s u + 2) ^ d u ≤ E.N u)
    (hw : ∀ u B, E.pre u B → (s u + (x u).width + 2) ^ b u ≤ B) :
    vertexLengths_aux_result E (fun u a ↦ P u a ∧ a.words ≤ (s u + 2) ^ d u ∧
      a.width ≤ (s u + (x u).width + 2) ^ b u) := by
  obtain ⟨_, hx⟩ := h
  unfold Runs at run
  choose t y he _ ht' hw' hp using run
  simp only [one_mul] at ht' hw'
  refine ⟨y, ⟨_, hx.comp (q := p) ⟨t, he, Small.base.mono fun u ↦ (ht' u).trans (ht u),
    Small.budget fun u B hB ↦ (hw' u).trans (hw u B hB)⟩⟩, fun u ↦ ?_⟩
  have hh := Seed.Euclidean.integer_sized (he u)
  exact ⟨hp u, hh.2.2.2.1.trans (ht' u), hh.2.2.2.2.trans (hw' u)⟩

end

/-! Passing to a quotient preserves arc indices, costs and vertex sets.
In particular the list from Claim 8.A has the same encoding in Lemma 8.2. -/

section
variable {G : Type} [AddCommGroup G] {n e k m κ : ℕ}

private def vertexLengths_aux_alive (P : PricedGraph G n e) (L : AddSubgroup G)
    (κ : ℕ) (S : Finset (Fin e)) :=
  ∀ X : Finset (Fin n), X.card ≤ κ → ∃ C : SimpleCycle P.D,
    C.gain ∉ L ∧ Disjoint C.verts X ∧ ∀ i ∈ C.arcs, i ∈ S

private def vertexLengths_aux_quot (P : PricedGraph G n e) (L : AddSubgroup G) :
    PricedGraph (G ⧸ L) n e :=
  ⟨PackingTransversals.reweight P.D (QuotientAddGroup.mk' L ∘ P.D.gain), P.price⟩

private theorem vertexLengths_aux_relabel (P : PricedGraph G n e) (L : AddSubgroup G)
    (a : ℚ) (B : ℕ) (U : CycleList P.D) (h : Light P L a B U) :
    ∃ R : CycleList (vertexLengths_aux_quot P L).D, R.count = U.count ∧ cyclesInput R = cyclesInput U ∧
      Light (vertexLengths_aux_quot P L) ⊥ a B R := by
  let f : ArcRelabel P.D (vertexLengths_aux_quot P L).D := toWeights (D := P.D) (QuotientAddGroup.mk' L ∘ P.D.gain)
  have arcs (C : SimpleCycle P.D) : (f.cycle C).arcs = C.arcs := List.map_id _
  refine ⟨⟨U.count, fun i ↦ f.cycle (U.C i), U.mass⟩, rfl, ?_, fun i ↦ ?_, h.2.1, ?_⟩
  · simp only [cyclesInput, arcs]
  · have gain : (f.cycle (U.C i)).gain = QuotientAddGroup.mk' L (U.C i).gain :=
      f.walk_gain (QuotientAddGroup.mk' L) (fun _ ↦ rfl) _
    refine ⟨?_, ?_, (h.1 i).2.2⟩
    · change (f.cycle (U.C i)).gain ∉ (⊥ : AddSubgroup (G ⧸ L))
      rw [gain, AddSubgroup.mem_bot]
      exact fun he ↦ (h.1 i).1 ((QuotientAddGroup.eq_zero_iff _).mp he)
    · simp only [arcs]
      exact (h.1 i).2.1
  · simp only [f.cycle_verts]
    exact h.2.2

private theorem vertexLengths_aux_survives (P : PricedGraph G n e) (L : AddSubgroup G)
    {S : Finset (Fin e)} (h : ∀ X : Finset (Fin n), X.card ≤ κ →
      ∃ C : SimpleCycle (vertexLengths_aux_quot P L).D, C.gain ≠ 0 ∧ Disjoint C.verts X ∧
        ∀ i ∈ C.arcs, i ∈ S) : vertexLengths_aux_alive P L κ S := by
  intro X hx
  obtain ⟨C, hg, hd, hs⟩ := h X hx
  let f : ArcRelabel (vertexLengths_aux_quot P L).D P.D := fromWeights (D := P.D) (QuotientAddGroup.mk' L ∘ P.D.gain)
  have arcs : (f.cycle C).arcs = C.arcs := List.map_id _
  refine ⟨f.cycle C, ?_, by rwa [f.cycle_verts], by rwa [arcs]⟩
  intro hm
  apply hg
  have he : QuotientAddGroup.mk' L (f.cycle C).gain = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hm
  rw [SimpleCycle.gain, Walk.gain, arcs, map_list_sum, List.map_map] at he
  exact he

/-- A missing packing gain in the quotient gives a deletion and a proper
overgroup. Enlarging this overgroup contradicts one of the tests. -/
private theorem vertexLengths_aux_full (g : Fin k ≃ G) (P : PricedGraph G n e)
    (H : AddSubgroup G) (hk : k ≤ m) (hw : Wall.PackingGainsAfterDeletion.{0,0,0} m κ)
    (S : Finset (Fin e))
    (h : ∀ L, H ≤ L → IsCoatom L → vertexLengths_aux_alive P L κ S) : Toll.Full P.D H S := by
  let := Fintype.ofEquiv _ g
  let R := onArcs P.D S
  let μ := QuotientAddGroup.mk' H
  let Q := PackingTransversals.reweight R (μ ∘ R.gain)
  have eq : gainSpectrum Q = μ '' gainSpectrum R := by
    rw [← spectrumOn_univ, ← spectrumOn_univ (D := R)]
    exact hom_image _ _
  have full : gainSpectrum Q = Set.univ := by
    by_contra omitted
    have ge : 2 ≤ Fintype.card (G ⧸ H) := by
      by_contra! small
      have : Subsingleton (G ⧸ H) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      apply omitted
      rw [← spectrumOn_univ]
      exact Set.eq_univ_of_forall fun x ↦ (Subsingleton.elim (0 : G ⧸ H) x) ▸ zero_mem_on _
    have ord : Fintype.card G ≤ m := by rwa [← Fintype.card_congr g, Fintype.card_fin]
    have card := (Fintype.card_le_of_surjective _ (QuotientAddGroup.mk'_surjective H)).trans ord
    obtain ⟨X,N,hx,pr,spec⟩ := hw _ ge card _ _ Q omitted
    let M := N.comap μ
    have inc : H ≤ M := by
      intro x hx
      change μ x ∈ N
      rw [show μ x = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hx]
      exact N.zero_mem
    have prop : M ≠ ⊤ := by
      intro e
      apply pr
      apply top_unique
      intro x _
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H x
      exact (show y ∈ M from by rw [e]; exact AddSubgroup.mem_top _)
    let s := univ.filter fun A : AddSubgroup G ↦ A ≠ ⊤
    obtain ⟨L, le, mx⟩ := exists_le_maximal s (show M ∈ s by simp [s, prop])
    have coat : IsCoatom L := by
      refine ⟨(mem_filter.mp mx.1).2, ?_⟩
      intro A ha
      by_contra ht
      exact ha.not_ge (mx.2 (mem_filter.mpr ⟨mem_univ _, ht⟩) ha.le)
    obtain ⟨C,hg,hd,hs⟩ := h L (inc.trans le) coat X hx
    obtain ⟨Z,hv,hz⟩ := restrict_cycle S C hs
    let f := toWeights (D := R) (μ ∘ R.gain)
    have hm : (f.cycle Z).gain ∈ packingGains (Q.deleteVerts X) :=
      avoiding_cycle_gain X (f.cycle Z) (by rw [f.cycle_verts,hv]; exact hd)
    have he : (f.cycle Z).gain = μ Z.gain := f.walk_gain μ (fun _ ↦ rfl) _
    rw [spec, he, hz] at hm
    exact hg (le hm)
  intro r
  obtain ⟨a, ⟨Z, he⟩, hz⟩ := (show μ r ∈ μ '' gainSpectrum R from
    by rw [← eq, full]; exact Set.mem_univ _)
  let f : ArcRelabel R P.D := ⟨Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have same (C) : (f.cycle C).gain = C.gain :=
    f.walk_gain (AddMonoidHom.id G) (fun _ ↦ rfl) _
  let W : CyclePacking P.D := ⟨Z.cycles.map f.cycle, by
    simpa [List.pairwise_map, f.cycle_verts] using Z.disjoint⟩
  have gain : W.totalGain = a := by
    rw [← he]
    simp [CyclePacking.totalGain, W, List.map_map, Function.comp_def, same]
  refine ⟨W, gain ▸ QuotientAddGroup.eq_iff_sub_mem.mp hz, ?_⟩
  intro i hi
  obtain ⟨C, hc, h'⟩ := List.mem_flatMap.mp hi
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hc
  change i ∈ C.arcs.map Subtype.val at h'
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp h'
  exact a.property

private theorem vertexLengths_aux_cost {r : ℕ} (T : Test G n e) (h : 0 ≤ T.price.val)
    (ha : 0 < T.a) (F : ℕ) (A : Fin r → Finset (Fin e)) (hr : r ≤ 2^m)
    (hc : ∀ i, (∑ j ∈ A i, T.price.val j) ≤ F * T.a) :
    (∑ j ∈ univ.biUnion A, T.price.val j) ≤ ((2^m * F : ℕ) : ℚ) * T.a := by
  have aux (s : Finset (Fin r)) :
      (∑ j ∈ s.biUnion A, T.price.val j) ≤ ∑ i ∈ s, ∑ j ∈ A i, T.price.val j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s hi ih =>
      rw [biUnion_insert, sum_insert hi]
      apply le_trans _ (add_le_add le_rfl ih)
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ h i)
  apply (aux univ).trans
  apply (sum_le_card_nsmul _ _ _ (fun i _ ↦ hc i)).trans
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right F hr) ha.le

end

/-! Decode candidate masks by testing closure under subtraction. Remove
duplicates before filtering for maximal proper subgroups containing H. -/

section
variable {G : Type} [AddCommGroup G] {k m : ℕ} (g : Fin k ≃ G)

private theorem vertexLengths_aux_mem {L : AddSubgroup G} {i : Fin k} : i ∈ Toll.mask g L ↔ g i ∈ L := by
  simp [Toll.mask]

private theorem vertexLengths_aux_le (L H : AddSubgroup G) : Toll.mask g L ⊆ Toll.mask g H ↔ L ≤ H := by
  constructor
  · intro h a ha
    simpa [Toll.mask] using h (show g.symm a ∈ Toll.mask g L by simp [Toll.mask,ha])
  · exact fun h _ hi ↦ (vertexLengths_aux_mem g).mpr (h ((vertexLengths_aux_mem g).mp hi))

private def vertexLengths_aux_closed (S : Finset (Fin k)) : Prop :=
  g.symm 0 ∈ S ∧ ∀ i j, i ∈ S → j ∈ S → g.symm (g i - g j) ∈ S

private def vertexLengths_aux_decode (S : Finset (Fin k)) : AddSubgroup G :=
  if h : vertexLengths_aux_closed g S then
    AddSubgroup.ofSub {a | g.symm a ∈ S} ⟨0,h.1⟩ (by
      intro a ha b hb
      simpa [sub_eq_add_neg] using h.2 (g.symm a) (g.symm b) ha hb)
  else ⊥

private def vertexLengths_aux_all :=
  Search.unique (fun A B : AddSubgroup G ↦ decide (A = B))
    ((choices (List.finRange k) k).map (vertexLengths_aux_decode g))

private theorem vertexLengths_aux_covers (L : AddSubgroup G) : L ∈ vertexLengths_aux_all g := by
  have h : vertexLengths_aux_closed g (Toll.mask g L) := by
    simp only [vertexLengths_aux_closed,vertexLengths_aux_mem,g.apply_symm_apply]
    exact ⟨L.zero_mem, fun _ _ hi hj ↦ L.sub_mem hi hj⟩
  have eq : vertexLengths_aux_decode g (Toll.mask g L) = L := by
    ext a
    rw [vertexLengths_aux_decode,dite_eq_left h]
    change g.symm a ∈ Toll.mask g L ↔ _
    simp [Toll.mask]
  have hc := mem_choices (vs := List.finRange k) (fun _ ↦ List.mem_finRange _)
    (show (Toll.mask g L).card ≤ k from (card_le_univ _).trans (Fintype.card_fin k).le)
  obtain ⟨y, hy, he⟩ := Search.unique_rep (fun A B : AddSubgroup G ↦ decide (A = B))
    id (by simp) _ (List.mem_map.mpr ⟨_, hc, eq⟩)
  exact (show y = L from he) ▸ hy

private def vertexLengths_aux_tests (H : AddSubgroup G) :=
  (vertexLengths_aux_all g).filter fun L ↦ decide (H ≤ L ∧ IsCoatom L)

private theorem vertexLengths_aux_testSpec (H L : AddSubgroup G) :
    L ∈ vertexLengths_aux_tests g H ↔ H ≤ L ∧ IsCoatom L := by
  simp [vertexLengths_aux_tests,vertexLengths_aux_covers]

private theorem vertexLengths_aux_numTests (H : AddSubgroup G) (hk : k ≤ m) :
    (vertexLengths_aux_tests g H).length ≤ 2^m := by
  have hn : (vertexLengths_aux_all g).Nodup := by
    simpa [vertexLengths_aux_all] using Search.nodup_unique (fun A B : AddSubgroup G ↦ decide (A = B))
      id (by simp) ((choices (List.finRange k) k).map (vertexLengths_aux_decode g))
  have hi : Function.Injective (Toll.mask g) := fun A B h ↦
    le_antisymm ((vertexLengths_aux_le g A B).mp h.le) ((vertexLengths_aux_le g B A).mp h.ge)
  have hh := List.toFinset_card_of_nodup (hn.map hi)
  have ht := card_le_univ ((vertexLengths_aux_all g).map (Toll.mask g)).toFinset
  rw [hh, List.length_map, Fintype.card_finset, Fintype.card_fin] at ht
  exact (List.length_filter_le _ _).trans (ht.trans (Nat.pow_le_pow_right (by decide) hk))

private theorem vertexLengths_aux_coat (L : AddSubgroup G) :
    IsCoatom L ↔ L ≠ ⊤ ∧ ∀ i, L ≤ (vertexLengths_aux_all g).get i →
      (vertexLengths_aux_all g).get i ≠ ⊤ → (vertexLengths_aux_all g).get i ≤ L := by
  constructor
  · refine fun h ↦ ⟨h.1,fun i hl hp ↦ ?_⟩
    exact by_contra fun ht ↦ hp (h.2 _ (lt_of_le_not_ge hl ht))
  · rintro ⟨h,hu⟩
    refine ⟨h,fun R hR ↦ ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (vertexLengths_aux_covers g R)
    exact by_contra fun hn ↦ hR.not_ge (hu i hR.le hn)
end

section
variable {Ω : Type 1} {E : Env Ω} {k : Ω → ℕ}
  {G : Ω → Type} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (k u) ≃ G u}
  {H L : ∀ u, AddSubgroup (G u)}

private theorem vertexLengths_aux_decodeProgram {S : ∀ u, Finset (Fin (k u))}
    (ht : SP E (fun u ↦ .group (g u))) (hs : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ subgroupInput (g u) (vertexLengths_aux_decode (g u) (S u))) := by
  let R := fun u (i j : Fin (k u)) ↦ i ∈ S u → j ∈ S u →
    (g u).symm (g u i - g u j) ∈ S u
  have test : SP E (fun u ↦ .bit (decide (vertexLengths_aux_closed (g u) (S u)))) := by
    refine ((hs.mem ht.fst).conj (hs.len.all (R := fun u i ↦ ∀ j, R u i j) fun D l hi ↦ ?_)).iff
      (fun _ ↦ Iff.rfl)
    refine (hs.len.pull l).all (R := fun i j ↦ R i.1 i.2 j) fun F r hj ↦ ?_
    have hm := hs.pull (r.trans l)
    have tg := ht.pull (r.trans l)
    have hi' := hi.pull r
    have sub := tg.groupSub (a := fun i ↦ g i.1.1 i.1.2) (b := fun i ↦ g i.1.1 i.2)
      (hi'.congr fun _ ↦ by simp [Value.element]) (hj.congr fun _ ↦ by simp [Value.element])
    exact (hm.mem hi').imp ((hm.mem hj).imp (hm.mem sub))
  have hb : SP E (fun u ↦ .mask (Toll.mask (g u) ⊥)) := by
    refine hs.len.mask fun D l hi ↦ ?_
    refine (hi.eqFin (ht.fst.pull l)).iff fun i ↦ ?_
    simp [Toll.mask,Equiv.eq_symm_apply]
  refine (test.ite hs hb).congr fun u ↦ ?_
  split
  · rename_i h
    apply congrArg Value.mask
    ext i
    rw [vertexLengths_aux_mem,vertexLengths_aux_decode,dite_eq_left h]
    change _ ↔ (g u).symm (g u i) ∈ S u
    simp
  · rename_i h
    rw [vertexLengths_aux_decode,dite_eq_right h]
    rfl

private theorem vertexLengths_aux_leProgram (h : SP E (fun u ↦ subgroupInput (g u) (H u)))
    (l : SP E (fun u ↦ subgroupInput (g u) (L u))) :
    SP E (fun u ↦ .bit (decide (H u ≤ L u))) :=
  (h.subset l).iff fun _ ↦ vertexLengths_aux_le ..

private theorem vertexLengths_aux_properProgram (h : SP E (fun u ↦ subgroupInput (g u) (H u))) :
    SP E (fun u ↦ .bit (decide (H u ≠ ⊤))) := by
  have top : SP E (fun u ↦ subgroupInput (g u) ⊤) :=
    h.len.univ.congr fun u ↦ by simp [subgroupInput,Toll.mask]
  exact (vertexLengths_aux_leProgram top h).neg.iff fun _ ↦ by simp

private theorem vertexLengths_aux_coatProgram
    (ha : SP E (fun u ↦ .list (subgroupInput (g u)) (vertexLengths_aux_all (g u))))
    (hl : SP E (fun u ↦ subgroupInput (g u) (L u))) :
    SP E (fun u ↦ .bit (decide (IsCoatom (L u)))) := by
  let R := fun u (i : Fin (vertexLengths_aux_all (g u)).length) ↦ L u ≤ (vertexLengths_aux_all (g u)).get i →
    (vertexLengths_aux_all (g u)).get i ≠ ⊤ → (vertexLengths_aux_all (g u)).get i ≤ L u
  have h : SP E (fun u ↦ .bit (decide (∀ i, R u i))) := by
    refine ha.len.all (R := R) fun D l hi ↦ ?_
    have hr := (ha.pull l).listGet (i := fun i ↦ i.2) hi
    exact (vertexLengths_aux_leProgram (hl.pull l) hr).imp
      ((vertexLengths_aux_properProgram hr).imp (vertexLengths_aux_leProgram hr (hl.pull l)))
  exact ((vertexLengths_aux_properProgram hl).conj h).iff fun _ ↦ (vertexLengths_aux_coat _ _).symm

private theorem vertexLengths_aux_testsProgram (hs : ∀ u, E.oracle u = silent)
    (ht : SP E (fun u ↦ .group (g u))) (hh : SP E (fun u ↦ subgroupInput (g u) (H u)))
    (size : Time E.N (fun u ↦ (k u + 1) ^ k u)) :
    ISP E (fun u ↦ .list (subgroupInput (g u)) (vertexLengths_aux_tests (g u) (H u))) := by
  have candidates := ht.snd.len.choicesList ht.snd.len size
  have mapped := candidates.listMap (B := fun u ↦ AddSubgroup (G u))
    (d := fun u ↦ subgroupInput (g u)) (f := fun u ↦ vertexLengths_aux_decode (g u))
    fun _ l h ↦ vertexLengths_aux_decodeProgram (ht.pull l) h
  have cmp : Comparison E (fun u ↦ subgroupInput (g u))
      (fun _ a b ↦ decide (a = b)) := by
    intro _ _ _ l a b ha hb
    exact (((vertexLengths_aux_leProgram ha hb).conj (vertexLengths_aux_leProgram hb ha)).iff
      fun _ ↦ le_antisymm_iff.symm).integer (l.silent hs)
  have all := cmp.uniqueList hs mapped
  refine all.share hs fun D l ha ↦ ?_
  refine ISP.filter ha (l.silent hs) fun F r a he ↦ ?_
  exact ((vertexLengths_aux_leProgram (hh.pull (r.trans l)) he).conj
    (vertexLengths_aux_coatProgram (ha.pull r) he)).integer ((r.trans l).silent hs)

end

/-! Compute quotient indices by retaining one representative for each coset. -/

section
variable {k : ℕ} {G : Type} [AddCommGroup G] (g : Fin k ≃ G) (L : AddSubgroup G)

private def vertexLengths_aux_same (x y : G) := decide (x - y ∈ L)
private def vertexLengths_aux_reps := Search.unique (vertexLengths_aux_same L) (List.ofFn g)

private theorem vertexLengths_aux_eq (x y : G) :
    vertexLengths_aux_same L x y ↔ QuotientAddGroup.mk' L x = QuotientAddGroup.mk' L y := by
  rw [vertexLengths_aux_same, decide_eq_true_eq]
  exact QuotientAddGroup.eq_iff_sub_mem.symm

private def vertexLengths_aux_numbering : Fin (vertexLengths_aux_reps g L).length ≃ (G ⧸ L) :=
  Equiv.ofBijective (fun i ↦ QuotientAddGroup.mk' L ((vertexLengths_aux_reps g L).get i)) (by
    let μ := QuotientAddGroup.mk' L
    constructor
    · have hn : ((vertexLengths_aux_reps g L).map μ).Nodup :=
        Search.nodup_unique _ _ (vertexLengths_aux_eq L) _
      intro i j h
      let f : Fin (vertexLengths_aux_reps g L).length → Fin ((vertexLengths_aux_reps g L).map μ).length :=
        fun i ↦ ⟨i,by simp⟩
      have he : f i = f j := hn.get_inj_iff.mp (by simpa [f,μ] using h)
      have hf := congrArg Fin.val he
      exact Fin.ext hf
    · intro z
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective L z
      obtain ⟨y,hy,he⟩ := Search.unique_rep _ _ (vertexLengths_aux_eq L) (List.ofFn g)
        (List.mem_ofFn.mpr (g.surjective x))
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
      exact ⟨i,he⟩)

private theorem vertexLengths_aux_order : (vertexLengths_aux_reps g L).length ≤ k := by
  have h := Fintype.card_le_of_surjective
    (fun i : Fin k ↦ (vertexLengths_aux_numbering g L).symm (QuotientAddGroup.mk' L (g i)))
    ((vertexLengths_aux_numbering g L).symm.surjective.comp
      ((QuotientAddGroup.mk'_surjective L).comp g.surjective))
  simpa using h
end

section
variable {Ω : Type 1} {E : Env Ω} {k n e : Ω → ℕ}
  {G : Ω → Type} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (k u) ≃ G u}
  {L : ∀ u, AddSubgroup (G u)} {P : ∀ u, PricedGraph (G u) (n u) (e u)}

private theorem vertexLengths_aux_group (h : SP E (fun u ↦ .pricedGraph (g u) (P u))) :
    SP E (fun u ↦ .group (g u)) := by
  let j := fun u ↦ (⟨0, ((g u).symm 0).pos⟩ : Fin (k u))
  let A : ∀ u, Labelling (e u) := fun u ↦
    ⟨k u, G u, inferInstance, g u, (P u).D.gain, g u (j u)⟩
  have hz : SP E (fun u ↦ .element (g u) (g u (j u))) :=
    (Run.zero E).congr fun _ ↦ by simp [Value.element,j]
  exact Run.labellingGroup (L := A) (h.snd.snd.snd.fst.both (h.snd.snd.snd.snd.both hz))

private theorem vertexLengths_aux_compare (ht : SP E (fun u ↦ .group (g u)))
    (hl : SP E (fun u ↦ subgroupInput (g u) (L u))) (hs : ∀ u, E.oracle u = silent) :
    Comparison E (fun u ↦ Value.element (g u)) (fun u ↦ vertexLengths_aux_same (L u)) := by
  intro _ F _ l a b ha hb
  have hc := (ht.pull l).groupSub ha hb
  exact (((hl.pull l).mem hc).iff (B := fun i ↦ a i - b i ∈ L _)
    (fun _ ↦ by simp [Toll.mask])).integer (l.silent hs)

private theorem vertexLengths_aux_index {x : ∀ u, G u} (ht : SP E (fun u ↦ .group (g u)))
    (hl : SP E (fun u ↦ subgroupInput (g u) (L u))) (hs : ∀ u, E.oracle u = silent)
    (hr : SP E (fun u ↦ .list (Value.element (g u)) (vertexLengths_aux_reps (g u) (L u))))
    (hx : SP E (fun u ↦ .element (g u) (x u))) :
    ISP E (fun u ↦ .element (vertexLengths_aux_numbering (g u) (L u)) (QuotientAddGroup.mk' (L u) (x u))) := by
  refine ISP.locate hs hr.len fun F l hi ↦ ?_
  have hc := vertexLengths_aux_compare ht hl hs l _ _ (hx.pull l)
    ((hr.pull l).listGet (i := fun i ↦ i.2) hi)
  exact hc.congr fun i ↦ by
    apply congrArg Value.bit
    rw [Bool.eq_iff_iff, decide_eq_true_eq, vertexLengths_aux_eq, Equiv.eq_symm_apply]
    exact eq_comm

private theorem vertexLengths_aux_quotProgram (hp : SP E (fun u ↦ .pricedGraph (g u) (P u)))
    (hl : SP E (fun u ↦ subgroupInput (g u) (L u))) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ .pricedGraph (vertexLengths_aux_numbering (g u) (L u)) (vertexLengths_aux_quot (P u) (L u))) := by
  have ht := vertexLengths_aux_group hp
  have he : SP E (fun u ↦ .list (Value.element (g u)) (List.ofFn (g u))) := by
    have hv : SP E (fun u ↦ .vec (k u) fun j ↦ .element (g u) (g u j)) :=
      ht.snd.len.vec fun _ _ hj ↦ hj.congr fun _ ↦ by simp [Value.element]
    exact hv.congr fun u ↦ by rw [Value.list_fn]
  have rep := (vertexLengths_aux_compare ht hl hs).uniqueList hs he
  refine rep.share hs fun D l hr ↦ ?_
  have hd := l.silent hs
  have base := hp.pull l
  refine (base.fst.integer hd).pair ((base.snd.fst.integer hd).pair
    ((base.snd.snd.fst.integer hd).pair (ISP.pair ?_ ?_)))
  · refine (hr.len.integer hd).vec fun F r hi ↦ ?_
    have ha := (hr.pull r).listGet (i := fun i ↦ i.2) hi
    refine ((hr.len.pull r).integer (r.silent hd)).vec fun U t hj ↦ ?_
    have z := t.trans r
    have hc := (hr.pull z).listGet (i := fun j ↦ j.2) hj
    have hsum := (ht.pull (z.trans l)).plus (ha.pull t) hc
    exact (vertexLengths_aux_index (ht.pull (z.trans l)) (hl.pull (z.trans l)) (z.silent hd)
      (hr.pull z) hsum).congr fun _ ↦ by rw [map_add]; rfl
  · have hg := base.snd.snd.snd.snd
    refine (hg.len.integer hd).vec fun F r hi ↦ ?_
    exact vertexLengths_aux_index (ht.pull (r.trans l)) (hl.pull (r.trans l)) (r.silent hd)
      (hr.pull r) ((hg.pull r).get (i := fun i ↦ i.2) hi)

end

/-! A common size for the two calls. The list length is bounded by the time
of the first call and its register width by that call's width bound. -/

private structure vertexLengths_aux_data where
  m : ℕ
  κ : ℕ
  hm : 2 ≤ m
  wall : Wall.PackingGainsAfterDeletion.{0,0,0} m κ
  n : ℕ
  e : ℕ
  k : ℕ
  G : Type
  [add : AddCommGroup G]
  g : Fin k ≃ G
  T : Test G n e
  u : ℤ
  v : ℕ
  small : k ≤ m
  nn : 0 ≤ T.price.val
  pos : 0 < T.a
  den : 0 < v
  scale : (u : ℚ) / v = T.a

attribute [local instance] vertexLengths_aux_data.add

private def vertexLengths_aux_raw (I : vertexLengths_aux_data) := tollInput I.g I.T I.u I.v
private def vertexLengths_aux_input (I : vertexLengths_aux_data) := packingInput I.m I.κ (vertexLengths_aux_raw I)
private def vertexLengths_aux_scale (I : vertexLengths_aux_data) : Fractions 1 :=
  ⟨fun _ ↦ I.u, fun _ ↦ I.v, fun _ ↦ I.den⟩
private def vertexLengths_aux_testIn (I : vertexLengths_aux_data) (L : AddSubgroup I.G) :=
  packingInput I.m I.κ (.pair (.pricedGraph I.g I.T.toPricedGraph)
    (.pair (.fractions (vertexLengths_aux_scale I)) (.pair (subgroupInput I.g I.T.H) (subgroupInput I.g L))))
private def vertexLengths_aux_testOut (I : vertexLengths_aux_data) (L : AddSubgroup I.G) (out : Value) :=
  (∃ y : Fractions I.n, out = .pair (.bit true) (.fractions y) ∧
    Charges I.T.toPricedGraph I.T.a L (Ξ₂ I.m I.κ) y.val) ∨
  ∃ U : CycleList I.T.D, out = .pair (.bit false) (cyclesInput U) ∧
    Light I.T.toPricedGraph L I.T.a (Ξ₂ I.m I.κ) U

private def vertexLengths_aux_roundIn (I : vertexLengths_aux_data) (L : AddSubgroup I.G) (U : CycleList I.T.D) :=
  packingInput I.m I.κ (.pair (.pricedGraph (vertexLengths_aux_numbering I.g L) (vertexLengths_aux_quot I.T.toPricedGraph L))
    (.pair (.fractions (vertexLengths_aux_scale I)) (cyclesInput U)))

private def vertexLengths_aux_roundOut (I : vertexLengths_aux_data) (L : AddSubgroup I.G) (out : Value) :=
  ∃ S : Finset (Fin I.e), out = .mask S ∧
    (∑ j ∈ S, I.T.price.val j) ≤ Ξ₁ I.m I.κ * I.T.a ∧
    vertexLengths_aux_alive I.T.toPricedGraph L I.κ S

private structure vertexLengths_aux_routines where
  testCode : ICode
  roundCode : ICode
  t : ℕ × ℕ → ℕ
  b : ℕ × ℕ → ℕ
  r : ℕ × ℕ → ℕ
  w : ℕ × ℕ → ℕ
  ct : Computable t
  cb : Computable b
  cr : Computable r
  cw : Computable w
  test : ∀ (I : vertexLengths_aux_data) (L : AddSubgroup I.G), I.T.H ≤ L → IsCoatom L →
    Runs testCode (t (I.m,I.κ)) (b (I.m,I.κ)) (I.n+I.e+I.k)
      (vertexLengths_aux_testIn I L) (vertexLengths_aux_testOut I L)
  round : ∀ (I : vertexLengths_aux_data) (L : AddSubgroup I.G) (U : CycleList I.T.D),
    Light I.T.toPricedGraph L I.T.a (Ξ₂ I.m I.κ) U →
    Runs roundCode (r (I.m,I.κ)) (w (I.m,I.κ)) (I.n+I.e+U.count)
      (vertexLengths_aux_roundIn I L U) (vertexLengths_aux_roundOut I L)

private theorem vertexLengths_aux_routinesExist : Nonempty vertexLengths_aux_routines := by
  obtain ⟨p,t,b,ct,cb,test⟩ := testForFixedSubgroup
  obtain ⟨q,r,w,cr,cw,round⟩ := roundingCycles
  refine ⟨⟨p,q,t,b,r,w,ct,cb,cr,cw,?_,?_⟩⟩
  · intro I L hL hc
    have sc : (vertexLengths_aux_scale I).val 0 = I.T.a := I.scale
    have run := test I.m I.κ I.hm I.wall I.G I.g I.T.toPricedGraph (vertexLengths_aux_scale I) I.T.H L
      I.small hL hc I.nn (sc.symm ▸ I.pos)
    dsimp only at run
    rw [sc] at run
    exact run
  · intro I L U hU
    obtain ⟨R,hr,hs,hl⟩ := vertexLengths_aux_relabel _ _ _ _ _ hU
    have sc : (vertexLengths_aux_scale I).val 0 = I.T.a := I.scale
    have run := round I.m I.κ I.hm I.wall _ (vertexLengths_aux_numbering I.g L)
      (vertexLengths_aux_quot I.T.toPricedGraph L) (vertexLengths_aux_scale I) R ((vertexLengths_aux_order _ _).trans I.small)
      I.nn (sc.symm ▸ I.pos) (by rw [sc]; exact hl)
    dsimp only at run
    rw [sc,hr,hs] at run
    obtain ⟨c,o,he,hz,ht,hw,S,ho,cost,ha⟩ := run
    exact ⟨c,o,he,hz,ht,hw,S,ho,cost,vertexLengths_aux_survives _ _ ha⟩

private def vertexLengths_aux_first (A : vertexLengths_aux_routines) (j : ℕ × ℕ) :=
  (j.1+j.2+2) * (j.1+A.t j+A.b j+1)

private def vertexLengths_aux_degree (A : vertexLengths_aux_routines) (j : ℕ × ℕ) :=
  (vertexLengths_aux_first A j + 2) * (A.r j + A.w j + 1)

private theorem vertexLengths_aux_computable (A : vertexLengths_aux_routines) : Computable (vertexLengths_aux_degree A) := by
  have h : Computable (vertexLengths_aux_first A) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp Computable.fst Computable.snd)
        (Computable.const 2))
      (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp Computable.fst A.ct) A.cb) (Computable.const 1))
  exact Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp h (Computable.const 2))
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp A.cr A.cw) (Computable.const 1))

private def vertexLengths_aux_cap (A : vertexLengths_aux_routines) (I : vertexLengths_aux_data) (z : ℕ) :=
  (I.n+I.e+z+2) ^ vertexLengths_aux_first A (I.m,I.κ)

private def vertexLengths_aux_limit (A : vertexLengths_aux_routines) (I : vertexLengths_aux_data) (z : ℕ) :=
  (I.n+I.e+z+2) ^ vertexLengths_aux_degree A (I.m,I.κ)

private theorem vertexLengths_aux_bound₁ (A : vertexLengths_aux_routines) (I : vertexLengths_aux_data) (z : ℕ) :
    let j := (I.m,I.κ)
    let c := vertexLengths_aux_cap A I z
    I.n+I.e+z+I.m+I.κ+2 ≤ c ∧ (I.k+1)^I.k ≤ c ∧
      (I.n+I.e+I.k+2)^(A.t j) ≤ c ∧ (I.n+I.e+I.k+z+2)^(A.b j) ≤ c := by
  intro j c
  let x := I.n+I.e+z+2
  let y := x ^ (I.m+I.κ+2)
  have hx : 2 ≤ x := by unfold x; omega
  have hy : x + (I.m+I.κ) ≤ y := by
    have p := (Nat.lt_two_pow_self (n := I.m+I.κ+1)).le.trans (Nat.pow_le_pow_left hx _)
    unfold y
    rw [pow_succ]
    nlinarith
  have aux (v d : ℕ) (hv : v ≤ y) (hd : d ≤ I.m+A.t j+A.b j+1) : v ^ d ≤ c := by
    unfold c vertexLengths_aux_cap vertexLengths_aux_first
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hv _).trans (Nat.pow_le_pow_right (by omega) hd)
  unfold x at hy
  have hk := I.small
  refine ⟨?_, aux _ _ (by omega) (by omega), aux _ _ (by omega) (by omega),
    aux _ _ (by omega) (by omega)⟩
  simpa using aux (I.n+I.e+z+I.m+I.κ+2) 1 (by omega) (by omega)

private theorem vertexLengths_aux_bound₂ (A : vertexLengths_aux_routines) (I : vertexLengths_aux_data) (z : ℕ)
    {v d : ℕ} (hv : v ≤ 4 * vertexLengths_aux_cap A I z) (hd : d ≤ A.r (I.m,I.κ) + A.w (I.m,I.κ) + 1) :
    v^d ≤ vertexLengths_aux_limit A I z := by
  have hx : 2 ≤ I.n+I.e+z+2 := by omega
  unfold vertexLengths_aux_limit vertexLengths_aux_degree
  rw [pow_mul, pow_add _ (vertexLengths_aux_first A (I.m,I.κ)) 2, mul_comm (_ ^ vertexLengths_aux_first A (I.m,I.κ))]
  have pos : 0 < I.n+I.e+z+2 := by omega
  have le : v ≤ (I.n+I.e+z+2)^2 * vertexLengths_aux_cap A I z :=
    hv.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx 2))
  exact (Nat.pow_le_pow_left le _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (pow_pos pos _) (pow_pos pos _)) hd)

private theorem vertexLengths_aux_large (A : vertexLengths_aux_routines) (I : vertexLengths_aux_data) (z : ℕ) :
    vertexLengths_aux_cap A I z ≤ vertexLengths_aux_limit A I z := by
  simpa using vertexLengths_aux_bound₂ A I z (v := vertexLengths_aux_cap A I z) (d := 1) (by omega) (by omega)

private theorem vertexLengths_aux_width (I : vertexLengths_aux_data) (L : AddSubgroup I.G) :
    (vertexLengths_aux_testIn I L).width = (vertexLengths_aux_raw I).width := by
  simp [vertexLengths_aux_testIn,packingInput,vertexLengths_aux_raw,tollInput,subgroupInput,Value.fractions,
    Value.integerVector,Value.rats,Value.width,vertexLengths_aux_scale,Finset.univ_unique]

private theorem vertexLengths_aux_roundWidth (I : vertexLengths_aux_data) (L : AddSubgroup I.G) (U : CycleList I.T.D) :
    (vertexLengths_aux_roundIn I L U).width ≤ max (vertexLengths_aux_raw I).width (cyclesInput U).width := by
  simp [vertexLengths_aux_roundIn,packingInput,vertexLengths_aux_raw,tollInput,subgroupInput,Value.fractions,
    Value.integerVector,Value.rats,Value.width,vertexLengths_aux_scale,Finset.univ_unique,
    Value.pricedGraph,Value.edgeData,Value.fixedTable,Value.labels,Value.groupIndex,vertexLengths_aux_quot,
    PackingTransversals.reweight]

private def vertexLengths_aux_display {n : ℕ} (explicit : Bool) (y : Fractions n) : Value :=
  if explicit then .fractions y else .rats y.val

private def vertexLengths_aux_lengths (explicit : Bool) (I : vertexLengths_aux_data) (a : Value) :=
  ∃ (L : AddSubgroup I.G) (y : Fractions I.n),
    a = .pair (subgroupInput I.g L) (vertexLengths_aux_display explicit y) ∧ IsCoatom L ∧
    Toll.Lengths I.T.D I.T.H I.T.price.val I.T.a (Ξ₂ I.m I.κ) L y.val

private def vertexLengths_aux_accept (explicit : Bool) (I : vertexLengths_aux_data) (out : Value) :=
  PackingReply I.T I.m (Ξ₁ I.m I.κ) out ∨
    ∃ a, out = withResult a ∧ vertexLengths_aux_lengths explicit I a

/-- Keep the arc mask in the same position for both tags, with an empty mask
when the subgroup test supplies lengths. -/
private def vertexLengths_aux_slot (explicit : Bool) (I : vertexLengths_aux_data) (L : AddSubgroup I.G) (out : Value) :=
  ∃ b S a, out = .pair (.bit b) (.pair (.mask S) a) ∧
    (b = true → vertexLengths_aux_lengths explicit I a) ∧
    (b = false → (∑ j ∈ S, I.T.price.val j) ≤ Ξ₁ I.m I.κ * I.T.a ∧
      vertexLengths_aux_alive I.T.toPricedGraph L I.κ S)

private def vertexLengths_aux_fits {Ω : Type 1} (A : vertexLengths_aux_routines)
    (E : Env Ω) (I : Ω → vertexLengths_aux_data) : Prop :=
  (∀ u, vertexLengths_aux_limit A (I u) 0 ≤ E.N u) ∧
  ∀ u B, E.pre u B → vertexLengths_aux_limit A (I u) (vertexLengths_aux_raw (I u)).width ≤ B

section
variable {Ω Ω' : Type 1} {E : Env Ω} {I : Ω → vertexLengths_aux_data} {A : vertexLengths_aux_routines}
  {L : ∀ u, AddSubgroup (I u).G}

private theorem vertexLengths_aux_pull {D : Env Ω'} {π : Ω' → Ω} (h : vertexLengths_aux_fits A E I)
    (l : Lift D E π) : vertexLengths_aux_fits A D (fun i ↦ I (π i)) :=
  ⟨fun i ↦ by rw [l.dim]; exact h.1 _, fun i B hb ↦ h.2 _ _ (l.pre i B hb)⟩

private theorem vertexLengths_aux_scaleProgram (hi : SP E (fun u ↦ vertexLengths_aux_input (I u))) :
    SP E (fun u ↦ .fractions (vertexLengths_aux_scale (I u))) :=
  ((Run.one E).vec fun _ l _ ↦ hi.snd.snd.fst.fst.pull l).both
    ((Run.one E).vec fun _ l _ ↦ hi.snd.snd.fst.snd.pull l)

private theorem vertexLengths_aux_roundProgram (explicit : Bool)
    (hs : ∀ u, E.oracle u = silent) (size : vertexLengths_aux_fits A E I)
    (hi : SP E (fun u ↦ vertexLengths_aux_input (I u))) (hl : SP E (fun u ↦ subgroupInput (I u).g (L u)))
    (U : ∀ u, CycleList (I u).T.D)
    (light : ∀ u, Light (I u).T.toPricedGraph (L u) (I u).T.a (Ξ₂ (I u).m (I u).κ) (U u))
    (hu : SP E (fun u ↦ cyclesInput (U u)))
    (cnt : ∀ u, (U u).count ≤ vertexLengths_aux_cap A (I u) 0)
    (wid : ∀ u, (cyclesInput (U u)).width ≤ vertexLengths_aux_cap A (I u) (vertexLengths_aux_raw (I u)).width) :
    vertexLengths_aux_result E (fun u ↦ vertexLengths_aux_slot explicit (I u) (L u)) := by
  have hq := vertexLengths_aux_quotProgram (P := fun u ↦ (I u).T.toPricedGraph) hi.snd.fst hl hs
  have hp : vertexLengths_aux_prog E (fun u ↦ vertexLengths_aux_roundIn (I u) (L u) (U u)) :=
    Seed.Integral.simulated ((hi.fst.integer hs).pair
      (hq.pair (((vertexLengths_aux_scaleProgram hi).both hu).integer hs)))
  have ht (u) :
      ((I u).n+(I u).e+(U u).count+2) ^ A.r ((I u).m,(I u).κ) ≤ E.N u := by
    apply le_trans _ (size.1 u)
    apply vertexLengths_aux_bound₂
    · have := (vertexLengths_aux_bound₁ A (I u) 0).1
      have := cnt u
      omega
    · omega
  have hw (u B) (hb : E.pre u B) :
      ((I u).n+(I u).e+(U u).count+(vertexLengths_aux_roundIn (I u) (L u) (U u)).width+2) ^
        A.w ((I u).m,(I u).κ) ≤ B := by
    apply le_trans _ (size.2 u B hb)
    apply vertexLengths_aux_bound₂
    · have h0 := (vertexLengths_aux_bound₁ A (I u) (vertexLengths_aux_raw (I u)).width).1
      have h1 := vertexLengths_aux_roundWidth (I u) (L u) (U u)
      have h2 := wid u
      have h3 : (U u).count ≤ vertexLengths_aux_cap A (I u) (vertexLengths_aux_raw (I u)).width :=
        (cnt u).trans (Nat.pow_le_pow_left (by omega) _)
      omega
    · omega
  obtain ⟨x, hx, ok⟩ := vertexLengths_aux_call hp (fun u ↦ A.round _ _ _ (light u)) ht hw
  refine vertexLengths_aux_bind hs hx fun D l hd ↦ ?_
  refine ⟨_, vertexLengths_aux_from (l.silent hs) ((Run.no D).both (hd.both (Run.no D))), fun u ↦ ?_⟩
  obtain ⟨S, hS, hc⟩ := (ok u).1
  exact ⟨false,S,_,by rw [hS],by simp,fun _ ↦ hc⟩

private theorem vertexLengths_aux_one (explicit : Bool)
    (hs : ∀ u, E.oracle u = silent) (size : vertexLengths_aux_fits A E I)
    (hi : SP E (fun u ↦ vertexLengths_aux_input (I u))) (hl : SP E (fun u ↦ subgroupInput (I u).g (L u)))
    (valid : ∀ u, (I u).T.H ≤ L u ∧ IsCoatom (L u)) :
    vertexLengths_aux_result E (fun u ↦ vertexLengths_aux_slot explicit (I u) (L u)) := by
  have hp : SP E (fun u ↦ vertexLengths_aux_testIn (I u) (L u)) :=
    hi.fst.both (hi.snd.fst.both ((vertexLengths_aux_scaleProgram hi).both (hi.snd.snd.snd.both hl)))
  have ht (u) : ((I u).n+(I u).e+(I u).k+2) ^ A.t ((I u).m,(I u).κ) ≤ E.N u :=
    (vertexLengths_aux_bound₁ A (I u) 0).2.2.1.trans ((vertexLengths_aux_large _ _ _).trans (size.1 u))
  have hw (u) :
      ((I u).n+(I u).e+(I u).k+(vertexLengths_aux_testIn (I u) (L u)).width+2) ^
        A.b ((I u).m,(I u).κ) ≤ vertexLengths_aux_cap A (I u) (vertexLengths_aux_raw (I u)).width := by
    rw [vertexLengths_aux_width]
    exact (vertexLengths_aux_bound₁ _ _ _).2.2.2
  obtain ⟨x,hx,ok⟩ := vertexLengths_aux_call (vertexLengths_aux_from hs hp)
    (fun u ↦ A.test (I u) (L u) (valid u).1 (valid u).2) ht
    (fun u B h ↦ (hw u).trans ((vertexLengths_aux_large _ _ _).trans (size.2 u B h)))
  let good := fun u ↦ ∃ y : Fractions (I u).n, x u = .pair (.bit true) (.fractions y) ∧
    Charges (I u).T.toPricedGraph (I u).T.a (L u) (Ξ₂ (I u).m (I u).κ) y.val
  have shape (u) : ∃ a, x u = .pair (.bit (decide (good u))) a := by
    by_cases h : good u
    · rw [decide_eq_true h]
      obtain ⟨y,he,_⟩ := h
      exact ⟨_,he⟩
    rw [decide_eq_false h]
    obtain ⟨U,he,_⟩ := (ok u).1.resolve_left h
    exact ⟨_,he⟩
  choose a ha using shape
  refine vertexLengths_aux_bind hs hx fun D l hd ↦ ?_
  have flag := (hd.congr ha).fst
  refine vertexLengths_aux_branch (l.silent hs) flag ?_ ?_
  · intro F r
    choose y he hy using fun u : {u // good u} ↦ u.property
    have fr : SP F (fun u ↦ .fractions (y u)) := ((hd.pull r).congr he).snd
    have output : SP F (fun u ↦ vertexLengths_aux_display explicit (y u)) := by
      cases explicit
      · exact fr.fractionValues
      · exact fr
    have t := r.trans l
    have empty := (hi.snd.fst.snd.fst.fst.len.pull t).empty
    refine ⟨_, vertexLengths_aux_from (t.silent hs) ((Run.yes F).both
      (empty.both ((hl.pull t).both output))), fun u ↦ ?_⟩
    exact ⟨true,∅,_,rfl,fun _ ↦ ⟨L u.1,y u,rfl,(valid u.1).2,
      (valid u.1).1,(valid u.1).2.1,hy u⟩,by simp⟩
  · intro F r
    choose U he hu using fun u : {u // ¬ good u} ↦ (ok u.1).1.resolve_left u.2
    have t := r.trans l
    refine vertexLengths_aux_roundProgram explicit (t.silent hs) (vertexLengths_aux_pull size t) (hi.pull t)
      (hl.pull t) U hu (((hd.pull r).congr he).snd) ?_ ?_
    · intro u
      have h := (ok u.1).2.1.trans (vertexLengths_aux_bound₁ A (I u.1) 0).2.2.1
      rw [he u] at h
      simp only [cyclesInput,Value.words] at h
      omega
    · intro u
      have h := (ok u.1).2.2.trans (hw u.1)
      rw [he u] at h
      exact (le_max_right _ _).trans h
end

private abbrev vertexLengths_aux_list (I : vertexLengths_aux_data) := vertexLengths_aux_tests I.g I.T.H

private theorem vertexLengths_aux_union (I : vertexLengths_aux_data)
    (S : Fin (vertexLengths_aux_list I).length → Finset (Fin I.e))
    (hs : ∀ i, (∑ j ∈ S i, I.T.price.val j) ≤ Ξ₁ I.m I.κ * I.T.a ∧
      vertexLengths_aux_alive I.T.toPricedGraph ((vertexLengths_aux_list I).get i) I.κ (S i)) :
    PackingReply I.T I.m (Ξ₁ I.m I.κ)
      (.pair (.bit false) (.pair (.mask (univ.biUnion S)) (.bit false))) := by
  refine ⟨_,_,rfl, vertexLengths_aux_cost I.T I.nn I.pos _ S (vertexLengths_aux_numTests _ _ I.small) (fun i ↦ (hs i).1),
    vertexLengths_aux_full I.g I.T.toPricedGraph I.T.H I.small I.wall _ ?_⟩
  intro L hL hc X hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ((vertexLengths_aux_testSpec I.g I.T.H L).mpr ⟨hL,hc⟩)
  obtain ⟨C,hg,hd,ha⟩ := (hs i).2 X hx
  exact ⟨C,hg,hd,fun j hj ↦ mem_biUnion.mpr ⟨i,mem_univ _,ha j hj⟩⟩

section
variable {Ω : Type 1} {E : Env Ω} {I : Ω → vertexLengths_aux_data} {A : vertexLengths_aux_routines}

private theorem vertexLengths_aux_collect (explicit : Bool) (hs : ∀ u, E.oracle u = silent)
    (hi : SP E (fun u ↦ vertexLengths_aux_input (I u)))
    (f : ∀ u, Fin (vertexLengths_aux_list (I u)).length → Value)
    (hf : SP E (fun u ↦ .vec (vertexLengths_aux_list (I u)).length (f u)))
    (ok : ∀ u i, vertexLengths_aux_slot explicit (I u) ((vertexLengths_aux_list (I u)).get i) (f u i)) :
    vertexLengths_aux_result E (fun u ↦ vertexLengths_aux_accept explicit (I u)) := by
  unfold vertexLengths_aux_slot at ok
  choose b S a he good cost using ok
  let n := fun u ↦ (vertexLengths_aux_list (I u)).length
  have hv : SP E (fun u ↦ .vec (n u) fun i ↦
      .pair (.bit (b u i)) (.pair (.mask (S u i)) (a u i))) :=
    hf.congr fun u ↦ congrArg (Value.vec _) (funext (he u))
  let C := fun u ↦ ∃ i, b u i = true
  have hc : SP E (fun u ↦ .bit (decide (C u))) :=
    hv.len.any (R := fun u i ↦ b u i = true) fun _ l hi ↦
      ((hv.pull l).get (i := fun i ↦ i.2) hi).fst.holds
  refine vertexLengths_aux_branch hs hc ?_ ?_
  · intro D l
    have ht := hv.pull l
    have ix := ht.len.selectIndex (R := fun u i ↦ b u.1 i = true)
      (fun u ↦ u.2) (fun _ r hj ↦ ((ht.pull r).get (i := fun i ↦ i.2) hj).fst.holds)
    let j := fun u : {u // C u} ↦ pick (P := fun i ↦ b u.1 i = true) u.2
    have hout := (ht.get (i := j) ix).snd.snd
    exact ⟨_, vertexLengths_aux_from (l.silent hs) ((Run.yes D).both hout), fun u ↦
      Or.inr ⟨_,rfl,good _ _ (pick_spec (P := fun i ↦ b u.1 i = true) u.2)⟩⟩
  · intro D l
    have ht := hv.pull l
    have hmask : SP D (fun u ↦ .mask (univ.biUnion (S u.1))) := by
      refine (hi.snd.fst.snd.fst.fst.len.pull l).mask fun F r hj ↦ ?_
      refine ((ht.len.pull r).any (R := fun j i ↦ j.2 ∈ S j.1.1 i) ?_).iff
        (fun _ ↦ by simp only [mem_biUnion,mem_univ,true_and]; exact Iff.rfl)
      intro J t hi
      exact (((ht.pull (t.trans r)).get (i := fun i ↦ i.2) hi).snd.fst).mem (hj.pull t)
    refine ⟨_, vertexLengths_aux_from (l.silent hs) ((Run.no D).both (hmask.both (Run.no D))), fun u ↦ ?_⟩
    exact Or.inl (vertexLengths_aux_union (I u.1) (S u.1) fun i ↦ cost _ _ (Bool.eq_false_iff.mpr
      (fun h ↦ u.2 ⟨i,h⟩)))

/-- Test each maximal overgroup once. A length certificate takes precedence over
all the masks. When there are no maximal overgroups, the empty union suffices. -/
private theorem vertexLengths_aux_main (explicit : Bool) (hs : ∀ u, E.oracle u = silent)
    (size : vertexLengths_aux_fits A E I) (hi : SP E (fun u ↦ vertexLengths_aux_input (I u))) :
    vertexLengths_aux_result E (fun u ↦ vertexLengths_aux_accept explicit (I u)) := by
  have hc : Time E.N (fun u ↦ ((I u).k+1)^(I u).k) :=
    Small.base.mono fun u ↦ (vertexLengths_aux_bound₁ A (I u) 0).2.1.trans
      ((vertexLengths_aux_large _ _ _).trans (size.1 u))
  have hg := vertexLengths_aux_group (P := fun u ↦ (I u).T.toPricedGraph) (g := fun u ↦ (I u).g) hi.snd.fst
  have ht := vertexLengths_aux_testsProgram (H := fun u ↦ (I u).T.H) hs hg hi.snd.snd.snd hc
  refine vertexLengths_aux_bind hs (Seed.Integral.simulated ht) fun D l hd ↦ ?_
  have one := vertexLengths_aux_tab (n := fun u ↦ (vertexLengths_aux_list (I u)).length)
    (P := fun i ↦ vertexLengths_aux_slot explicit (I i.1) ((vertexLengths_aux_list (I i.1)).get i.2))
    (l.silent hs) hd.len (fun F r h ↦
      vertexLengths_aux_one (E := F) (I := fun i ↦ I i.1) (L := fun i ↦ (vertexLengths_aux_list (I i.1)).get i.2)
        explicit ((r.trans l).silent hs) (vertexLengths_aux_pull size (r.trans l))
        (hi.pull (π := Sigma.fst) (r.trans l)) ((hd.pull r).listGet (i := fun i ↦ i.2) h)
        (fun i ↦ (vertexLengths_aux_testSpec _ _ _).mp (List.get_mem _ i.2)))
  obtain ⟨f,hf,ok⟩ := one
  refine vertexLengths_aux_bind (l.silent hs) hf fun F r h ↦ ?_
  exact vertexLengths_aux_collect explicit ((r.trans l).silent hs) (hi.pull (r.trans l)) f h ok
end

/-! Input size, initialization and conversion back to the bounds in the statement. -/

private def vertexLengths_aux_src (indexed : Bool) (I : vertexLengths_aux_data) :=
  if indexed then vertexLengths_aux_input I else vertexLengths_aux_raw I

private theorem vertexLengths_aux_srcWidth (indexed : Bool) (I : vertexLengths_aux_data) :
    (vertexLengths_aux_src indexed I).width = (vertexLengths_aux_raw I).width := by
  cases indexed <;> simp [vertexLengths_aux_src, vertexLengths_aux_input, packingInput, Value.width]

section
variable {Ω : Type 1} {N n : Ω → ℕ} {P : Ω → ℕ → Prop}

private theorem vertexLengths_aux_words (A : vertexLengths_aux_routines) (indexed : Bool)
    (I : Ω → vertexLengths_aux_data) :
    Time (fun u ↦ vertexLengths_aux_limit A (I u) 0) (fun u ↦ (vertexLengths_aux_src indexed (I u)).words) := by
  let N := fun u ↦ vertexLengths_aux_limit A (I u) 0
  have h (u) := (vertexLengths_aux_bound₁ A (I u) 0).1.trans (vertexLengths_aux_large A (I u) 0)
  have hn : Time N (fun u ↦ (I u).n) := Small.base.mono fun u ↦ by
    unfold N; have := h u; omega
  have he : Time N (fun u ↦ (I u).e) := Small.base.mono fun u ↦ by
    unfold N; have := h u; omega
  have hk : Time N (fun u ↦ (I u).k) := Small.base.mono fun u ↦ by
    unfold N; have := h u; have := (I u).small; omega
  have hm : Time N (fun u ↦ (I u).m) := Small.base.mono fun u ↦ by
    unfold N; have := h u; omega
  have hb : Time N (fun u ↦ (I u).κ) := Small.base.mono fun u ↦ by
    unfold N; have := h u; omega
  have raw : Time N (fun u ↦ (vertexLengths_aux_raw (I u)).words) := by
    refine WordCost.pair
      (WordCost.pair (hn.add (.const 1))
        (WordCost.pair (WordCost.pair ?_ ?_)
          (WordCost.pair (WordCost.pair ?_ ?_) (WordCost.pair ?_ ?_))))
      (WordCost.pair (.const 3) ?_)
    · exact WordCost.vec he ((hn.pull Sigma.fst).mono fun i ↦ ((I i.1).T.D.tail i.2).isLt)
    · exact WordCost.vec he ((hn.pull Sigma.fst).mono fun i ↦ ((I i.1).T.D.head i.2).isLt)
    · exact WordCost.vec he (.const 1)
    · exact WordCost.vec he (.const 1)
    · refine WordCost.vec hk (WordCost.vec (hk.pull Sigma.fst) ?_)
      exact ((hk.pull Sigma.fst).pull Sigma.fst).mono fun i ↦
        ((I i.1.1).g.symm ((I i.1.1).g i.1.2 + (I i.1.1).g i.2)).isLt
    · exact WordCost.vec he ((hk.pull Sigma.fst).mono fun i ↦
        ((I i.1).g.symm ((I i.1).T.D.gain i.2)).isLt)
    · exact WordCost.vec hk (.const 1)
  cases indexed
  · exact raw
  · exact WordCost.pair (WordCost.pair (hm.add (.const 1)) (hb.add (.const 1))) raw

/-- The nonempty subgroup mask provides a discrete unit. Dividing the positive
scale denominator by itself provides the rational unit. -/
private theorem vertexLengths_aux_start (indexed : Bool) (I : Ω → vertexLengths_aux_data)
    (h : Seed.Integral.Fits N P (fun u ↦ vertexLengths_aux_src indexed (I u))) :
    ∃ p, Seed.Integral.Runs N P (fun u ↦ vertexLengths_aux_src indexed (I u)) p
      (fun u ↦ .pair (Seed.seed true) (vertexLengths_aux_src indexed (I u))) := by
  have source : ∃ p, Seed.Integral.Runs N P (fun u ↦ vertexLengths_aux_src indexed (I u)) p
      (fun u ↦ vertexLengths_aux_src indexed (I u)) := by
    cases indexed <;> simp only [vertexLengths_aux_src, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact ⟨_, h.first.pair h.second⟩
    · exact ⟨_, h.first.pair h.second⟩
  have raw : ∃ p, Seed.Integral.Runs N P (fun u ↦ vertexLengths_aux_src indexed (I u)) p
      (fun u ↦ vertexLengths_aux_raw (I u)) := by
    cases indexed
    · exact source
    · exact ⟨_, h.second⟩
  obtain ⟨_, idRun⟩ := source
  obtain ⟨_, hr⟩ := raw
  have rest := hr.comp hr.out.second
  have mask := rest.comp rest.out.second
  have scale := rest.comp rest.out.first
  have den := scale.comp scale.out.second
  have unit : ∃ p, Seed.Integral.Runs N P (fun u ↦ vertexLengths_aux_src indexed (I u)) p (fun _ ↦ .rat 1) := by
    refine ⟨_, (den.pair den).comp ((den.pair den).out.prim .divQ .divQ ?_ ?_)⟩
    · intro u
      have nz : ((I u).v : ℚ) ≠ 0 := by exact_mod_cast (I u).den.ne'
      simp [WithLiterals.Prim.eval, nz]
    · intro u
      have nz : ((I u).v : ℚ) ≠ 0 := by exact_mod_cast (I u).den.ne'
      simp [Prim.eval, nz]
  obtain ⟨_, unit⟩ := unit
  have base := hr.pair (mask.pair hr)
  have a := base.comp (Seed.Integral.start (fun u ↦ ((I u).g.symm 0).pos) base.out)
  have b := a.comp a.out.first
  have one := b.comp b.out.first
  exact ⟨_, (one.pair unit).pair idRun⟩
end

private theorem vertexLengths_aux_finalBound {s w d c : ℕ} :
    ((s+2)^d + (s+w+2)^d + 2)^c ≤ (s+w+2)^((d+2)*c) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_add]
  have h := Nat.pow_le_pow_left (show s+2 ≤ s+w+2 by omega) d
  have hp : 0 < (s+w+2)^d := by positivity
  have h4 := Nat.mul_le_mul_left ((s+w+2)^d)
    (Nat.pow_le_pow_left (show 2 ≤ s+w+2 by omega) 2)
  omega

private theorem vertexLengths_aux_close {Ω : Type 1} (A : vertexLengths_aux_routines) (indexed : Bool)
    (I : Ω → vertexLengths_aux_data)
    (read : ∀ E : Env Ω, SP E (fun u ↦ vertexLengths_aux_src indexed (I u)) →
      SP E (fun u ↦ vertexLengths_aux_input (I u))) :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
      ∀ u, let j := ((I u).m,(I u).κ)
           Runs q (time j) (bits j) ((I u).n+(I u).e) (vertexLengths_aux_src indexed (I u))
             (vertexLengths_aux_accept indexed (I u)) := by
  let N := fun u ↦ vertexLengths_aux_limit A (I u) 0
  let B := fun u ↦ vertexLengths_aux_limit A (I u) (vertexLengths_aux_raw (I u)).width
  let x := fun u ↦ vertexLengths_aux_src indexed (I u)
  have fit : Seed.Integral.Fits N (fun u b ↦ B u ≤ b) x := by
    refine ⟨vertexLengths_aux_words A indexed I, Small.budget fun u b h ↦ le_trans ?_ h⟩
    unfold x
    rw [vertexLengths_aux_srcWidth]
    have le := (vertexLengths_aux_bound₁ A (I u) (vertexLengths_aux_raw (I u)).width).1.trans
      (vertexLengths_aux_large _ _ _)
    unfold B
    omega
  let E : Env Ω := ⟨fun _ ↦ silent, N, x, fun u b ↦ B u ≤ b, fit.1, fit.2⟩
  have size : vertexLengths_aux_fits A E I := ⟨fun _ ↦ le_rfl,fun _ _ h ↦ h⟩
  obtain ⟨y,⟨q,hq⟩,ok⟩ := vertexLengths_aux_main indexed (fun _ ↦ rfl) size (read E (Run.arg E))
  obtain ⟨p,hp⟩ := vertexLengths_aux_start indexed I fit
  obtain ⟨t,he,ht,b,hb⟩ := hp.comp hq
  obtain ⟨c,hc⟩ := ht.bound
  let deg := fun (d : ℕ) (j : ℕ × ℕ) ↦ (vertexLengths_aux_degree A j+2)*d
  have comp (d : ℕ) : Computable (deg d) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp (vertexLengths_aux_computable A) (Computable.const 2)) (Computable.const d)
  refine ⟨_,deg c,deg b,comp _,comp _,fun u ↦
    ⟨_,_,he u,(Seed.Integral.noCalls (he u)).1,?_,?_,ok u⟩⟩
  · rw [one_mul]
    apply (hc u).trans
    have bound := vertexLengths_aux_finalBound (s := (I u).n+(I u).e) (w := 0)
      (d := vertexLengths_aux_degree A ((I u).m,(I u).κ)) (c := c)
    apply le_trans _ bound
    exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right ..) _) _
  · rw [one_mul,vertexLengths_aux_srcWidth]
    apply (hb u (B u) le_rfl).trans
    exact vertexLengths_aux_finalBound

private theorem vertexLengths_aux_factors {κ : ℕ → ℕ} (h : Computable κ) :
    Computable (fun m ↦ Ξ₁ m (κ m)) ∧ Computable (fun m ↦ Ξ₂ m (κ m)) := by
  have pow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have size : Computable (fun m ↦ batchSize m (κ m)) :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.id h) (Computable.const 1)
  have mass : Computable (fun m ↦ batchMass m (κ m)) :=
    Primrec.nat_add.to_comp.comp (pow.comp size (Computable.const 2)) (Computable.const 1)
  have next := Primrec.nat_add.to_comp.comp h (Computable.const 1)
  exact ⟨Primrec.nat_add.to_comp.comp (Computable.const 1) (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) size) next),
    Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp
      (pow.comp next (Computable.const 2)) size)
      (Primrec.nat_add.to_comp.comp mass (Computable.const 1))⟩

/-- Theorem 8.1 (Packings or vertex lengths).
Fix m ≥ 2. For a finite directed multigraph with nonnegative costs, labels in a finite abelian
group of order at most m and scale a > 0, find a subgraph of cost at most 2ᵐΞ₁a realizing every
coset of H, or a maximal proper subgroup L containing H and nonnegative vertex lengths of sum
at most Ξ₂ charging each closed walk of gain outside L at least one.
The first part gives the deterministic strongly polynomial algorithm for fixed m.
For Claim 9.B one program also works for every admissible m and κ, with the factors of (F.1),
computable degrees and explicit numerators and positive denominators for the lengths. -/
theorem vertexLengths :
    (∃ costFactor budget : ℕ → ℕ, Computable costFactor ∧ Computable budget ∧
      ∀ m, 2 ≤ m → 0 < costFactor m ∧ 0 < budget m ∧ ∃ (p : ICode) (d b : ℕ),
      ∀ {n e k : ℕ} (G : Type) [AddCommGroup G] (g : Fin k ≃ G)
        (T : Test G n e) (u : ℤ) (v : ℕ),
        k ≤ m → 0 ≤ T.price.val → 0 < T.a → 0 < v → (u : ℚ) / v = T.a →
        Runs p d b (n + e) (tollInput g T u v) fun out ↦
          PackingReply T m (costFactor m) out ∨
          ∃ L y, out = withResult (.pair (subgroupInput g L) (.rats y)) ∧
            IsCoatom L ∧ Toll.Lengths T.D T.H T.price.val T.a (budget m) L y) ∧
    (∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
      ∀ m κ : ℕ, 2 ≤ m → Wall.PackingGainsAfterDeletion.{0,0,0} m κ →
      ∀ {n e k : ℕ} (G : Type) [AddCommGroup G] (g : Fin k ≃ G)
        (T : Test G n e) (u : ℤ) (v : ℕ),
        k ≤ m → 0 ≤ T.price.val → 0 < T.a → 0 < v → (u : ℚ) / v = T.a →
        let input := packingInput m κ (tollInput g T u v)
        Runs q (time (m,κ)) (bits (m,κ)) (n + e) input fun out ↦
          PackingReply T m (Ξ₁ m κ) out ∨
          ∃ (L : AddSubgroup G) (y : Fractions n),
            out = withResult (.pair (subgroupInput g L) (.fractions y)) ∧
            IsCoatom L ∧ Toll.Lengths T.D T.H T.price.val T.a (Ξ₂ m κ) L y.val) := by
  obtain ⟨A⟩ := vertexLengths_aux_routinesExist
  constructor
  · obtain ⟨κ,hκ,_,wall⟩ := confiningPackingGains.{0,0,0}
    obtain ⟨cf,cb⟩ := vertexLengths_aux_factors hκ
    refine ⟨_,_,cf,cb,fun m hm ↦ ?_⟩
    let Ω := {I : vertexLengths_aux_data // I.m = m ∧ I.κ = κ m}
    have read (E : Env Ω) (h : SP E (fun u ↦ vertexLengths_aux_src false u.val)) :
        SP E (fun u ↦ vertexLengths_aux_input u.val) := by
      refine (((Run.const E m).both (Run.const E (κ m))).both h).congr fun i ↦ ?_
      unfold vertexLengths_aux_input packingInput
      rw [i.2.1,i.2.2]
      rfl
    obtain ⟨p,t,b,_,_,run⟩ := vertexLengths_aux_close A false (fun u : Ω ↦ u.val) read
    refine ⟨by unfold Ξ₁; positivity, by unfold Ξ₂ batchMass batchSize; positivity,
      p,t (m,κ m),b (m,κ m),?_⟩
    intro n e k G _ g T u v hk nn pos den scale
    let I : Ω := ⟨⟨m,κ m,hm,wall m hm,n,e,k,G,g,T,u,v,hk,nn,pos,den,scale⟩,
      rfl,rfl⟩
    obtain ⟨c,x,he,hz,ht,hw,ok⟩ := run I
    refine ⟨c,x,he,hz,ht,hw,?_⟩
    rcases ok with h | ⟨a,ha,L,y,hy,hL,hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨L,y.val,ha.trans (congrArg withResult hy),hL,hl⟩
  · obtain ⟨q,t,b,ct,cb,run⟩ := vertexLengths_aux_close A true id (fun _ h ↦ h)
    refine ⟨q,t,b,ct,cb,?_⟩
    intro m κ hm wall n e k G _ g T u v hk nn pos den scale
    let I : vertexLengths_aux_data := ⟨m,κ,hm,wall,n,e,k,G,g,T,u,v,hk,nn,pos,den,scale⟩
    obtain ⟨c,x,he,hz,ht,hw,ok⟩ := run I
    refine ⟨c,x,he,hz,ht,hw,?_⟩
    rcases ok with h | ⟨a,ha,L,y,hy,hL,hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨L,y,ha.trans (congrArg withResult hy),hL,hl⟩

end GroupConstrainedIP

end GroupOptimization
