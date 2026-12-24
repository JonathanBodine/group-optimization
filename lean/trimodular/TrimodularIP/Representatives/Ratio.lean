import TrimodularIP.Representatives.Cheap
import TrimodularIP.Representatives.SignedWalk

/-! # The signed clique on a connected balanced component -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {a b d : κ} {i j : ι} {h q r : ι → ℤ} {p : ℕ}
  {B D : Set ι} {A : Finset (ι → ℤ)} {c : (ι → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}
  {s t u z : ℤ}

structure Witness (V : Submodule ℝ (ι → ℝ)) (F : κ → ι → ℤ) (a b : κ)
    (z : ℤ) (q : ι → ℤ) : Prop where
  circ : Circuit V q
  distinct : a ≠ b
  left : F a ⬝ᵥ q ≠ 0
  right : F b ⬝ᵥ q ≠ 0
  ratio : z = -((F a ⬝ᵥ q) * (F b ⬝ᵥ q))

def PairEdge (V : Submodule ℝ (ι → ℝ)) (F : κ → ι → ℤ) (a b : κ) (z : ℤ) : Prop :=
  ∃ q, Witness V F a b z q

omit [Fintype κ] in
theorem Witness.symm (h : Witness V F a b z q) : Witness V F b a z q :=
  ⟨h.circ,h.distinct.symm,h.right,h.left,by rw [h.ratio, mul_comm]⟩

theorem Witness.sign (h : Witness V F a b z q) (hg : UnitSpace (graph V F)) : IsSign z := by
  rw [h.ratio]
  exact IsSign.neg (IsSign.mul (formSign hg h.circ h.left) (formSign hg h.circ h.right))

omit [Fintype κ] in
theorem Witness.restrict (h : Witness V F a b z q) (hs : support q ⊆ B) :
    Witness (inside V B) F a b z q :=
  ⟨circuit_restrict h.circ hs,h.distinct,h.left,h.right,h.ratio⟩

omit [Fintype κ] in
theorem Witness.out (h : Witness (inside V B) F a b z q) : Witness V F a b z q :=
  ⟨circuit_inside h.circ,h.distinct,h.left,h.right,h.ratio⟩

omit [Fintype κ] in
theorem Witness.supported (h : Witness (inside V B) F a b z q) : support q ⊆ B := by
  simpa using (mem_inside.mp h.circ.elementary.mem).2

theorem pair_signed (hg : UnitSpace (graph V F)) : SignedEdges (PairEdge V F) := by
  constructor
  · rintro a b z ⟨q,h⟩; exact ⟨q,h.symm⟩
  · rintro a b z ⟨q,h⟩; exact h.sign hg

theorem ExchangeControl.inside (hc : ExchangeControl V F p h) (B : Set ι) :
    ExchangeControl (Representatives.inside V B) F p h :=
  ⟨hc.modulus, unit_graph_inside hc.graphTU _,
    fun hp _ hq ↦ hc.two hp _ (circuit_inside hq),
    fun hp _ hq ↦ hc.three hp _ (circuit_inside hq)⟩

omit [Fintype κ] in
theorem pair_exists (hv : UnitSpace V) (hconn : CircuitConnected V)
    (hq : Circuit V q) (hr : Circuit V r) (hab : a ≠ b)
    (ha : F a ⬝ᵥ q ≠ 0) (hb : F b ⬝ᵥ r ≠ 0) : ∃ z, PairEdge V F a b z := by
  obtain ⟨v, hv, ha', hb'⟩ := bothForms hv hconn (f := row (realVec (F a))) (g := row (realVec (F b)))
    ⟨_, hq.elementary.mem, by change realVec (F a) ⬝ᵥ realVec q ≠ 0; simpa [realVec_dot] using ha⟩
    ⟨_, hr.elementary.mem, by change realVec (F b) ⬝ᵥ realVec r ≠ 0; simpa [realVec_dot] using hb⟩
  change realVec (F a) ⬝ᵥ realVec v ≠ 0 at ha'
  change realVec (F b) ⬝ᵥ realVec v ≠ 0 at hb'
  exact ⟨_, v, hv, hab, by simpa [realVec_dot] using ha', by simpa [realVec_dot] using hb', rfl⟩

/-- All circuits have at most two marks and each edge has a unique sign. -/
structure Clique (V : Submodule ℝ (ι → ℝ)) (F : κ → ι → ℤ) : Prop where
  unit : UnitSpace V
  conn : CircuitConnected V
  graphUnit : UnitSpace (graph V F)
  two : ∀ q, Circuit V q → markCount F q ≤ 2
  unique : ∀ {a b s t}, PairEdge V F a b s → PairEdge V F a b t → s = t

theorem Working.clique (hw : Working V p h) (hv : UnitSpace V)
    (hc : ExchangeControl V F p h) (hb : Balanced V p h B) (i : ι) :
    Clique (inside (inside V B) (piece (inside V B) i)) F := by
  have hV := unit_inside hv B
  refine ⟨unit_inside hV _, connectedPiece hV _, unit_graph_inside (unit_graph_inside hc.graphTU _) _,
    fun q hq ↦ hc.neutral_bound (circuit_inside (circuit_inside hq)) (hb _
      (circuit_inside (circuit_inside hq)).elementary.mem
      (by simpa using (mem_inside.mp (circuit_inside hq).elementary.mem).2)), ?_⟩
  rintro a b s t ⟨q,hq⟩ ⟨r,hr⟩
  have hsub : piece (inside V B) i ⊆ piece V i := by
    rintro j ⟨w,hw',hi,hj⟩
    exact ⟨_, circuit_inside hw',hi,hj⟩
  obtain ⟨j,hj⟩ := exists_coord hq.circ.elementary.ne
  obtain ⟨w, hw', hi, _⟩ := hsub (hq.supported (by simpa using hj))
  have ht := hw i ⟨_, hw'.elementary.mem, by simpa using hi⟩
  rw [hq.ratio,hr.ratio]
  congr 1
  exact unambiguousSignRatio (unit_inside hv _) (connectedPiece hv i) (hc.inside _) ht
    (fun _ hm hs ↦ hb _ (mem_inside.mp hm).1 hs)
    (circuit_restrict hq.out.out.circ (hq.supported.trans hsub))
    (circuit_restrict hr.out.out.circ (hr.supported.trans hsub))
    hq.out.supported hr.out.supported hq.left hq.right hr.left hr.right

/-- A circuit seeing the two endpoints splits through an active third
form. Capacity two separates the endpoints onto opposite summands. -/
theorem Clique.triangle (h : Clique V F) (hab : a ≠ b) (hbd : b ≠ d)
    (e : Witness V F a d z q) (hr : Circuit V r) (hb : F b ⬝ᵥ r ≠ 0) :
    ∃ s t, PairEdge V F a b s ∧ PairEdge V F b d t ∧ s * t = z := by
  have hbq := markCount_other e.distinct e.left e.right (h.two _ e.circ) hab.symm hbd
  obtain ⟨u,v,hu,hv,hub,hvb,he⟩ := splitForm h.unit h.conn (f := row (realVec (F b)))
    ⟨_,hr.elementary.mem,by change realVec (F b) ⬝ᵥ realVec r ≠ 0; simpa [realVec_dot] using hb⟩
    e.circ (by change realVec (F b) ⬝ᵥ realVec q = 0; simp [realVec_dot,hbq])
  change realVec (F b) ⬝ᵥ realVec u ≠ 0 at hub
  change realVec (F b) ⬝ᵥ realVec v ≠ 0 at hvb
  simp only [realVec_dot, ne_eq, Int.cast_eq_zero] at hub hvb
  have aux (u v : ι → ℤ) (hu : Circuit V u) (hv : Circuit V v)
      (hub : F b ⬝ᵥ u ≠ 0) (hvb : F b ⬝ᵥ v ≠ 0) (he : q = u+v) (hua : F a ⬝ᵥ u ≠ 0) :
      ∃ s t, PairEdge V F a b s ∧ PairEdge V F b d t ∧ s * t = z := by
    have hud := markCount_other hab hua hub (h.two _ hu) e.distinct.symm hbd.symm
    have hvd : F d ⬝ᵥ v ≠ 0 := by simpa [he,dotProduct_add,hud] using e.right
    have hva := markCount_other hbd hvb hvd (h.two _ hv) hab e.distinct
    have hneg : F b ⬝ᵥ v = -(F b ⬝ᵥ u) := by rw [he,dotProduct_add] at hbq; omega
    refine ⟨_,_,⟨u,hu,hab,hua,hub,rfl⟩,⟨v,hv,hbd,hvb,hvd,rfl⟩,?_⟩
    rw [e.ratio, he, dotProduct_add, dotProduct_add, hva, hud, hneg]
    rcases formSign h.graphUnit hu hub with h'|h' <;> rw [h'] <;> ring
  by_cases ha : F a ⬝ᵥ u = 0
  · exact aux v u hv hu hvb hub (by rw [add_comm]; exact he)
      (by simpa [he,dotProduct_add,ha] using e.left)
  exact aux u v hu hv hub hvb he ha

theorem Clique.compose (h : Clique V F) (e : PairEdge V F a b s) (f : PairEdge V F b d t) :
    (a = d ∧ s*t = 1) ∨ PairEdge V F a d (s*t) := by
  obtain ⟨q,hq⟩ := e
  obtain ⟨r,hr⟩ := f
  by_cases had : a = d
  · subst d
    have he : s = t := h.unique ⟨q,hq⟩ ⟨r,hr.symm⟩
    exact Or.inl ⟨rfl, by rw [he]; exact (hr.sign h.graphUnit).sq⟩
  obtain ⟨z,v,hv⟩ := pair_exists h.unit h.conn hq.circ hr.circ had hq.left hr.right
  obtain ⟨s',t',hs,ht,he⟩ := h.triangle hq.distinct hr.distinct hv hq.circ hq.right
  rw [h.unique ⟨q,hq⟩ hs, h.unique ⟨r,hr⟩ ht, he]
  exact .inr ⟨v,hv⟩

end GroupOptimization.TrimodularIP.Representatives
