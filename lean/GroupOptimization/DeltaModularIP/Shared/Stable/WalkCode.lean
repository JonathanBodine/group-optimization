import GroupOptimization.DeltaModularIP.Shared.Stable.ClauseBonus
import TrimodularIP.Timing.ShiftCode

/-! # The lower, upper and ordered-pair blocks of the stable-set LP -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Relax.CoreCode

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}

def rows (n : ℕ) : Numbering (Row (Fin n)) :=
  let L := Numbering.fin n
  L.sum (L.sum (L.prod L))

theorem rowTable (f : ∀ i, Row (Fin (n i)) → Value)
    (size : SP E (fun i ↦ .idx (n i)))
    (lo : SP E (fun i ↦ .vec (n i) fun u ↦ f i (.inl u)))
    (hi : SP E (fun i ↦ .vec (n i) fun u ↦ f i (.inr (.inl u))))
    (grid : SP E (fun i ↦ .vec (n i) fun u ↦ .vec (n i) fun v ↦ f i (.inr (.inr (u,v))))) :
    SP E (fun i ↦ (rows (n i)).table (f i)) := by
  let L := fun i ↦ Numbering.fin (n i)
  let P := fun i ↦ (L i).prod (L i)
  refine NumberLP.sumTable L (fun i ↦ (L i).sum (P i)) f lo ?_
  refine NumberLP.sumTable L P (fun i a ↦ f i (.inr a)) hi ?_
  exact NumberLP.prodTable L L (fun i a ↦ f i (.inr (.inr a))) size grid

theorem unitCode {u v : ∀ i, Fin (n i)} (hu : SP E (fun i ↦ .idx (u i).val))
    (hv : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .rat (unit (u i) (v i) : ℚ)) := by
  refine ((hu.eqFin hv).ite (Run.oneQ E) (Run.zeroQ E)).congr fun i ↦ ?_
  by_cases eq : u i = v i <;> simp [unit, eq]

theorem memCode {u : ∀ i, Fin (n i)}
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (hu : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .bit (decide (u i ∈ A i))) :=
  (bits.get (i := u) hu).congr fun i ↦ by
    apply congrArg Value.bit
    apply congrArg (@decide (u i ∈ A i))
    exact Subsingleton.elim _ _

theorem activeCode {u v : ∀ i, Fin (n i)}
    (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (hu : SP E (fun i ↦ .idx (u i).val))
    (hv : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (active (G i) (A i) (u i) (v i)))) := by
  have edge := (graph.get (i := u) hu).get (i := v) hv
  exact ((memCode bits hu).conj ((memCode bits hv).conj edge)).iff fun _ ↦ Iff.rfl

end GroupOptimization.DeltaModularIP.Shared.Stable.Relax.CoreCode

end

/-! # Constructing the numbered stable-set constraints -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Relax.CoreCode

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}

private theorem pairRows {u v : ∀ i, Fin (n i)}
    (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (hu : SP E (fun i ↦ .idx (u i).val))
    (hv : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .integerVector (entries (G i) (A i) (.inr (.inr (u i,v i))))) := by
  have size : SP E (fun i ↦ .idx (n i)) := bits.len
  refine size.vector fun F l k ↦ ?_
  have sum := (unitCode (hu.pull l) k).addQ (unitCode (hv.pull l) k)
  refine (((activeCode graph bits hu hv).pull l).ite sum (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases act : active (G i.1) (A i.1) (u i.1) (v i.1) <;> simp [entries, act]

private theorem constraints
    (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i))) :
    SP E (fun i ↦ (rows (n i)).table fun r ↦ .integerVector (entries (G i) (A i) r)) := by
  have size : SP E (fun i ↦ .idx (n i)) := bits.len
  refine rowTable _ size ?_ ?_ ?_
  · refine size.vec fun _ l u ↦ (size.pull l).vector fun _ r k ↦ ?_
    exact (unitCode (u.pull r) k).negQ.congr fun i ↦ by simp [entries]
  · refine size.vec fun _ l u ↦ (size.pull l).vector fun _ r k ↦ ?_
    exact unitCode (u.pull r) k
  · refine size.vec fun _ l u ↦ (size.pull l).vec fun _ r v ↦ ?_
    exact pairRows ((graph.pull l).pull r) ((bits.pull l).pull r) (u.pull r) v

private theorem bounds (w : ∀ i, Fin (n i) → ℤ) (G : ∀ i, Graph (Fin (n i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i))) :
    SP E (fun i ↦ (rows (n i)).table fun r ↦ .rat ((model (G i) (A i) (w i)).b r : ℚ)) := by
  have size : SP E (fun i ↦ .idx (n i)) := bits.len
  refine rowTable _ size ?_ ?_ ?_
  · exact size.vec fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp [model]
  · refine size.vec fun F l u ↦ ?_
    refine ((memCode (bits.pull l) u).ite (Run.oneQ F) (Run.zeroQ F)).congr fun i ↦ ?_
    by_cases hi : i.2 ∈ A i.1 <;> simp [model, hi]
  · exact size.vec fun _ l _ ↦ (size.pull l).vec fun F _ _ ↦
      (Run.oneQ F).congr fun _ ↦ by simp [model]

theorem input {src : Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (graph : Binary src (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (bits : Binary src (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (weights : Binary src (fun i ↦ (Numbering.fin (n i)).weights (w i))) :
    Binary src (fun i ↦ ((model (G i) (A i) (w i)).reindex
      (rows (n i)).e (Numbering.fin (n i)).e).input) := by
  have mat := Binary.map seed (graph.pair bits) fun _ data ↦
    constraints (G := G) (A := A) data.fst data.snd
  have rhs := Binary.map seed bits fun _ b ↦ bounds w G b
  exact seed.pair (mat.pair (rhs.pair weights))

end GroupOptimization.DeltaModularIP.Shared.Stable.Relax.CoreCode

end

/-! # Computing the fixed ones and the fractional core -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Relax

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}

open CoreCode

private theorem bitsCode {S : ∀ i, Finset (Fin (n i))}
    (h : SP E (fun i ↦ .vec (n i) fun j ↦ .bit (decide (j ∈ S i)))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (S i)) := by
  refine h.congr fun i ↦ congrArg (Value.vec _) ?_
  funext j
  apply congrArg Value.bit
  apply congrArg (@decide (j ∈ S i))
  exact Subsingleton.elim _ _

/-- Compare to the common denominator directly, so extracting either
mask takes only integer comparisons. -/
private theorem masks {Z : ∀ i, Solution (Fin (n i))}
    (pos : ∀ i, 0 < (Z i).p)
    (data : SP E (fun i ↦ Value.pair (.rat (Z i).p)
      ((Numbering.fin (n i)).weights (Z i).x))) :
    SP E (fun i ↦ Value.pair ((Numbering.fin (n i)).bits (ones (point (Z i))))
      ((Numbering.fin (n i)).bits (core (point (Z i))))) := by
  have hp (i : Ω) : 0 < ((Z i).p : ℚ) := by exact_mod_cast pos i
  have x : SP E (fun i ↦ .integerVector (Z i).x) := data.snd
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine bitsCode (x.len.vec fun _ l j ↦ ?_)
    refine (((x.pull l).entry j).eqQ (data.fst.pull l)).iff fun i ↦ ?_
    simp [ones, point, div_eq_iff (hp i.1).ne']
  · refine bitsCode (x.len.vec fun F l j ↦ ?_)
    have b := (x.pull l).entry j
    refine (((Run.zeroQ F).ltQ b).conj (b.ltQ (data.fst.pull l))).iff fun i ↦ ?_
    simp [core, point, div_lt_iff₀ (hp i.1), lt_div_iff₀ (hp i.1)]

theorem coreCode {src : Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (graph : Binary src (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (bits : Binary src (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (weights : Binary src (fun i ↦ (Numbering.fin (n i)).weights (w i))) :
    ∃ x : ∀ i, Fin (n i) → ℚ,
      (∀ i, Optimal (G i) (A i) (w i) (x i) ∧ ∃ μ, Prices (G i) (A i) (w i) (x i) μ) ∧
      Binary src (fun i ↦ Value.pair ((Numbering.fin (n i)).bits (ones (x i)))
        ((Numbering.fin (n i)).bits (core (x i)))) := by
  have valid := fun i ↦ validModel (G i) (A i) (w i)
  obtain ⟨Z, cert, code⟩ := NumberLP.solve (fun i ↦ rows (n i)) (fun i ↦ Numbering.fin (n i))
    (fun i ↦ model (G i) (A i) (w i)) 2 (CoreCode.input seed graph bits weights)
    (fun i ↦ (valid i).2) (fun i ↦ (valid i).1)
  refine ⟨fun i ↦ point (Z i), ?_, ?_⟩
  · intro i
    have facts := certified _ _ _ _ (cert i)
    exact ⟨facts.1, _, facts.2⟩
  exact Binary.map seed code.fst fun _ data ↦ masks (Z := Z) (fun i ↦ (cert i).pos) data

end GroupOptimization.DeltaModularIP.Shared.Stable.Relax

end

/-! # Rectangular storage for the parity program -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

def vertices (n : ℕ) := Numbering.fin n
def states (n : ℕ) := (vertices n).node
def trips (n : ℕ) := (vertices n).prod ((states n).prod (states n))
def places (n : ℕ) := (vertices n).prod (states n)
def rows (n : ℕ) := (vertices n).sum (trips n)
def columns (n : ℕ) := (vertices n).sum (places n)

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}

theorem statesCount (h : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .idx (states (n i)).n) :=
  h.mul (Run.const E 2)

theorem tripsCount (h : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .idx (trips (n i)).n) :=
  h.mul ((statesCount h).mul (statesCount h))

theorem placesCount (h : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .idx (places (n i)).n) :=
  h.mul (statesCount h)

theorem unitCode {I : Ω → Type} (L : ∀ i, Numbering (I i)) {x y : ∀ i, I i}
    (hx : SP E (fun i ↦ (L i).key (x i))) (hy : SP E (fun i ↦ (L i).key (y i))) :
    SP E (fun i ↦ .rat (unit (x i) (y i))) := by
  have eq := (hx.eqFin hy).iff (B := fun i ↦ x i = y i) fun i ↦ (L i).e.symm.injective.eq_iff
  exact (eq.ite (Run.oneQ E) (Run.zeroQ E)).congr fun i ↦ by by_cases h : x i = y i <;> simp [unit,h]

end GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

end

/-! # Computing an active arc predicate on parity states -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
variable {u v : ∀ i, Node (Fin (n i))}

theorem side (b : Bool) : SP E (fun _ ↦ Numbering.binary.key b) :=
  Run.const E (Numbering.binary.e.symm b).val

theorem nodeKey {z : ∀ i, Fin (n i)} (zkey : SP E (fun i ↦ .idx (z i).val)) (b : Bool) :
    SP E (fun i ↦ (states (n i)).key (z i,b)) :=
  (Run.const E 2).packIndex zkey (side b)

theorem nodeParts (h : SP E (fun i ↦ .idx (n i))) (p : SP E (fun i ↦ (states (n i)).key (u i))) :
    SP E (fun i ↦ .idx (u i).1.val) ∧ SP E (fun i ↦ Numbering.binary.key (u i).2) := by
  have q : SP E (fun i ↦ .idx (Graphic.Grid.pack (u i).1 (Numbering.binary.e.symm (u i).2)).val) := p
  have two := Run.const E Numbering.binary.n
  exact ⟨(h.gridRow two q).congr fun i ↦ congrArg (fun j ↦ Value.idx (j : Fin (n i)).val)
      (Graphic.Grid.row_pack (u i).1 (Numbering.binary.e.symm (u i).2)),
    (two.unpackVertex h q).congr fun i ↦ congrArg (fun j ↦ Value.idx (j : Fin Numbering.binary.n).val)
      (Graphic.Grid.col_pack (u i).1 (Numbering.binary.e.symm (u i).2))⟩

theorem arcCode
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ .bit (decide (arc (G i) (A i) (u i) (v i)))) := by
  obtain ⟨x,b⟩ := nodeParts graph.len p
  obtain ⟨y,c⟩ := nodeParts graph.len q
  have dif := (b.eqFin c).neg.iff (B := fun i ↦ (u i).2 ≠ (v i).2)
    fun i ↦ not_congr Numbering.binary.e.symm.injective.eq_iff
  exact ((Relax.CoreCode.memCode set x).conj ((Relax.CoreCode.memCode set y).conj
    (((graph.get x).get y).conj dif))).iff fun _ ↦ Iff.rfl

end GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

end

/-! # Root and arc rows at a fixed pair of endpoints -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
variable {z : ∀ i, Fin (n i)} {u v : ∀ i, Node (Fin (n i))}

theorem differences
    (h : SP E (fun i ↦ .idx (n i)))
    (hz : SP E (fun i ↦ .idx (z i).val))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ (places (n i)).table fun y ↦
      .rat ((unit (z i,u i) y - unit (z i,v i) y : ℤ) : ℚ)) := by
  have a := (statesCount h).packIndex hz p
  have b := (statesCount h).packIndex hz q
  refine (placesCount h).vec fun _ l j ↦ ?_
  let L := fun i : Steps (fun k ↦ (places (n k)).n) ↦ places (n i.1)
  let y := fun i ↦ (L i).e i.2
  have code : SP _ (fun i ↦ (L i).key (y i)) := j.congr (fun i ↦ by simp only [Numbering.key, y, Equiv.symm_apply_apply])
  have left := unitCode L (x := fun i ↦ (z i.1,u i.1)) (a.pull l) code
  have right := unitCode L (x := fun i ↦ (z i.1,v i.1)) (b.pull l) code
  exact (left.subQ right).congr fun _ ↦ by rw [← Int.cast_sub]

theorem rootCode
    (h : SP E (fun i ↦ .idx (n i)))
    (hz : SP E (fun i ↦ .idx (z i).val)) :
    SP E (fun i ↦ (columns (n i)).table fun j ↦ .rat (entries (G i) (A i) (.inl (z i)) j)) := by
  refine NumberLP.sumTable (fun i ↦ vertices (n i)) (fun i ↦ places (n i))
    (fun i j ↦ .rat (entries (G i) (A i) (.inl (z i)) j)) ?_ ?_
  · exact h.vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [entries]
  exact differences h hz (nodeKey hz true) (nodeKey hz false)

end GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

end

/-! # Generating step constraints on the two sheets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
variable {z : ∀ i, Fin (n i)} {u v : ∀ i, Node (Fin (n i))}

private theorem endpoints
    (h : SP E (fun i ↦ .idx (n i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ (vertices (n i)).table fun j ↦
      .rat ((-(unit (u i).1 j + unit (v i).1 j) : ℤ) : ℚ)) := by
  refine h.vec fun D l j ↦ ?_
  have x := Relax.CoreCode.unitCode ((nodeParts h p).1.pull l) j
  have y := Relax.CoreCode.unitCode ((nodeParts h q).1.pull l) j
  exact ((Run.zeroQ D).subQ (x.addQ y)).congr fun _ ↦ by simp [vertices,Numbering.fin]; rfl

theorem stepCode
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (hz : SP E (fun i ↦ .idx (z i).val))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ (columns (n i)).table fun j ↦ .rat (entries (G i) (A i) (.inr (z i,u i,v i)) j)) := by
  have gate := arcCode graph set p q
  have h : SP E (fun i ↦ .idx (n i)) := graph.len
  refine NumberLP.sumTable (fun i ↦ vertices (n i)) (fun i ↦ places (n i))
    (fun i j ↦ .rat (entries (G i) (A i) (.inr (z i,u i,v i)) j)) ?_ ?_
  · have blank : SP E (fun i ↦ (vertices (n i)).table fun _ ↦ .rat 0) :=
      h.vec fun D _ _ ↦ Run.zeroQ D
    refine (gate.ite (endpoints h p q) blank).congr fun i ↦ ?_
    by_cases he : arc (G i) (A i) (u i) (v i) <;> simp [he, Numbering.table, entries]
  have blank : SP E (fun i ↦ (places (n i)).table fun _ ↦ .rat 0) :=
    (placesCount h).vec fun D _ _ ↦ Run.zeroQ D
  refine (gate.ite (differences h hz p q) blank).congr fun i ↦ ?_
  by_cases he : arc (G i) (A i) (u i) (v i) <;> simp [he, Numbering.table, entries]

end GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

end

/-! # The complete coefficient matrix on the double cover -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}

theorem atKey {V : Ω → Type} (L : ∀ i, Numbering (V i)) {j : ∀ i, Fin (L i).n}
    (h : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ (L i).key ((L i).e (j i))) :=
  h.congr fun _ ↦ by simp only [Numbering.key, Equiv.symm_apply_apply]

theorem constraints
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i))) :
    SP E (fun i ↦ (rows (n i)).table fun r ↦ (columns (n i)).table fun j ↦
        .rat (entries (G i) (A i) r j)) := by
  have h : SP E (fun i ↦ .idx (n i)) := graph.len
  refine NumberLP.sumTable (fun i ↦ vertices (n i)) (fun i ↦ trips (n i))
    (fun i r ↦ (columns (n i)).table fun j ↦ .rat (entries (G i) (A i) r j)) ?_ ?_
  · exact h.vec fun D l z ↦ rootCode (E := D) (G := fun i ↦ G i.1) (A := fun i ↦ A i.1) (h.pull l) z
  have m := statesCount h
  refine NumberLP.prodTable (fun i ↦ vertices (n i))
    (fun i ↦ (states (n i)).prod (states (n i)))
    (fun i t ↦ (columns (n i)).table fun j ↦ .rat (entries (G i) (A i) (.inr t) j))
    (m.mul m) (h.vec fun D l z ↦ ?_)
  refine NumberLP.prodTable (E := D) (fun i ↦ states (n i.1)) (fun i ↦ states (n i.1))
    (fun i t ↦ (columns (n i.1)).table fun j ↦ .rat (entries (G i.1) (A i.1) (.inr (i.2,t)) j))
    (m.pull l) ((m.pull l).vec fun F r u ↦ ((m.pull l).pull r).vec fun U k v ↦ ?_)
  have p := atKey (E := F) (fun i ↦ states (n i.1.1)) u
  have q := atKey (E := U) (fun i ↦ states (n i.1.1.1)) v
  exact stepCode (((graph.pull l).pull r).pull k) (((set.pull l).pull r).pull k)
    ((z.pull r).pull k) (p.pull k) q

end GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

end

/-! # Solving the compact pricing LP on the integer machine -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}

private theorem rhs (G : ∀ i, Graph (Fin (n i))) (A : ∀ i, Finset (Fin (n i)))
    (w : ∀ i, Fin (n i) → ℤ) (h : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ (rows (n i)).weights (model (G i) (A i) (w i)).b) := by
  refine NumberLP.sumTable (fun i ↦ vertices (n i)) (fun i ↦ trips (n i))
    (fun i j ↦ .rat ((model (G i) (A i) (w i)).b j)) ?_ ?_
  · exact h.vec fun D _ _ ↦ ((Run.oneQ D).addQ (Run.oneQ D)).negQ.congr
      fun _ ↦ by simp [model,one_add_one_eq_two]
  exact (tripsCount h).vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [model]

private theorem objective (G : ∀ i, Graph (Fin (n i))) (A : ∀ i, Finset (Fin (n i)))
    (profit : SP E (fun i ↦ (vertices (n i)).weights (w i))) :
    SP E (fun i ↦ (columns (n i)).weights (model (G i) (A i) (w i)).c) := by
  have p : SP E (fun i ↦ .integerVector (w i)) := profit
  refine NumberLP.sumTable (fun i ↦ vertices (n i)) (fun i ↦ places (n i))
    (fun i j ↦ .rat ((model (G i) (A i) (w i)).c j)) ?_ ?_
  · exact p.len.vec fun _ l j ↦ ((p.pull l).entry j).negQ.congr
      fun _ ↦ by simp [model,vertices,Numbering.fin]; rfl
  exact (placesCount p.len).vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [model]

theorem solve {src : Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (graph : Binary src (fun i ↦ (vertices (n i)).graph (G i)))
    (set : Binary src (fun i ↦ (vertices (n i)).bits (A i)))
    (weights : Binary src (fun i ↦ (vertices (n i)).weights (w i)))
    (sat : ∀ i, Supported (G i) (A i) (w i)) :
    ∃ Z : ∀ i, Solution (Fin (n i)), (∀ i, (model (G i) (A i) (w i)).Cert (Z i)) ∧
      Binary src (fun i ↦ (rows (n i)).weights (Z i).y) := by
  have ok := fun i ↦ validModel (G i) (A i) (w i) (sat i)
  have mat := Binary.map seed (graph.pair set) fun _ e ↦ constraints (G := G) (A := A) e.fst e.snd
  have b := Binary.map seed set fun _ e ↦ rhs G A w e.len
  have c := Binary.map seed weights fun _ e ↦ objective G A (w := w) e
  obtain ⟨Z,cert,data⟩ := NumberLP.solve (fun i ↦ rows (n i)) (fun i ↦ columns (n i))
    (fun i ↦ model (G i) (A i) (w i)) 2 (seed.pair (mat.pair (b.pair c)))
    (fun i ↦ (ok i).2) (fun i ↦ (ok i).1)
  exact ⟨Z,cert,data.snd.snd⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

end

/-! # Decoding individual commodities from a dual solution -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
variable {Z : ∀ i, Solution (Fin (n i))} {z : ∀ i, Fin (n i)}
    {u v : ∀ i, Node (Fin (n i))}

theorem atWeight {I : Ω → Type} (L : ∀ i, Numbering (I i))
    {c : ∀ i, I i → ℤ} {x : ∀ i, I i}
    (data : SP E (fun i ↦ (L i).weights (c i))) (key : SP E (fun i ↦ (L i).key (x i))) :
    SP E (fun i ↦ .rat (c i (x i))) :=
  (data.entry (j := fun i ↦ (L i).e.symm (x i)) key).congr
    fun i ↦ by simp only [Equiv.apply_symm_apply]

theorem amountCode (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y))
    (hz : SP E (fun i ↦ .idx (z i).val)) :
    SP E (fun i ↦ .rat (amount (Z i) (z i))) :=
  atWeight (fun i ↦ rows (n i)) (c := fun i ↦ (Z i).y) (x := fun i ↦ .inl (z i)) data hz

theorem tripCode
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y))
    (hz : SP E (fun i ↦ .idx (z i).val))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ .rat (traffic (G i) (A i) (Z i) (z i) (u i) (v i))) := by
  have h : SP E (fun i ↦ .idx (n i)) := graph.len
  have m := statesCount h
  have step := h.add ((m.mul m).packIndex hz (m.packIndex p q))
  have term := atWeight (fun i ↦ rows (n i)) (c := fun i ↦ (Z i).y)
    (x := fun i ↦ .inr (z i,u i,v i)) data step
  refine ((arcCode graph set p q).ite term (Run.zeroQ E)).congr fun i ↦ ?_
  by_cases e : arc (G i) (A i) (u i) (v i) <;> simp [traffic,e]

theorem routeData
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y))
    (hz : SP E (fun i ↦ .idx (z i).val)) :
    SP E (fun i ↦ .pair (.rat (amount (Z i) (z i)))
      ((states (n i)).loads (traffic (G i) (A i) (Z i) (z i)))) := by
  have m := statesCount (n := n) graph.len
  refine (amountCode (Z := Z) data hz).both (Q := fun _ _ ↦ True) ?_
  refine m.vec fun F l a ↦ (m.pull l).vector fun U r b ↦ ?_
  have ap := atKey (E := F) (fun i ↦ states (n i.1)) a
  have bp := atKey (E := U) (fun i ↦ states (n i.1.1)) b
  exact tripCode (E := U) (Z := fun i ↦ Z i.1.1) ((graph.pull l).pull r)
    ((set.pull l).pull r) ((data.pull l).pull r) ((hz.pull l).pull r) (ap.pull r) bp

end GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

end

/-! # Pruning the positive support between the two parity copies -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Peel

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {z : ∀ i, Fin (n i)}
    {f : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → ℤ}

theorem pathCode (first : SP E (fun i ↦ .idx (z i).val))
    (loads : SP E (fun i ↦ (Numbering.fin (n i)).node.loads (f i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).node.edges (path (Numbering.fin (n i)) (z i) (f i))) := by
  refine Numbering.routeCode (L := fun i ↦ (Numbering.fin (n i)).node)
    (D := fun i ↦ live (f i)) (s := fun i ↦ (z i,false)) (t := fun i ↦ (z i,true))
    ?_ (WalkLP.nodeKey first false) (WalkLP.nodeKey first true)
  unfold Numbering.edges Numbering.table
  refine loads.len.vec fun _ l u ↦ (loads.len.pull l).vec fun F r v ↦ ?_
  have row := (loads.pull (r.trans l)).get (i := fun i ↦ i.1.2) (u.pull r)
  have entry := row.get (i := fun i ↦ i.2) v
  exact ((Run.zeroQ F).ltQ entry).congr fun _ ↦ by simp [live]

end GroupOptimization.DeltaModularIP.Shared.Stable.Peel

/-! # Selecting the amount sent on a path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Peel

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω}

private theorem leastCode {X : Ω → Type} (L : ∀ i, Numbering (X i))
    (v : ∀ i, X i → ℤ) (m : Ω → ℤ)
    (data : SP E (fun i ↦ (L i).table fun x ↦ .rat (v i x)))
    (low : ∀ i x, m i ≤ v i x) (hit : ∀ i, ∃ x, v i x = m i) :
    SP E (fun i ↦ .rat (m i)) := by
  let a := fun i j ↦ v i ((L i).e j)
  let best := fun i j ↦ ∀ k, a i j ≤ a i k
  have attains (i) : ∃ j, a i j = m i := by
    obtain ⟨x, hx⟩ := hit i
    obtain ⟨j, rfl⟩ := (L i).e.surjective x
    exact ⟨j, hx⟩
  have ex (i) : ∃ j, best i j := by
    obtain ⟨j, hj⟩ := attains i
    exact ⟨j, fun k ↦ hj.le.trans (low _ _)⟩
  have index := data.len.selectIndex (R := best) ex ?_
  · refine (data.get index).congr fun i ↦ ?_
    obtain ⟨j, hj⟩ := attains i
    have eq : a i (pick (ex i)) = m i := le_antisymm ((pick_spec (ex i) j).trans hj.le) (low _ _)
    exact congrArg (fun z : ℤ ↦ Value.rat z) eq
  · intro _ l j
    refine (data.len.pull l).all (R := fun i k ↦ a i.1 i.2 ≤ a i.1 k) fun _ r k ↦ ?_
    have arr := data.pull (r.trans l)
    have one := arr.get (i := fun i ↦ i.1.2) (j.pull r)
    have two := arr.get (i := fun i ↦ i.2) k
    exact (one.leQ two).iff fun _ ↦ Int.cast_le

variable {V : Type}

private def clipped (k : ℤ) (f : Node V → Node V → ℤ) (D : Finset (Node V × Node V))
    (e : Node V × Node V) : ℤ := if e ∈ D then min k (f e.1 e.2) else k

private theorem bounds (k : ℤ) (f : Node V → Node V → ℤ) (D : Finset (Node V × Node V))
    (e : Node V × Node V) : amount k f D ≤ clipped k f D e := by
  have base : amount k f D ≤ k := min'_le _ _ (mem_insert_self _ _)
  unfold clipped
  split
  · next he => exact le_min base (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ he)))
  exact base

private theorem attains (z : V) (k : ℤ) (f : Node V → Node V → ℤ)
    (D : Finset (Node V × Node V)) : ∃ e, clipped k f D e = amount k f D := by
  have mem : amount k f D ∈ insert k (D.image fun e ↦ f e.1 e.2) := min'_mem _ _
  rcases mem_insert.mp mem with eq | rest
  · refine ⟨((z,false),(z,true)), le_antisymm ?_ (bounds k f D _)⟩
    rw [eq]
    unfold clipped
    split
    · exact min_le_left _ _
    exact le_rfl
  obtain ⟨e, he, eq⟩ := mem_image.mp rest
  exact ⟨e, le_antisymm (by rw [clipped, ite_eq_left he]; exact (min_le_right _ _).trans eq.le)
    (bounds k f D _)⟩

variable {n : Ω → ℕ} {k : Ω → ℤ}
    {f : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → ℤ}
    {D : ∀ i, Finset (Node (Fin (n i)) × Node (Fin (n i)))}

theorem amountCode (z : ∀ i, Fin (n i)) (load : SP E (fun i ↦ (Numbering.fin (n i)).node.loads (f i)))
    (edges : SP E (fun i ↦ (Numbering.fin (n i)).node.edges (D i)))
    (base : SP E (fun i ↦ .rat (k i))) :
    SP E (fun i ↦ .rat (amount (k i) (f i) (D i))) := by
  let L := fun i ↦ (Numbering.fin (n i)).node
  refine leastCode (fun i ↦ (L i).prod (L i)) (fun i ↦ clipped (k i) (f i) (D i)) _
    ?_ (fun i ↦ bounds _ _ _) (fun i ↦ attains (z i) _ _ _)
  refine NumberLP.prodTable L L _ load.len ?_
  unfold Numbering.table
  refine load.len.vec fun _ l u ↦ (load.len.pull l).vec fun _ r v ↦ ?_
  have entry := ((load.pull (r.trans l)).get (i := fun i ↦ i.1.2) (u.pull r)).get (i := fun i ↦ i.2) v
  have edge := ((edges.pull (r.trans l)).get (i := fun i ↦ i.1.2) (u.pull r)).get (i := fun i ↦ i.2) v
  have b := base.pull (r.trans l)
  refine (edge.holds.ite (b.minQ entry) b).congr fun i ↦ ?_
  by_cases h : ((L i.1.1).e i.1.2, (L i.1.1).e i.2) ∈ D i.1.1
  all_goals simp [clipped, L] at h ⊢
  all_goals simp [h]

end GroupOptimization.DeltaModularIP.Shared.Stable.Peel

end

/-! # Subtracting a single path from the residual matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Peel

open Finset GroupSFM.Machine
open scoped Classical

def encode {m : ℕ} (p : ℤ × (Node (Fin m) → Node (Fin m) → ℤ)) : Value :=
  Value.pair (.rat p.1) ((Numbering.fin m).node.loads p.2)

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {z : ∀ i, Fin (n i)}
    {k : Ω → ℤ} {f : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → ℤ}

theorem nextCode (first : SP E (fun i ↦ .idx (z i).val))
    (start : SP E (fun i ↦ Value.pair (.rat (k i)) ((Numbering.fin (n i)).node.loads (f i)))) :
    SP E (fun i ↦ encode (next (Numbering.fin (n i)) (z i) (k i) (f i))) := by
  let L := fun i ↦ Numbering.fin (n i)
  let D := fun i ↦ path (L i) (z i) (f i)
  have edges := pathCode first start.snd
  have delta := amountCode z start.snd edges start.fst
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · exact (start.fst.subQ delta).congr fun _ ↦ by simp [next]
  · unfold Numbering.loads Value.integerMatrix Value.integerVector Value.rats
    refine edges.len.vec fun _ l u ↦ (edges.len.pull l).vec fun _ r v ↦ ?_
    have entry := ((start.snd.pull (r.trans l)).get (i := fun i ↦ i.1.2) (u.pull r)).get
      (i := fun i ↦ i.2) v
    have edge := ((edges.pull (r.trans l)).get (i := fun i ↦ i.1.2) (u.pull r)).get
      (i := fun i ↦ i.2) v
    refine (edge.holds.ite (entry.subQ (delta.pull (r.trans l))) entry).congr fun i ↦ ?_
    by_cases h : ((L i.1.1).node.e i.1.2, (L i.1.1).node.e i.2) ∈ D i.1.1
    all_goals unfold D L at h
    all_goals simp [next, pulse, h]

end GroupOptimization.DeltaModularIP.Shared.Stable.Peel

end

/-! # Bounded storage throughout the path extraction loop -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Peel

open Finset GroupSFM.Machine RationalTape
open scoped Classical

private theorem size_le {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ratSize (x : ℚ) ≤ ratSize (y : ℚ) := by
  have le : x.natAbs ≤ y.natAbs := by omega
  simp only [ratSize, Rat.num_intCast, Rat.den_intCast]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size le) _) _

private theorem residual_width (res : (
    ∀ {V : Type} [Fintype V] (L : Numbering V) {z : V} {k : ℤ}
      {f : Node V → Node V → ℤ}, Flow f z k → ∀ j : ℕ,
      let p := state L z k f j
      Flow p.2 z p.1 ∧ p.1 ≤ k ∧ p.2 ≤ f ∧
        (0 < p.1 → Thin (path L z p.2) (z,false) (z,true) ∧ path L z p.2 ⊆ live f))) {m : ℕ} {z : Fin m} {k : ℤ}
    {f : Node (Fin m) → Node (Fin m) → ℤ} (flow : Flow f z k) (j : ℕ) :
    (encode (state (Numbering.fin m) z k f j)).width ≤ (encode (k,f)).width := by
  obtain ⟨current, le, sub, _⟩ := res (Numbering.fin m) flow j
  simp only [encode, Value.width, Numbering.loads, Value.integerMatrix,
    Value.integerVector, Value.rats, Matrix.of_apply]
  refine max_le_max (size_le current.1 le) ?_
  refine Finset.sup_le fun i hi ↦ le_trans ?_ (Finset.le_sup hi)
  refine Finset.sup_le fun t ht ↦ le_trans ?_ (Finset.le_sup ht)
  exact size_le (current.2.1 _ _) (sub _ _)

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {z : ∀ i, Fin (n i)}
    {k : Ω → ℤ} {f : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → ℤ} {j : Ω → ℕ}

theorem stateCode (res : (
    ∀ {V : Type} [Fintype V] (L : Numbering V) {z : V} {k : ℤ}
      {f : Node V → Node V → ℤ}, Flow f z k → ∀ j : ℕ,
      let p := state L z k f j
      Flow p.2 z p.1 ∧ p.1 ≤ k ∧ p.2 ≤ f ∧
        (0 < p.1 → Thin (path L z p.2) (z,false) (z,true) ∧ path L z p.2 ⊆ live f))) (flow : ∀ i, Flow (f i) (z i) (k i))
    (first : SP E (fun i ↦ .idx (z i).val))
    (start : SP E (fun i ↦ Value.pair (.rat (k i)) ((Numbering.fin (n i)).node.loads (f i))))
    (count : SP E (fun i ↦ .idx (j i))) :
    SP E (fun i ↦
      let p := state (Numbering.fin (n i)) (z i) (k i) (f i) (j i)
      Value.pair (.rat p.1) ((Numbering.fin (n i)).node.loads p.2)) := by
  let p := fun i ↦ state (Numbering.fin (n i)) (z i) (k i) (f i)
  refine start.share fun F l init width ↦ ?_
  have store : Storage F j (fun i t ↦ encode (p i t)) (fun _ _ _ ↦ True) := by
    constructor
    · refine (init.words.pull Sigma.fst).mono fun i ↦ ?_
      simp [encode, Value.words, Numbering.loads, Value.integerMatrix,
        Value.integerVector, Value.rats]
    · exact ((width.pull Sigma.fst).restrict (fun _ _ h ↦ h.1)).mono
        fun i ↦ residual_width res (flow i.1) _
  refine (count.pull l).fold init store fun H r _ current ↦ ?_
  exact nextCode (E := H) (n := fun i ↦ n i.1) (z := fun i ↦ z i.1)
    (k := fun i ↦ (p i.1 i.2.val).1) (f := fun i ↦ (p i.1 i.2.val).2)
    (first.pull (r.trans l)) current

end GroupOptimization.DeltaModularIP.Shared.Stable.Peel

/-! # Enumerating parity arcs in a numbered table -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.PatternCode

open Finset GroupSFM.Machine WalkLP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {D H : ∀ i, Finset (Node (Fin (n i)) × Node (Fin (n i)))}
    {u v : ∀ i, Node (Fin (n i))}

theorem vertexCount (data : SP E (fun i ↦ (states (n i)).edges (D i))) :
    SP E (fun i ↦ .idx (n i)) := by
  have size : SP E (fun i ↦ .idx (n i * 2)) := data.len
  let R := fun i (j : Fin (n i * 2 + 1)) ↦ j.val * 2 = n i * 2
  have ex (i) : ∃ j, R i j := ⟨⟨n i, by omega⟩, rfl⟩
  refine ((size.add (Run.const E 1)).selectIndex (R := R) ex ?_).congr fun i ↦ ?_
  · exact fun F l j ↦ (j.mul (Run.const F 2)).eq (size.pull l)
  · have h := pick_spec (ex i)
    exact congrArg Value.idx (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h)

theorem readEdge (data : SP E (fun i ↦ (states (n i)).edges (D i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ .bit (decide ((u i, v i) ∈ D i))) := by
  have row := data.get (i := fun i ↦ (states (n i)).e.symm (u i)) p
  refine (row.get (i := fun i ↦ (states (n i)).e.symm (v i)) q).congr fun i ↦ ?_
  simp only [Equiv.apply_symm_apply]

theorem someArc (data : SP E (fun i ↦ (states (n i)).edges (D i)))
    (Q : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → Prop) [∀ i u, DecidablePred (Q i u)]
    (test : ∀ {Ξ : Type} {F : Env Ξ} {π : Ξ → Ω}
      {a b : ∀ i, Node (Fin (n (π i)))}, Lift F E π →
      SP F (fun i ↦ (states (n (π i))).key (a i)) →
      SP F (fun i ↦ (states (n (π i))).key (b i)) →
      SP F (fun i ↦ .bit (decide (Q (π i) (a i) (b i))))) :
    SP E (fun i ↦ .bit (decide (∃ a b, (a,b) ∈ D i ∧ Q i a b))) := by
  let L := fun i ↦ states (n i)
  let P := fun i (a b : Fin (L i).n) ↦
    ((L i).e a, (L i).e b) ∈ D i ∧ Q i ((L i).e a) ((L i).e b)
  have size : SP E (fun i ↦ .idx (L i).n) := data.len
  refine (size.any (R := fun i a ↦ ∃ b, P i a b) ?_).iff fun i ↦ ?_
  · intro _ l p
    refine (size.pull l).any (R := fun i b ↦ P i.1 i.2 b) fun F r q ↦ ?_
    have a : SP F (fun i ↦ (L i.1.1).key ((L i.1.1).e i.1.2)) :=
      (p.pull r).congr fun _ ↦ by simp [Numbering.key]
    have b : SP F (fun i ↦ (L i.1.1).key ((L i.1.1).e i.2)) :=
      q.congr fun _ ↦ by simp [Numbering.key]
    exact (readEdge (data.pull (r.trans l)) a b).conj (test (r.trans l) a b)
  · constructor
    · rintro ⟨a,b,h⟩
      exact ⟨_,_,h⟩
    · rintro ⟨a,b,h⟩
      obtain ⟨x,rfl⟩ := (L i).e.surjective a
      obtain ⟨y,rfl⟩ := (L i).e.surjective b
      exact ⟨x,y,h⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.PatternCode

/-! # Computing the bit transitions for each pair of physical sites -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.PatternCode

open Finset GroupSFM.Machine WalkLP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {D H : ∀ i, Finset (Node (Fin (n i)) × Node (Fin (n i)))}
    {u v : ∀ i, Node (Fin (n i))}

private theorem update {a b : ∀ i, Node (Fin (n i))}
    (holes : SP E (fun i ↦ (states (n i)).edges (H i)))
    (p : SP E (fun i ↦ (states (n i)).key (a i)))
    (q : SP E (fun i ↦ (states (n i)).key (b i)))
    (s : SP E (fun i ↦ Numbering.binary.key (u i).2))
    (t : SP E (fun i ↦ Numbering.binary.key (v i).2)) :
    SP E (fun i ↦ .bit (decide ((v i).2 =
      if (a i,b i) ∈ H i then false else !(u i).2))) := by
  have hit := readEdge holes p q
  have reset := (t.eqFin (side false)).iff (B := fun i ↦ (v i).2 = false)
    fun _ ↦ Numbering.binary.e.symm.injective.eq_iff
  have flip := (t.eqFin s).neg.iff (B := fun i ↦ (v i).2 ≠ (u i).2)
    fun _ ↦ not_congr Numbering.binary.e.symm.injective.eq_iff
  refine (hit.ite reset flip).congr fun i ↦ ?_
  by_cases mem : (a i,b i) ∈ H i <;>
    cases (u i).2 <;> cases (v i).2 <;> simp [mem]

private theorem stepCode (data : SP E (fun i ↦ (states (n i)).edges (D i)))
    (holes : SP E (fun i ↦ (states (n i)).edges (H i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ .bit (decide ((u i,v i) ∈ transitions (D i) (H i)))) := by
  have size := vertexCount data
  obtain ⟨x,s⟩ := nodeParts size p
  obtain ⟨y,t⟩ := nodeParts size q
  let Q := fun i (a b : Node (Fin (n i))) ↦ a.1 = (u i).1 ∧ b.1 = (v i).1 ∧
    (v i).2 = if (a,b) ∈ H i then false else !(u i).2
  refine (someArc data Q ?_).iff fun i ↦ ?_
  · intro Ξ F π a b l ha hb
    have left := (nodeParts (size.pull l) ha).1.eqFin (x.pull l)
    have right := (nodeParts (size.pull l) hb).1.eqFin (y.pull l)
    have step := update (u := fun i ↦ u (π i)) (v := fun i ↦ v (π i))
      (holes.pull l) ha hb (s.pull l) (t.pull l)
    exact left.conj (right.conj step)
  · rw [mem_transitions]
    refine exists_congr fun a ↦ exists_congr fun b ↦ ?_
    by_cases h : (a,b) ∈ H i <;> simp [Q,h]

theorem transitionsCode (data : SP E (fun i ↦ (states (n i)).edges (D i)))
    (holes : SP E (fun i ↦ (states (n i)).edges (H i))) :
    SP E (fun i ↦ (states (n i)).edges (transitions (D i) (H i))) := by
  let L := fun i ↦ states (n i)
  have size : SP E (fun i ↦ .idx (L i).n) := data.len
  refine size.vec fun _ l p ↦ (size.pull l).vec fun F r q ↦ ?_
  have a : SP F (fun i ↦ (L i.1.1).key ((L i.1.1).e i.1.2)) :=
    (p.pull r).congr fun _ ↦ by simp [Numbering.key]
  have b : SP F (fun i ↦ (L i.1.1).key ((L i.1.1).e i.2)) :=
    q.congr fun _ ↦ by simp [Numbering.key]
  refine (stepCode (data.pull (r.trans l)) (holes.pull (r.trans l)) a b).congr fun i ↦ ?_
  apply congrArg Value.bit
  apply congrArg (@decide _)
  exact Subsingleton.elim _ _

end GroupOptimization.DeltaModularIP.Shared.Stable.PatternCode

/-! # Computing touched vertices and the recovered pattern -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset GroupSFM.Machine WalkLP
open scoped Classical

open PatternCode

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {D H : ∀ i, Finset (Node (Fin (n i)) × Node (Fin (n i)))}
    {z : ∀ i, Fin (n i)} {b : Ω → Bool}

private theorem encodeSet {S : ∀ i, Finset (Fin (n i))}
    (h : SP E (fun i ↦ .vec (n i) fun j ↦ .bit (decide (j ∈ S i)))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (S i)) := by
  refine h.congr fun i ↦ congrArg (Value.vec _) ?_
  funext j
  apply congrArg Value.bit
  apply congrArg (@decide (j ∈ S i))
  exact Subsingleton.elim _ _

theorem touchedCode (data : SP E (fun i ↦ (Numbering.fin (n i)).node.edges (D i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (touched (D i))) := by
  have size := vertexCount data
  refine encodeSet (size.vec fun F l j ↦ ?_)
  let Q := fun i : Steps n ↦ fun a b : Node (Fin (n i.1)) ↦ a.1 = i.2 ∨ b.1 = i.2
  refine (someArc (data.pull l) Q ?_).iff fun _ ↦ mem_touched.symm
  intro Ξ M π a b r p q
  have count := size.pull (r.trans l)
  exact ((nodeParts count p).1.eqFin (j.pull r)).disj ((nodeParts count q).1.eqFin (j.pull r))

private theorem startKey (hz : SP E (fun i ↦ .idx (z i).val))
    (bit : SP E (fun i ↦ .bit (b i))) :
    SP E (fun i ↦ (states (n i)).key (z i,b i)) := by
  refine (bit.holds.ite (nodeKey hz true) (nodeKey hz false)).congr fun i ↦ ?_
  cases h : b i <;> simp

private theorem visited {W : Ω → Type} [∀ i, Fintype (W i)] {L : ∀ i, Numbering (W i)}
    {B : ∀ i, Finset (W i × W i)} {s t : ∀ i, W i}
    (seen : SP E (fun i ↦ (L i).bits (visit (B i) (s i) (L i).n)))
    (last : SP E (fun i ↦ (L i).key (t i))) :
    SP E (fun i ↦ .bit (decide (CanReach (B i) (s i) (t i)))) := by
  refine (seen.get (i := fun i ↦ (L i).e.symm (t i)) last).iff fun i ↦ ?_
  rw [Equiv.apply_symm_apply, visitAll]

theorem patternCode (data : SP E (fun i ↦ (Numbering.fin (n i)).node.edges (D i)))
    (hz : SP E (fun i ↦ .idx (z i).val))
    (holes : SP E (fun i ↦ (Numbering.fin (n i)).node.edges (H i)))
    (bit : SP E (fun i ↦ .bit (b i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (pattern (D i) (z i) (H i) (b i))) := by
  have seen := Numbering.visitCode (transitionsCode data holes) (startKey hz bit)
  have touch := touchedCode data
  refine encodeSet ((vertexCount data).vec fun F l j ↦ ?_)
  have mem := Relax.CoreCode.memCode (touch.pull l) j
  have hit := visited (seen.pull l) (nodeKey j true)
  refine (mem.conj hit).iff fun i ↦ ?_
  rw [pattern, mem_filter]

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # A single candidate from the routed dual certificate -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Scan

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin WalkLP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {Z : ∀ i, Solution (Fin (n i))}

theorem trialCode (K : ℕ) {z : ∀ i, Fin (n i)}
    {j : ∀ i, Fin (iterations (vertices (n i))).n}
    {q : ∀ i, Fin (guesses (vertices (n i)) K).n} {b : Ω → Bool}
    (cert : ∀ i, (model (G i) (A i) (w i)).Cert (Z i))
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y))
    (hz : SP E (fun i ↦ .idx (z i).val)) (hj : SP E (fun i ↦ .idx (j i).val))
    (hq : SP E (fun i ↦ .idx (q i).val)) (hb : SP E (fun i ↦ .bit (b i))) :
    SP E (fun i ↦ (trial (vertices (n i)) (G i) (A i) (Z i) K (z i) (j i) (q i) (b i)).encode
      (vertices (n i))) := by
  have start := routeData (Z := Z) graph set data hz
  have flow := fun i ↦ (routed _ _ _ _ (cert i)).1 (z i)
  have state := Peel.stateCode Peel.allResiduals flow hz start hj
  have path := Peel.pathCode hz state.snd
  have holes := smallEdges K (L := fun i ↦ states (n i)) (a := q)
    (statesCount (n := n) graph.len) hq
  have masks := (touchedCode path).both (patternCode path hz holes hb)
  refine Run.both (P := fun _ _ ↦ True) ?_ masks
  refine ((Run.zeroQ E).ltQ state.fst).congr fun i ↦ ?_
  apply congrArg Value.bit
  apply decide_eq_decide.mpr
  simp [trial, current, vertices]

end GroupOptimization.DeltaModularIP.Shared.Stable.Scan

end

/-! # Flattening the rectangular trial table in the declared order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Scan

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin WalkLP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {Z : ∀ i, Solution (Fin (n i))}

private theorem startBits :
    SP E (fun _ ↦ Numbering.binary.table Value.bit) := by
  refine (Run.const E Numbering.binary.n).vec fun F _ j ↦ ?_
  refine (j.eqFin (side true)).congr fun i ↦ ?_
  apply congrArg Value.bit
  simp [Equiv.eq_symm_apply]

private theorem candidates (K : ℕ) {z : ∀ i, Fin (n i)}
    {j : ∀ i, Fin (iterations (vertices (n i))).n}
    (cert : ∀ i, (model (G i) (A i) (w i)).Cert (Z i))
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y))
    (hz : SP E (fun i ↦ .idx (z i).val)) (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ ((guesses (vertices (n i)) K).prod Numbering.binary).table fun a ↦
      (trial (vertices (n i)) (G i) (A i) (Z i) K (z i) (j i) a.1 a.2).encode
        (vertices (n i))) := by
  have bits := startBits (E := E)
  have m := statesCount (n := n) graph.len
  have count : SP E (fun i ↦ .idx (guesses (vertices (n i)) K).n) :=
    smallCount K (m.mul m)
  refine NumberLP.prodTable (fun i ↦ guesses (vertices (n i)) K) (fun _ ↦ Numbering.binary)
    _ bits.len ?_
  refine count.vec fun _ l q ↦ (bits.len.pull l).vec fun F r b ↦ ?_
  have bit := (bits.pull (r.trans l)).get (i := fun i ↦ i.2) b
  exact trialCode (E := F) K (fun i ↦ cert i.1.1) (graph.pull (r.trans l))
    (set.pull (r.trans l)) (data.pull (r.trans l)) (hz.pull (r.trans l))
    (hj.pull (r.trans l)) (q.pull r) bit

private theorem iterationsCode (K : ℕ) {z : ∀ i, Fin (n i)}
    (cert : ∀ i, (model (G i) (A i) (w i)).Cert (Z i))
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y))
    (hz : SP E (fun i ↦ .idx (z i).val)) :
    SP E (fun i ↦ ((iterations (vertices (n i))).prod
      ((guesses (vertices (n i)) K).prod Numbering.binary)).table fun a ↦
      (trial (vertices (n i)) (G i) (A i) (Z i) K (z i) a.1 a.2.1 a.2.2).encode
        (vertices (n i))) := by
  have m := statesCount (n := n) graph.len
  have count : SP E (fun i ↦ .idx (iterations (vertices (n i))).n) := m.mul m
  refine NumberLP.prodTable (fun i ↦ iterations (vertices (n i)))
    (fun i ↦ (guesses (vertices (n i)) K).prod Numbering.binary) _
    ((smallCount K count).mul (Run.const E 2)) ?_
  refine count.vec fun F l j ↦ ?_
  exact candidates (E := F) K (fun i ↦ cert i.1) (graph.pull l) (set.pull l)
    (data.pull l) (hz.pull l) j

theorem arrayCode (K : ℕ)
    (cert : ∀ i, (model (G i) (A i) (w i)).Cert (Z i))
    (graph : SP E (fun i ↦ (vertices (n i)).graph (G i)))
    (set : SP E (fun i ↦ (vertices (n i)).bits (A i)))
    (data : SP E (fun i ↦ (rows (n i)).weights (Z i).y)) :
    SP E (fun i ↦ offers (Numbering.fin (n i))
      (array (Numbering.fin (n i)) (G i) (A i) (Z i) K)) := by
  have size : SP E (fun i ↦ .idx (n i)) := graph.len
  have m := statesCount size
  have count := m.mul m
  refine NumberLP.prodTable (fun i ↦ vertices (n i))
    (fun i ↦ (iterations (vertices (n i))).prod
      ((guesses (vertices (n i)) K).prod Numbering.binary))
    (fun i a ↦ (trial (vertices (n i)) (G i) (A i) (Z i) K a.1 a.2.1 a.2.2.1 a.2.2.2).encode
      (vertices (n i))) (count.mul ((smallCount K count).mul (Run.const E 2))) ?_
  refine size.vec fun F l z ↦ ?_
  exact iterationsCode (E := F) K (fun i ↦ cert i.1) (graph.pull l) (set.pull l)
    (data.pull l) z

end GroupOptimization.DeltaModularIP.Shared.Stable.Scan

end

/-! # From the walk LP to a binary-time shortlist program -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin WalkLP
open scoped Classical

theorem scanCode (proof : (
    open Finset Matrix in
    ∀ {V : Type} [Fintype V] (L : Numbering V) (G : Graph V) (A : Finset V) (w : V → ℤ)
      (Z : Solution V) (r : ℕ), Pack G A r → Supported G A w → (model G A w).Cert Z →
      Shortlist G A w (Scan.array L G A Z (48*r)))) (r : ℕ)
    {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (graph : Binary src (fun i ↦ (vertices (n i)).graph (G i)))
    (set : Binary src (fun i ↦ (vertices (n i)).bits (A i)))
    (weights : Binary src (fun i ↦ (vertices (n i)).weights (w i)))
    (pack : ∀ i, Pack (G i) (A i) r) (sat : ∀ i, Supported (G i) (A i) (w i)) :
    ∃ m : Ω → ℕ, ∃ a : ∀ i, Fin (m i) → Cut (Fin (n i)),
      (∀ i, Shortlist (G i) (A i) (w i) (a i)) ∧
      Binary src (fun i ↦ offers (Numbering.fin (n i)) (a i)) := by
  obtain ⟨Z, cert, data⟩ := WalkLP.solve seed graph set weights sat
  refine ⟨_, fun i ↦ Scan.array (vertices (n i)) (G i) (A i) (Z i) (48*r),
    fun i ↦ proof _ _ _ _ _ r (pack i) (sat i) (cert i), ?_⟩
  exact Binary.map seed (graph.pair (set.pair data)) fun _ h ↦
    Scan.arrayCode (48*r) cert h.fst h.snd.fst h.snd.snd

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Computing the lower candidate and its two signed readings

The initial integer quotient is taken on the integer machine. The
remaining tests only require rational arithmetic and table lookups.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open GroupSFM GroupSFM.Machine TrimodularIP.Margin
open Clause (Literal)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {t : ∀ i, Fin (n i) → ℤ}

theorem floorCode {src : Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (gridData : Binary src (fun i ↦ .integerVector (t i))) :
    Binary src (fun i ↦ .integerVector (floor (t i))) := by
  refine TrimodularIP.Program.computeAct seed gridData fun D hs h ↦ ?_
  exact TrimodularIP.Short.Translation.divideCode (d := fun _ ↦ 2) hs h
    ((Run.const D 2).castQ)

namespace RoundCode

variable {u : ∀ i, Literal (Fin (n i))}

theorem flag {s : Ω → Bool} (key : SP E (fun i ↦ Numbering.binary.key (s i))) :
    SP E (fun i ↦ .bit (decide (s i = true))) :=
  (key.eqFin (WalkLP.side true)).iff fun _ ↦ Numbering.binary.e.symm.injective.eq_iff

theorem optionCode (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i))) :
    SP E (fun i ↦ .rat (option (t i) (u i))) := by
  obtain ⟨j,b⟩ := WalkLP.nodeParts floors.len key
  have z := floors.entry j
  exact ((flag b).ite (z.addQ (Run.oneQ E)) z).congr fun i ↦ by
    cases h : (u i).2 <;> simp [option,h]

theorem highCode (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i))) :
    SP E (fun i ↦ .rat (high (t i) (u i))) := by
  have bit := flag (WalkLP.nodeParts floors.len key).2
  have y := optionCode floors key
  exact (bit.ite y y.negQ).congr fun i ↦ by cases h : (u i).2 <;> simp [high, act, h]

theorem lowCode (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i))) :
    SP E (fun i ↦ .rat (low (t i) (u i))) := by
  obtain ⟨j,b⟩ := WalkLP.nodeParts floors.len key
  have z := floors.entry j
  exact ((flag b).ite z (z.addQ (Run.oneQ E)).negQ).congr fun i ↦ by
    cases h : (u i).2 <;> simp [low, option, act, h]

theorem oddCode (gridData : SP E (fun i ↦ .integerVector (t i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i))) :
    SP E (fun i ↦ .bit (decide ((u i).2 = true → t i (u i).1 % 2 = 1))) := by
  obtain ⟨j,b⟩ := WalkLP.nodeParts floors.len key
  have z := floors.entry j
  refine (flag b).imp (((gridData.entry j).eqQ ((z.addQ z).addQ (Run.oneQ E))).iff ?_)
  intro i
  norm_cast
  unfold floor
  omega

end RoundCode

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

/-! # Reading signed bounds and testing forbidden pairs -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box.RoundCode

open GroupSFM.Machine
open Clause (Literal)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {C : ∀ i, System (Fin (n i))} {t : ∀ i, Fin (n i) → ℤ}
    {u v : ∀ i, Literal (Fin (n i))}

theorem boundCode (arg : SP E (fun i ↦ data (C i)))
    (p : SP E (fun i ↦ (WalkLP.states (n i)).key (u i)))
    (q : SP E (fun i ↦ (WalkLP.states (n i)).key (v i))) :
    SP E (fun i ↦ .rat ((C i).bound (u i) (v i))) := by
  let R := fun i ↦ WalkLP.states (n i)
  have row := arg.snd.snd.get (i := fun i ↦ (R i).e.symm (u i)) p
  refine (row.get (i := fun i ↦ (R i).e.symm (v i)) q).congr fun i ↦ ?_
  change Value.rat ((C i).bound ((R i).e ((R i).e.symm (u i)))
    ((R i).e ((R i).e.symm (v i)))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem edgeCode (size : SP E (fun i ↦ .idx (n i))) (arg : SP E (fun i ↦ data (C i)))
    (p : SP E (fun i ↦ (WalkLP.states (n i)).key (u i)))
    (q : SP E (fun i ↦ (WalkLP.states (n i)).key (v i))) :
    SP E (fun i ↦ .bit (decide (edge (C i) (u i) (v i)))) := by
  have dif := ((WalkLP.nodeParts size p).1.eqFin (WalkLP.nodeParts size q).1).neg
  have lim := (Run.const E 2).castQ.mulQ arg.fst.castQ
  exact (dif.conj ((boundCode arg p q).ltQ lim)).iff fun _ ↦ by
    unfold edge
    norm_cast

theorem badCode (arg : SP E (fun i ↦ data (C i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (p : SP E (fun i ↦ (WalkLP.states (n i)).key (u i)))
    (q : SP E (fun i ↦ (WalkLP.states (n i)).key (v i))) :
    SP E (fun i ↦ .bit (decide (bad (C i) (t i) (u i) (v i)))) := by
  have sum := (highCode floors p).addQ (highCode floors q)
  exact ((edgeCode floors.len arg p q).conj ((boundCode arg p q).ltQ sum)).iff fun _ ↦ by
    unfold bad
    norm_cast

theorem graphCode (arg : SP E (fun i ↦ data (C i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i)))) :
    SP E (fun i ↦ (WalkLP.states (n i)).graph (rounding (C i) (t i)).relation) := by
  have count := WalkLP.statesCount floors.len
  refine count.vec fun D l j ↦ (count.pull l).vec fun F k m ↦ ?_
  have p := WalkLP.atKey (E := D) (fun i ↦ WalkLP.states (n i.1)) j
  have q := WalkLP.atKey (E := F) (fun i ↦ WalkLP.states (n i.1.1)) m
  exact badCode ((arg.pull l).pull k) ((floors.pull l).pull k) (p.pull k) q

end GroupOptimization.DeltaModularIP.Shared.Stable.Box.RoundCode

/-! # Checking individual bits against both signs and all partners -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box.RoundCode

open GroupSFM.Machine
open Clause (Literal)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {C : ∀ i, System (Fin (n i))} {t : ∀ i, Fin (n i) → ℤ}
    {u : ∀ i, Literal (Fin (n i))} {x : Ω → ℤ}

private theorem partner (arg : SP E (fun i ↦ data (C i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i)))
    (value : SP E (fun i ↦ .rat (x i))) :
    SP E (fun i ↦ .bit (decide (∀ j, edge (C i) (u i) j →
      x i + low (t i) j ≤ (C i).bound (u i) j))) := by
  let R := fun i ↦ WalkLP.states (n i)
  let P := fun i j ↦ edge (C i) (u i) j → x i + low (t i) j ≤ (C i).bound (u i) j
  refine ((WalkLP.statesCount floors.len).all (R := fun i j ↦ P i ((R i).e j)) ?_).iff
    fun i ↦ ?_
  · intro F l j
    have q := WalkLP.atKey (E := F) (fun i ↦ R i.1) j
    have yes := edgeCode (floors.len.pull l) (arg.pull l) (key.pull l) q
    have bound := boundCode (arg.pull l) (key.pull l) q
    have sum := (value.pull l).addQ (lowCode (floors.pull l) q)
    exact (yes.imp (sum.leQ bound)).iff fun _ ↦ by unfold P; norm_cast
  exact ⟨fun h j ↦ by simpa only [Equiv.apply_symm_apply] using h ((R i).e.symm j),
    fun h j ↦ h _⟩

private theorem sideCode (s : Bool) (arg : SP E (fun i ↦ data (C i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i))) :
    SP E (fun i ↦ .bit (decide (
      act s (option (t i) (u i)) ≤ (C i).upper ((u i).1,s) ∧
      ∀ j, edge (C i) ((u i).1,s) j →
        act s (option (t i) (u i)) + low (t i) j ≤ (C i).bound ((u i).1,s) j))) := by
  have p := WalkLP.nodeKey (WalkLP.nodeParts floors.len key).1 s
  have upper := WalkLP.atWeight (fun i ↦ WalkLP.states (n i))
    (c := fun i ↦ (C i).upper) arg.snd.fst p
  have value : SP E (fun i ↦ .rat (act s (option (t i) (u i)) : ℤ)) := by
    cases s
    · exact (optionCode floors key).negQ.congr fun _ ↦ by simp [act]
    exact optionCode floors key
  exact ((value.leQ upper).conj (partner arg floors p value)).iff fun _ ↦ by norm_cast

theorem acceptsCode (arg : SP E (fun i ↦ data (C i)))
    (gridData : SP E (fun i ↦ .integerVector (t i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i))) :
    SP E (fun i ↦ .bit (decide (accepts (C i) (t i) (u i)))) := by
  have sides := (sideCode false arg floors key).conj (sideCode true arg floors key)
  refine ((oddCode gridData floors key).conj sides).iff fun i ↦ ?_
  unfold accepts
  apply and_congr_right
  intro _
  exact ⟨fun h ↦ ⟨fun s ↦ by cases s; exact h.1.1; exact h.2.1,
      fun s ↦ by cases s; exact h.1.2; exact h.2.2⟩,
    fun h ↦ ⟨⟨h.1 false,h.2 false⟩,⟨h.1 true,h.2 true⟩⟩⟩

theorem maskCode (arg : SP E (fun i ↦ data (C i)))
    (gridData : SP E (fun i ↦ .integerVector (t i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i)))) :
    SP E (fun i ↦ (WalkLP.states (n i)).bits (Clause.allowed (rounding (C i) (t i)))) := by
  refine (WalkLP.statesCount gridData.len).vec fun D l j ↦ ?_
  have p := WalkLP.atKey (E := D) (fun i ↦ WalkLP.states (n i.1)) j
  refine (acceptsCode (arg.pull l) (gridData.pull l) (floors.pull l) p).congr fun _ ↦ ?_
  apply congrArg Value.bit
  apply decide_eq_decide.mpr
  rw [Clause.allowed, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Stable.Box.RoundCode

/-! # Compiling signed rounding constraints into a binary clause system -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open GroupSFM.Machine TrimodularIP.Margin

variable {Ω : Type} {n : Ω → ℕ} {C : ∀ i, System (Fin (n i))}
    {t : ∀ i, Fin (n i) → ℤ}

/-- The entire conversion after the integer division uses rational registers. -/
theorem roundingWithFloor {E : Env Ω} (arg : SP E (fun i ↦ data (C i)))
    (gridData : SP E (fun i ↦ .integerVector (t i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i)))) :
    SP E (fun i ↦
      let R := (Numbering.fin (n i)).node
      let A := rounding (C i) (t i)
      Value.pair (R.bits (Clause.allowed A)) (R.graph A.relation)) :=
  (RoundCode.maskCode arg gridData floors).both (RoundCode.graphCode arg floors)

theorem roundingCode {src : Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ data (C i)))
    (gridData : Binary src (fun i ↦ .integerVector (t i))) :
    Binary src (fun i ↦
      let R := (Numbering.fin (n i)).node
      let A := rounding (C i) (t i)
      Value.pair (R.bits (Clause.allowed A)) (R.graph A.relation)) :=
  Binary.map seed (arg.pair (gridData.pair (floorCode seed gridData))) fun _ h ↦
    roundingWithFloor h.fst h.snd.fst h.snd.snd

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

/-! # The literal carried by each point

The first block stores the true literal at each variable. In the
rectangular block the false literal is constant along each row.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {C : ∀ i, System (Fin (n i))}

theorem literalTable (size : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ (points (n i)).table fun u ↦ (Numbering.fin (n i)).node.key (literal u)) := by
  let L := fun i ↦ Numbering.fin (n i)
  let N := fun i ↦ (L i).node
  have count := WalkLP.statesCount size
  refine NumberLP.sumTable L (fun i ↦ (L i).prod (N i))
    (fun i u ↦ (N i).key (literal u)) ?_ ?_
  · exact size.vec fun _ _ j ↦ WalkLP.nodeKey j true
  refine NumberLP.prodTable L N (fun i u ↦ (N i).key (literal (.inr u))) count ?_
  exact size.vec fun _ l j ↦ (count.pull l).vec fun _ r _ ↦ WalkLP.nodeKey (j.pull r) false

theorem activeCode (size : SP E (fun i ↦ .idx (n i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).node.bits (allowed (C i)))) :
    SP E (fun i ↦ (points (n i)).bits (active (C i))) := by
  have table := literalTable size
  refine table.len.vec fun _ l j ↦ ?_
  have k := (table.pull l).get (i := fun i ↦ i.2) j
  refine ((bits.pull l).get (i := fun i ↦ (Numbering.fin (n i.1)).node.e.symm
    (literal ((points (n i.1)).e i.2))) k).congr fun i ↦ ?_
  simp [allowed, active]

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause

/-! # A constant number of lookups per adjacency test

The witnesses to a ban are forced by the literals at the two endpoints.
Testing the two reference indices then selects the correct copies.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause

open GroupSFM.Machine
open scoped Classical

private theorem literal_ref {V : Type} (x y : Literal V) : literal (ref x y) = x := by
  rcases x with ⟨i,_|_⟩ <;> rfl

private theorem adjacency {V : Type} (C : System V) (u v : Point V) :
    (graph C).adj u v ↔
      ((literal u).1 = (literal v).1 ∧ (literal u).2 ≠ (literal v).2) ∨
      (C.ban (literal u) (literal v) ∧ u = ref (literal u) (literal v) ∧
        v = ref (literal v) (literal u)) := by
  change adjacent C u v ↔ _
  unfold adjacent
  apply or_congr
  · cases u <;> cases v <;> simp [link, literal, eq_comm]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    simpa only [literal_ref, and_self, and_true] using h
  exact fun h ↦ ⟨_,_,h⟩

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {C : ∀ i, System (Fin (n i))}

private theorem refKey {x y : ∀ i, Literal (Fin (n i))}
    (size : SP E (fun i ↦ .idx (n i)))
    (a : SP E (fun i ↦ (Numbering.fin (n i)).node.key (x i)))
    (b : SP E (fun i ↦ (Numbering.fin (n i)).node.key (y i))) :
    SP E (fun i ↦ (points (n i)).key (ref (x i) (y i))) := by
  obtain ⟨j,flag⟩ := WalkLP.nodeParts size a
  have yes := (flag.eqFin (WalkLP.side true)).iff (B := fun i ↦ (x i).2 = true)
    fun _ ↦ Numbering.binary.e.symm.injective.eq_iff
  have left : SP E (fun i ↦ (points (n i)).key (.inl (x i).1)) := j
  have right : SP E (fun i ↦ (points (n i)).key (.inr ((x i).1, y i))) :=
    size.add ((WalkLP.statesCount size).packIndex j b)
  refine (yes.ite left right).congr fun i ↦ ?_
  cases h : (x i).2 <;> simp [ref, h]

theorem cellCode {u v : ∀ i, Point (Fin (n i))}
    (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ (Numbering.fin (n i)).node.graph (C i).relation))
    (p : SP E (fun i ↦ (points (n i)).key (u i)))
    (q : SP E (fun i ↦ (points (n i)).key (v i)))
    (a : SP E (fun i ↦ (Numbering.fin (n i)).node.key (literal (u i))))
    (b : SP E (fun i ↦ (Numbering.fin (n i)).node.key (literal (v i)))) :
    SP E (fun i ↦ .bit (decide ((graph (C i)).adj (u i) (v i)))) := by
  obtain ⟨x,xbit⟩ := WalkLP.nodeParts size a
  obtain ⟨y,ybit⟩ := WalkLP.nodeParts size b
  have same := (x.eqFin y).conj (xbit.eqFin ybit).neg
  have ban := (data.get (i := fun i ↦ (Numbering.fin (n i)).node.e.symm (literal (u i))) a).get
    (i := fun i ↦ (Numbering.fin (n i)).node.e.symm (literal (v i))) b
  have left := p.eqFin (refKey size a b)
  have right := q.eqFin (refKey size b a)
  refine (same.disj (ban.conj (left.conj right))).iff fun i ↦ ?_
  rw [adjacency]
  simp [System.relation]

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause

/-! # Generating the full adjacency matrix from signed constraints -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause

open GroupSFM.Machine

theorem graphCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {C : ∀ i, System (Fin (n i))}
    (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ (Numbering.fin (n i)).node.graph (C i).relation)) :
    SP E (fun i ↦ (points (n i)).graph (graph (C i))) := by
  have table := literalTable size
  refine table.len.vec fun D l j ↦ (table.len.pull l).vec fun F k t ↦ ?_
  have p := WalkLP.atKey (E := D) (fun i ↦ points (n i.1)) j
  have q := WalkLP.atKey (E := F) (fun i ↦ points (n i.1.1)) t
  have a := (table.pull l).get (i := fun i ↦ i.2) j
  have b := ((table.pull l).pull k).get (i := fun i ↦ i.2) t
  exact cellCode ((size.pull l).pull k) ((data.pull l).pull k) (p.pull k) q (a.pull k) b

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause

/-! # Choosing between colors and extending a stable set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} {G : Graph V} {A B C S U : Finset V}
    {a : V → ℤ} {d g r : ℕ} {μ : V → V → ℚ}

theorem Pack.mono (p : Pack G A r) (sub : B ⊆ A) : Pack G B r :=
  fun D le ↦ p D (fun i ↦ (le i).trans sub)

theorem Girth.mono (h : Girth G U a g) (sub : A ⊆ U) : Girth G A a g :=
  fun x n walk ↦ h x n (walk.mono sub)

theorem shortest (odd : Odd G A) (a : V → ℤ) : ∃ g, Girth G A a g ∧ ∃ x, Walk G A a x x true g := by
  obtain ⟨x,m,walk⟩ := odd
  obtain ⟨n,path⟩ := walk.change a
  have ex : ∃ k, ∃ y, Walk G A a y y true k := ⟨n,x,path⟩
  exact ⟨Nat.find ex,fun x _ h ↦ Nat.find_min' ex ⟨x,h⟩,Nat.find_spec ex⟩

theorem bestOfTwo (w : V → ℚ) (S : Bool → Finset V) :
    ∃ b, total w (S false) + total w (S true) ≤ 2*total w (S b) := by
  rcases le_total (total w (S false)) (total w (S true)) with h|h
  · exact ⟨true,by linarith⟩
  exact ⟨false,by linarith⟩

theorem colored [Fintype V] (noOdd : ¬ Odd G A) (w : V → ℚ) :
    ∃ S ⊆ A, Independent G S ∧ total w A ≤ 2*total w S := by
  obtain ⟨b,proper⟩ := bipartition G A noOdd
  let S := fun d ↦ A.filter (fun x ↦ b x = d)
  obtain ⟨d,best⟩ := bestOfTwo w S
  refine ⟨S d,filter_subset _ _,?_,?_⟩
  · intro x hx y hy e
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    exact proper hx hy e (ex.trans ey.symm)
  apply le_trans _ best
  simp only [total,S,sum_filter,← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ by cases h : b i <;> simp

theorem Independent.combine {T : Finset V} (left : Independent G S)
    (right : Independent G T) (clear : ∀ x ∈ S, ∀ y ∈ T, ¬ G.adj x y) : Independent G (S ∪ T) := by
  intro x hx y hy e
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact left hx hy e
  · exact clear x hx y hy e
  · exact clear y hy x hx (G.sym e)
  exact right hx hy e

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Decreasing the odd-walk packing parameter -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A B C S U : Finset V}
    {a : V → ℤ} {d g r : ℕ} {μ : V → V → ℚ}

private theorem selectColor (R : Roads G A a g) (C : Finset V) (t : ℕ)
    (S : Bool → Finset V) (w : V → ℚ)
    (count : ∀ x, bit A x - bit B x - bit (S false) x - bit (S true) x = R.bias C t x) :
    ∃ b, total w A - total w B - 2*total w (S b) ≤ ∑ x, w x * R.bias C t x := by
  obtain ⟨b,hb⟩ := bestOfTwo w S
  refine ⟨b,?_⟩
  simp only [← count,mul_sub,sum_sub_distrib,bitSum]
  linarith

theorem peelStep (pack : Pack G A (r+1)) (hd : 0 < d) (nn : Nonneg G U a)
    (large : Girth G U a (2*d)) (h : Loads G U μ) (inside : A ⊆ U)
    (guard : Guarded G U A a) (odd : Odd G A) :
    ∃ B S, B ⊆ A ∧ Guarded G U B a ∧ Pack G B r ∧ S ⊆ A \ B ∧
      Independent G S ∧ (∀ x ∈ S, ∀ y ∈ B, ¬ G.adj x y) ∧
      (d : ℚ) * (total (mass μ) A - total (mass μ) B - 2*total (mass μ) S)
        ≤ 16 * price μ a := by
  obtain ⟨g,small,x,path⟩ := shortest odd a
  have le := large.mono inside x g path
  obtain ⟨R⟩ := roadMap G A a g small
  obtain ⟨C,L,sub,few,inL,bad,near⟩ := fourCenters G A a g (by omega) x path R
  obtain ⟨t,ht,cheap⟩ := bias_cost R C sub few inside nn guard h hd le
  have localNN : Nonneg G A a := fun _ hx _ hy ↦ nn (inside hx) (inside hy)
  obtain ⟨B,S,sm,new,far,layers,eq⟩ := twoColors R C sub localNN guard t ht
  obtain ⟨b,hb⟩ := selectColor R C t S (mass μ) eq
  refine ⟨B,S b,sm,new,Pack.mono (pack.peel L inL bad) ?_,(layers b).1,(layers b).2.1,
    (layers b).2.2,(mul_le_mul_of_nonneg_left hb (by positivity)).trans cheap⟩
  intro v hv
  refine mem_sdiff.mpr ⟨sm hv,?_⟩
  intro onL
  obtain ⟨z,hz,close⟩ := near v onL
  exact (far v hv z hz).not_ge close

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # The factor-sixteen packing estimate

All radius choices for the estimate can be made by finite averaging
after clearing denominators. The number of radii has no bearing on
the pricing algorithm. It only uses the resulting inequality.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A B C S U : Finset V}
    {a : V → ℤ} {d g r : ℕ} {μ : V → V → ℚ}

private theorem whole (hd : 0 < d) (nn : Nonneg G U a) (large : Girth G U a (2*d))
    (h : Loads G U μ) (pack : Pack G A r) (inside : A ⊆ U) (guard : Guarded G U A a) :
    ∃ S ⊆ A, Independent G S ∧
      (d : ℚ) * (total (mass μ) A - 2*total (mass μ) S) ≤ 16*r*price μ a := by
  induction r generalizing A with
  | zero =>
    obtain ⟨S,sub,ind,le⟩ := colored pack.no_odd (mass μ)
    exact ⟨S,sub,ind,by simpa using
      mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ d by positivity) (sub_nonpos.mpr le)⟩
  | succ r ih =>
    by_cases odd : Odd G A
    · obtain ⟨B,S,sub,safe,left,out,ind,clear,cost⟩ := peelStep pack hd nn large h inside guard odd
      obtain ⟨T,small,free,low⟩ := ih left (sub.trans inside) safe
      have sep : Disjoint S T := disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp (out hx)).2 (small hy)
      refine ⟨S ∪ T,union_subset (out.trans sdiff_subset) (small.trans sub),
        ind.combine free (fun x hx y hy ↦ clear x hx y (small hy)),?_⟩
      have totalUnion : total (mass μ) (S ∪ T) = total (mass μ) S + total (mass μ) T := sum_union sep
      rw [totalUnion,Nat.cast_succ]
      linarith
    obtain ⟨S,sub,ind,le⟩ := colored odd (mass μ)
    have nonneg := h.price_nonneg a
    exact ⟨S,sub,ind,(mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr le)).trans (by positivity)⟩

theorem weightedGap :
    open Matrix in
    ∀ {V : Type} [Fintype V] (G : Graph V) (U : Finset V) (r : ℕ), Pack G U r →
      ∀ (a : V → ℤ) (d : ℕ), 0 < d → Nonneg G U a → Girth G U a (2*d) →
        ∀ μ, Loads G U μ → ∃ S ⊆ U, Independent G S ∧
          (d : ℚ) * (total (mass μ) U - 2*total (mass μ) S) ≤ 16 * r * price μ a := by
  intro V _ G U r pack a d hd nn large μ h
  exact whole hd nn large h pack (Subset.refl _) (fun _ hx _ _ _ _ ↦ hx)

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Restricting to a branch and lifting its independent sets -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

theorem branchFacts {V : Type} {G : Graph V} {A B P : Finset V}
    (inside : B ⊆ A) (part : P ⊆ B) (ind : Independent G P) :
    BranchFacts G A B P := by
  have sub : remainder G A B P ⊆ A \ B := by
    intro x hx
    obtain ⟨ha, out, _⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨ha, out⟩
  refine ⟨sub, ?_, ?_, fun pack odd ↦ Pack.mono (pack.peel B inside odd) sub⟩
  · intro S hs stable
    have le := hs.trans sub
    refine ⟨union_subset (part.trans inside) (le.trans sdiff_subset), ind.combine stable ?_, ?_⟩
    · intro u hu v hv
      exact (mem_filter.mp (hs hv)).2.2 u hu
    exact disjoint_left.mpr fun _ hu hv ↦ (mem_sdiff.mp (le hv)).2 (part hu)
  · intro Y hy stable eq
    refine ⟨?_, fun _ hu _ hv ↦ stable (sdiff_subset hu) (sdiff_subset hv)⟩
    intro v hv
    obtain ⟨mem, out⟩ := mem_sdiff.mp hv
    refine mem_filter.mpr ⟨hy mem, ?_, ?_⟩
    · exact fun hb ↦ out (eq ▸ mem_inter.mpr ⟨mem, hb⟩)
    · intro u hu
      rw [← eq] at hu
      exact stable (mem_inter.mp hu).1 mem

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Checking a pattern and computing the remaining vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A B P : ∀ i, Finset (Fin (n i))}

private theorem clearCode {v : ∀ i, Fin (n i)}
    (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (mask : SP E (fun i ↦ .mask (P i))) (index : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (∀ u ∈ P i, ¬ (G i).adj u (v i)))) := by
  refine mask.len.all (R := fun i u ↦ u ∈ P i → ¬ (G i).adj u (v i)) fun _ l u ↦ ?_
  have row := (graph.pull l).get (i := fun i ↦ i.2) u
  exact ((mask.pull l).mem u).imp (row.get (i := fun i ↦ v i.1) (index.pull l)).neg

theorem independentCode (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (P i))) :
    SP E (fun i ↦ .bit (decide (Independent (G i) (P i)))) := by
  simp_rw [bits_mask] at bits
  have check := bits.len.all (R := fun i v ↦ v ∈ P i → ∀ u ∈ P i, ¬ (G i).adj u v) ?_
  · exact check.iff fun _ ↦ ⟨fun h x hx y hy ↦ h y hy x hx, fun h _ hy _ hx ↦ h hx hy⟩
  · intro _ l v
    exact ((bits.pull l).mem v).imp (clearCode (graph.pull l) (bits.pull l) v)

theorem remainderCode (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (active : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (touched : SP E (fun i ↦ (Numbering.fin (n i)).bits (B i)))
    (pattern : SP E (fun i ↦ (Numbering.fin (n i)).bits (P i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (remainder (G i) (A i) (B i) (P i))) := by
  simp_rw [bits_mask] at active touched pattern ⊢
  refine active.len.mask fun _ l v ↦ ?_
  have clear := clearCode (graph.pull l) (pattern.pull l) v
  exact (((active.pull l).mem v).conj (((touched.pull l).mem v).neg.conj clear)).iff
    fun _ ↦ by simp only [remainder, mem_filter]

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Bounding the stable set deficit by the total routed flow -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

open Matrix WalkLP

variable {V : Type} [Fintype V] {G : Graph V} {A B C S U : Finset V}
    {a : V → ℤ} {d g r : ℕ} {μ : V → V → ℚ}
variable {w : V → ℤ}

theorem Loads.eval (h : Loads G A μ) (sat : ∀ x, mass μ x = w x)
    (nn : Nonneg G A a) : price μ a = ((w ⬝ᵥ a : ℤ) : ℚ) := by
  have eq := chargeSum μ (fun x ↦ (a x : ℚ))
  simp only [sat] at eq
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, eq, price]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hz : μ x y = 0
  · simp [hz]
  obtain ⟨hx,hy,e⟩ := h.supported x y hz
  have p : (length a x y : ℤ) = a x + a y := Int.toNat_of_nonneg (nn hx hy e)
  exact congrArg (μ x y * ·) (by exact_mod_cast p)

theorem paidGap :
    ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (r : ℕ),
      Pack G A r → Supported G A w → ∀ Z, (model G A w).Cert Z →
        ∃ S ⊆ A, Independent G S ∧
          (Z.q : ℤ) * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) ≤ 32 * r * ∑ z, amount Z z := by
  intro V _ G A w r pack h Z cert
  obtain ⟨μ,load,sat⟩ := h
  obtain ⟨nn,girth⟩ := priceWitness G A w Z cert
  obtain ⟨S,sub,ind,le⟩ := weightedGap G A r pack _ _ cert.pos nn girth μ load
  refine ⟨S,sub,ind,?_⟩
  rw [load.eval sat nn] at le
  simp only [total,sat] at le
  have bound : (Z.p : ℤ) * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) ≤ 16 * r * (w ⬝ᵥ fares Z) := by
    exact_mod_cast le
  have cost := (routed G A w Z cert).2.2
  have hp : 0 < (Z.p : ℤ) := by exact_mod_cast cert.pos
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg Z.q),
    congrArg (fun t ↦ (r : ℤ) * t) cost]

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Capturing all low-deficit targets in one list -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Scan

open Finset
open scoped Classical

open WalkLP

variable {V : Type} [Fintype V] (L : Numbering V) {G : Graph V} {A : Finset V}
    {w : V → ℤ} {Z : Solution V} {z : V} {S : Finset V} {K r : ℕ}

theorem capture (cert : (model G A w).Cert Z) (ind : Independent G S)
    (pos : 0 < ∑ z, amount Z z)
    (le : (Z.q : ℤ) * deficit w A S ≤ 2 * (K : ℤ) * ∑ z, amount Z z) :
    ∃ i, (array L G A Z K i).ready ∧
      (array L G A Z K i).chosen = S ∩ (array L G A Z K i).block := by
  obtain ⟨z,hz,bound⟩ := cheapRoot G A w Z cert S ind K pos le
  obtain ⟨j,hj,low⟩ := Peel.extractPath L ((routed G A w Z cert).1 z) K S hz bound
  let D := Peel.path L z (current L G A Z z j.val).2
  obtain ⟨thin,active⟩ := path_info L cert (z := z) (j := j.val) hj
  have card : (dropSet D S).card ≤ K := by
    have u : ((dropSet D S).card : ℤ) ≤ K := (dropCount D S).2.trans_le low
    exact_mod_cast u
  obtain ⟨a,e⟩ := (smallSets (arcs L) K).2 _ card
  refine ⟨(trials L K).e.symm (z,j,a,decide (z ∈ S)),?_⟩
  simp only [array, Equiv.apply_symm_apply]
  refine ⟨hj,?_⟩
  change pattern D z (smallSet (arcs L) K a) _ = S ∩ touched D
  rw [e]
  exact walkPattern thin active S ind

theorem nonnegative (cert : (model G A w).Cert Z) (ind : Independent G S) :
    0 ≤ deficit w A S := by
  have h : (Z.q : ℤ) * deficit w A S = 2 * ∑ z, misses (traffic G A Z z) S :=
    missedArcs G A w Z cert S ind
  have pos : 0 < (Z.q : ℤ) := by exact_mod_cast cert.denom
  apply le_of_mul_le_mul_left _ pos
  rw [mul_zero,h]
  refine mul_nonneg (by decide) (sum_nonneg fun z _ ↦ ?_)
  refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
  split
  · exact ((routed G A w Z cert).1 z).2.1 u v
  exact le_rfl

theorem cover (cert : (model G A w).Cert Z) (pack : Pack G A r)
    (sat : Supported G A w) (ind : Independent G S) (good : near G A w S)
    (pos : 0 < ∑ z, amount Z z) :
    ∃ i, (array L G A Z (48*r) i).ready ∧
      (array L G A Z (48*r) i).chosen = S ∩ (array L G A Z (48*r) i).block := by
  obtain ⟨T,sub,free,le⟩ := paidGap G A w r pack sat Z cert
  refine capture L cert ind pos ?_
  have h := mul_le_mul_of_nonneg_left (good T sub free) (Int.natCast_nonneg Z.q)
  simp only [deficit, Nat.cast_mul] at h ⊢
  norm_num
  linarith only [h,le]

end GroupOptimization.DeltaModularIP.Shared.Stable.Scan

end

/-! # The same list suffices for all near-optimal stable sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

open WalkLP Scan

theorem trialList :
    open Matrix in
    ∀ {V : Type} [Fintype V] (L : Numbering V) (G : Graph V) (A : Finset V) (w : V → ℤ)
      (Z : Solution V) (r : ℕ), Pack G A r → Supported G A w → (model G A w).Cert Z →
      Shortlist G A w (Scan.array L G A Z (48*r)) := by
  intro V _ L G A w Z r pack sat cert
  refine ⟨valid L cert,fun _ h ↦ nonnegative cert h,?_,?_⟩
  · intro none
    obtain ⟨T,sub,free,le⟩ := paidGap G A w r pack sat Z cert
    change (Z.q : ℤ) * deficit w A T ≤ _ at le
    have nn := nonnegative cert free
    by_cases pos : 0 < ∑ z, amount Z z
    · have p : 0 ≤ (r : ℤ) * ∑ z, amount Z z :=
        mul_nonneg (Int.natCast_nonneg r) pos.le
      have bound : (Z.q : ℤ)*deficit w A T ≤ 2*((48*r : ℕ) : ℤ) * ∑ z, amount Z z := by
        norm_num
        linarith only [le,p]
      obtain ⟨i,hi,_⟩ := capture L cert free pos bound
      exact (none ⟨i,hi⟩).elim
    have hz := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 32 * (r:ℤ) by positivity) (le_of_not_gt pos)
    have den : 0 < (Z.q : ℤ) := by exact_mod_cast cert.denom
    refine ⟨T,sub,free,le_antisymm ?_ nn⟩
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact le.trans hz) den
  · intro h S ind good
    exact cover L cert pack sat ind good (positive L cert h)

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # The shortlist recovers the optimum from the best enabled branch -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} {m : ℕ} {G : Graph V} {A : Finset V} {w : V → ℤ}
    {a : Fin m → Cut V}

private theorem credit_bound (list : Shortlist G A w a) (j : Fin m) :
    credit G A w (a j) ≤ alpha G A w := by
  unfold credit
  split
  · next en =>
    obtain ⟨sub, _, part⟩ := list.sound j en.1
    obtain ⟨S, hs, ind, eq⟩ := attained G (rest G A (a j)) w
    obtain ⟨inside, stable, dis⟩ := (branchFacts sub part en.2).extend S hs ind
    rw [← eq, ← sum_union dis]
    exact le_alpha inside stable
  exact alpha_nonneg G A w

theorem branchMaximum :
    open Matrix in
    open GroupSFM.Machine GroupConstrainedIP in
    ∀ {V : Type} {m : ℕ} (G : Graph V) (A : Finset V) (w : V → ℤ) (a : Fin m → Cut V),
      Shortlist G A w a →
      (∀ j, credit G A w (a j) ≤ alpha G A w) ∧
      ((¬ ∃ j, (a j).ready) → 2 * alpha G A w = ∑ i ∈ A, w i) ∧
      ((∃ j, (a j).ready) → ∃ j, enabled G (a j) ∧ credit G A w (a j) = alpha G A w) := by
  intro V m G A w a list
  obtain ⟨Y, sub, ind, eq⟩ := attained G A w
  have nonneg := list.upper Y ind
  unfold deficit at nonneg
  refine ⟨credit_bound list, ?_, ?_⟩
  · intro none
    obtain ⟨S, hs, stable, zero⟩ := list.empty none
    have bound := le_alpha (w := w) hs stable
    unfold deficit at zero
    omega
  intro ready
  have nearY : near G A w Y := by
    intro S hs stable
    have bound := le_alpha (w := w) hs stable
    unfold deficit
    omega
  obtain ⟨j, valid, pattern⟩ := list.covers ready Y ind nearY
  obtain ⟨inside, _, part⟩ := list.sound j valid
  have contained : (a j).chosen ⊆ Y := pattern ▸ inter_subset_left
  have chosen : Independent G (a j).chosen := fun _ hu _ hv ↦ ind (contained hu) (contained hv)
  have en : enabled G (a j) := ⟨valid, chosen⟩
  refine ⟨j, en, le_antisymm (credit_bound list j) ?_⟩
  obtain ⟨hs, stable⟩ := (branchFacts inside part chosen).restrict Y sub ind pattern.symm
  have bound : (∑ i ∈ Y \ (a j).chosen, w i) ≤ alpha G (rest G A (a j)) w :=
    le_alpha hs stable
  rw [credit, ite_eq_left en]
  rw [sum_sdiff_eq_sub contained] at bound
  omega

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Calling the smaller packing program only on enabled cuts -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {r : ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {c : ∀ i, Cut (Fin (n i))}

private theorem enabledValue (code : ValueAt r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (item : Binary src (fun i ↦ (c i).encode (Numbering.fin (n i))))
    (pack : ∀ i, Pack (G i) (rest (G i) (A i) (c i)) r)
    (good : ∀ i, enabled (G i) (c i)) :
    Binary src (fun i ↦ .rat (credit (G i) (A i) (w i) (c i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  have small : Binary src (fun i ↦ input (G i) (rest (G i) (A i) (c i)) (w i)) := by
    refine Binary.map seed (arg.pair item) fun F h ↦ ?_
    have graph := h.fst.snd.fst
    have left := remainderCode graph h.fst.snd.snd.fst h.snd.snd.fst h.snd.snd.snd
    exact h.fst.fst.both (graph.both (left.both h.fst.snd.snd.snd))
  have val := callValue code small pack
  have gain : Binary src (fun i ↦ .rat (∑ j ∈ (c i).chosen, w i j : ℤ)) := by
    refine Binary.map seed (arg.pair item) fun _ h ↦ ?_
    exact profitCode h.fst.snd.snd.snd h.snd.snd.snd
  refine Binary.map seed (gain.pair val) fun _ h ↦ (h.fst.addQ h.snd).congr fun i ↦ ?_
  rw [credit, ite_eq_left (good i), Int.cast_add]

theorem creditCode (code : ValueAt r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (item : Binary src (fun i ↦ (c i).encode (Numbering.fin (n i))))
    (pack : ∀ i, Pack (G i) (A i) (r+1))
    (sound : ∀ i, (c i).ready → (c i).block ⊆ A i ∧ Odd (G i) (c i).block ∧
      (c i).chosen ⊆ (c i).block) :
    Binary src (fun i ↦ .rat (credit (G i) (A i) (w i) (c i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  let C := fun i ↦ enabled (G i) (c i)
  have test : Binary src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map seed (arg.pair item) fun _ h ↦ ?_
    have ind := independentCode h.fst.snd.fst h.snd.snd.snd
    exact (h.snd.fst.conj ind).iff fun _ ↦ Iff.rfl
  refine Binary.split (C := C) test ?_ ?_
  · let π := Subtype.val (p := C)
    refine enabledValue code (arg.pull π) (item.pull π) ?_ (fun i ↦ i.property)
    intro i
    obtain ⟨sub, odd, part⟩ := sound (π i) i.property.1
    exact (branchFacts sub part i.property.2).pack (pack (π i)) odd
  · let π := Subtype.val (p := fun i ↦ ¬ C i)
    refine Binary.map (seed.pull π) (seed.pull π) fun F _ ↦ (Run.zeroQ F).congr fun i ↦ ?_
    rw [credit, ite_eq_right i.property, Int.cast_zero]

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Tabulating branch credits and selecting their maximum -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {a : ∀ i, Fin (m i) → Cut (Fin (n i))}

theorem anyReady (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ offers (Numbering.fin (n i)) (a i))) :
    Binary src (fun i ↦ .bit (decide (∃ j, (a i j).ready))) := by
  refine Binary.map seed data fun _ h ↦ ?_
  exact h.len.any (R := fun i j ↦ (a i j).ready)
    fun _ l j ↦ ((h.pull l).get (i := fun i ↦ i.2) j).fst

private theorem maxCode {E : Env Ω} {v : ∀ i, Fin (m i) → ℤ} {b : Ω → ℤ}
    (data : SP E (fun i ↦ Value.integerVector (v i)))
    (upper : ∀ i j, v i j ≤ b i) (hit : ∀ i, ∃ j, v i j = b i) :
    SP E (fun i ↦ .rat (b i)) := by
  let best := fun i j ↦ ∀ k, v i k ≤ v i j
  have ex (i) : ∃ j, best i j := by
    obtain ⟨j, hj⟩ := hit i
    exact ⟨j, fun k ↦ (upper i k).trans hj.ge⟩
  have index := data.len.selectIndex (R := best) ex ?_
  · refine (data.get index).congr fun i ↦ ?_
    obtain ⟨j, hj⟩ := hit i
    have eq : v i (pick (ex i)) = b i :=
      le_antisymm (upper _ _) (hj.ge.trans (pick_spec (ex i) j))
    exact congrArg (fun z : ℤ ↦ Value.rat z) eq
  · intro _ l j
    refine (data.len.pull l).all (R := fun i k ↦ v i.1 k ≤ v i.1 i.2) fun _ r k ↦ ?_
    have arr := data.pull (r.trans l)
    have one := arr.get (i := fun i ↦ i.1.2) (j.pull r)
    have two := arr.get (i := fun i ↦ i.2) k
    exact (two.leQ one).iff fun _ ↦ Int.cast_le

theorem readyValue {r : ℕ} (code : ValueAt r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (data : Binary src (fun i ↦ offers (Numbering.fin (n i)) (a i)))
    (pack : ∀ i, Pack (G i) (A i) (r+1))
    (list : ∀ i, Shortlist (G i) (A i) (w i) (a i))
    (pos : ∀ i, ∃ j, (a i j).ready) :
    Binary src (fun i ↦ .rat (alpha (G i) (A i) (w i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  let v := fun i j ↦ credit (G i) (A i) (w i) (a i j)
  have count : Binary src (fun i ↦ .idx (m i)) :=
    Binary.map seed data fun _ h ↦ h.len
  have credits : Binary src (fun i ↦ Value.integerVector (v i)) := by
    refine Binary.tab (v := fun i j ↦ .rat (v i j)) count ?_
    let d := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
    have base := d.fst.seq (arg.pull Sigma.fst)
    have items := d.fst.seq (data.pull Sigma.fst)
    have item := Binary.map (d.fst.seq (seed.pull Sigma.fst)) (items.pair d.snd)
      (z := fun i ↦ (a i.1 i.2).encode (Numbering.fin (n i.1)))
      fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
    exact creditCode code base item (fun i ↦ pack i.1) (fun i ↦ (list i.1).sound i.2)
  have facts (i) := branchMaximum _ _ _ _ (list i)
  refine Binary.map seed credits fun _ h ↦ maxCode h (fun i ↦ (facts i).1) ?_
  intro i
  obtain ⟨j, _, eq⟩ := (facts i).2.2 (pos i)
  exact ⟨j, eq⟩

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # The zero-flow case and the base of the recursion -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.ValueRec

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {m : Ω → ℕ}
    {a : ∀ i, Fin (m i) → Cut (Fin (n i))} {r : ℕ} {src : Ω → Value}

def OnCore (r : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ},
    Binary src (fun i ↦ input (G i) (A i) (w i)) →
    (∀ i, Pack (G i) (A i) r) → (∀ i, Supported (G i) (A i) (w i)) →
    Binary src (fun i ↦ .rat (alpha (G i) (A i) (w i)))

theorem half
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (spec : ∀ i, Shortlist (G i) (A i) (w i) (a i))
    (none : ∀ i, ¬ ∃ j, (a i j).ready) :
    Binary src (fun i ↦ .rat (alpha (G i) (A i) (w i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  refine Binary.map seed arg fun D h ↦ ?_
  have cost := profitCode (w := w) (A := A) h.snd.snd.snd h.snd.snd.fst
  refine (cost.divQ ((Run.oneQ D).addQ (Run.oneQ D)) (fun _ ↦ by norm_num)).congr fun i ↦ ?_
  have eq := (branchMaximum _ _ _ _ (spec i)).2.1 (none i)
  rw [← eq]
  push_cast
  congr 1
  ring

theorem base : OnCore 0 := by
  intro Ω src n G A w arg pack sat
  obtain ⟨m,a,spec,_⟩ := scanCode trialList 0 (G := G) (A := A) (w := w)
    arg.fst arg.snd.fst arg.snd.snd.fst arg.snd.snd.snd pack sat
  refine half arg spec ?_
  rintro i ⟨j,hj⟩
  obtain ⟨sub,odd,_⟩ := (spec i).sound j hj
  exact Pack.no_odd (Pack.mono (pack i) sub) odd

end GroupOptimization.DeltaModularIP.Shared.Stable.ValueRec

end

/-! # Reduction to the fractional vertices with integral weights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.ValueRec

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {m : Ω → ℕ}
    {a : ∀ i, Fin (m i) → Cut (Fin (n i))} {r : ℕ} {src : Ω → Value}

theorem extend (small : OnCore r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (pack : ∀ i, Pack (G i) (A i) r) :
    Binary src (fun i ↦ .rat (alpha (G i) (A i) (w i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  obtain ⟨x,ok,masks⟩ := Relax.coreCode (G := G) (A := A) (w := w)
    seed arg.snd.fst arg.snd.snd.fst arg.snd.snd.snd
  have facts (i) : Relax.CoreFacts (G i) (A i) (w i) (x i) := by
    obtain ⟨h,μ,price⟩ := ok i
    exact Relax.persistent _ _ _ _ _ h price
  have inner := Binary.map seed (arg.snd.snd.snd.pair masks.snd) fun _ d ↦
    maskCode (w := w) (A := fun i ↦ Relax.core (x i)) d.fst d.snd
  have left := Binary.map seed (arg.snd.snd.snd.pair masks.fst) fun _ d ↦
    profitCode (w := w) (A := fun i ↦ Relax.ones (x i)) d.fst d.snd
  have right := small (seed.pair (arg.snd.fst.pair (masks.snd.pair inner)))
    (fun i ↦ Pack.mono (pack i) (facts i).core_sub) (fun i ↦ (facts i).supported)
  refine Binary.map seed (left.pair right) fun _ p ↦ ?_
  exact (p.fst.addQ p.snd).congr fun i ↦ by rw [coreAlpha (facts i),Int.cast_add]

private structure Query (r : ℕ) where
  n : ℕ
  G : Graph (Fin n)
  A : Finset (Fin n)
  w : Fin n → ℤ
  pack : Pack G A r

theorem lift (small : OnCore r) : ValueAt r := by
  let src := fun i : Query r ↦ input i.G i.A i.w
  have arg : Binary src src := Binary.arg _ _
  obtain ⟨code,d,e,run⟩ := (extend small (n := Query.n) (G := Query.G) (A := Query.A)
    (w := Query.w) arg Query.pack).finish
  exact ⟨code,d,e,fun {n} G A w pack ↦ run ⟨n,G,A,w,pack⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.ValueRec

end

/-! # Sweeping a membership mask on the integer machine

Compute the target once. The immutable graph, weights and target
are available at every step, so only a mask needs to be stored.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Recovery

open Finset GroupSFM GroupSFM.Machine TrimodularIP.Margin GroupConstrainedIP.Certificates

variable {r : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
  {G : ∀ i, Graph (Fin (n i))} {A B : ∀ i, Finset (Fin (n i))}
  {w : ∀ i, Fin (n i) → ℤ} {j : ∀ i, Fin (n i)}

theorem testCode (code : ValueAt r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (value : Binary src (fun i ↦ .rat (alpha (G i) (A i) (w i))))
    (current : Binary src (fun i ↦ (Numbering.fin (n i)).bits (B i)))
    (idx : Binary src (fun i ↦ .idx (j i).val))
    (pack : ∀ i, Pack (G i) (B i) r) :
    Binary src (fun i ↦ (Numbering.fin (n i)).bits (test (G i) (A i) (w i) (B i) (j i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  have erased : Binary src (fun i ↦ (Numbering.fin (n i)).bits ((B i).erase (j i))) := by
    simp_rw [bits_mask] at current ⊢
    exact Binary.map seed (current.pair idx) fun _ h ↦ h.fst.erase h.snd
  have request : Binary src (fun i ↦ input (G i) ((B i).erase (j i)) (w i)) :=
    seed.pair (arg.snd.fst.pair (erased.pair arg.snd.snd.snd))
  have read := callValue code request (fun i ↦ Pack.mono (pack i) (erase_subset _ _))
  refine Binary.map seed ((read.pair value).pair (erased.pair current)) fun _ h ↦ ?_
  refine ((h.fst.fst.eqQ h.fst.snd).ite h.snd.fst h.snd.snd).congr fun i ↦ ?_
  by_cases eq : alpha (G i) ((B i).erase (j i)) (w i) = alpha (G i) (A i) (w i) <;>
    simp [test,eq]

theorem sweep (code : ValueAt r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (pack : ∀ i, Pack (G i) (A i) r) :
    Binary src (fun i ↦ (Numbering.fin (n i)).bits (selection (G i) (A i) (w i) (n i))) := by
  let B := fun i ↦ selection (G i) (A i) (w i)
  let data := fun i ↦ input (G i) (A i) (w i)
  let target := fun i ↦ Value.rat (alpha (G i) (A i) (w i))
  let tape := fun i ↦ Value.pair (data i) (target i)
  let state := fun i k ↦ (Numbering.fin (n i)).bits (B i k)
  refine (arg.pair (callValue code arg pack)).seq ?_
  have fixed := Binary.arg data target
  have init : Binary tape (fun i ↦ (Numbering.fin (n i)).bits (A i)) :=
    fixed.fst.snd.snd.fst
  have count : Binary tape (fun i ↦ .idx (n i)) := Act.len init
  refine Binary.loop (v := state) count init ?_ ?_
  · refine (init.sized.pull Sigma.fst).mono fun i ↦ ?_
    simp [state,size,bits_mask]
  have d := Binary.arg (fun i : Steps n ↦ tape i.1)
    (fun i ↦ .pair (.idx i.2.val) (state i.1 i.2.val))
  have step := testCode code (G := fun i : Steps n ↦ G i.1) (A := fun i ↦ A i.1)
    (w := fun i ↦ w i.1) (B := fun i ↦ B i.1 i.2.val) (j := fun i ↦ i.2)
    d.fst.fst d.fst.snd d.snd.snd d.snd.fst
    (fun i ↦ Pack.mono (pack i.1) (invariant _ _ _ _).1)
  exact step.congr fun i ↦ congrArg (Numbering.fin (n i.1)).bits (selection_succ _ _ _ i.2).symm

end GroupOptimization.DeltaModularIP.Shared.Stable.Recovery

/-! # Recovering an ordinary optimum from its value -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open GroupSFM.Machine TrimodularIP.Margin

private structure Recovery.Request (r : ℕ) where
  n : ℕ
  G : Graph (Fin n)
  A : Finset (Fin n)
  w : Fin n → ℤ
  pack : Pack G A r

theorem recover : (
    open Finset Matrix in
    open scoped Classical in
    open GroupConstrainedIP in
    ∀ r, ValueAt r) → (
    open Finset Matrix in
    open scoped Classical in
    open GroupConstrainedIP in
    ∀ r : ℕ, ∃ (q : ICode) (d e : ℕ),
      ∀ {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ),
        Pack G A r → let x := input G A w
        Runs q d e (Gain.cost x) x fun out ↦
          ∃ S, Optimum G A w S ∧ out = (Numbering.fin n).bits S) := by
  intro value r
  let src := fun i : Recovery.Request r ↦ input i.G i.A i.w
  have arg : Binary src src := Binary.arg _ _
  have solve := Recovery.sweep (Ω := Recovery.Request r) (value r)
    (n := fun i ↦ i.n) (G := fun i ↦ i.G)
    (A := fun i ↦ i.A) (w := fun i ↦ i.w) arg (fun i ↦ i.pack)
  have done : Procedure src (fun i out ↦
      ∃ S, Optimum i.G i.A i.w S ∧ out = (Numbering.fin i.n).bits S) :=
    solve.result fun i ↦ ⟨_,Recovery.selected i.G i.A i.w,rfl⟩
  obtain ⟨q,d,e,run⟩ := done
  exact ⟨q,d,e,fun {n} G A w pack ↦ run ⟨n,G,A,w,pack⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Numbering the price LP and computing the guessed coefficients -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bid

open Finset GroupSFM.Machine

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}

def rows (n m : ℕ) : Numbering (Row (Fin n) m) :=
  (Numbering.fin n).sum ((Numbering.fin n).sum (Numbering.fin m))

def single : Numbering Unit := ⟨1,finOneEquiv⟩

def cols (n : ℕ) : Numbering (Col (Fin n)) := (Numbering.fin n).sum single

theorem rowTable (f : ∀ i, Row (Fin (n i)) (m i) → Value)
    (top : SP E (fun i ↦ .vec (n i) fun u ↦ f i (.inl u)))
    (mid : SP E (fun i ↦ .vec (n i) fun u ↦ f i (.inr (.inl u))))
    (bot : SP E (fun i ↦ .vec (m i) fun j ↦ f i (.inr (.inr j)))) :
    SP E (fun i ↦ (rows (n i) (m i)).table (f i)) := by
  let L := fun i ↦ Numbering.fin (n i)
  let M := fun i ↦ Numbering.fin (m i)
  refine NumberLP.sumTable L (fun i ↦ (L i).sum (M i)) f top ?_
  exact NumberLP.sumTable L M (fun i a ↦ f i (.inr a)) mid bot

theorem colTable (f : ∀ i, Col (Fin (n i)) → Value)
    (left : SP E (fun i ↦ .vec (n i) fun u ↦ f i (.inl u)))
    (right : SP E (fun i ↦ f i (.inr ()))) :
    SP E (fun i ↦ (cols (n i)).table (f i)) := by
  refine NumberLP.sumTable (fun i ↦ Numbering.fin (n i)) (fun _ ↦ single) f left ?_
  exact (Run.one E).vec fun _ l _ ↦ right.pull l

theorem coeffCode {Y U : ∀ i, Finset (Fin (n i))}
    (y : SP E (fun i ↦ (Numbering.fin (n i)).bits (Y i)))
    (u : SP E (fun i ↦ (Numbering.fin (n i)).bits (U i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).weights (coeff (Y i) (U i))) := by
  change SP E (fun i ↦ .integerVector (coeff (Y i) (U i)))
  have size : SP E (fun i ↦ .idx (n i)) := y.len
  refine size.vector fun F l j ↦ ?_
  have a := Relax.CoreCode.memCode (y.pull l) j
  have b := Relax.CoreCode.memCode (u.pull l) j
  have two := (Run.oneQ F).addQ (Run.oneQ F)
  have three := two.addQ (Run.oneQ F)
  refine (b.ite (a.ite two (Run.oneQ F)) (a.ite three (Run.zeroQ F))).congr fun i ↦ ?_
  by_cases hu : i.2 ∈ U i.1 <;> by_cases hy : i.2 ∈ Y i.1 <;> norm_num [coeff,hu,hy]

end GroupOptimization.DeltaModularIP.Shared.Stable.Bid

end

/-! # Compiling the two price bounds and one upper bound per set -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bid

open Finset GroupSFM.Machine

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {S : ∀ i, Fin (m i) → Finset (Fin (n i))}

theorem matrixCode (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ Value.vec (m i) fun j ↦ (Numbering.fin (n i)).bits (S i j))) :
    SP E (fun i ↦ (rows (n i) (m i)).table fun r ↦
      (cols (n i)).table fun c ↦ .rat (entries (S i) r c)) := by
  refine rowTable _ ?_ ?_ ?_
  · refine size.vec fun F l u ↦ colTable _ ((size.pull l).vec ?_) ?_
    · intro H t v
      refine (((u.pull t).eqFin v).ite (Run.oneQ H) (Run.zeroQ H)).congr fun i ↦ ?_
      by_cases h : i.1.2 = i.2 <;> simp [entries,h]
    exact (Run.zeroQ F).congr fun _ ↦ by simp [entries]
  · refine size.vec fun F l u ↦ colTable _ ((size.pull l).vec ?_) ?_
    · intro H t v
      refine (((u.pull t).eqFin v).ite (Run.oneQ H).negQ (Run.zeroQ H)).congr fun i ↦ ?_
      by_cases h : i.1.2 = i.2 <;> simp [entries,h]
    exact (Run.zeroQ F).congr fun _ ↦ by simp [entries]
  · refine data.len.vec fun F l j ↦ colTable _ ((size.pull l).vec ?_) ?_
    · intro H t v
      have bits := (data.pull l).get (i := fun i ↦ i.2) j
      have test := Relax.CoreCode.memCode (bits.pull t) v
      refine (test.ite (Run.oneQ H) (Run.zeroQ H)).congr fun i ↦ ?_
      by_cases h : i.2 ∈ S i.1.1 i.1.2 <;> simp [entries,h]
    exact (Run.oneQ F).negQ.congr fun _ ↦ by simp [entries]

end GroupOptimization.DeltaModularIP.Shared.Stable.Bid

/-! # Compiling the right side and objective of the price LP -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bid

open Finset GroupSFM.Machine TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
  {w c : ∀ i, Fin (n i) → ℤ} {P : ∀ i, Finset (Fin (n i))}
  {S : ∀ i, Fin (m i) → Finset (Fin (n i))}

theorem budgetCode (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i))) :
    SP E (fun i ↦ .rat (budget (w i))) := by
  change SP E (fun i ↦ .integerVector (w i)) at weights
  have magnitude : SP E (fun i ↦ .rats (fun j ↦ |(w i j : ℚ)|)) :=
    weights.len.vector fun _ l j ↦ ((weights.pull l).entry j).absQ
  exact magnitude.sumQArray.congr fun i ↦ by simp [budget]

theorem widthCode (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (pins : SP E (fun i ↦ (Numbering.fin (n i)).bits (P i))) :
    SP E (fun i ↦ .integerVector (width (P i) (budget (w i)))) := by
  have W := budgetCode weights
  have size : SP E (fun i ↦ .idx (n i)) := pins.len
  refine size.vector fun F l j ↦ ?_
  have test := Relax.CoreCode.memCode (pins.pull l) j
  refine (test.ite ((W.addQ W).pull l) (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases h : i.2 ∈ P i.1 <;> simp [width,h,two_mul]

theorem rhsCode (c : ∀ i, Fin (n i) → ℤ)
    (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (pins : SP E (fun i ↦ (Numbering.fin (n i)).bits (P i)))
    (data : SP E (fun i ↦ Value.vec (m i) fun j ↦ (Numbering.fin (n i)).bits (S i j))) :
    SP E (fun i ↦ (rows (n i) (m i)).weights
      (model (w i) (budget (w i)) (P i) (c i) (S i)).b) := by
  have limits := widthCode weights pins
  refine rowTable (fun i r ↦ .rat ((model (w i) (budget (w i)) (P i) (c i) (S i)).b r))
    limits limits (data.len.vec fun _ l j ↦ ?_)
  have gain := profitCode (weights.pull l) ((data.pull l).get (i := fun i ↦ i.2) j)
  exact gain.negQ.congr fun i ↦ by simp [model]

theorem objectiveCode (coef : SP E (fun i ↦ (Numbering.fin (n i)).weights (c i))) :
    SP E (fun i ↦ (cols (n i)).weights (Sum.elim (c i) (fun _ ↦ -3))) := by
  refine colTable (n := n) (fun i j ↦ .rat (Sum.elim (c i) (fun _ : Unit ↦ -3) j : ℤ))
    coef ?_
  have one := Run.oneQ E
  exact ((one.addQ one).addQ one).negQ.congr fun _ ↦ by norm_num

theorem inputCode {src : Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (weights : Binary src (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (pins : Binary src (fun i ↦ (Numbering.fin (n i)).bits (P i)))
    (coef : Binary src (fun i ↦ (Numbering.fin (n i)).weights (c i)))
    (data : Binary src (fun i ↦ Value.vec (m i) fun j ↦ (Numbering.fin (n i)).bits (S i j))) :
    Binary src (fun i ↦ ((model (w i) (budget (w i)) (P i) (c i) (S i)).reindex
      (rows (n i) (m i)).e (cols (n i)).e).input) := by
  have mat := Binary.map seed (pins.pair data) fun _ h ↦ matrixCode (S := S) h.fst.len h.snd
  have rhs := Binary.map seed (weights.pair (pins.pair data)) fun _ h ↦
    rhsCode c h.fst h.snd.fst h.snd.snd
  have objective := Binary.map seed coef fun _ h ↦ objectiveCode h
  exact seed.pair (mat.pair (rhs.pair objective))

end GroupOptimization.DeltaModularIP.Shared.Stable.Bid

/-! # A certified price LP call and the adjusted weights

Only the primal numerators and their common positive scale are
needed to form the adjusted integer objective.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bid

open Finset GroupSFM.Machine TrimodularIP.Margin

variable {Ω : Type} {n m : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}

theorem adjustCode {E : Env Ω} {Z : ∀ i, Solution (Fin (n i)) (m i)}
    (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (primal : SP E (fun i ↦ .pair (.rat (Z i).p) ((cols (n i)).weights (Z i).x))) :
    SP E (fun i ↦ (Numbering.fin (n i)).weights (adjust (w i) (Z i))) := by
  change SP E (fun i ↦ .integerVector (w i)) at weights
  change SP E (fun i ↦ .integerVector (adjust (w i) (Z i)))
  refine weights.len.vector fun _ l j ↦ ?_
  have scaled := (primal.fst.pull l).mulQ ((weights.pull l).entry j)
  have delta := WalkLP.atWeight (fun i : Steps n ↦ cols (n i.1))
    (c := fun i ↦ (Z i.1).x) (x := fun i ↦ .inl i.2) (primal.snd.pull l) j
  exact (scaled.addQ delta).congr fun _ ↦ by simp [adjust,shift]

theorem bidCode (prog : (
    open Matrix in
    open scoped Classical in
    ∀ {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
      (w : V → ℤ) (W : ℤ) (P : Finset V) (c : V → ℤ) (S : Fin m → Finset V),
      0 ≤ W → 0 < m → (model w W P c S).Ok ∧ (model w W P c S).Small 1)) (bound : (
    open Matrix in
    open scoped Classical in
    ∀ {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
      (w : V → ℤ) (W : ℤ) (P : Finset V) (c : V → ℤ) (S : Fin m → Finset V)
      (Z : Solution V m), (model w W P c S).Cert Z → Bound w W P c S Z)) {src : Ω → Value}
    {c : ∀ i, Fin (n i) → ℤ} {P : ∀ i, Finset (Fin (n i))}
    {S : ∀ i, Fin (m i) → Finset (Fin (n i))}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (weights : Binary src (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (pins : Binary src (fun i ↦ (Numbering.fin (n i)).bits (P i)))
    (coef : Binary src (fun i ↦ (Numbering.fin (n i)).weights (c i)))
    (data : Binary src (fun i ↦ Value.vec (m i) fun j ↦ (Numbering.fin (n i)).bits (S i j)))
    (pos : ∀ i, 0 < m i) :
    ∃ Z : ∀ i, Solution (Fin (n i)) (m i),
      (∀ i, Bound (w i) (budget (w i)) (P i) (c i) (S i) (Z i)) ∧
      Binary src (fun i ↦ (Numbering.fin (n i)).weights (adjust (w i) (Z i))) := by
  have valid := fun i ↦ prog (w i) (budget (w i)) (P i) (c i) (S i)
    (sum_nonneg fun _ _ ↦ abs_nonneg _) (pos i)
  obtain ⟨Z,cert,code⟩ := NumberLP.solve (fun i ↦ rows (n i) (m i)) (fun i ↦ cols (n i))
    (fun i ↦ model (w i) (budget (w i)) (P i) (c i) (S i)) 1
    (inputCode seed weights pins coef data) (fun i ↦ (valid i).2) (fun i ↦ (valid i).1)
  refine ⟨Z,fun i ↦ bound _ _ _ _ _ _ (cert i),?_⟩
  exact Binary.map seed (weights.pair code.fst) fun _ h ↦ adjustCode (Z := Z) h.fst h.snd

end GroupOptimization.DeltaModularIP.Shared.Stable.Bid

/-! # Lifting the optimum of a residual graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} {G : Graph V} {A P T S : Finset V} {w : V → ℤ}

theorem pinned.compare [DecidableEq V] (h : pinned G A w P T S)
    {Y : Finset V} (sub : Y ⊆ A) (ind : Independent G Y) (pattern : Y ∩ P = T) :
    (∑ i ∈ Y, w i) ≤ ∑ i ∈ S, w i := by
  have eq : (fun a b : V ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq V) := Subsingleton.elim _ _
  apply h.2.2 Y sub ind
  rw [eq]
  exact pattern

theorem remainder_inside (G : Graph V) (A P T : Finset V) : remainder G A P T ⊆ A :=
  filter_subset _ _

def fillPins (G : Graph V) (T S : Finset V) := if Independent G T then T ∪ S else ∅

theorem fillPins_spec (inside : P ⊆ A) (sub : T ⊆ P)
    (best : Optimum G (remainder G A P T) w S) :
    pinned G A w P T (fillPins G T S) ∧ (Independent G T → fillPins G T S ∩ P = T) := by
  obtain ⟨ss,ind,val⟩ := best
  unfold fillPins
  by_cases ok : Independent G T
  · rw [ite_eq_left ok]
    have facts := branchFacts inside sub ok
    obtain ⟨valid,free,sep⟩ := facts.extend S ss ind
    refine ⟨⟨valid,free,?_⟩,?_⟩
    · intro Y hy stable pattern
      obtain ⟨small,clear⟩ := facts.restrict Y hy stable pattern
      have le := le_alpha (w := w) small clear
      have part : T ⊆ Y := pattern ▸ inter_subset_left
      rw [sum_sdiff_eq_sub part, ← val] at le
      rw [sum_union sep]
      omega
    intro _
    ext i
    rw [mem_inter,mem_union]
    constructor
    · rintro ⟨hi | hi,hp⟩
      · exact hi
      exact ((mem_sdiff.mp (facts.sub (ss hi))).2 hp).elim
    exact fun hi ↦ ⟨.inl hi,sub hi⟩
  rw [ite_eq_right ok]
  refine ⟨⟨empty_subset _,fun _ h ↦ (notMem_empty _ h).elim,?_⟩,fun h ↦ (ok h).elim⟩
  intro Y _ stable pattern
  have part : T ⊆ Y := pattern ▸ inter_subset_left
  exact (ok (fun _ hi _ hj ↦ stable (part hi) (part hj))).elim

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Ordinary stable-set pricing with a fixed odd-walk packing bound

The only recursive calls are on the graph after deleting the touched
region and the selected vertices' neighbors. All other computations
pass through the same fractional-core and shortlist interfaces.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

open GroupSFM.Machine TrimodularIP.Margin

theorem ValueRec.step {r : ℕ} (code : ValueAt r) : ValueRec.OnCore (r+1) := by
  intro Ω src n G A w arg pack sat
  obtain ⟨m,a,spec,data⟩ := scanCode trialList (r+1) (G := G) (A := A) (w := w)
    arg.fst arg.snd.fst arg.snd.snd.fst arg.snd.snd.snd pack sat
  let C := fun i ↦ ∃ j, (a i j).ready
  refine Binary.split (C := C) (anyReady arg.fst data) ?_ ?_
  · let π := Subtype.val (p := C)
    exact readyValue code (arg.pull π) (data.pull π) (fun i ↦ pack i.1)
      (fun i ↦ spec i.1) (fun i ↦ i.property)
  · let π := Subtype.val (p := fun i ↦ ¬ C i)
    exact ValueRec.half (arg.pull π) (fun i ↦ spec i.1) (fun i ↦ i.property)

theorem ordinaryValue :
    open Matrix in
    open GroupConstrainedIP in
    ∀ r, ValueAt r := by
  intro r
  induction r with
  | zero => exact ValueRec.lift ValueRec.base
  | succ _ ih => exact ValueRec.lift (ValueRec.step ih)

theorem ordinary :
    open Matrix in
    open GroupConstrainedIP in
    ∀ r : ℕ, ∃ (q : ICode) (d e : ℕ),
      ∀ {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ),
        Pack G A r → let x := input G A w
        Runs q d e (Gain.cost x) x fun out ↦
          ∃ S, Optimum G A w S ∧ out = (Numbering.fin n).bits S := recover ordinaryValue

end GroupOptimization.DeltaModularIP.Shared.Stable

end
