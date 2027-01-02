import GroupOptimization.DeltaModularIP.Shared.Gain.WireQuotient
import GroupOptimization.DeltaModularIP.Shared.Stable.WalkCode

/-! # The two combinatorial inputs to TU splitting and guided pricing -/


/-! # The two circuit packing inputs suffice for all gain ranks -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

theorem centeredReduction :
    open Finset Matrix in
    CenteredPacking → ResidueWidth := transfer_width markedWidth traceCenter

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Restoring coordinates of sheet terms

The same zero extension acts on integer words and on real height
combinations. It commutes with the inclusion of the integers into the
reals and places every restricted support at its image.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.RaiseSheet

open Finset Matrix

variable {N h : ℕ} {R : Type} [AddCommMonoid R] {F : Finset (Fin N)}

def pad (F : Finset (Fin N)) : (Fin F.card → R) →+ (Fin N → R) where
  toFun y i := if hi : i ∈ F then y ((F.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0
  map_zero' := by funext i; simp
  map_add' x y := by funext i; by_cases hi : i ∈ F <;> simp [hi]

theorem off (y : Fin F.card → R) : On F (pad F y) := by
  intro i hi
  simp [pad, hi]

theorem at_col (y : Fin F.card → R) (j) : pad F y (F.orderEmbOfFin rfl j) = y j := by
  let e := F.orderIsoOfFin rfl
  change (if hi : (e j).val ∈ F then y (e.symm ⟨(e j).val, hi⟩) else 0) = y j
  simp [(e j).property]

theorem restore {x : Fin N → R} (hx : On F x) : pad F (x ∘ F.orderEmbOfFin rfl) = x := by
  funext i
  by_cases hi : i ∈ F
  · obtain ⟨j, rfl⟩ : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
    exact at_col _ j
  exact (off _ i hi).trans (hx i hi).symm

variable {T : Matrix (Fin h) (Fin N) ℤ}

theorem word {y : Fin F.card → ℤ} (box : ∀ j, y j = 0 ∨ y j = 1)
    (ker : restrictCols F T *ᵥ y = 0) :
    On F (pad F y) ∧ (∀ i, pad F y i = 0 ∨ pad F y i = 1) ∧ T *ᵥ pad F y = 0 := by
  refine ⟨off _, fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ F
    · obtain ⟨j, rfl⟩ : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
      rw [at_col]
      exact box _
    exact .inl (off y i hi)
  rw [← restrict_int T (off y), show pad F y ∘ F.orderEmbOfFin rfl = y from funext (at_col y)]
  exact ker

end GroupOptimization.DeltaModularIP.Shared.Gain.RaiseSheet

end

/-! # A restriction inside a restricted set of columns

Reading the selected columns in two stages or by their image in the
original set gives the same normalized cap. The two lists of indices
have the same range, and the direct list has no repetitions.
-/


/-! # Lifting a sheet model to its original columns

Extend the literal terms and the regular part by zero. The height
coefficients and the chart stay unchanged. Moving each anchor by
the column embedding preserves its bound and its pinning property.
-/


/-! # The regular core in the original coordinates

Take an integral TU presentation of the perpendicular of the
restricted equations. Pad its rows by zero. Testing a supported
vector against a price uses just the restricted price, so the
perpendicularity statement survives this extension.
-/


/-! # Combining the two row signings

The padded core and the pulses have disjoint column supports.
Each column therefore sees just one of the two signings, with no
need to adjust the relative signs.
-/


/-! # Regularity when there are no negative closed walks

The packing hypothesis permits a coherent orientation covering all
literal pairs. Its pulse rows and a padded TU basis of the regular
core together give a TU presentation of the perpendicular of the
equation space.
-/


/-! # Restricting to the support of selected parts

The sum of the selected parts restricts to the all-ones word. In
the other direction, padding any disjoint family by zero gives a
packing on the union of the original supports.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix RaiseSheet

theorem union_restricted {N h m c : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ} (hz : ∀ i, z i = 0 ∨ z i = 1)
    (hf : Maximum T z f) (A : Finset (Fin m)) (hc : A.card ≤ c) :
    restrictCols (unionSupport f A) T *ᵥ (1 : Fin (unionSupport f A).card → ℤ) = 0 ∧
      PackLimit (restrictCols (unionSupport f A) T) univ c := by
  let F := unionSupport f A
  constructor
  · have onF : On F (∑ i ∈ A, f i) := by
      intro j hj
      rw [hf.toPartition.union_entry hz, ite_eq_right hj]
    have one : (∑ i ∈ A, f i) ∘ F.orderEmbOfFin rfl = 1 := by
      funext i
      rw [Function.comp_apply, hf.toPartition.union_entry hz, ite_eq_left (F.orderEmbOfFin_mem rfl i)]
      rfl
    rw [← one, restrict_int T onF, mulVec_sum]
    exact sum_eq_zero fun i _ ↦ hf.ker i
  intro k g words load
  refine (unionPacking T z hz f hf A k (fun i ↦ pad F (g i)) ?_ ?_).trans hc
  · intro i
    obtain ⟨_, box, ker, nz⟩ := words i
    obtain ⟨supp, bin, eq⟩ := word box ker
    refine ⟨supp, bin, eq, fun zero ↦ nz ?_⟩
    funext j
    rw [← at_col (g i) j, zero]
    rfl
  intro j
  by_cases hj : j ∈ F
  · obtain ⟨b, rfl⟩ : j ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hj
    simp_rw [at_col]
    exact load b
  rw [sum_eq_zero fun i _ ↦ off (g i) j hj]
  exact zero_le_one

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Monotone allocation by a common threshold

For each vertex the total share varies continuously from at least the
requested height to zero. If the height rises by more than twice the
total possible score drift, the threshold must decrease sufficiently
to offset every individual score decrease.
-/


/-! # A superlevel set with at least the average weighted score

Raise the baseline to the next height and compare the score of this
first layer with the score selected recursively above it. Taking the
better one allows signed coefficients and an empty last layer.
-/


/-! # Selecting one patch test from rising heights

Allocate the heights monotonically across sheets, then select a sheet
of maximum weighted contribution. Only this sheet needs a threshold.
Every positive superlevel set on it is closed under all outgoing arcs.
-/


/-! # Comparing the two contributions of a sheet model

Optimize the core using a TU presentation of its restricted equation
space. The remaining contribution is a weighted sum of literal heights
and admits a single patch test. The better of the two words suffices.
-/


/-!
# Subdividing a measurement

A private pair of opposite literals allows the original measurement
to be written as two independent readings with the prescribed sum.
No adjacency joins two private literals.
-/


/-!
# The graph of a divided measurement

Both new literals have only old neighbors. For the positive literal
they are the two original endpoints, and for the negative literal
they are their reverses. When both endpoints are nonfixed, the old
measurement therefore supplies the required projected edge.
-/


/-!
# Projecting walks through a subdivision

At an old vertex, consume either one old edge or two edges through
a fresh vertex. In the latter case the projected endpoints may agree.
A walk from a fresh vertex to its reverse can first be shifted to an
old neighbor by appending the reversed-sign copy of its first edge.
-/


/-!
# Paths to ground after division

An unchanged link lifts to one step and a divided link to two.
Every new literal is linked to a retained endpoint. These links
also apply when an endpoint is fixed, since grounding uses the
whole wiring rather than its graph on nonfixed literals.
-/


/-! # Pulling a disjoint packing back to the original vertices -/


/-!
# Height and diameter on a union of parts

On the retained coordinates the all-ones vector is a word. Every
potential reading outside the regular core is consequently one. A
bound on the number of disjoint words controls both the height and
the number of positive local maxima.
-/


/-! # A disjoint family of positive words at the peaks

A unit step cannot join a negative integral height to a positive
one. Hence the entire set of peaks is coherent. Apply the pulse
criterion both to this set and to each singleton, and use grounding
to ensure that every singleton gives a nonzero word.
-/


/-! # Covering the pair graph by peaks and their reverses

Each arc raises the height by one. At zero height, the first link
on a path to ground supplies an outgoing arc on one of the two
orientations. From then on one can climb to a positive terminal.
-/


/-!
# Distances when a component is covered by few balls

Grow the set of centers within reach of the initial literal. Once
one more step of length twice the radius plus one adds no center,
walk induction shows that the component is already covered.
-/


/-! # Signed height thresholds

The odd threshold at index t takes the sign of an integer outside
the interval from −t to t and vanishes inside. A unit rise crosses
exactly one threshold, whether its endpoints are positive or negative.
-/


/-! # Unit heights are bounded by the packing limit

A vertex above the packing bound survives every threshold up to
that bound. Grounding forces a nonzero reading at each threshold,
giving one too many disjoint positive words.
-/


/-!
# Integer levels and short routes to ground

Each unit reading fixes an integral potential difference. Grounding
propagates integrality to every literal. A component diameter bound
can be applied before the last, unary step to ground.
-/


/-!
# A bounded all-ones packing forces bounded radius

Every live literal lies near a positive terminal or the reverse of
one. Apply the diameter bound both to routes towards a unary and
to walks joining opposite literals.
-/


/-! # Copying the regular core

A surjection on the columns restricts to a surjection from the
preimage of the core onto the original core. Reading the restricted
matrix along this induced map preserves its normalized minor bound.
-/


/-! # Geometry depends only on the undirected links

Both grounding and the pair graph persist when measurements are
reordered or their endpoints are swapped.
-/


/-! # Reversing a selected set of measurements

Column signs act on real coordinates by an involution. On the potential
part the same involution is realized by swapping the endpoints of each
negative measurement. On the regular core, sign a full TU presentation.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset Cap

namespace Wiring.Orientation

variable {V : Type} {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {B : Finset (Fin N)} {s : Fin N → ℤ}

private def twist (s : Fin N → ℤ) : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) where
  toFun x i := x i * s i
  map_add' x y := by ext; simp [add_mul]
  map_smul' t x := by ext; simp [mul_assoc]

private theorem span_sign (T : Matrix (Fin h) (Fin N) ℤ) (s : Fin N → ℤ) :
    rowSpace (signedCols T s) = (rowSpace T).map (twist s) := by
  rw [rowSpace, rowSpace, Submodule.map_span, ← Set.range_comp]
  refine congrArg (Submodule.span ℚ) (congrArg Set.range ?_)
  funext i j
  exact Int.cast_mul _ _

private theorem regular (fit : Fits TUFamily T) (hs : ∀ i, |s i| = 1) :
    Fits TUFamily (signedCols T s) := by
  obtain ⟨k, U, _, pres, tu, _⟩ := Saturation.exists_tu_presentation_of_atMost_one
    (L := rowSpace T) (rho_le_iff.mp fit)
  rw [Fits, span_sign, ← pres.2, ← span_sign]
  exact ((MaxMinors.of_tu tu pres.1).reorient hs).cap

end Wiring.Orientation

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Renaming the measurements by a permutation

The inverse permutation restores the original coordinates of a
kernel vector. The regular core is pulled back by the permutation
and the literal graph is unchanged.
-/


/-!
# The linear map summing two copies of a column

The representation only needs a right inverse on non-core readings.
Any remainder belongs to the regular coordinates by subtraction.
-/


/-! # Extending an odd potential by one intermediate height -/


/-! # Copying a regular coordinate leaves the literal graph unchanged -/


/-!
# Signed replication of arbitrary potential coordinates

Duplicating a regular column changes only the regular core. For all
other positions the two new measurements form a path with one new
free potential. The distance to ground may grow after duplication.
-/


/-! # Truncated depth in a sheet

Depth is the largest number up to the truncation radius such that
every shorter walk stays in the sheet at its endpoint. Prepending an
edge to such a walk costs just one unit of depth.
-/


/-! # Scores for a padded cover

Choose the truncation radius so that one step of scaled depth meets
both variation bounds. A covering sheet has full depth at its center,
while any positive depth certifies membership.
-/


/-! # Uniform sheet models when every negative walk is long -/


/-!
# Lowering the packing bound by pinning a short walk

Record one coordinate per step of a walk from a literal to its
opposite. Every quotient killing those coordinates collapses the
entire walk into a fixed point. The discarded vertices therefore
contain a negative walk, including in the case of a single loop.
-/


/-! # Reading the signed row and the corresponding endpoint -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading.BoundsCode

open Matrix GroupSFM.Machine
open Stable.Clause (Literal)
open Stable.Box (act)
open Stable.WalkLP (states nodeParts side)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    {I : ∀ i, Box (N i)} {z : ∀ i, Fin (N i) → ℤ}
    {e : ∀ i, Literal (Fin (N i))} {u : ∀ i, Literal (Fin (m i))}
    {v : ∀ i, Fin (m i) → ℤ}

private theorem flag {s : Ω → Bool} (key : SP E (fun i ↦ Stable.Numbering.binary.key (s i))) :
    SP E (fun i ↦ .bit (decide (s i = true))) :=
  (key.eqFin (side true)).iff fun _ ↦ Stable.Numbering.binary.e.symm.injective.eq_iff

theorem unitCode (size : SP E (fun i ↦ .idx (m i)))
    (key : SP E (fun i ↦ (states (m i)).key (u i))) :
    SP E (fun i ↦ .integerVector (unit (u i))) := by
  obtain ⟨j,b⟩ := nodeParts size key
  have sign := (flag b).ite (Run.oneQ E) (Run.oneQ E).negQ
  refine size.vector fun D l a ↦ ?_
  refine ((a.eqFin (j.pull l)).ite (sign.pull l) (Run.zeroQ D)).congr fun i ↦ ?_
  by_cases eq : i.2 = (u i.1).1 <;> cases h : (u i.1).2 <;> simp [unit,eq,h,act]

theorem matchesCode (size : SP E (fun i ↦ .idx (m i)))
    (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (key : SP E (fun i ↦ (states (N i)).key (e i)))
    (target : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .bit (decide (row (A i) (e i) = v i))) := by
  obtain ⟨j,b⟩ := nodeParts matrix.len key
  have vec := matrix.get (i := fun i ↦ (e i).1) j
  refine (size.all (R := fun i a ↦ row (A i) (e i) a = v i a) ?_).iff
    fun _ ↦ funext_iff.symm
  intro D l a
  have val := (vec.pull l).entry a
  have entry : SP D (fun i ↦ .rat (row (A i.1) (e i.1) i.2)) :=
    (((flag b).pull l).ite val val.negQ).congr fun i ↦ by
      cases h : (e i.1).2 <;> simp [row,act,h]
  exact (entry.eqQ ((target.pull l).entry a)).iff fun _ ↦ by norm_cast

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading.BoundsCode

/-! # Minimum over matching readings

Prepend the default bound to the table and use it for all nonmatching
readings. This also handles a matrix with no rows.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading.BoundsCode

open Matrix Finset GroupSFM.Machine
open Stable (Numbering)
open Stable.Clause (Literal)
open Stable.WalkLP (states statesCount atKey)
open scoped Classical

variable {Ω : Type} {E : Env Ω}

private theorem leastCode {X : Ω → Type} (L : ∀ i, Numbering (X i))
    (v : ∀ i, X i → ℤ) (m : Ω → ℤ)
    (low : ∀ i x, m i ≤ v i x) (hit : ∀ i, ∃ x, v i x = m i)
    (table : SP E (fun i ↦ (L i).table fun x ↦ .rat (v i x))) :
    SP E (fun i ↦ .rat (m i)) := by
  let a := fun i j ↦ v i ((L i).e j)
  let best := fun i j ↦ ∀ k, a i j ≤ a i k
  have attains (i) : ∃ j, a i j = m i := by
    obtain ⟨x,hx⟩ := hit i
    exact ⟨(L i).e.symm x,by simpa [a] using hx⟩
  have ex (i) : ∃ j, best i j := by
    obtain ⟨j,hj⟩ := attains i
    exact ⟨j, fun k ↦ hj.le.trans (low _ _)⟩
  have index := table.len.selectIndex (R := best) ex ?_
  · refine (table.get index).congr fun i ↦ ?_
    obtain ⟨j,hj⟩ := attains i
    have eq : a i (pick (ex i)) = m i := le_antisymm ((pick_spec (ex i) j).trans hj.le) (low _ _)
    exact congrArg (fun z : ℤ ↦ Value.rat z) eq
  intro _ l j
  refine (table.len.pull l).all (R := fun i k ↦ a i.1 i.2 ≤ a i.1 k) fun _ r k ↦ ?_
  have arr := table.pull (r.trans l)
  have one := arr.get (i := fun i ↦ i.1.2) (j.pull r)
  have two := arr.get (i := fun i ↦ i.2) k
  exact (one.leQ two).iff fun _ ↦ Int.cast_le


end GroupOptimization.DeltaModularIP.Shared.Gain.Reading.BoundsCode

end

/-! # Constructing a signed box and testing constant constraints -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Matrix GroupSFM.Machine
open Stable.WalkLP (states statesCount atKey)
open BoundsCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    {I : ∀ i, Box (N i)} {z : ∀ i, Fin (N i) → ℤ}

private theorem sumCode {u v : ∀ i, Fin (m i) → ℤ}
    (a : SP E (fun i ↦ .integerVector (u i))) (b : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .integerVector (u i + v i)) := by
  refine a.len.vector fun _ l j ↦ ?_
  exact (((a.pull l).entry j).addQ ((b.pull l).entry j)).congr fun _ ↦ by simp

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

/-! # Testing a row for signed incidence form

Search the signed literals, in the existing state numbering, for either
a single unit or a pair on distinct columns. The all-zero row is tested
separately, so a matrix with no columns needs no witness.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading.Core

open GroupSFM.Machine
open Stable.WalkLP (states statesCount atKey nodeParts)
open BoundsCode (unitCode)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {v w : ∀ i, Fin (n i) → ℤ}

private theorem sameCode (a : SP E (fun i ↦ .integerVector (v i)))
    (b : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .bit (decide (v i = w i))) := by
  refine (a.len.all (R := fun i j ↦ v i j = w i j) ?_).iff fun _ ↦ funext_iff.symm
  intro _ l j
  exact (((a.pull l).entry j).eqQ ((b.pull l).entry j)).iff fun _ ↦ by norm_cast

private theorem sumCode (a : SP E (fun i ↦ .integerVector (v i)))
    (b : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .integerVector (v i + w i)) := by
  refine a.len.vector fun _ l j ↦ ?_
  exact (((a.pull l).entry j).addQ ((b.pull l).entry j)).congr fun _ ↦ by simp

theorem simpleCode (a : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .bit (decide (Simple (v i)))) := by
  have zero : SP E (fun i ↦ .integerVector (0 : Fin (n i) → ℤ)) :=
    a.len.vector fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp
  let L := fun i ↦ states (n i)
  have len := statesCount a.len
  have one := len.any (R := fun i j ↦ v i = unit ((L i).e j)) ?_
  · have two := len.any (R := fun i j ↦ ∃ k, ((L i).e j).1 ≠ ((L i).e k).1 ∧
        v i = unit ((L i).e j) + unit ((L i).e k)) ?_
    · refine ((sameCode a zero).disj (one.disj two)).iff fun i ↦ ?_
      simp only [Simple, Equiv.exists_congr_left (L i).e, Equiv.apply_symm_apply]
    intro D l j
    have p := atKey (E := D) (fun i ↦ L i.1) j
    have u := unitCode (a.len.pull l) p
    have jp := (nodeParts (a.len.pull l) p).1
    refine (len.pull l).any (R := fun i k ↦ ((L i.1).e i.2).1 ≠ ((L i.1).e k).1 ∧
      v i.1 = unit ((L i.1).e i.2) + unit ((L i.1).e k)) fun F r k ↦ ?_
    have q := atKey (E := F) (fun i ↦ L i.1.1) k
    have size := a.len.pull (r.trans l)
    have kp := (nodeParts size q).1
    have ne := ((jp.pull r).eqFin kp).neg
    exact ne.conj (sameCode (a.pull (r.trans l)) (sumCode (u.pull r) (unitCode size q)))
  intro D l j
  exact sameCode (a.pull l) (unitCode (a.len.pull l) (atKey (E := D) (fun i ↦ L i.1) j))

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading.Core

/-! # Bounding binary column loss by a full minor

All rows of the chosen minor reduce into the binary row space of the
input. Its codimension gives a power of two dividing the determinant.
-/

