import GeneralDeltaIP.AstraWalks.PulseMotion
import GeneralDeltaIP.AstraWalks.PulseAbstract

/-! # A vertex appears in at most four supports, and all its pairs are dependent -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
open Module
variable {J U : Type} {g : P → ℂ} {ψ : AddChar G ℂ}
  {M N : Matrix P (State J) K} {Y : Matrix P P K} {θ : Two K} {u : State J}
  {a b a' b' : State J → K}
open Rational
variable {δ : Diff (Link f p) ℂ} {v : V} {e : Transition f p}
  {t : Two (FieldOf f p)} {o : Node I P}

theorem beam_line (f : I → Dart V) (p : P → State V) (v : V) (d : Bool)
    (x y : Node I P → K) (r : K) :
    beam f p v d (x + r • y) = beam f p v d x + r • beam f p v d y := by
  ext i
  by_cases h : spot f p i = some (v,d) <;> simp [beam,h]

theorem beam_single {d : Bool} (h : spot f p x = some (v,d)) :
    beam f p v d (Pi.single x (1:K)) = Pi.single x 1 := by
  ext i
  by_cases a : i = x
  · subst i; simp [beam,h]
  simp [beam,a]

local instance (priority := high) forceExistential (p : V → Prop) :
    Decidable (∃ v, p v) := Classical.propDecidable _

variable [Fintype V] [Fintype I] [Fintype P]
  {A : Finset (Node I P)} {Θ : Node I P → Two (FieldOf f p)}

theorem vertex_count (hd : Partial δ)
    (joint : Joint (space (discrepancy f p γ ψ g)) (transfer f p) A)
    (rep : ∀ u ∈ A, basisChange (transfer f p) (paint f p γ ψ g) (discrepancy f p γ ψ g) u (Θ u))
    (v : V) : (A.filter fun u ↦ v ∈ vertexSet δ (Θ u)).card ≤ 4 := by
  exact pulse_count (pulse δ v) (pulse_form δ v) (filter_subset _ _) Θ
    (fun u m ↦ lamp (mem_filter.mp m).2)
    (fun a b ↦ (pulse_motion hd γ ψ g v a b).count Θ A joint rep)

theorem vertex_bad (hd : Partial δ)
    (free : objFree (transfer f p) (discrepancy f p γ ψ g) o)
    (rep : basisChange (transfer f p) (paint f p γ ψ g) (discrepancy f p γ ψ g) o t)
    (m : v ∈ vertexSet δ t) (z : atSite e v) :
    ¬ Independent (localSpace (transfer f p) (discrepancy f p γ ψ g) o)
      ((transfer f p).col e.val.1) ((transfer f p).col e.val.2) := by
  let L (d : Bool) (x : NodeWeights f p) := transfer f p *ᵥ beam f p v d x
  have line (d) (a b : NodeWeights f p) (s : FieldOf f p) :
      L d (a+s • b) = L d a + s • L d b := by simp only [L,beam_line,mulVec_add,mulVec_smul]
  have k := pulse_bad (pulse δ v) (pulse_form δ v) L line
    (localSpace (transfer f p) (discrepancy f p γ ψ g) o) t (lamp m)
    (fun a b ↦ (pulse_motion hd γ ψ g v a b).stuck rep free)
    (Pi.single e.val.1 1) (Pi.single e.val.2 1)
  simpa only [L,beam_single z.1,beam_single z.2,mulVec_single_one] using k

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
