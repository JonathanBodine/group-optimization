import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.NetworkData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open GainGraphs NetworkOpt

/-- Section 9.3. The base radius of the directed balls. -/
def δ : ℚ := 1/16

/-- Lemma 9.5. An effective bound depends only on m and the rational Θ.
Use natural codes (m, numerator, denominator minus one) for nonnegative Θ.
All representations of the same rational give the same bound. -/
def EffectiveBound (Ξ : ℕ → ℚ → ℕ) :=
  Computable (fun x : ℕ × ℕ × ℕ ↦ Ξ x.1 ((x.2.1 : ℚ) / (x.2.2 + 1)))

variable {n e : ℕ} {G : Type}

/-- Section 9.3. The distance inequality d(u,v) ≤ t, false if v is unreachable. -/
def NearBy (D : NetworkOpt.Digraph G n e) (d : Vec ℚ e) (u v : Fin n) (t : ℚ) :=
  ∃ W : Walk D, W.start = u ∧ W.finish = v ∧ (W.arcs.map d).sum ≤ t

/-- Lemma 9.5. A pair of centers with independent forward and backward radii. -/
structure BallPair (n : ℕ) where
  u : Fin n
  v : Fin n
  radii : Fractions 2

/-- Section 9.3. The first fraction is the forward radius. -/
def BallPair.plus (p : BallPair n) := p.radii.val 0

/-- Section 9.3. The second fraction is the backward radius. -/
def BallPair.minus (p : BallPair n) := p.radii.val 1

/-- Section 9.3. Closed balls, with distances measured only in D. -/
def balls (D : NetworkOpt.Digraph G n e) (d : Vec ℚ e) (p : BallPair n) (forward : Bool) :=
  {x | if forward then NearBy D d p.u x p.plus else NearBy D d x p.v p.minus}

/-- Section 9.3. The larger intersection S(u,v). -/
def largeIntersection (D : NetworkOpt.Digraph G n e) (d : Vec ℚ e) (p : BallPair n) :=
  {x | NearBy D d p.u x (2*δ) ∧ NearBy D d x p.v (2*δ)}

/-- Lemma 9.5. An auxiliary multigraph lists the arcs used in the cycles. Each is an original
arc of the given length or an extra arc of length one. Copies of an arc are interchangeable. -/
def Fits {f : ℕ} (D : NetworkOpt.Digraph Unit n e) (d : Vec ℚ e)
    (A : NetworkOpt.Digraph Unit n f) (w : Vec ℚ f) :=
  ∀ a, w a = 1 ∨ ∃ i, A.tail a = D.tail i ∧ A.head a = D.head i ∧ w a = d i

/-- Lemma 9.5. Each arc occurrence is recorded separately with endpoints and length. -/
structure Occurrence (n : ℕ) where
  tail : Fin n
  head : Fin n
  length : ℚ

/-- Lemma 9.5 (ii). The exceptional arcs have length above δ or lack a common covering pair. -/
def exceptions (D : NetworkOpt.Digraph G n e) (d : Vec ℚ e)
    (ps : List (BallPair n)) (arcs : List (Occurrence n)) :=
  (arcs.filter fun a ↦ decide (¬(a.length ≤ δ ∧ ∃ p ∈ ps, ∀ b,
    a.tail ∈ balls D d p b ∧ a.head ∈ balls D d p b))).length

/-- Lemma 9.5 (iii). Exactly one endpoint belongs to the individual ball. -/
def crossings (S : Set (Fin n)) (arcs : List (Occurrence n)) :=
  (arcs.filter fun a ↦ decide (¬(a.tail ∈ S ↔ a.head ∈ S))).length

/-- Lemma 9.5. No m pairwise disjoint nonempty members. -/
def FewDisjoint (m : ℕ) (I : Set (Set (Fin n))) :=
  ¬∃ f : Fin m → Set (Fin n), (∀ i, f i ∈ I ∧ (f i).Nonempty) ∧
    Pairwise (fun i j ↦ Disjoint (f i) (f j))

/-- Lemma 9.5 (i). The short return or exclusion condition. -/
def GoodPair (D : NetworkOpt.Digraph G n e) (d : Vec ℚ e) (I : Set (Set (Fin n)))
    (p : BallPair n) :=
  NearBy D d p.u p.v δ ∧ (NearBy D d p.v p.u (5*δ) ∨ largeIntersection D d p ∉ I)

/-- Lemma 9.5. Give both centers as vertex indices. Use the numerator and positive
denominator arrays of Section 2.1 for the two radii, including in Claim 9.D. -/
def ballCode (p : BallPair n) :=
  Value.pair (.pair (.idx p.u.val) (.idx p.v.val)) (.fractions p.radii)

end GroupOptimization.GroupConstrainedIP
