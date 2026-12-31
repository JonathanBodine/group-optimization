import GeneralDeltaChallenges.ShoreDistrict

/-! # Binary words on all local columns of a signed tree -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}

abbrev Site (S : SignedTree n b k) := Σ u, Fin (S.cols u)
abbrev Words (S : SignedTree n b k) := Site S → Bin
abbrev Local (S : SignedTree n b k) (u : Fin b) := Fin (S.cols u) → Bin

def location (h : S.Placement) (a : Fin n) : Site S :=
  ⟨(h.owns a).choose, (S.pos _ a).get (h.owns a).choose_spec.1⟩

def atNode (S : SignedTree n b k) (u : Fin b) := Replication.read Bin (fun i : Fin (S.cols u) ↦ (⟨u,i⟩ : Site S))

def raw {e : ℕ} (s : Slot e) : (Fin e → Bin) →ₗ[Bin] Triple where
  toFun w := marker w s
  map_add' x y := by cases s <;> funext i <;> fin_cases i <;> simp [marker]
  map_smul' c x := by cases s <;> funext i <;> fin_cases i <;> simp [marker]

def endWord (S : SignedTree n b k) (u : Fin b) (j : Fin k) :=
  (raw (S.slot u j)).comp (atNode S u)

def tied (S : SignedTree n b k) (J : Finset (Fin k)) :=
  ⨅ j ∈ J, LinearMap.ker (endWord S (S.tree.parent j) j - endWord S (S.tree.child j) j)

def cycles {e : ℕ} (D : Display e) : Space e :=
  match D with
  | .graphic _ G => dual (Binary.rowSpace G.incidence)
  | .matrix _ A => dual (Binary.rowSpace A)
  | .cographic _ G => Subdivision.tension Bin G.tail G.head

/-- False means row words and true means kernel words. -/
def bag (S : SignedTree n b k) (p : Bool) (u : Fin b) :=
  if p then cycles (S.display u) else dual (cycles (S.display u))

def allBags (S : SignedTree n b k) (p : Bool) :=
  ⨅ u, (bag S p u).comap (atNode S u)

def lanes (S : SignedTree n b k) (p : Bool) (J : Finset (Fin k)) := allBags S p ⊓ tied S J

def joined (S : SignedTree n b k) (p : Bool) := lanes S p univ

def shows (S : SignedTree n b k) (p : Bool) (W : Space n) :=
  ∀ h : S.Placement, copies (joined S p) (location h) = W

def TiedDual : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k} (h : S.Placement),
    dual (tied S univ) = tied S univ ⊓ LinearMap.ker (Replication.read Bin (location h))

def ProjectDual : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k} (h : S.Placement) (p : Bool),
    dual (copies (joined S p) (location h)) = copies (joined S (!p)) (location h)

def ModelWords : Prop :=
  ∀ {n b k r : ℕ} {S : SignedTree n b k} {A : Matrix (Fin r) (Fin n) ℤ}, Model A S →
    shows S true (dual (Binary.rowSpace A)) ∧ shows S false (Binary.rowSpace A)

end GroupOptimization.GeneralDeltaIP.Fabric
