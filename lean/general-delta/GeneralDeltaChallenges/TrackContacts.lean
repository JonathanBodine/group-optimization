import GeneralDeltaChallenges.TimeSheets
import GroupOptimization.Statements.LinkageWall

/-! # From dense contacts on a sheet to rerouting with few heavy paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {V I U : Type} {D : Digraph (State V)} {r : ℕ}

/-- All but a linear number of paths lie entirely in the remaining center.
The deletion bound and the coefficient need not depend on the linkage order. -/
def Anchored (f : I → Dart V) (R : Finset V) (b c : ℕ) (Q : Linkage D r) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Center f (R \ X) T →
    (univ.filter (fun i ↦ ∃ x ∈ (Q.paths i).verts, x ∉ T)).card ≤ c * X.card

def OneSheet (D : Digraph (State V)) : Prop :=
  ∃ A : Set (State V), (∀ x ∈ A, mate x ∉ A) ∧ ∀ ⦃x y⦄, D.Adj x y → x ∈ A ∧ y ∈ A

def Board (f : I → Dart V) (R : Finset V) (b c s : ℕ) : Prop :=
  ∃ D ≤ inside f R, OneSheet D ∧
    ∃ F : AlternatingFence D (2*s) s, Anchored f R b c F.cols

def SparseSheet (f : I → Dart V) (R : Finset V) (b c z K : ℕ) : Prop :=
  ∀ D ≤ inside f R, OneSheet D → ∀ {m r : ℕ} (P : Linkage D m) (Q : Linkage D r),
    1 ≤ m → Anchored f R b c Q → RelMinimal P Q.arcGraph → ¬ CommonContacts P Q z (K*m)

def heavy {D : Digraph U} {n r : ℕ} (P : Linkage D n) (Q : Linkage D r) (z : ℕ) :=
  univ.filter (fun j ↦ z ≤ (univ.filter fun i ↦
    ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts).card)

def Light (f : I → Dart V) (R : Finset V) (b c z : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ D ≤ inside f R, Displays f D → ∀ {r : ℕ} (Q : Linkage D r), Displays f Q.arcGraph →
    Anchored f R b c Q → ∀ S n, Sheet S → Joins D S (S.image mate) n →
    ∃ P : Linkage D n, P.starts ⊆ S ∧ P.ends ⊆ S.image mate ∧ (heavy P Q z).card ≤ B n

def SheetReduction : Prop :=
  ∀ s, 2 ≤ s → ∃ z K, 0 < z ∧ 0 < K ∧ ∀ {V I : Type} [Fintype V]
    (f : I → Dart V) (R : Finset V) (b c : ℕ),
    ¬ Board f R b (2*c + 10) s → SparseSheet f R b c z K

def ContactReduction : Prop :=
  ∀ z K, 0 < z → ∃ B, ∀ {V I : Type} [Fintype V]
    (f : I → Dart V) (R : Finset V) (b c : ℕ),
    SparseSheet f R b c z K → Light f R b c (2*z) B

def LightReduction : Prop :=
  ∀ s, 2 ≤ s → ∃ z B, 0 < z ∧ ∀ {V I : Type} [Fintype V]
    (f : I → Dart V) (R : Finset V) (b c : ℕ),
    ¬ Board f R b (2*c + 10) s → Light f R b c z B

end GroupOptimization.GeneralDeltaIP.Flow
