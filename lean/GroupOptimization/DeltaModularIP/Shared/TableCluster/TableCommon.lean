import GroupOptimization.DeltaModularIP.Shared.TableEdit.TableMerge

/-! # Optimal witnesses on disjoint groups of marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableCluster

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut

variable {E I W J : Type} {U : Space E} {p : I → E} {P S T A B X Y : Set E}
    {k m n : ℕ} {s : W → Set E} {L D : Set W} {i : W} {f : Chart I E}

/-- One mark per cluster in total. Only clusters in L can be on the left. -/
def Allowed (s : W → Set E) (L : Set W) (S T : Set E) :=
  S ⊆ ⋃ i ∈ L, s i ∧ T ⊆ ⋃ i, s i ∧ Disjoint S T ∧
    ∀ i, ((S ∪ T) ∩ s i).ncard ≤ 1

structure Layout (P : Set E) (s : W → Set E) : Prop where
  privateMarks : Disjoint P (⋃ i, s i)
  apart : ∀ i j, i ≠ j → Disjoint (s i) (s j)

def touched (s : W → Set E) (S T : Set E) := {i | ((S ∪ T) ∩ s i).Nonempty}

def group (s : W → Set E) (L D : Set W) (i : W) :=
  if i ∈ L \ D then s i else ∅

def right (s : W → Set E) (L D : Set W) :=
  ⋃ i ∈ (L ∪ D)ᶜ, s i

def Bounded (U : Space E) (P : Set E) (s : W → Set E) (L : Set W) (k : ℕ) :=
  ∀ S T H m, Allowed s L S T → S.ncard = m → T.ncard = m → Shows U P S T m H → m ≤ k

end GroupOptimization.DeltaModularIP.Shared.TableCluster

end

/-! # A common chart for a finite family of cluster tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.TableCluster

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut

variable {E I W J : Type} {U : Space E} {p : I → E} {P S T A B X Y : Set E}
    {k m n : ℕ} {s : W → Set E} {L D : Set W} {i : W} {f : Chart I E}

def checked (P : Set E) (s : W → Set E) (D : Set W) :=
  P ∪ ⋃ i ∈ Dᶜ, s i

def desired (L : Set W) (i : W) : Option W := if i ∈ L then some i else none

def Assigned (s : W → Set E) (L D : Set W) (t : E → Option W) :=
  ∀ i, i ∉ D → ∀ e ∈ s i, t e = desired L i

end GroupOptimization.DeltaModularIP.Shared.TableCluster

end
