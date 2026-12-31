import GeneralDeltaChallenges.StarMachine
import GeneralDeltaChallenges.ForestSector

/-! # A common forest computed layer by layer -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)}

def neighbors (a z : Fin N → Fin m) (x y : Fin m) := ∃ e, adjacent a z e x y

def expand (a z : Fin N → Fin m) (F S : Finset (Fin m)) :=
  S ∪ Finset.univ.filter (fun x ↦ x ∉ F ∧ ∃ y ∈ S, neighbors a z x y)

def ball (a z : Fin N → Fin m) (F G : Finset (Fin m)) : ℕ → Finset (Fin m)
  | 0 => G
  | n+1 => expand a z F (ball a z F G n)

def layer (a z : Fin N → Fin m) (F G : Finset (Fin m)) (x : Fin m) :=
  #{i : Fin m | x ∉ ball a z F G i.val}

def earlier (a z : Fin N → Fin m) (F G : Finset (Fin m)) (x : Fin m) : Finset (Fin m) :=
  {y | y ∈ ball a z F G m ∧ neighbors a z x y ∧ layer a z F G y < layer a z F G x}

def prefer (x : Fin m) (S : Finset (Fin m)) :=
  if h : S.Nonempty then S.min' h else x

def parent (a z : Fin N → Fin m) (F G : Finset (Fin m)) (x : Fin m) :=
  if x ∈ ball a z F G m then prefer x (earlier a z F G x) else x

def Reached : Prop :=
  ∀ {N m : ℕ} (a z : Fin N → Fin m) (F G : Finset (Fin m)), Disjoint F G →
    ∃ R : Growth a z F G, R.U = ↑(ball a z F G m) ∧ R.up = parent a z F G ∧
      R.ht = layer a z F G

def barrier (A : Fin 4 → Finset (Fin m)) :=
  removed fun i : View ↦ A i.castSucc

def BuildSector : Prop :=
  ∀ {N m : ℕ} [Nonempty (Fin m)] (a z : Fin N → Fin m)
    (A : Fin 4 → Finset (Fin m)), (Pairwise fun i j ↦ Disjoint (A i) (A j)) →
    let F := barrier A
    let G := A 3
    let U := ball a z F G m
    ∃ T : ForestLift.Tree (Fin m), Realizes T (parent a z F G) (layer a z F G) ∧
      (∀ v, T.ht v ≤ m) ∧ Sector a z A T (edgeSet a z ↑U)

end GroupOptimization.GeneralDeltaIP.ForestCode
