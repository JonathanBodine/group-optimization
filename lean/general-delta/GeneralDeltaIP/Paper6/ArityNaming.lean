import GeneralDeltaIP.Paper6.ArityReplace
import GeneralDeltaChallenges.Paper6NetworkCode
import GeneralDeltaIP.Paper6.PartitionResults

/-! # Canonical lexicographic numbering of the temporary complete graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

namespace Number

def pairs (m : ℕ) : Finset (Fin ((m+1)*(m+1))) :=
  univ.filter fun i ↦
    let z : Site m × Site m := finProdFinEquiv.symm i
    z.1 < z.2

abbrev links (m : ℕ) := (pairs m).card
abbrev count (m n : ℕ) := n + links m

def asLink (m : ℕ) : Link m ≃ ↥(pairs m) where
  toFun k := ⟨finProdFinEquiv k.val,by
    rw [pairs,mem_filter]
    exact ⟨mem_univ _,by rw [Equiv.symm_apply_apply]; exact k.property⟩⟩
  invFun j := ⟨finProdFinEquiv.symm j.val,(mem_filter.mp j.property).2⟩
  left_inv k := by ext <;> simp
  right_inv j := Subtype.ext (finProdFinEquiv.apply_symm_apply _)

def arc (m : ℕ) := (asLink m).trans ((pairs m).orderIsoOfFin rfl).toEquiv.symm

def names (m n : ℕ) : Labels m n ≃ Fin (count m n) :=
  (Equiv.sumCongr (Equiv.refl _) (arc m)).trans finSumFinEquiv

def tail (m : ℕ) (i : Fin (links m)) := ((arc m).symm i).val.1
def head (m : ℕ) (i : Fin (links m)) := ((arc m).symm i).val.2

theorem physical (i : Fin n) : names m n (Input.physical m i) = i.castAdd (links m) := rfl

theorem anchor (b : Link m) : names m n (Input.anchor n b) = Fin.natAdd n (arc m b) := rfl

theorem first (i : Fin n) :
    (names m n).symm (i.castAdd (links m)) = Input.physical m i :=
  (names m n).symm_apply_apply (Input.physical m i)

theorem last (i : Fin (links m)) :
    (names m n).symm (Fin.natAdd n i) = Input.anchor n ((arc m).symm i) := by
  apply (names m n).symm_apply_eq.mpr
  rw [anchor,Equiv.apply_symm_apply]

theorem endpoints (i : Fin (links m)) :
    finProdFinEquiv (tail m i,head m i) = (pairs m).orderEmbOfFin rfl i := by
  change ((asLink m) ((arc m).symm i)).val = _
  simp [arc]

def K (m n : ℕ) : Finset (Fin (count m n)) := univ.filter fun i ↦ n ≤ i.val

theorem anchor_mem (j : Labels m n) :
    names m n j ∈ K m n ↔ j ∈ Set.range (Input.anchor n) := by
  cases j with
  | inl i =>
    change names m n (Input.physical m i) ∈ _ ↔ _
    simp [K,physical,Input.anchor,i.isLt]
  | inr b =>
    change names m n (Input.anchor n b) ∈ _ ↔ _
    rw [anchor]
    simp [K,Input.anchor]

end Number

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
