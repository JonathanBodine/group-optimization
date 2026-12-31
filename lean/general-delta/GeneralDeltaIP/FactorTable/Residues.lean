import GeneralDeltaChallenges.FactorTable
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding
import GroupOptimization.Tape.Tables

/-! # Numbered residue groups

For each allowed dimension and modulus, compile the addition table
and coordinate vectors of the residue group. Evaluating the coordinate
vectors at an integer column then returns the index of all its residues.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.FactorTable

open GroupSFM GroupSFM.Machine

def basis (r S : ℕ) (hp : 0 < S) : Labelling.{0} r where
  m := S ^ r
  G := Fin r → ZMod S
  add := inferInstance
  e := by
    letI : NeZero S := ⟨hp.ne'⟩
    exact (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm
  γ j k := if j = k then 1 else 0
  r := 0

theorem evaluate {r S : ℕ} (hp : 0 < S) (x : Fin r → ℤ) :
    IP.evaluate (basis r S hp).γ x = (fun j ↦ (x j : ZMod S)) := by
  change (∑ j, x j • (fun k ↦ if j = k then (1 : ZMod S) else 0)) = _
  funext k
  simp [Finset.sum_apply,zsmul_eq_mul]

variable {Ω : Type*} {E : Env Ω}

/-- Each fixed numbered group and list of labels uses only index literals,
implemented by repeated addition from the seed. -/
private theorem constant {n : ℕ} (L : Labelling.{0} n) :
    SP E (fun _ ↦ L.input) := by
  have table : SP E (fun _ ↦ .fixedTable L.e) :=
    Run.fixedVector fun _ ↦ Run.fixedVector fun _ ↦ Run.const E _
  have labels : SP E (fun _ ↦ .labels L.e L.γ) :=
    Run.fixedVector fun _ ↦ Run.const E _
  exact table.both (labels.both (Run.const E _))

theorem basisCode {r S : Ω → ℕ} (R U : ℕ) (hr : ∀ i, r i ≤ R)
    (hp : ∀ i, 0 < S i) (hu : ∀ i, S i ≤ U)
    (rank : SP E (fun i ↦ .idx (r i))) (modulus : SP E (fun i ↦ .idx (S i))) :
    SP E (fun i ↦ (basis (r i) (S i) (hp i)).input) := by
  let Key := Fin (R+1) × {s : Fin (U+1) // 0 < s.val}
  let key : Ω → Key := fun i ↦
    (⟨r i,Nat.lt_succ_of_le (hr i)⟩,⟨⟨S i,Nat.lt_succ_of_le (hu i)⟩,hp i⟩)
  let table := fun a : Key ↦ basis a.1.val a.2.val.val a.2.property
  refine Run.finiteBranch (key := key) (body := fun a _ ↦ (table a).input) ?_
    (fun a ↦ constant (table a))
  intro a
  refine ((rank.eq (Run.const E a.1.val)).conj
    (modulus.eq (Run.const E a.2.val.val))).iff fun i ↦ ?_
  constructor
  · exact fun h ↦ Prod.ext (Fin.ext h.1) (Subtype.ext (Fin.ext h.2))
  · rintro rfl
    exact ⟨rfl,rfl⟩

end GroupOptimization.GeneralDeltaIP.Gain.FactorTable
