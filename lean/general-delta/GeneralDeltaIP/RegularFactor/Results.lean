import GeneralDeltaIP.RegularFactor.Program

/-! # Relaxed pricing on a regular factor

One table program and one equation program suffice for every request in
the family. The boxes and integer costs can vary independently of the table.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM GroupSFM.Machine TrimodularIP.Margin

private theorem extension_order {J : Task} {L : Labelling.{0} J.n} {R U g : ℕ}
    (ext : J.Extends L) (hr : J.r ≤ R) (hs : J.S ≤ U) (hg : J.L.m ≤ g) :
    L.m ≤ g * (max 1 U)^R := by
  rw [ext.1]
  refine Nat.mul_le_mul hg ?_
  exact (Nat.pow_le_pow_left (hs.trans (le_max_right 1 U)) J.r).trans
    (Nat.pow_le_pow_right (le_max_left 1 U) hr)

/-- Build the congruence table from the task data, then minimize on its
equations with the actual bounds and objective supplied by each query. -/
theorem regularFactorOfTable : FactorTable → RegularFactor := by
  intro make Ω J R U g good
  obtain ⟨q,d,e,run⟩ := make R U
  have table : Procedure (fun i ↦ (J i).data) (fun i out ↦
      ∃ L : Labelling.{0} (J i).n, out = L.input ∧ (J i).Extends L) :=
    ⟨q,d,e,fun i ↦ run (J i) (good i).1 (good i).2.1 (good i).2.2.1⟩
  obtain ⟨out,ho,ok⟩ := Procedure.iff_binary.mp table
  choose L he ext using ok
  have order := fun i ↦ extension_order (ext i) (good i).1 (good i).2.2.1 (good i).2.2.2.1
  let Ξ := Σ i, Box (J i).n × (Fin (J i).n → ℤ)
  let A := fun i : Ξ ↦ J i.1
  let I := fun i : Ξ ↦ i.2.1
  let b := fun i : Ξ ↦ i.2.2
  let src := fun i : Ξ ↦ (A i).query (I i) (b i)
  have arg : Binary src src := Binary.arg (fun i ↦ (A i).data)
    (fun i ↦ .pair (I i).input (.integerVector (b i)))
  have labels := arg.fst.seq ((ho.congr he).pull Sigma.fst)
  obtain ⟨p,s,t,solve⟩ := RegularFactor.call (J := A) (I := I) (b := b)
    (L := fun i ↦ L i.1) arg labels (fun i ↦ ext i.1) (fun i ↦ order i.1)
    (fun i ↦ (good i.1).2.2.2.2.1) (fun i ↦ (good i.1).2.2.2.2.2)
  exact ⟨p,s,t,fun i B c ↦ solve ⟨i,B,c⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
