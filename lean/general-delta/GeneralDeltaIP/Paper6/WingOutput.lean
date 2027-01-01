import GeneralDeltaIP.Paper6.WingWipe

/-! # Producing the normalized matrices and the list of sites -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Wing

open Matrix Function Polyhedra Binary PortMap PortMinor PortSign Charts
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open PathTest (points)
open scoped Classical

variable {n p v : ℕ} {T : Mat ℤ p n} {a b : Fin n → ℤ} {I : Fin p → Fin n}
  {u w : Fin 3 → Fin (v+1)}

variable {Ω : Type} {E : Env Ω} {N P V : Ω → ℕ} {A : ∀ i, Mat ℤ (P i) (N i)}
  {r s : ∀ i, Fin (N i) → ℤ} {J : ∀ i, Fin (P i) → Fin (N i)}
  {U W : ∀ i, Fin 3 → Fin (V i + 1)}

theorem outputCode (chart : SP E (fun i ↦ .integerMatrix (normT (A i) (J i))))
    (pivot : SP E (fun i ↦ points (J i)))
    (a : SP E (fun i ↦ .integerVector (r i))) (b : SP E (fun i ↦ .integerVector (s i)))
    (left : SP E (fun i ↦ points (U i))) (right : SP E (fun i ↦ points (W i))) :
    SP E (fun i ↦ output (A i) (J i) (r i) (s i) (U i) (W i)) := by
  have first := wipeCode (A := A) (J := J) chart pivot a
  have second := wipeCode (A := A) (J := J) chart pivot b
  have x := named left 0
  have y := named right 0
  have u := named left 1
  have w := named right 1
  have test := (y.eq u).iff (B := fun i ↦ W i 0 = U i 1) fun _ ↦ Fin.val_inj
  have two := test.ite (twoCode first second x y w) (twoCode second first u w y)
  have one := (zeroCode b).ite (oneCode first x y) two
  exact chart.both ((zeroCode a).ite (noneCode N x) one)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Wing
