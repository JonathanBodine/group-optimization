import GeneralDeltaIP.AstraRegular.Cofactor

/-! # The sharpness example of §5, with rows ordered 5,6,7,4,3,1,2 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Sample

open Matrix Cap Cofactor

abbrev X := Fin 7 ⊕ Fin 7

def M : Matrix (Fin 7) X ℤ := of fun i ↦ Sum.elim
  (!![0,0,0,0,0,0,0;
      0,0,0,0,0,0,0;
      0,0,0,0,0,0,0;
      2,0,0,0,0,0,0;
     -1,0,0,1,0,-1,1;
      1,1,0,0,1,1,0;
      1,0,1,0,1,0,1] i)
  (!![0,1,1,0,-1,0,0;
      0,1,0,-1,0,-1,0;
      0,0,1,1,0,0,-1;
     -1,-1,-1,-1,0,0,0;
      0,0,0,0,0,0,0;
     -1,-1,0,0,0,0,0;
     -1,-1,0,0,0,0,0] i)

def labels : List X :=
  [.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,
    .inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 32000 in
theorem checked : valid M labels 2 = true := by decide +kernel

theorem bound (I) : magnitude M I ≤ 2 := Cofactor.bound M labels (by decide) 2 checked I

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Sample
