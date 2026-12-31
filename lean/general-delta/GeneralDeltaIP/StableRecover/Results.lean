import GeneralDeltaIP.StableRecover.Code
import TrimodularIP.SearchCode.Compose

/-! # Recovering an ordinary optimum from its value -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open GroupSFM.Machine TrimodularIP.Margin

private structure Recovery.Request (r : ℕ) where
  n : ℕ
  G : Graph (Fin n)
  A : Finset (Fin n)
  w : Fin n → ℤ
  pack : Pack G A r

theorem recover : OrdinaryValue → Ordinary := by
  intro value r
  let src := fun i : Recovery.Request r ↦ input i.G i.A i.w
  have arg : Binary src src := Binary.arg _ _
  have solve := Recovery.sweep (Ω := Recovery.Request r) (value r)
    (n := fun i ↦ i.n) (G := fun i ↦ i.G)
    (A := fun i ↦ i.A) (w := fun i ↦ i.w) arg (fun i ↦ i.pack)
  have done : Procedure src (fun i out ↦
      ∃ S, Optimum i.G i.A i.w S ∧ out = (Numbering.fin i.n).bits S) :=
    solve.result fun i ↦ ⟨_,Recovery.selected i.G i.A i.w,rfl⟩
  obtain ⟨q,d,e,run⟩ := done
  exact ⟨q,d,e,fun {n} G A w pack ↦ run ⟨n,G,A,w,pack⟩⟩

end GroupOptimization.GeneralDeltaIP.Stable
