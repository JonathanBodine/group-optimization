import GeneralDeltaIP.DeviceReduction.System
import GeneralDeltaIP.DeviceLoads.Results
import GeneralDeltaIP.LayoutReduction.Assembly

/-! # A bound on devices implies the estimate on a quiet region -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

namespace Node

variable {N n e b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e}
  (P : Node G D b l)
variable {d C k s m a p : ℕ} {B : Finset (Fin n)}

theorem estimate (hd : 0 < d) (center : D.Center d C) (sealed : D.Seal P.R B)
    (size : B.card ≤ s) (cap : D.Cap P.R k) (prime : D.p = p)
    {A : P.Local} (model : P.Models A)
    (bound : A.Estimate (P.L.S.display P.u) p m (d * ((s+2)*(C+1) + k + m) + 1) a) :
    Packed (D.Item P.R) a := by
  intro H _ f w good nn load
  choose x work atom mark proj using good
  choose z hz read using fun i ↦ P.tags model (work i) (atom i)
  refine bound z (fun i r ↦ P.pay r (x i)) w hz ?_ ?_ nn ?_
  · intro i r
    rw [read]
    exact P.small (atom i) _
  · intro i
    rw [P.pay_total, ← prime]
    exact mark i
  · intro r t root low
    simp_rw [fun i ↦ read i r]
    apply P.low_load hd center sealed size cap r _ (model.2 r) t root low x w work atom nn
    intro i
    have eq (h) : x h (D.π i) = f h i := congrFun (proj h) i
    simpa only [eq] using load i

end Node

theorem deviceReduction : DeviceReduction := by
  intro devices d C k s q p hd hp
  obtain ⟨m, _, estimate⟩ := devices q p hp
  obtain ⟨a, bound⟩ := estimate (d * ((s+2)*(C+1) + k + m) + 1)
  refine ⟨a, ?_⟩
  intro G _ _ size cop N n e b l D L label prime rule center R B sealed hB cap u sink
  let P : Node G D b l := ⟨L, R, u, sink, label⟩
  obtain ⟨A, model⟩ := P.model
  change Packed (D.Item P.R) a
  exact P.estimate (m := m) (a := a) hd center sealed hB cap prime model
    (bound size cop A _ (P.shape model) (P.rule model rule))

theorem centered_of_devices (devices : DevicePacking) : CenteredPacking :=
  centered_of_quiet (deviceReduction devices)

end GroupOptimization.GeneralDeltaIP.Packing
