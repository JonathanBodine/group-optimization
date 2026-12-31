import GeneralDeltaChallenges.TransportSeries
import GeneralDeltaIP.Binary.Metric

/-! # Witnesses and edit costs for composition along a shared boundary -/

namespace GroupOptimization.GeneralDeltaIP.Transport

open Binary Relations

theorem seriesSpec : SeriesSpec := by
  intro E F M N T Q a b z
  constructor
  · rintro ⟨⟨x, w⟩, ⟨⟨hx, hw⟩, zero⟩, eq⟩
    have joint : marks E M x = phys M N (marks F (M ⊕ N) w) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp zero)
    have left : x = Sum.elim a (marks E M x) := by
      funext i
      cases i with
      | inl e => exact congrFun eq (.inl (.inl e))
      | inr m => rfl
    have right : w = Sum.elim b (Sum.elim (marks E M x) z) := by
      funext i
      rcases i with f | m | n
      · exact congrFun eq (.inl (.inr f))
      · exact congrFun joint.symm m
      exact congrFun eq (.inr n)
    exact ⟨marks E M x, left ▸ hx, right ▸ hw⟩
  rintro ⟨y, hy, hw⟩
  refine ⟨(Sum.elim a y, Sum.elim b (Sum.elim y z)), ⟨⟨hy, hw⟩,
    LinearMap.mem_ker.mpr (sub_self y)⟩, ?_⟩
  funext i
  rcases i with (e | f) | n <;> rfl

theorem plugSpec : PlugSpec := by
  intro M N U V z
  constructor
  · rintro ⟨w, ⟨hw, hy⟩, rfl⟩
    have eq : Sum.elim (phys M N w) (marks M N w) = w := by
      funext i
      cases i <;> rfl
    exact ⟨phys M N w, hy, eq.symm ▸ hw⟩
  rintro ⟨y, hy, hw⟩
  exact ⟨Sum.elim y z, ⟨hw, hy⟩, rfl⟩

theorem seriesDistance : SeriesDistance := by
  intro E F M N _ _ _ _ T T' Q Q'
  have bound := distance_triangle (T.prod Q) (T'.prod Q) (T'.prod Q')
  rw [distance_prod_right, distance_prod_left] at bound
  unfold series
  exact (distance_map_le _ _ _).trans ((distance_inf_le _ _ _).trans bound)

end GroupOptimization.GeneralDeltaIP.Transport
