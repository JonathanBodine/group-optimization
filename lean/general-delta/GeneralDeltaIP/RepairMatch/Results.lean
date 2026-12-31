import GeneralDeltaChallenges.RepairMatch
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.Binary.Metric

/-! # Matching repaired relations supported on opposite shores -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Binary Relations Block

theorem matchCost : MatchCost := by
  intro E M _ _ T R T' R'
  have prod := distance_triangle (T.prod R) (T'.prod R) (T'.prod R')
  rw [distance_prod_right, distance_prod_left] at prod
  unfold matching
  exact (distance_map_le _ _ _).trans ((distance_inf_le _ _ _).trans prod)

theorem keepShore : KeepShore := by
  rintro E M _ _ T S k shore ⟨R, even, gen, cost⟩
  let A := (Sum.inl : E → E ⊕ M) '' Sᶜ
  have fixed : center T A = T := by
    refine le_antisymm (cut_le _ _) ?_
    intro x hx
    refine mem_cut.mpr ⟨hx, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact by_contra fun nz ↦ hi (shore _ ⟨x, hx, rfl⟩ (show i ∈ Function.support (phys E M x) from nz))
  refine ⟨center R A, ?_, fun x hx ↦ even x (cut_le _ _ hx), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ i hit
    exact by_contra fun off ↦ hit ((mem_cut.mp hx).2 _ ⟨i, off, rfl⟩)
  · intro D
    have more := gen (Sᶜ ∪ D)
    rw [attainable, Set.image_union, cut_union] at more
    exact more
  rw [← fixed]
  exact (distance_inf_le _ _ _).trans cost

theorem matchNear_of_join (joins : MatchJoin) : MatchNear := by
  intro E M _ _ T R S k l left right first second
  obtain ⟨T', st, et, gt, ct⟩ := keepShore T S k left first
  obtain ⟨R', sr, er, gr, cr⟩ := keepShore R Sᶜ l right second
  exact ⟨matching T' R', joins T' R' S st sr et gt er gr,
    (matchCost T R T' R').trans (Nat.add_le_add ct cr)⟩

end GroupOptimization.GeneralDeltaIP.PairRepair
