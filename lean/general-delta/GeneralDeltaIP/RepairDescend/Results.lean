import GeneralDeltaChallenges.RepairCollapse
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.GroupFresh.Basic

/-! # Descending marked readings to a pair map on the physical domain -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Function

theorem collapseSum : CollapseSum := by
  intro E M _ _ T R genT genR
  apply sup_le
  · have incl : nullMarks T ≤ nullMarks T ⊔ nullMarks R := le_sup_left
    exact (genT Set.univ).trans (Submodule.span_mono fun _ hx ↦ ⟨incl hx.1, hx.2⟩)
  have incl : nullMarks R ≤ nullMarks T ⊔ nullMarks R := le_sup_right
  exact (genR Set.univ).trans (Submodule.span_mono fun _ hx ↦ ⟨incl hx.1, hx.2⟩)

theorem descend : Descend := by
  intro E M _ _ T h kill
  let r := (phys E M).comp T.subtype
  obtain ⟨lift, inv⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q, agree⟩ := lift.exists_extend
  refine ⟨(h.comp (marks E M)).comp (T.subtype.comp q), ?_⟩
  intro x hx
  let v : T := ⟨x, hx⟩
  have right : r (q (r v)) = r v := by
    have eq : q (r v) = lift (r.rangeRestrict v) := DFunLike.congr_fun agree (r.rangeRestrict v)
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun inv (r.rangeRestrict v))
  have zero : marks E M ((q (r v)).val - x) ∈ nullMarks T := by
    refine ⟨_, mem_cut.mpr ⟨T.sub_mem (q (r v)).property hx, ?_⟩, rfl⟩
    rintro _ ⟨i, _, rfl⟩
    exact sub_eq_zero.mpr (congrFun right i)
  have eq := LinearMap.mem_ker.mp (kill zero)
  rw [map_sub, map_sub] at eq
  exact sub_eq_zero.mp eq

theorem pairMap : PairMap := by
  intro E M _ _ T h f gen even weight parity read
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    rw [read x hx, parity]
    exact even x hx
  intro x elem
  rw [Nat.card_coe_set_eq]
  change wt (f x) ≤ 2
  let D := (support x)ᶜ
  -- Pinning off an elementary support leaves just zero and the original word.
  have choices (z) (hz : z ∈ attainable T D) : h z = 0 ∨ h z = f x := by
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨mem, zero⟩ := mem_cut.mp hy
    rw [← read y mem]
    by_cases trivialWord : phys E M y = 0
    · exact .inl (by rw [trivialWord, map_zero])
    have sub : support (phys E M y) ⊆ support x := by
      intro i hi
      exact by_contra fun off ↦ hi (zero _ ⟨i, off, rfl⟩)
    have rev := elem.2.2 _ ⟨y, mem, rfl⟩ trivialWord sub
    exact .inr (congrArg f (bits_equal (Set.Subset.antisymm sub rev)))
  by_contra! big
  have vanishes : attainable T D ≤ LinearMap.ker h := by
    refine (gen D).trans (Submodule.span_le.mpr ?_)
    rintro z ⟨hz, small⟩
    apply LinearMap.mem_ker.mpr
    exact (choices z hz).resolve_right fun eq ↦ big.not_ge (eq ▸ (weight z).trans small)
  obtain ⟨y, hy, eq⟩ := elem.1
  have mem : marks E M y ∈ attainable T D := by
    refine ⟨y, mem_cut.mpr ⟨hy, ?_⟩, rfl⟩
    rintro _ ⟨i, off, rfl⟩
    exact (congrFun eq i).trans (not_ne_iff.mp off)
  have zero : f x = 0 := by
    rw [← eq, read y hy]
    exact LinearMap.mem_ker.mp (vanishes mem)
  simp [zero, wt] at big

end GroupOptimization.GeneralDeltaIP.PairRepair
