import GeneralDeltaChallenges.TerminalEnclose
import GeneralDeltaIP.TerminalCorner.Basic

/-! # The public shore avoids the enclosed vertices -/

namespace GroupOptimization.GeneralDeltaIP.Terminal.Squeezing

open Module Function Relations

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} {S X : Set K} {Q H : Submodule (ZMod 2) K}
    {p : K →ₗ[ZMod 2] K} {e c : K} {t : K →ₗ[ZMod 2] Bits M}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U Z : Set (M ⊕ V)}

omit [Fintype K] in
theorem inside (enc : Encloses S H p h X U Z c) {x : K} (hx : x ∈ S \ X) : x ∈ H :=
  by_contra fun n ↦ hx.2 (enc.outer ⟨hx.1,n⟩)

theorem misses (fan : Fan S Q H e p) (d : Sketch (drop S e p) Q t h)
    (enc : Encloses S H p h X U Z c) (apart : Disjoint U (roots M V))
    {x : K} (hx : x ∈ whole (S \ X) Q) : Disjoint (support (h x)) U := by
  have sub : S \ X ⊆ drop S e p := fun _ hy ↦ fan.inside hy.1 (inside enc hy)
  apply Set.disjoint_left.mpr
  intro v hit hv
  rcases support_whole (d.restrict sub) hx hit with ⟨y,hy,mem⟩ | root
  · exact Set.disjoint_left.mp (enc.misses _ hy) mem hv
  exact Set.disjoint_left.mp apart hv root

theorem upper [Fintype M] [Fintype V] (fan : Fan S Q H e p)
    (d : Sketch (drop S e p) Q t h) (enc : Encloses S H p h X U Z c)
    (apart : Disjoint U (roots M V)) (le : whole (S \ X) Q ≤ H) :
    rk (boundary X (S \ X) Q) ≤ 3 := by
  let B := boundary X (S \ X) Q
  have inj : Injective (h.domRestrict B) := by
    have sub : B ≤ whole (drop S e p) Q := by
      rw [projectSpan _ _ _ _ _ fan.pivot]
      exact inf_le_right.trans le
    exact fun x y eq ↦ Subtype.ext (d.inj (sub x.property) (sub y.property) eq)
  have rank := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict] at rank
  let W := support (h (p c)) \ (U ∪ Z)
  have supp : Pair.Supported (B.map h) (Z ∪ W) := by
    rintro _ ⟨x,hx,rfl⟩ v hit
    have out := Set.disjoint_left.mp (misses fan d enc apart hx.2) hit
    by_cases hz : v ∈ Z
    · exact .inl hz
    have avoid : v ∉ U ∪ Z := fun mem ↦ hz (mem.resolve_left out)
    have mem : v ∈ support ((h.comp p) x) := by
      rw [LinearMap.comp_apply,fan.pivot.fixes _ (le hx.2)]
      exact hit
    obtain ⟨y,hy,vy⟩ := support_lin hx.1 mem
    have eq : y = c := by_contra fun ne ↦ avoid (enc.ends y hy ne vy)
    exact .inr ⟨eq ▸ vy,avoid⟩
  have ev : lin X ≤ (even (M ⊕ V)).comap (h.comp p) := by
    apply Submodule.span_le.mpr
    intro y hy
    change h (p y) ∈ even _
    by_cases eq : y = e
    · rw [eq,fan.pivot.zero,map_zero]
      exact Submodule.zero_mem _
    exact (d.edges _ ⟨y,⟨enc.sub hy,eq⟩,rfl⟩).mem_even
  have bound := supp.finrank_even_le (by
    rintro _ ⟨x,hx,rfl⟩
    have hx' : h (p x) ∈ even (M ⊕ V) := ev hx.1
    rw [fan.pivot.fixes _ (le hx.2)] at hx'
    have eq : parity Set.univ (h x) = 0 := LinearMap.mem_ker.mp hx'
    simpa [parity] using eq)
  rw [rank, Nat.card_coe_set_eq] at bound
  have small : (Z ∪ W).ncard ≤ 3 + 1 :=
    (Set.ncard_union_le Z W).trans (Nat.add_le_add enc.size enc.extra)
  change finrank (ZMod 2) B ≤ 3
  omega

end GroupOptimization.GeneralDeltaIP.Terminal.Squeezing
