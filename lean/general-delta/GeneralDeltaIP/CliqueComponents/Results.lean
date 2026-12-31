import GeneralDeltaIP.CliqueComponents.Split

/-! # Two nonzero readings determine a prescribed nonzero trace in rank at most two -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Module

variable {M : Type} [Fintype M]

private theorem rank_drop {U : Space M} {z : Bits M} (hz : z ∈ U)
    (a : Bits M →ₗ[ZMod 2] ZMod 2) (ha : a z ≠ 0) :
    finrank (ZMod 2) ↥(U ⊓ LinearMap.ker a) < finrank (ZMod 2) U := by
  by_contra! h
  have eq := Submodule.eq_of_le_of_finrank_le
    (show U ⊓ LinearMap.ker a ≤ U from inf_le_left) h
  exact ha (LinearMap.mem_ker.mp (show z ∈ U ⊓ LinearMap.ker a from eq.symm ▸ hz).2)

private theorem separating_reading (K : Space M) (dim : finrank (ZMod 2) K ≤ 1) :
    ∃ b : Bits M →ₗ[ZMod 2] ZMod 2, ∀ x ∈ K, b x = 0 → x = 0 := by
  by_cases bot : K = ⊥
  · exact ⟨0, fun x hx _ ↦ by simpa [bot] using hx⟩
  obtain ⟨w, hw, nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nw
  let b : Bits M →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  have h := rank_drop hw b hi
  have zero : K ⊓ LinearMap.ker b = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  refine ⟨b, fun x hx hb ↦ ?_⟩
  have mem : x ∈ K ⊓ LinearMap.ker b := ⟨hx, LinearMap.mem_ker.mpr hb⟩
  rwa [zero, Submodule.mem_bot] at mem

private theorem two_readings (U : Space M) (dim : finrank (ZMod 2) U ≤ 2)
    (z : Bits M) (hz : z ∈ U) (nz : z ≠ 0) :
    ∃ a b : Bits M →ₗ[ZMod 2] ZMod 2, a z ≠ 0 ∧ b z ≠ 0 ∧
      ∀ x ∈ U, a x ≠ 0 → b x ≠ 0 → x = z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
  let a : Bits M →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  have one : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  have az : a z = 1 := one _ hi
  have h := rank_drop hz a hi
  obtain ⟨b, sep⟩ := separating_reading (U ⊓ LinearMap.ker a) (by omega)
  let g := b + (1 - b z) • a
  have gz : g z = 1 := by simp [g, az]
  refine ⟨a, g, hi, by rw [gz]; exact one_ne_zero, ?_⟩
  intro x hx ax gx
  have ea : a (x - z) = 0 := by rw [map_sub, one _ ax, az, sub_self]
  have eg : g (x - z) = 0 := by rw [map_sub, one _ gx, gz, sub_self]
  apply sub_eq_zero.mp
  apply sep _ ⟨U.sub_mem hx hz, LinearMap.mem_ker.mpr ea⟩
  simpa [g, ea] using eg

theorem exactTrace_of_together : Together → ExactTrace := by
  intro together E M _ _ A S comp f dim z hz nz
  obtain ⟨a, b, ha, hb, unique⟩ := two_readings _ dim z hz nz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨x, hx, ax, bx⟩ := together A S comp (a.comp f) (b.comp f)
    ⟨w, hw, ha⟩ ⟨w, hw, hb⟩
  exact ⟨x, hx, unique _ ⟨x, hx.1, rfl⟩ ax bx⟩

end GroupOptimization.GeneralDeltaIP.Clique
