import GeneralDeltaChallenges.ShoreDistrict
import GeneralDeltaIP.Binary.Projection
import GeneralDeltaIP.Cap.Duality
import GeneralDeltaIP.PortAdapter.Results
import GeneralDeltaIP.Saturation.Basis

/-! # Blocks on at most one coordinate

Use a single generator of the binary projection. Mark it twice if it
lies outside the section, so that pinning the marks recovers the section.
-/

namespace GroupOptimization.GeneralDeltaIP.Shore

open Binary DisplayTree Module Saturation
open PortChart (Bin Triple tagged)
open private twoRows from GeneralDeltaIP.PortAdapter.Results
open scoped Classical

private theorem smallCap {n : ℕ} (hn : n ≤ 1) (L : Rational n) : Cap.rho L = 1 := by
  by_cases h : L = ⊥
  · rw [h, Cap.rho_bot]
  rw [← Submodule.finrank_eq_zero] at h
  have top : L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have bound := L.finrank_le
    rw [finrank_pi, Fintype.card_fin] at bound ⊢
    omega
  rw [top, Cap.rho_top]

private theorem smallTagged {E : Type} [Fintype E] {U V : PortChart.Space E}
    (sub : U ≤ V) (dim : finrank Bin V ≤ 1) : tagged U V := by
  have gen : ∃ x : E → Bin, Submodule.span Bin {x} = V := by
    by_cases h : V = ⊥
    · exact ⟨0, by simp [h]⟩
    obtain ⟨x, hx, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    refine ⟨x, Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) ?_⟩
    rwa [finrank_span_singleton ne]
  obtain ⟨x, rfl⟩ := gen
  let t : Triple := if x ∈ U then 0 else ![1,0,1]
  let w := Sum.elim x t
  have zero (a : Bin) : a • t = 0 ↔ a • x ∈ U := by
    by_cases ha : a = 0
    · simp [ha]
    rw [U.smul_mem_iff ha]
    by_cases hx : x ∈ U
    · simp [t,hx]
    simp only [t,hx,↓reduceIte,iff_false]
    intro eq
    exact ha (by simpa using congrFun eq 0)
  have mem (z : E → Bin) (s : Triple) :
      Sum.elim z s ∈ Submodule.span Bin {w} ↔ ∃ a : Bin, a • x = z ∧ a • t = s := by
    rw [Submodule.mem_span_singleton]
    refine exists_congr fun a ↦ ⟨fun eq ↦ ⟨funext fun i ↦ congrFun eq (.inl i),
      funext fun j ↦ congrFun eq (.inr j)⟩, ?_⟩
    rintro ⟨rfl,rfl⟩
    funext i
    cases i <;> rfl
  refine ⟨Submodule.span Bin {w}, by simpa using twoRows w w, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    by_cases hx : x ∈ U <;> simp [PortChart.even,w,t,hx]
  · intro z
    simp only [mem, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨_,a,rfl,rfl⟩
    rintro ⟨_,a,ha,_⟩
    exact ⟨a,ha⟩
  intro z
  rw [mem]
  constructor
  · intro hz
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (sub hz)
    exact ⟨a,rfl,(zero a).mpr hz⟩
  rintro ⟨a,rfl,ha⟩
  exact (zero a).mp ha

theorem small : Small := by
  intro n L X size
  have sub : segment L X true ≤ segment L X false :=
    Submodule.map_mono (sectionSpace_le_project L (↑X))
  refine ⟨sub, smallCap size _, smallCap size _, smallTagged (modTwo_mono sub) ?_⟩
  exact (modTwo (segment L X false)).finrank_le.trans (by
    rw [finrank_pi, Fintype.card_fin]
    exact size)

end GroupOptimization.GeneralDeltaIP.Shore
