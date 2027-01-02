import TrimodularChallenges.Caps
import TrimodularIP.Sites.ProjectionContract
import TrimodularIP.Caps.Bound
import TrimodularIP.Caps.Stars

/-! # Claims 7.A and 7.D -/

namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset Sites Sites.Projection
open scoped Classical

namespace SiteSystem.Local
variable {A : SiteSystem} (h : A.Local)
include h

theorem cap_iff (S : Finset A.ι) : A.Cap S ↔ Caps.Cap h.localData S := by
  constructor
  · rintro ⟨hs,hp,ht⟩
    exact ⟨hs,fun i hi j hj hn ↦ (h.hit_iff _).mp (hp i hi j hj hn),
      fun i hi j hj k hk a b c ↦ mt (h.hit_iff _).mpr (ht i hi j hj k hk a b c)⟩
  rintro ⟨hs,hp,ht⟩
  exact ⟨hs,fun i hi j hj hn ↦ (h.hit_iff _).mpr (hp i hi j hj hn),
    fun i hi j hj k hk a b c ↦ mt (h.hit_iff _).mp (ht i hi j hj k hk a b c)⟩

theorem ordinary_iff (S : Finset A.ι) : A.Ordinary S ↔ Caps.Ordinary h.localData S := by
  simp only [Ordinary,Caps.Ordinary,h.cap_iff,h.marked_iff]

end SiteSystem.Local

theorem capSizeAndFourSites : CapSizeAndFourSites := by
  intro A h
  refine ⟨fun S hs ↦ Caps.capBound ((h.cap_iff S).mp hs),?_⟩
  intro p i j k a b c d e f
  simp only [h.hit_iff]
  exact Caps.fourSite h.localData a b c d e f

theorem SiteSystem.SignedJointColumns.of_nonnegative {A : SiteSystem} {τ : Type}
    {u : τ → Fin A.n → ℝ} (hu : A.SignedJointColumns u) (hn : ∀ t, 0 ≤ realMat A.D *ᵥ u t) :
    Linkage.Joint A.D u := by
  obtain ⟨b,j,hb,he⟩ := hu
  have hread (t k) : position A.D (b k) (u t) = if k = j t then 1 else 0 := by
    rw [← he t k,abs_of_nonneg (hn t (b k))]
    rfl
  refine ⟨fun t ↦ b (j t),fun a t ↦ ?_,fun y hy hz ↦ ?_⟩
  · simp [hread]
  apply Matrix.mulVec_injective_of_det_ne_zero hb
  rw [mulVec_zero]
  ext k
  change position A.D (b k) y = 0
  by_cases hk : ∃ t, k = j t
  · obtain ⟨t,rfl⟩ := hk
    exact hz t
  exact hy _ fun t ↦ (hread t k).trans (ite_eq_right fun eq ↦ hk ⟨t,eq⟩)

theorem graphsOfPairTraces : GraphsOfPairTraces := by
  intro A h k u hu hn G hsymm hp
  have tr : Caps.PairTrace A.F u some none G := by
    refine ⟨fun {_ _} ↦ hsymm _ _,fun i j hij ↦ ?_⟩
    obtain ⟨r,hr,hx⟩ := hp i j hij
    refine ⟨r,fun a ↦ ?_,hx⟩
    split <;> rename_i e <;> simpa only [e,↓reduceIte] using! hr a
  have hj := hu.of_nonnegative hn
  constructor
  · intro hk hs
    apply tr.starsFour h hj (by simp [hk])
    intro i
    obtain ⟨r,hr,hx⟩ := hs i
    refine ⟨r,fun a ↦ ?_,hx⟩
    split <;> rename_i e <;> simpa only [e,↓reduceIte] using! hr a
  intro hk hs
  exact tr.starsLarge h hj (by simpa using hk) hs

end GroupOptimization.TrimodularIP
