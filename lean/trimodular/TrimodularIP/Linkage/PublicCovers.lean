import TrimodularChallenges.PropagationCovers
import TrimodularIP.Linkage.PublicCross
import TrimodularIP.Linkage.Same
import TrimodularIP.Linkage.Two
import TrimodularIP.Linkage.LargeCover
import TrimodularIP.Obstruction.LinkageContract

/-! # Differences of centered rows and bounds on covers -/
namespace GroupOptimization.TrimodularIP
open Matrix Circuits Finset Sites Sites.Projection Linkage
open scoped Classical

theorem SiteSystem.positivePart_dominates {A : SiteSystem} {q : A.Side → ℤ}
    (hq : A.Minimal q) {P : A.Cost} (he : ∀ y, A.positivePart q y = P y) :
    Dominates A.D A.F q P := by
  intro y hy
  rw [← he]
  change (∑ a, (q a : ℝ) * (A.inequalities *ᵥ y) a) ≤ _
  unfold positivePart
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : 0 < A.limit a
  · rw [ite_eq_left ha]
  rw [ite_eq_right ha]
  apply mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (show (0:ℤ) ≤ q a from hq.2 a))
  rcases a with ⟨i|j,_|_⟩ <;> norm_num [limit] at ha
  change -(realMat A.D i) ⬝ᵥ y ≤ 0
  rw [neg_dotProduct, neg_nonpos]
  exact hy i

theorem differenceAtTwoVertices : DifferenceAtTwoVertices := by
  intro A h he q hq _ S hp hmax r hr hm P hP heq
  obtain ⟨i,hi,j,hj,_,hu⟩ := hp
  obtain ⟨k,l,rfl,hk,hl⟩ := hP
  obtain ⟨m,hm⟩ := hm
  have hd := SiteSystem.positivePart_dominates hq heq
  have hf := dom_free (I := A.I) hq hd
  have hs : S ⊆ A.I := filter_subset ..
  have hp' : ∀ b ∈ S, Projection.Lower A.D A.I (A.center k - A.center l) b 1 := by
    intro b hb
    have hc : A.normal q b = 1 := (mem_filter.mp hb).2
    rw [h.normal_eq,normal_in h.localData q (hs hb)] at hc
    have ht := dom_lower h.localData hq hd ⟨b,hs hb⟩
    rw [hc] at ht
    exact ht
  simp only [h.covered_iff] at hmax
  obtain ⟨hf₁,hf₂,hf₃⟩ := same_difference (k := k) (l := l) (m := m) h.localData he
    ((positionRay_iff h.rows.rounding).mpr hr.1) (mem_kernel.mpr hr.2)
    hk hl hm hs Subset.rfl hi hj (mt (h.hit_iff _).mpr hu) hf hp' hmax
  exact ⟨fun a ha ↦ (h.unitMin_iff (hs ha) hf _).mpr (hf₁ a ha),
    fun a ha hn ↦ (h.unitMin_iff ha hf _).mpr (hf₂ a ha hn),
    fun a ha b hb c hc ↦ mt (h.marked_iff _).mp (hf₃ a ha b hb c hc)⟩

theorem SiteSystem.Local.crossingCase {A : SiteSystem} (h : A.Local) (he : A.Excludes)
    {U : Finset A.ι} {r : Fin A.n → ℤ}
    (hc : (∀ T ⊆ U, ¬ A.Marked T) ∨ ∃ m, A.center m (realVec r) = 1) :
    CrossingCase A.D A.F A.I U (realVec r) := by
  rcases hc with ht | hm
  · left
    intro q hq hs
    by_contra! hn
    obtain ⟨T,hT,hM⟩ := markedTriple h.localData he hq (by omega)
    exact ht T (hT.trans hs) ((h.marked_iff T).mpr hM)
  exact Or.inr hm

theorem twoCoversAtCrossing : TwoCoversAtCrossing := by
  constructor
  · rintro A h he U hu ⟨i,hi,j,hj,hne,x,y,r,hc,ht⟩
    simp only [SiteSystem.HasUnlinkedPair,h.covered_iff,h.hit_iff]
    exact two_covers h.localData he hu hi hj hne ((h.crossing_iff (hu hi) (hu hj)).mp hc)
      (h.crossingCase he ht)
  rintro A G ⟨i,hi,j,hj,hne,x,y,r,hc,ht⟩
  rw [A.weight_eq]
  exact crossing_bound G.globalData hi hj hne ((G.toLocal.crossing_iff hi hj).mp hc)
    (G.toLocal.crossingCase G.excludes ht)

theorem boundedUnlinkedCovers : BoundedUnlinkedCovers := by
  refine ⟨largeBound,?_⟩
  intro A G hw S hs hp
  rw [A.weight_eq] at hw
  simp only [SiteSystem.HasUnlinkedPair,G.toLocal.hit_iff] at hp
  exact large G.globalData hw ((G.toLocal.covered_iff S).mp hs) hp

end GroupOptimization.TrimodularIP
