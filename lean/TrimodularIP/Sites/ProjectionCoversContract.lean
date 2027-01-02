import TrimodularChallenges.ProjectionCovers
import TrimodularIP.Sites.ProjectionContract
import TrimodularIP.Obstruction.LinkageContract
import TrimodularIP.Sites.Unhit
import TrimodularIP.Sites.Global
import TrimodularIP.Sites.Local
import TrimodularIP.Sites.Six

/-! # The five cover statements in the original projection -/

noncomputable section
namespace GroupOptimization.TrimodularIP

open Circuits Matrix Finset Sites Sites.Projection
open scoped Classical

theorem anchorCovers : AnchorCovers := by
  intro A h he
  simp only [SiteSystem.positiveSites,h.normal_eq,SiteSystem.bound_eq,h.hit_iff,h.covered_iff]
  constructor
  · intro p hp j hj hu hh
    have a : Anchors h.localData p j := ⟨hp,hj,hu,hh⟩
    refine ⟨⟨a.feasible,?_⟩,?_,fun _ _ hs hi ↦ a.extend he hs hi⟩
    · intro y z hy hz
      exact a.projected he y z hy hz (Set.subset_univ _) (Set.subset_univ _)
    intro U hs hl hr hn hm i hi q hq hb ho
    have f : Failure h.localData p j U := ⟨⟨hs,hl,hr⟩,hn,hm⟩
    exact f.omitted a he hi hq hb ho
  intro q hq hb p hp j hj _ hu hm i hi
  exact maximal_signs h.localData he hq hb (p := p) (l := j) hp hj hu hm hi

theorem unhitSubsets : UnhitSubsets := by
  constructor
  · intro A h he p
    simp only [SiteSystem.unhitSites,h.hit_iff,h.covered_iff]
    exact unhit_cover h.localData he (p := p)
  intro B
  refine ⟨(90*B)^3+1,?_⟩
  intro A h he hn
  let U := unhit h.localData
  have hu : A.unhitSites = U := by
    simp only [SiteSystem.unhitSites,h.hit_iff]
    rfl
  rw [hu] at hn ⊢
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨P,hs,hb,hc⟩ := unhit_cover h.localData he hp
  refine ⟨insert p P,insert_subset hp (hs.trans (erase_subset _ _)),?_,(h.covered_iff _).mpr hc⟩
  let k := U.card - 1
  have ht : k < (Selection.cubeRoot k + 1)^3 := by
    exact_mod_cast (Selection.cube_bounds (Nat.cast_nonneg (α := ℝ) k)).2
  have hlow : 90 * B ≤ Selection.cubeRoot k := by
    by_contra! hn'
    have := Nat.pow_le_pow_left (Nat.succ_le_of_lt hn') 3
    exact (not_le.mpr ht) (this.trans (show (90 * B)^3 ≤ k by unfold k; omega))
  change Selection.cubeRoot k ≤ 90 * P.card at hb
  exact le_trans (show B ≤ P.card by omega) (card_le_card (subset_insert _ _))

theorem partnersAndWeight : PartnersAndWeight := by
  constructor
  · intro A h he p
    simp only [h.hit_iff,h.covered_iff]
    exact fun hp _ hs hm hc ↦ partners h.localData he hp hs hm hc
  intro A h q hq hb p hp j hj _ hu
  simp only [SiteSystem.positiveSites,h.toLocal.normal_eq,h.toLocal.hit_iff,
    SiteSystem.bound_eq] at hp hj hu hb ⊢
  rw [← wt_eval,A.weight_eq]
  exact cover_weight (p := p) (l := j) h.globalData hq hb hp hj hu

theorem localUnitCover : LocalUnitCover := by
  intro A h U hs hn i hi j hj hno g hg hf hl hr
  have hm : NoMulti A.D A.I U :=
    fun r hq ↦ hn r ((positionRay_iff h.rows.rounding).mp hq)
  have ns : ¬ Single A.D A.F A.I {i,j} := by
    rintro ⟨a,ha,hu⟩
    apply hno
    refine ⟨a,fun y hy hz ↦ ha y ⟨hy,fun k hk ↦ ?_⟩,?_⟩
    · simpa [bit] using hz k hk
    have ht := insert_subset (hs hi) (singleton_subset_iff.mpr (hs hj))
    exact fun k hk r hq ↦ hu k hk r ((h.lift_iff (ht hk) r).mp hq)
  have hu : UnitForm A.D A.F g := by
    rcases hg with ⟨d,hd⟩|⟨a,b,hab⟩|⟨a,b,c,habc⟩
    · exact Or.inl ⟨d,LinearMap.ext hd⟩
    · exact Or.inr (Or.inl ⟨a,b,LinearMap.ext hab⟩)
    · exact Or.inr (Or.inr ⟨a,b,c,LinearMap.ext habc⟩)
  obtain ⟨q,hq,hb,hq'⟩ := local_cover h.localData hs hm hi hj ns hu hf hl hr
  refine ⟨q,hq,(A.bound_eq q).trans hb,?_⟩
  intro k hk
  obtain ⟨a,ha⟩ := minimum h.localData (hs hk) (P := g) hf
  obtain ⟨r,hq,he⟩ := ha.2
  refine ⟨realVec r,lift_mem h.localData hq,?_⟩
  rw [he,h.normal_eq,normal_in h.localData q (hs hk)]
  exact ⟨ha.1,hq' ⟨k,hs hk⟩ hk a ha⟩

theorem sixHitSets : SixHitSets := by
  intro A h p hp
  simp only [SiteSystem.hitSites,h.normal_eq,SiteSystem.bound_eq,h.hit_iff]
  exact six h.localData hp

end GroupOptimization.TrimodularIP
