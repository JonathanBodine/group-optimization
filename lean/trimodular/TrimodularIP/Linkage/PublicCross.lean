import TrimodularChallenges.PropagationCross
import TrimodularIP.Linkage.PublicMasks
import TrimodularIP.Linkage.AdjacentB
import TrimodularIP.Linkage.EdgeTurn
import TrimodularIP.Linkage.Forced

/-! # Geometric crossings in both directions -/

namespace GroupOptimization.TrimodularIP
open Matrix Circuits Finset Sites Sites.Projection Linkage
open scoped Classical

namespace SiteSystem
variable {A : SiteSystem} {x y d : Fin A.n → ℝ} {i j : A.ι} {r : Fin A.n → ℤ}

theorem sameFiber_iff :
    A.sameFiber x y ↔ Slice A.D (kernel A.D A.I) x y :=
  and_congr (mem_kernel.symm) Iff.rfl

theorem exposedRay_iff : A.ExposedRay x d ↔ ExposedOnMinimum A.D A.I x d := by
  simp only [ExposedRay,ExposedOnMinimum,fiberMinimum_iff,sameFiber_iff]

theorem Local.crossing_iff (h : A.Local) (hi : i ∈ A.I) (hj : j ∈ A.I) :
    A.Crossing i j x y r ↔ Linkage.Crossing A.D A.F A.I i j x y (realVec r) := by
  simp only [Crossing,RecessionRay,h.lifts_eq hi,h.lifts_eq hj,exposedRay_iff,
    ← positionRay_iff h.rows.rounding]
  constructor
  · rintro ⟨⟨hr,_⟩,hs,he,hp,hq⟩
    exact Linkage.Crossing.of_minimum_edge h.localData hr he hs hp hq
  intro hc
  obtain ⟨he,q,hq,eq,_⟩ := hc.edge h.localData
  have hr : q = r := by
    ext a
    simpa using congrFun eq a
  exact ⟨⟨hr ▸ hq,mem_kernel.mp hc.incident.kernel⟩,hc.selected,
    ExposedOnMinimum.of_exposes he,hc.first,hc.second⟩

end SiteSystem

theorem adjacentDirections : AdjacentDirections := by
  intro A h he k l m P ho
  have obs := h.obstruction (h.noTwo_iff.mpr (no_two h.localData he)) ho
  constructor
  · intro fk fl fm i hi j hj hp hz
    exact mt (h.certificate_iff hi hj).mp
      (adjacent_a (k := k) (l := l) (m := m) h.localData obs rfl hi hj hp
        ((h.unitMin_iff hj obs.free _).mp hz) fk fl fm)
  intro p u a b c Q hn hs hu hv hp hy hz hq ns hq'
  have h₁ := hu.1 1
  have h₂ := hu.1 2
  obtain ⟨d,hd⟩ := adjacent_b (p := p) (k := k) (l := l) (m := m) (q := a)
    (a' := b) (b' := c) h.localData obs rfl rfl hp hy ((h.unitMin_iff h₂ obs.free _).mp hz)
    hq.2.1 ((h.unitMin_iff h₁ hq.1 _).mp hq') hq.2.2
    (mt (h.single_iff (hu.1 0) h₂).mpr ns) (mt (h.marked_iff _).mpr hn)
    (h.simultaneous hs hu) (h.selected hv)
  obtain ⟨_,r,_,rfl,_⟩ := hd.edge h.localData
  exact ⟨r,(h.crossing_iff h₁ h₂).mpr hd⟩

theorem crossingsAndMatches : CrossingsAndMatches := by
  intro A h he
  constructor
  · rintro i hi j hj _ ns k l P ⟨hf,h₁,h₂⟩ both
    constructor
    · obtain ⟨r,hr,hz,hk,hl⟩ := match_ray (k := k) (l := l) h.localData
        (mt (h.single_iff hi hj).mpr ns) hf h₁ h₂
      exact ⟨r,⟨(positionRay_iff h.rows.rounding).mp hr,mem_kernel.mp hz⟩,hk,hl⟩
    rintro r ⟨⟨hr,hz⟩,hk,hl⟩ z hz' ⟨y,hy,hy'⟩ b hb hm
    rw [h.lifts_eq hz'] at hy
    obtain ⟨u,v,hc⟩ := match_crossing (k := k) (l := l) (P := P) h.localData
      (no_two h.localData he) hb hz' hf rfl hm.1 hy hy'
      ((positionRay_iff h.rows.rounding).mpr hr) (mem_kernel.mpr hz) hk hl
    exact ⟨u,v,(h.crossing_iff hb hz').mpr hc⟩
  intro i hi j hj ne x y r hc
  have hf := ((h.crossing_iff hi hj).mp hc).forced h.localData hi hj ne
  exact ⟨mt (h.single_iff hi hj).mp hf.1,fun P hp hq ↦ hf.2 P hp hq.1 hq.2.1 hq.2.2⟩

end GroupOptimization.TrimodularIP
