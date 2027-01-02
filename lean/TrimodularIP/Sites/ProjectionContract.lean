import TrimodularChallenges.Projection
import TrimodularIP.Structure.Extreme
import TrimodularIP.Sites.Maximal
import TrimodularIP.Sites.Hit
import TrimodularIP.Sites.UnitFiber

/-! # Original site coordinates under H1 -/

noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset Sites Sites.Projection
open scoped Classical

namespace SiteSystem
variable {A : SiteSystem}

theorem GloballyMinimizing.toLocal (h : A.GloballyMinimizing) : A.Local :=
  ⟨h.rows,h.lifts,h.character⟩

theorem bound_eq (A : SiteSystem) (q : A.Side → ℤ) : A.bound q = beta q := by
  have he : A.limit = rhs := by
    funext a
    rcases a with ⟨_|_,_|_⟩ <;> rfl
  rw [bound,he]
  rfl

namespace Local
variable (h : A.Local)
include h

theorem localData : LocalData A.D A.F A.γ A.I := by
  refine ⟨h.rows,?_,h.character⟩
  intro i hi
  obtain ⟨r,hr,he,hz⟩ := h.lifts i hi
  exact ⟨r,(positionRay_iff h.rows.rounding).mpr hr,he,hz⟩

theorem lift_iff {i : A.ι} (hi : i ∈ A.I) (r : Fin A.n → ℤ) :
    A.Lift i r ↔ IsLift A.D A.I i r := by
  rw [Lift,← positionRay_iff h.rows.rounding]
  constructor
  · rintro ⟨hr,he,hz⟩
    refine ⟨hr,?_⟩
    ext j
    rw [mem_footprint,mem_singleton]
    exact ⟨fun ⟨hj,hn⟩ ↦ by_contra fun hne ↦ hn (hz j hj hne),
      fun e ↦ e.symm ▸ (show i ∈ A.I ∧ (A.D *ᵥ r) i ≠ 0 from ⟨hi,by omega⟩)⟩
  rintro ⟨hr,hf⟩
  have hn := (mem_footprint.mp (hf.symm ▸ mem_singleton_self i :
    i ∈ Projection.footprint A.D A.I r)).2
  refine ⟨hr,(hr.binary h.rows.tu i).resolve_left hn,?_⟩
  intro j hj hne
  by_contra hne'
  exact hne (mem_singleton.mp (hf ▸ mem_footprint.mpr ⟨hj,hne'⟩))

theorem noTwo_iff : A.NoTwo ↔ Projection.NoTwo A.D A.I := by
  simp only [NoTwo,Projection.NoTwo,positionRay_iff h.rows.rounding]
  rfl

theorem marked_iff (S : Finset A.ι) : A.Marked S ↔ Projection.Marked A.D A.I S := by
  simp only [Marked,Projection.Marked,positionRay_iff h.rows.rounding]
  rfl

theorem lifts_eq {i : A.ι} (hi : i ∈ A.I) : A.liftsAt i = Lifts A.D A.I i := by
  ext
  simp only [liftsAt,Lifts,Set.mem_ofPred_eq,h.lift_iff hi]

theorem coeff_eq (q : A.Side → ℤ) : A.coefficient q = coeff h.localData q := by
  funext i
  rw [coefficient,dite_eq_left (h.localData.lifts i i.property)]
  rfl

theorem normal_eq (q : A.Side → ℤ) : A.normal q = Projection.normal h.localData q := by
  funext i
  simp only [normal,Projection.normal,h.coeff_eq]

theorem hit_iff (S : Finset A.ι) : A.Hit S ↔ Projection.Hit h.localData S := by
  simp only [Hit,Projection.Hit,bound_eq,h.coeff_eq]
  rfl

theorem covered_iff (S : Finset A.ι) : A.Covered S ↔ Projection.Covered h.localData S := by
  simp only [Covered,Projection.Covered,bound_eq,h.coeff_eq]
  rfl

theorem linked_iff (ht : A.NoTwo) {i j : A.ι} (hi : i ∈ A.I) (hj : j ∈ A.I) (hn : i ≠ j) :
    A.Linked i j ↔ Projection.Hit h.localData {i,j} := by
  have hs : ({i,j} : Finset A.ι) ⊆ A.I :=
    insert_subset hi (singleton_subset_iff.mpr hj)
  have hc : ({i,j} : Finset A.ι).card = 2 := by simp [hn]
  rw [Projection.hit_iff h.localData hs (h.noTwo_iff.mp ht) (by omega)
    (fun hm ↦ by have := hm.1; omega)]
  constructor
  · rintro ⟨a,hf,hu⟩
    refine ⟨a,fun y hy ↦ hf y hy.1 (fun k hk ↦ ?_),?_⟩
    · simpa [bit] using hy.2 k hk
    exact fun k hk r hr ↦ hu k hk r ((h.lift_iff (hs hk) r).mpr hr)
  rintro ⟨a,hf,hu⟩
  refine ⟨a,fun y hy he ↦ hf y ⟨hy,fun k hk ↦ ?_⟩,?_⟩
  · simpa [bit] using he k hk
  exact fun k hk r hr ↦ hu k hk r ((h.lift_iff (hs hk) r).mp hr)

end Local
end SiteSystem

theorem projectionInequalities : ProjectionInequalities := by
  intro A h
  refine ⟨?_,normalize h.localData,?_,?_⟩
  · intro x
    simp only [h.coeff_eq,SiteSystem.bound_eq]
    exact projection h.localData x
  · intro q hq
    rw [h.coeff_eq,SiteSystem.bound_eq]
    exact ⟨binary h.localData hq,thirds h.localData hq,common_fraction h.localData hq⟩
  rintro he
  refine ⟨fun _ hs hc ↦ indicator_excluded h.localData he hs hc,?_⟩
  intro i hi j hj hn
  rw [h.hit_iff,h.covered_iff]
  have hs := insert_subset hi (singleton_subset_iff.mpr hj)
  obtain ⟨q,hq,(⟨hb,ha,hc⟩|⟨hb,ha,hc⟩)⟩ :=
    Projection.pair h.localData he ⟨i,hi⟩ ⟨j,hj⟩ (fun e ↦ hn (congrArg Subtype.val e))
  · left
    refine ⟨hs,q,hq,hb,?_⟩
    rintro ⟨k,hk⟩ hk'
    simp only [mem_insert,mem_singleton] at hk'
    rcases hk' with rfl|rfl
    · exact ha
    · exact hc
  · right
    refine ⟨hs,q,hq,hb,?_⟩
    rintro ⟨k,hk⟩ hk'
    simp only [mem_insert,mem_singleton] at hk'
    rcases hk' with rfl|rfl
    · exact ha
    · exact hc

theorem smallConeFibers : SmallConeFibers := by
  intro A h
  constructor
  · intro i hi
    rw [h.lifts_eq hi]
    exact unit_fiber_vertices h.localData hi
  intro ht S hs hc hu x
  rw [h.marked_iff] at hu
  have hm := small_fibers (x := x) h.localData (h.noTwo_iff.mp ht) hs hc hu
  refine hm.trans ?_
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  apply exists_congr
  intro u
  apply and_congr_left
  intro _
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [h.lifts_eq (hs hi)]

end GroupOptimization.TrimodularIP
