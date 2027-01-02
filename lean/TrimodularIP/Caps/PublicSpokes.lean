import TrimodularChallenges.CapsSpokes
import TrimodularIP.Caps.Public
import TrimodularIP.Caps.Private
import TrimodularIP.Linkage.GenericMinimum

/-! # Claims 7.B–C with explicit uniqueness on the entire unit fiber -/

noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset Sites Sites.Projection Linkage
open scoped Classical

namespace SiteSystem.Local

variable {A : SiteSystem} (h : A.Local)
include h

theorem through_iff (a : A.κ) (i : A.ι) :
    A.Through a i ↔ Caps.Through A.D A.F A.I a i :=
  ⟨fun H r hr ↦ H r ((positionRay_iff h.rows.rounding).mp hr.1) hr.2,
   fun H r hr he ↦ H r ⟨(positionRay_iff h.rows.rounding).mpr hr,he⟩⟩

theorem spoke_iff (S : Finset A.ι) (p i : A.ι) (a : A.κ) :
    A.Spoke S p i a ↔ Caps.Spoke A.D A.F A.I S p i a := by
  simp only [Spoke,h.through_iff]
  exact ⟨fun ⟨f,c,l,w⟩ ↦ ⟨f,c,l,w⟩,fun ⟨f,c,l,w⟩ ↦ ⟨f,c,l,w⟩⟩

variable {τ : Type} {R : Finset A.κ} {p : τ → A.ι} {u : τ → Fin A.n → ℝ}

theorem jointMinima_iff :
    A.JointMinima R p u ↔ ∃ c, Caps.Simultaneous A.D A.F A.I R p u c := by
  constructor
  · rintro ⟨hp,hi,hl,⟨c,hc,hm⟩,hr⟩
    have hf : Free A.D A.I c := by
      intro y hy
      by_cases hz : y = 0
      · rw [hz,map_zero]
      exact (hc y hy hz).le
    obtain ⟨g,hg,hf',href⟩ := Caps.genericLifts h.localData hf
    have hu (i) : u i ∈ Lifts A.D A.I (p i) := (h.lifts_eq (hp i)) ▸ hl i
    refine ⟨g,hg,⟨⟨hp,hi,hu⟩,hf',fun i ↦ ?_⟩,hr⟩
    obtain ⟨x,hx⟩ := best_exists h.localData hf' (hp i)
    have hx' := hx.mem h.localData
    have he := (hm i x hx').2 ((hm i x hx').1.antisymm
      (href _ (hp i) x hx.1 hx.2 _ (Caps.liftFiber h.localData (hu i))))
    exact he ▸ hx.2
  rintro ⟨c,hg,⟨hu,hf,hm⟩,hr⟩
  refine ⟨hu.inside,hu.distinct,fun i ↦ (h.lifts_eq (hu.inside i)).symm ▸ hu.lifts i,
    ⟨c,?_,?_⟩,hr⟩
  · intro y hy hn
    have hz : (0 : Fin A.n → ℝ) ∈ Projection.fiber A.D A.I ∅ := by
      simp [Projection.fiber,bit]
    exact (hf y hy).lt_of_ne (fun he ↦ hn (hg.uniqueMinimum hz hy
      (fun z h' ↦ by rw [map_zero];exact hf z h') (by rw [map_zero]; exact he)))
  exact fun i y hy ↦ ⟨hm i y hy,hg.uniqueMinimum
    (Caps.liftFiber h.localData (hu.lifts i)) hy (hm i)⟩

end SiteSystem.Local

theorem simultaneousMinimization : SimultaneousMinimization := by
  intro A h hx R hf hm
  have hR : Caps.Intersecting A.D A.F A.I R := by
    refine ⟨hf,fun a ha b hb e ↦ ?_⟩
    obtain ⟨i,hi,h1,h2⟩ := hm a ha b hb e
    exact ⟨i,hi,(h.through_iff _ _).mp h1,(h.through_iff _ _).mp h2⟩
  have hp (i : A.I) : i.val ∈ A.I := i.property
  constructor
  · obtain ⟨c,u,hu⟩ := Caps.simultaneous h.localData hx hR hp Subtype.val_injective
    exact ⟨u,h.jointMinima_iff.mpr ⟨c,hu⟩⟩
  intro i hi x hu
  rw [h.lifts_eq i.property] at hu
  obtain ⟨c,u,hs,he⟩ := Caps.simultaneousPrescribed h.localData hx hR hp
    Subtype.val_injective i hu (fun a ha ↦ (h.through_iff _ _).mp (hi a ha))
  exact ⟨u,h.jointMinima_iff.mpr ⟨c,hs⟩,he⟩

theorem spokeBound : SpokeBound := by
  intro A h hx p u R S hn hu hw
  obtain ⟨c,hc⟩ := h.jointMinima_iff.mp hu
  obtain ⟨r,hr,wr⟩ := hw (p 0) (by simp [S])
  obtain ⟨s,hs,ws⟩ := hw (p 1) (by simp [S])
  obtain ⟨t,ht,wt⟩ := hw (p 2) (by simp [S])
  have hp : univ.image p ⊆ ({p 3,p 0,p 1,p 2} : Finset A.ι) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    fin_cases j <;> simp
  obtain ⟨h1,h2⟩ := Caps.privateSpokes (o := 3) (a := 0) (b := 1) (e := 2)
    h.localData hx hc hp (by decide) (by decide) (by decide)
    (mt (h.marked_iff S).mpr hn) hr hs ht
    ((h.spoke_iff _ _ _ _).mp wr) ((h.spoke_iff _ _ _ _).mp ws) ((h.spoke_iff _ _ _ _).mp wt)
  exact ⟨h1,fun j ⟨a,b,c⟩ ↦ h2 j a b c⟩

end GroupOptimization.TrimodularIP
