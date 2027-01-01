import GeneralDeltaIP.RationalWallOrient.Results
import GeneralDeltaIP.TableEquations.Results
import GeneralDeltaChallenges.Paper3Localization

/-!
# Theorem 3.19 — direct-sum parts and the central window
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Localization

open Cap Saturation Replication Subdivision Wall Tracks Perimeter PortCut Patchwork
open PotentialTable TableRegion


variable {F V H : Type} {T : Relations.Rel F V} {q : F → H} {r : ℕ}

theorem parts [Fintype H] (faith : Faithful T) (sub : Supports T q) : Parts T q := by
  intro z hz
  choose y mem eq using fun j ↦ sub j z hz
  have onPart (j f) : y j (.inl f) = if q f = j then z (.inl f) else 0 := by
    have val : y j (.inl f) = (q ⁻¹' {j}).indicator (phys F V z) f := congrFun (eq j) f
    by_cases h : q f = j
    · rw [val,Set.indicator_of_mem (show f ∈ q ⁻¹' {j} from h),ite_eq_left h]
      rfl
    rw [val,Set.indicator_of_notMem (show f ∉ q ⁻¹' {j} from h),ite_eq_right h]
  have extract (w : H → Bits (F ⊕ V)) (off : ∀ j, ∀ f, q f ≠ j → w j (.inl f) = 0)
      (f : F) : (∑ j, w j) (.inl f) = w (q f) (.inl f) := by
    rw [Finset.sum_apply,Fintype.sum_eq_single (q f)]
    exact fun j ne ↦ off _ _ ne.symm
  have off : ∀ j, ∀ f, q f ≠ j → y j (.inl f) = 0 :=
    fun j f h ↦ (onPart j f).trans (ite_eq_right h)
  refine ⟨y,⟨fun j ↦ ⟨mem j,off j⟩,?_⟩,?_⟩
  · apply faith (show ∑ j, y j ∈ T from T.sum_mem (fun j _ ↦ mem j)) hz
    funext f
    exact (extract y off f).trans ((onPart _ _).trans (ite_eq_left rfl))
  rintro w ⟨valid,total⟩
  funext j
  apply faith (valid j).1 (mem j)
  funext f
  change w j (.inl f) = y j (.inl f)
  rw [onPart]
  by_cases h : q f = j
  · subst j
    rw [ite_eq_left rfl,← total,extract w (fun i ↦ (valid i).2)]
  exact ((valid j).2 f h).trans (ite_eq_right h).symm

theorem central : window r ⊆ middle r := by
  intro p h
  left
  change Tracks.inside p (r/4)
  change Tracks.close r (1000 * col p) (1000 * r) ∧
    Tracks.close r (1000 * row p) (500 * r) at h
  unfold Tracks.close at h
  unfold Tracks.inside
  omega

theorem localizedDisplay : LocalizedDisplay := by
  intro d p hd hp
  obtain ⟨a,b,c,r₀,ha,hb,hc,hr,loc⟩ := RationalWall.oriented d p hd hp
  have pos : 0 < (c : ℚ) := by exact_mod_cast (show 0 < c by omega)
  refine ⟨a,b,r₀,(c : ℚ)⁻¹,ha,hb,by omega,inv_pos.mpr pos,?_⟩
  intro r large D F _ L s cap exactSteps exclude
  obtain ⟨H,_,T,q,B,o,k,x,y,n,le,few,cost,side,
    ⟨faith,even,⟨supports,touched⟩,remote',one,room',square',apart,patch⟩,regular⟩ :=
      loc r large D L s cap exactSteps exclude
  have relax {P Q : Site r} (bound : Tracks.far k P Q) : Tracks.far a P Q := by
    unfold Tracks.far Tracks.within Tracks.close at *
    omega
  refine ⟨H,inferInstance,T,q,B,o,x,y,n,faith,even,parts faith supports,
    PotentialTable.equations _ _ T,cost,few,?_,remote',one,?_,room',square',apart,?_,regular⟩
  · rintro j ⟨P,win,hP,active⟩ Q R hQ hR left right
    exact relax (touched j ⟨P,central win,hP,active⟩ Q R hQ hR left right)
  · rw [inv_mul_le_iff₀ pos]
    exact_mod_cast side
  exact fun j active P Q hP hQ ↦ relax (patch j active P Q hP hQ)

end Localization

end GroupOptimization.GeneralDeltaIP.Paper.S3
