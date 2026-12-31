import GeneralDeltaIP.DeviceTouch.Basic
import GeneralDeltaIP.DeviceRegular.Basic

/-! # A pinned triangle lifts by one choice of the common shift -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device.Touch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}

theorem equal (zero : ∀ v ∈ A, omitOne e x v = 0)
    {i : Fin 3} (hi : e i ∈ A) {a b : Fin 3} (ai : a ≠ i) (bi : b ≠ i) :
    x (e a) = x (e b) := by
  by_cases ab : a = b
  · rw [ab]
  have h := zero _ hi
  rw [mate ai.symm bi.symm ab] at h
  exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero _).symm)

theorem common (zero : ∀ v ∈ A, omitOne e x v = 0) :
    ∃ b : ZMod 2, ∀ v ∈ touch e A, v ∈ Set.range e → x v = b := by
  by_cases hex : ∃ i, e i ∈ A
  · obtain ⟨i,hi⟩ := hex
    obtain ⟨a,ai⟩ := exists_ne i
    refine ⟨x (e a),?_⟩
    rintro _ (⟨out,_⟩|⟨_,j,hj,ne⟩) ⟨b,rfl⟩
    · exact (out ⟨_,rfl⟩).elim
    obtain ⟨k,ki,kj⟩ := third i j
    exact (equal zero hj (fun eq ↦ ne (congrArg e eq)) kj).trans (equal zero hi ki ai)
  refine ⟨0,?_⟩
  rintro v (⟨out,_⟩|⟨_,j,hj,_⟩) hit
  · exact (out hit).elim
  exact (hex ⟨j,hj⟩).elim

theorem pins (inj : Injective e) (free : shift e ∈ U) (A : Set E) :
    center (U.map (omitOne e)) A = (center U (touch e A)).map (omitOne e) := by
  ext w
  rw [Wing.mem_center_iff]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,zero⟩
    obtain ⟨b,all⟩ := common zero
    refine ⟨x+b • shift e,Wing.mem_center_iff.mpr ⟨U.add_mem hx (U.smul_mem _ free),?_⟩,?_⟩
    · rintro v (⟨out,mem⟩|⟨hit,mem⟩)
      · have eq := zero v mem
        rw [other out] at eq
        simp [shift,out,eq]
      rw [Pi.add_apply,all v (.inr ⟨hit,mem⟩) hit,Pi.smul_apply,shift,
        Set.indicator_of_mem hit,Pi.one_apply,smul_eq_mul,mul_one,CharTwo.add_self_eq_zero]
    have skip : omitOne e (shift e) = 0 := by
      change shift e + parity e (shift e) • shift e = 0
      rw [parity_shift inj,one_smul]
      exact funext fun i ↦ CharTwo.add_self_eq_zero (shift e i)
    rw [map_add,map_smul,skip,smul_zero,add_zero]
  rintro ⟨x,hx,rfl⟩
  refine ⟨⟨_,hx.1,rfl⟩,?_⟩
  have agree : Set.EqOn x 0 (touch e A) := fun v hv ↦ (Wing.mem_center_iff.mp hx).2 v hv
  exact fun v hv ↦ (agrees inj A agree hv).trans (congrFun (map_zero _) v)

theorem layer_eq (inj : Injective e) (free : shift e ∈ U) (A B : Set E) :
    padded (U.map (omitOne e)) A B =
      (padded U (touch e A) (touch e B)).map ((keep B).comp (omitOne e)) := by
  unfold padded
  rw [pins inj free,← Submodule.map_comp,← Submodule.map_comp]
  congr 1
  ext x i
  change B.indicator (omitOne e x) i = B.indicator (omitOne e ((touch e B).indicator x)) i
  by_cases hi : i ∈ B
  · rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi]
    exact agrees inj B (fun _ h ↦ (Set.indicator_of_mem h x).symm) hi
  rw [Set.indicator_of_notMem hi,Set.indicator_of_notMem hi]

end GroupOptimization.GeneralDeltaIP.Device.Touch
