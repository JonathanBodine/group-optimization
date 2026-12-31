import GeneralDeltaChallenges.RelationTypes
import GeneralDeltaIP.GroupLiteral.Parity
import GeneralDeltaIP.GroupPartner.Results
import GeneralDeltaIP.GroupRegroup.Results
import GeneralDeltaIP.GroupSingle.Results

/-! # Existence of an exchange and the formula for every reading -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

open Wing

theorem exchange : Exchange := by
  intro E M I _ _ _ T L s r g C y d i F even mx grp all more lit hit
  obtain ⟨x,hx,old,a,ha,b,hb,p⟩ := partner T L s r g C y d i F even mx grp all more lit hit
  exact ⟨g b,regroup T L s r g C y d i F grp all more lit hit x hx old a ha b hb p⟩

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x y : Bits (E ⊕ M)}
    {z : Bits M} {d e : E} {a b : M} {i j : I} {F G : Set M}

variable [Fintype M]

theorem parity_change (G F : Set M) (t : ZMod 2) (z : Bits M) :
    parity (changeSet G F t) z = parity G z + parity F z * t := by
  by_cases h : t = 0
  · simp [changeSet,h]
  simp [changeSet,nz_one h,parity_delta]

theorem pivot_residual (read : Reads L d F) (hit : residual d F y = 1)
    (old : Reads L e G) (hx : x ∈ pivot L y d) :
    residual e G x = parity F (marks E M x) * residual e G y := by
  obtain ⟨mem,pin⟩ := mem_center_iff.mp hx
  have eq : residual d F x = parity F (marks E M x) := by
    rw [residual_apply,pin _ rfl,zero_add]
  rw [← eq]
  rcases mem_bump.mp mem with h | ⟨u,hu,rfl⟩
  · rw [reads_iff.mp read x h,reads_iff.mp old x h,zero_mul]
  rw [map_add,map_add,reads_iff.mp read u hu,reads_iff.mp old u hu,hit,add_zero,
    add_zero,one_mul]

theorem Reads.pivot (read : Reads L e G) (hf : Reads L d F) (hit : residual d F y = 1) :
    Reads (pivot L y d) e (changeSet G F (residual e G y)) := by
  intro z hz
  rw [parity_change,← pivot_residual hf hit read hz,residual_apply,add_left_comm,
    double_zero,add_zero]

theorem Reads.thin [Fintype E] [Fintype I] (read : Reads L d F) (even : EvenMarks T)
    (mx : Maximum T s r) (grp : Grouped T L s r g C) (all : active L = Set.univ) :
    thin g F := by
  have detects (a b : M) (ha : a ∈ F) (hb : b ∉ F) (eq : g a = g b) :
      Detects L d a b := by
    obtain ⟨u,sw⟩ := grp.swap all eq
    exact ⟨u,sw,by rw [read _ sw.1,sw.2,Regroup.crosses ha hb]; exact one_ne_zero⟩
  rintro _ _ ⟨a,ha,b,hb,rfl,h⟩ ⟨v,hv,w,hw,rfl,l⟩
  exact oneGroup T L s r g C d a b v w even mx grp h.symm l.symm
    (detects a b ha hb h.symm) (detects v w hv hw l.symm)

end GroupOptimization.GeneralDeltaIP.Relations
