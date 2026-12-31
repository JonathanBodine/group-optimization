import GeneralDeltaChallenges.TerminalFrame
import GeneralDeltaIP.TerminalSigns.Results

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix
open Gain.Reading GroupOptimization.GeneralDeltaIP.Flow PortLinks
open scoped Classical

variable {n t f : ℕ}

open private pair from GeneralDeltaIP.TerminalSigns.Results

private theorem export_row (F : Frame n) (i : Fin n) (z : Fin F.t → ℤ)
    (hz : Simple z) (ok : place (F.sites i) (F.signs i) z) :
    ∃ x ∈ F.terminals i, ∃ y ∈ F.terminals i, z = x - y := by
  have zero : (0 : Fin F.t → ℤ) ∈ F.terminals i := Set.mem_insert _ _
  have sg : Signs (F.signs i) := by
    intro j
    unfold Frame.signs
    split <;> simp
  have mem (j) (h : z j ≠ 0) : F.site i j ∈ F.terminals i := by
    have hj : j ∈ F.sites i := by_contra fun e ↦ h (ok.1 j e)
    exact Set.mem_insert_of_mem _ ⟨j,hj,rfl⟩
  by_cases e : z = 0
  · exact ⟨0,zero,0,zero,by simp [e]⟩
  obtain ⟨v,hv⟩ := Function.ne_iff.mp e
  change z v ≠ 0 at hv
  by_cases two : ∃ w, v ≠ w ∧ z w ≠ 0
  · obtain ⟨w,ne,hw⟩ := two
    rcases pair hz sg ok ne hv hw with eq|eq
    · exact ⟨_,mem v hv,_,mem w hw,eq⟩
    exact ⟨_,mem w hw,_,mem v hv,eq.trans (neg_sub _ _)⟩
  have only (j) (ne : j ≠ v) : z j = 0 := by_contra fun h ↦ two ⟨j,ne.symm,h⟩
  have s := sg v
  have b := (ternary hz).2 v
  rw [abs_eq_max_neg] at s b
  have alt : z v = F.signs i v ∨ z v = -F.signs i v := by omega
  rcases alt with eq|eq
  · refine ⟨_,mem v hv,0,zero,?_⟩
    rw [sub_zero]
    funext j
    by_cases jv : j = v
    · simp [Frame.site,jv,eq]
    simp [Frame.site,jv,only j jv]
  refine ⟨0,zero,_,mem v hv,?_⟩
  rw [zero_sub]
  funext j
  by_cases jv : j = v
  · simp [Frame.site,jv,eq]
  simp [Frame.site,jv,only j jv]

private theorem sign_eq (S : Shore.Family n) (M : Matrix (Fin f) (Fin n) ℤ)
    (P : Matrix (Fin t) (Fin n) ℤ) (B : Fin n → Trio t) (i : Fin n) :
    (make S M P B).signs i = orientation (B i) := by
  funext v
  change Fin t at v
  change (if v ∈ univ.filter (negative (B i)) then (-1 : ℤ) else 1) = orientation (B i) v
  simp [orientation]

theorem describe : Describe := by
  intro n f t q S M P B part layout lin bound
  obtain ⟨tu,rows,localData,exports⟩ := layout
  have sg := sign_eq S M P B
  refine ⟨part,rows,tu,lin,fun i ↦ (assign (localData i).1).1,
    fun i ↦ (localData i).2,?_,?_⟩
  · intro i z hz support
    have row (j) := export_row (make S M P B) i (B i j) ((localData i).1.1 j)
      (by rw [sg]; exact (assign (localData i).1).2.2 j)
    rcases exports i z hz support with h|⟨j,h⟩|⟨j,h⟩
    · have e : P *ᵥ z = 0 := funext fun k ↦ Int.cast_eq_zero.mp (congrFun h k)
      exact ⟨0,Set.mem_insert _ _,0,Set.mem_insert _ _,e.trans (sub_self _).symm⟩
    · have e : P *ᵥ z = B i j :=
        funext fun k ↦ Int.cast_injective (α := ℚ) (congrFun h k).symm
      obtain ⟨x,hx,y,hy,d⟩ := row j
      exact ⟨x,hx,y,hy,e.trans d⟩
    have e : P *ᵥ z = -B i j := by
      funext k
      have h' : (B i j k : ℚ) = -((P *ᵥ z) k : ℚ) := congrFun h k
      change (P *ᵥ z) k = -B i j k
      exact_mod_cast (show ((P *ᵥ z) k : ℚ) = -(B i j k : ℚ) by rw [h',neg_neg])
    obtain ⟨x,hx,y,hy,d⟩ := row j
    exact ⟨y,hy,x,hx,e.trans ((congrArg Neg.neg d).trans (neg_sub x y))⟩
  intro m V disj fail
  apply bound V disj
  rintro k ⟨η,sign,ok⟩
  apply fail k
  refine ⟨η,sign,fun i v hv w hw u d ↦ ?_⟩
  rw [sg]
  exact ok i v hv w hw u d

end GroupOptimization.GeneralDeltaIP.Terminals
