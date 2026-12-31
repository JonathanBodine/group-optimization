import GeneralDeltaChallenges.PortProfile
import GeneralDeltaIP.PortClear.Results
import GeneralDeltaIP.PortFundamental.Results
import GeneralDeltaIP.PortAttain.Results

/-! # Two triangular directions at every private basis -/

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Schur PortSign
open scoped Classical

variable {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
  {B : Matrix (Fin t) E ℚ} {I : Fin p → E} {u v : Fin t → ℚ} {f g : Form E}

private theorem activeAt (basis : basisAt A I) (live : active (dependencies A) f) :
    ∃ j x, atom (dependencies A) x ∧ OnBasis I j x ∧ f x ≠ 0 := by
  let M : Matrix (Fin 1) E ℚ := Matrix.of fun _ i ↦ f (Pi.single i 1)
  have eval (x : E → ℚ) : (M *ᵥ x) 0 = f x := by
    have eq : (∑ i, x i • (Pi.single i 1 : E → ℚ)) = x := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv => rhs; rw [← eq]
    simp [M,mulVec,dotProduct,mul_comm]
  obtain ⟨x,hx,nz⟩ := live
  obtain ⟨zero,agree,read⟩ := clear A M I basis
  rw [← eval,← agree x hx] at nz
  have hit : ∃ j, (residual A M I).col j 0 ≠ 0 := by
    by_contra! h
    exact nz (Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_left (h i) _)
  obtain ⟨j,hj⟩ := hit
  have outside : j ∉ Set.range I := by
    rintro ⟨i,rfl⟩
    exact hj (congrFun (zero i) 0)
  obtain ⟨y,hy,onb⟩ := fundamental A I basis j outside
  rw [read j y hy.1 onb,eval] at hj
  exact ⟨j,y,hy,onb,hj⟩

private theorem another (ch : Channels A B u v f g) (basis : basisAt A I)
    (d : Fin 3) (l : Form E) (live : active (dependencies A) l)
    (vanish : ∀ x, f x = 0 → g x = 0 → l x = 0)
    (avoid : ∀ x (a : ℚ), (f x,g x) = a • named d → l x = 0) :
    ∃ i, d ≠ i ∧ permits (Set.range (residual A B I).col) (trio u v i) := by
  obtain ⟨j,x,hx,onb,nz⟩ := activeAt basis live
  have nonzero : x j ≠ 0 := onb.1.trans_ne one_ne_zero
  obtain ⟨i,a,unit,eq⟩ := (directions ch.tri x hx j nonzero).resolve_left
    (fun pair ↦ nz (vanish x pair.1 pair.2))
  refine ⟨i,fun h ↦ nz (avoid x a (by rwa [h])),?_⟩
  have col : (residual A B I).col j = a • trio u v i := by
    rw [(clear A B I basis).2.2 j x hx.1 onb,ch.output x hx.1]
    rw [show f x = a * (named i).1 from congrArg Prod.fst eq,
      show g x = a * (named i).2 from congrArg Prod.snd eq]
    fin_cases i <;> simp [trio,named,smul_add]
  rw [onb.1] at unit
  rcases abs_eq_abs.mp unit with rfl|rfl
  · exact .inr (.inl ⟨j,by simpa using col⟩)
  exact .inr (.inr ⟨j,by simpa using col⟩)

theorem residualPair : ResidualPair := by
  rintro E _ p t A B u v f g ch D ⟨I,basis,rfl⟩
  rcases ch.reach with ⟨rfl,rfl⟩|⟨rfl,hf,hg⟩|⟨hf,hg,hd⟩
  · exact ⟨0,1,by decide,.inl rfl,.inl rfl⟩
  · obtain ⟨i,ne,ok⟩ := another ch basis 1 f hf (fun _ h _ ↦ h)
      (fun x a h ↦ by simpa [named] using congrArg Prod.fst h)
    exact ⟨1,i,ne,.inl rfl,ok⟩
  have pick (d : Fin 3) : ∃ i, d ≠ i ∧
      permits (Set.range (residual A B I).col) (trio u v i) := by
    fin_cases d
    · exact another ch basis _ g hg (fun _ _ h ↦ h)
        (fun x a h ↦ by simpa [named] using congrArg Prod.snd h)
    · exact another ch basis _ f hf (fun _ h _ ↦ h)
        (fun x a h ↦ by simpa [named] using congrArg Prod.fst h)
    refine another ch basis _ (f-g) hd (fun x left right ↦ by simp [left,right]) ?_
    intro x a h
    exact sub_eq_zero.mpr ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  obtain ⟨i,_,hi⟩ := pick 0
  obtain ⟨j,ne,hj⟩ := pick i
  exact ⟨i,j,ne,hi,hj⟩

end GroupOptimization.GeneralDeltaIP.PortMinor
