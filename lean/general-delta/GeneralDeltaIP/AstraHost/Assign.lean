import GeneralDeltaIP.AstraHost.Network
import GeneralDeltaChallenges.AstraHostFamily

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # The terminal map and the new vertices -/

variable {v d n z m : ℕ}

theorem join_col (A : Mat ℤ v n) (B : Mat ℤ z n) (j) :
    (rjoin A B).col j = Fin.append (A.col j) (B.col j) := by
  ext i
  induction i using Fin.addCases <;> simp

theorem upper (z : ℕ) (a : Fin v) (s : ℤ) :
    Fin.append (Pi.single a s : Fin v → ℤ) (0 : Fin z → ℤ) = Pi.single (Fin.castAdd z a) s := by
  ext i
  induction i using Fin.addCases with
  | left i => simp [Pi.single_apply,Fin.ext_iff]
  | right j =>
    have ne : Fin.natAdd v j ≠ Fin.castAdd z a := by simp [Fin.ext_iff]; omega
    simp [ne]

theorem lower (v : ℕ) (a : Fin z) (s : ℤ) :
    Fin.append (0 : Fin v → ℤ) (Pi.single a s : Fin z → ℤ) = Pi.single (Fin.natAdd v a) s := by
  ext i
  induction i using Fin.addCases with
  | right j => simp [Pi.single_apply,Fin.ext_iff]
  | left j =>
    have ne : Fin.castAdd z j ≠ Fin.natAdd v a := by simp [Fin.ext_iff]; omega
    simp [ne]

theorem bottom_zero {D : Mat ℤ v n} (h : Signed D) :
    Signed (rjoin D (0 : Mat ℤ z n)) := by
  obtain ⟨a,inj,eq⟩ := h
  refine ⟨Fin.castAdd z ∘ a,fun _ _ e ↦ inj (Fin.ext (congrArg (@Fin.val (v+z)) e)),fun j ↦ ?_⟩
  obtain ⟨s,u,b⟩ := eq j
  exact ⟨s,u,by rw [join_col,b]; exact upper _ _ _⟩

def outside (p : Fin m → Fin z) := (1 : Mat ℤ z z) - place p * (place p)ᵀ

def assign (D : Mat ℤ v m) (p : Fin m → Fin z) :=
  rjoin (D * (place p)ᵀ) (outside p)

theorem place_signed {p : Fin m → Fin z} (inj : Function.Injective p) : Signed (place p) :=
  ⟨p,inj,fun j ↦ ⟨1,isUnit_one,place_col p j⟩⟩

theorem assign_old {D : Mat ℤ v m} {p : Fin m → Fin z} (inj : Function.Injective p) (i) :
    (assign D p).col (p i) = Fin.append (D.col i) (0 : Fin z → ℤ) := by
  have e : (place p)ᵀ.col (p i) = Pi.single i 1 := by
    ext j
    simp [place,Matrix.one_apply,Pi.single_apply,inj.eq_iff,eq_comm]
  rw [assign,join_col,col_mul_eq_mulVec_col,e,mulVec_single_one]
  congr 1
  have a : outside p * place p = 0 := by
    rw [outside,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,(place_signed inj).left,
      Matrix.mul_one,sub_self]
  have b := congrArg (fun M : Mat ℤ z m ↦ M.col i) a
  change (outside p * place p).col i = _ at b
  rw [col_mul_eq_mulVec_col,place_col,mulVec_single_one] at b
  exact b

theorem assign_new {D : Mat ℤ v m} {p : Fin m → Fin z} {j} (h : j ∉ Set.range p) :
    (assign D p).col j = Fin.append (0 : Fin v → ℤ) (Pi.single j 1) := by
  have e : (place p)ᵀ.col j = 0 := by
    ext i
    have ne : j ≠ p i := fun eq ↦ h ⟨i,eq.symm⟩
    simp [place,ne.symm]
  rw [assign,join_col,col_mul_eq_mulVec_col,e,mulVec_zero]
  congr 1
  have a : (place p * (place p)ᵀ).col j = 0 := by rw [col_mul_eq_mulVec_col,e,mulVec_zero]
  ext i
  simp [outside,Matrix.one_apply,Pi.single_apply,show (place p * (place p)ᵀ) i j = 0 from congrFun a i]

theorem assign_signed {D : Mat ℤ v m} {p : Fin m → Fin z} (s : Signed D)
    (inj : Function.Injective p) : Signed (assign D p) := by
  obtain ⟨a,ha,sgn⟩ := s
  let f (j) := if h : j ∈ Set.range p then Fin.castAdd z (a h.choose) else Fin.natAdd v j
  have old (i) : f (p i) = Fin.castAdd z (a i) := by
    unfold f
    rw [dite_eq_left (Set.mem_range_self i)]
    exact congrArg (Fin.castAdd z ∘ a) (inj (Set.mem_range_self i (f := p)).choose_spec)
  have new {j} (h : j ∉ Set.range p) : f j = Fin.natAdd v j := by unfold f; rw [dite_eq_right h]
  refine ⟨f,?_,?_⟩
  · intro i j e
    by_cases r : i ∈ Set.range p
    · obtain ⟨u,rfl⟩ := r
      rw [old] at e
      by_cases h : j ∈ Set.range p
      · obtain ⟨w,rfl⟩ := h
        rw [old] at e
        exact congrArg p (ha (Fin.ext (congrArg (@Fin.val (v+z)) e)))
      rw [new h] at e
      simp [Fin.ext_iff] at e
      omega
    rw [new r] at e
    by_cases h : j ∈ Set.range p
    · obtain ⟨w,rfl⟩ := h
      rw [old] at e
      simp [Fin.ext_iff] at e
      omega
    rw [new h] at e
    simpa [Fin.ext_iff] using e
  intro j
  by_cases h : j ∈ Set.range p
  · obtain ⟨i,rfl⟩ := h
    obtain ⟨s,u,e⟩ := sgn i
    exact ⟨s,u,by rw [old,assign_old inj,e,upper]⟩
  exact ⟨1,isUnit_one,by rw [new h,assign_new h,lower]⟩

end GroupOptimization.GeneralDeltaIP.Astra.Host
