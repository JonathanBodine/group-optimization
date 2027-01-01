import GeneralDeltaChallenges.AstraHostConfig
import GeneralDeltaIP.AstraHost.CleanCode

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Locality and the size of a configuration -/

open TrimodularIP.Sites

variable {m d n p : ℕ}

theorem Signed.left {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    {D : Matrix I J ℤ} (h : Signed D) : Dᵀ * D = 1 := by
  obtain ⟨a,inj,v⟩ := h
  ext i j
  obtain ⟨s,hs,e⟩ := v i
  obtain ⟨t,_,f⟩ := v j
  change D.col i ⬝ᵥ D.col j = _
  by_cases g : i = j
  · subst j
    rcases Int.isUnit_iff.mp hs with u|u <;> simp [e,u]
  rw [e,f]
  simp [g,inj.eq_iff]

theorem Signed.inj {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {D : Matrix I J ℤ} (h : Signed D) : Function.Injective (overQ D).mulVec := by
  classical
  apply Function.LeftInverse.injective (g := (overQ Dᵀ).mulVec)
  intro x
  rw [mulVec_mulVec,← mapZ,h.left]
  simp [overQ]

theorem RepresentsDir.bound {I : Type} {A : Matrix (Fin d) I ℤ} {v : Fin d → ℤ}
    (h : RepresentsDir A v) (ha : ∀ i j, |A i j| ≤ 1) (i : Fin d) : |v i| ≤ 1 := by
  rcases h with rfl|⟨j,rfl|rfl⟩
  · simp
  · exact ha i j
  simpa using ha i j

theorem RepresentsDir.of_dir {I : Type} {A : Matrix (Fin d) I ℤ} {x y : Fin d → ℤ}
    (h : RepresentsDir A y) (e : Dir x y) : RepresentsDir A x := by
  rcases h with rfl|⟨j,g⟩
  · rcases e with rfl|rfl <;> simp [RepresentsDir]
  exact .inr ⟨_,e.trans g⟩

theorem RepresentsDir.map {I : Type} {A : Matrix (Fin d) I ℤ} {x : Fin d → ℤ}
    (h : RepresentsDir A x) (B : Mat ℤ p d) : RepresentsDir (B * A) (B *ᵥ x) := by
  rcases h with rfl|⟨i,e⟩
  · exact .inl (mulVec_zero _)
  exact .inr ⟨i,e.map B⟩

theorem zero_off {M : Mat ℤ p n} {P : Mat ℤ d n} {I : Fin p → Fin n}
    (tu : M.IsTotallyUnimodular) (units : M.submatrix id I = 1) (zero : P.submatrix id I = 0)
    (j : Fin n) : P.col j = 0 ∨ ∃ z, Circuits.Circuit (Circuits.null M) z ∧ z j = 1 ∧ P *ᵥ z = P.col j := by
  by_cases hj : j ∈ Set.range I
  · obtain ⟨i,rfl⟩ := hj
    exact .inl (congrArg (·.col i) zero)
  obtain ⟨z,hz,zj,sub,_⟩ := ((fundamental M tu).1 I (by rw [units,det_one]; simp)).2.2 j hj
  refine .inr ⟨z,hz,zj,?_⟩
  ext i
  rw [mulVec,dotProduct,Finset.sum_eq_single j]
  · simp [zj]
  · intro b _ ne
    by_cases hb : z b = 0
    · rw [hb,mul_zero]
    obtain ⟨l,rfl⟩ := (sub hb).resolve_left ne
    rw [show P i (I l) = 0 from congrFun (congrFun zero i) l,zero_mul]
  simp

theorem Board.wSmall (B : Board m) (i j) : |B.W i j| ≤ 1 := by
  by_cases h : j = 0
  · rw [h,show B.W i 0 = 0 from congrFun B.root i]
    simp
  obtain ⟨l,e⟩ := B.anchor j 0 h
  rw [B.root,sub_zero] at e
  exact RepresentsDir.bound (A := B.H) (.inr ⟨l,e⟩) (entry B.tu) i

namespace Config.Valid

variable {C : Config m} (h : C.Valid)

include h in
theorem col (j : Fin C.e) : RepresentsDir (C.T (C.owner j)) (C.P.col j) := by
  rcases zero_off h.tu h.units h.clear j with e|⟨z,hz,a,b⟩
  · exact .inl e
  rw [← b]
  exact h.exports z hz j (by simp [a])

include h in
theorem ternary : C.ternary := by
  have tags (u i j) : |C.T u i j| ≤ 1 := (h.marked u j).bound (entry C.tu) i
  exact ⟨entry h.tu,fun i j ↦ (h.col j).bound (tags _) i,entry C.tu,C.toBoard.wSmall,tags⟩

end Config.Valid

end GroupOptimization.GeneralDeltaIP.Astra.Host
