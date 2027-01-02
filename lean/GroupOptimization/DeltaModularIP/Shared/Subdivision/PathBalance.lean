import GroupOptimization.DeltaModularIP.Shared.Interior.Color

/-! # Physical paths for the algebraic series classes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Subdivision

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Interior

variable {E V I J : Type} {a z : I → V} {U W : Space E} {X : Space I}
    {n k m r : ℕ} {d : I → ℕ} {K : Type} [Field K]

/-- The length of path i is d i + 1. Internal vertex j follows step j. -/
abbrev Steps (d : I → ℕ) := Σ i, Fin (d i + 1)
abbrev Nodes (V : Type) (d : I → ℕ) := V ⊕ (Σ i, Fin (d i))

def source (a : I → V) (d : I → ℕ) (e : Steps d) : Nodes V d :=
  Fin.cases (.inl (a e.1)) (fun j ↦ .inr ⟨e.1,j⟩) e.2

def target (z : I → V) (d : I → ℕ) (e : Steps d) : Nodes V d :=
  Fin.lastCases (.inl (z e.1)) (fun j ↦ .inr ⟨e.1,j⟩) e.2

def diff (K : Type) [Field K] (a z : I → V) : (V → K) →ₗ[K] (I → K) :=
  LinearMap.pi fun i ↦ (LinearMap.proj (z i) : (V → K) →ₗ[K] K) - LinearMap.proj (a i)

def tension (K : Type) [Field K] (a z : I → V) := LinearMap.range (diff K a z)

def paths (K : Type) [Field K] (a z : I → V) (d : I → ℕ) :=
  tension K (source a d) (target z d)

def On (U : Space E) (a z : I → V) :=
  ∃ (d : I → ℕ) (f : Steps d → E), Injective f ∧ copies U f = paths (ZMod 2) a z d

end GroupOptimization.DeltaModularIP.Shared.Subdivision

end

/-! # Conservation at internal vertices of a subdivision -/

namespace GroupOptimization.DeltaModularIP.Shared.Subdivision

open Binary
open scoped Classical

variable {I V K : Type} [Field K] {d : I → ℕ}

private theorem entering (z : I → V) (i : I) (j : Fin (d i)) (e : Steps d) :
    target z d e = Sum.inr ⟨i,j⟩ ↔ e = ⟨i,j.castSucc⟩ := by
  obtain ⟨k,l⟩ := e
  cases l using Fin.lastCases with
  | last =>
    simp only [target,Fin.lastCases_last,reduceCtorEq,false_iff]
    rintro eq
    obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
    exact (Fin.castSucc_lt_last j).ne (eq_of_heq h).symm
  | cast l =>
    by_cases eq : k = i
    · subst k
      simp [target]
    simp [target,Sigma.mk.injEq,eq]

private theorem leaving (a : I → V) (i : I) (j : Fin (d i)) (e : Steps d) :
    source a d e = Sum.inr ⟨i,j⟩ ↔ e = ⟨i,j.succ⟩ := by
  obtain ⟨k,l⟩ := e
  cases l using Fin.cases with
  | zero =>
    simp only [source,Fin.cases_zero,reduceCtorEq,false_iff]
    rintro eq
    obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
    exact (Fin.succ_ne_zero j) (eq_of_heq h).symm
  | succ l =>
    by_cases eq : k = i
    · subst k
      simp [source]
    simp [source,Sigma.mk.injEq,eq]

/-- The potential concentrated at a path's internal vertex tests the
difference between the entering and leaving coordinates. -/
private theorem internal (a z : I → V) (i : I) (j : Fin (d i)) :
    (Pi.single (⟨i,j.castSucc⟩ : Steps d) 1 - Pi.single ⟨i,j.succ⟩ 1) ∈ paths K a z d := by
  refine ⟨Pi.single (.inr ⟨i,j⟩) 1,?_⟩
  funext e
  simp [diff,Pi.single_apply,entering,leaving]

theorem pathBalance :
    open Finset Matrix Module Function Cap Saturation in
    open Relations Replication Interior in
    ∀ {I V K : Type} [Field K] [Fintype I] (a z : I → V) (d : I → ℕ)
      (y : Steps d → K), y ∈ dual (paths K a z d) →
      ∀ i j, y ⟨i,j⟩ = y ⟨i,0⟩ := by
  intro I V K _ _ a z d y hy i j
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have h := mem_dual.mp hy _ (internal a z i j)
    rw [sub_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul] at h
    exact (sub_eq_zero.mp h).symm.trans ih

end GroupOptimization.DeltaModularIP.Shared.Subdivision
