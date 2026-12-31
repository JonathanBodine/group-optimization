import GeneralDeltaChallenges.PortEncode
import GeneralDeltaIP.PortReader.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart.ReadersProof

open Matrix PortSign PortMinor PortMap
open scoped Classical

variable {p r n : ℕ}

private theorem padding {A : Matrix (Fin r) (Fin n) ℤ} {H : Matrix (Fin p) (Fin n) ℤ}
    (tu : H.IsTotallyUnimodular) (rows : ∀ i, A i = 0 ∨ ∃ j, A i = H j) :
    A.IsTotallyUnimodular := by
  intro k f g _ _
  by_cases h : ∃ i, A (f i) = 0
  · obtain ⟨i,hi⟩ := h
    rw [det_eq_zero_of_row_eq_zero i (fun j ↦ congrFun hi (g j))]
    exact ⟨0,rfl⟩
  choose u hu using fun i ↦ (rows (f i)).resolve_left (fun e ↦ h ⟨i,e⟩)
  have eq : A.submatrix f g = H.submatrix u g := by
    ext i j
    exact congrFun (hu i) (g j)
  rw [eq]
  exact (isTotallyUnimodular_iff_fintype _).mp tu _ u g

private theorem tuTwin {T : Matrix (Fin r) (Fin n) ℤ} {a b : Fin n → ℤ}
    {x y : Fin 0 → ℚ} (given : Given T a b x y) :
    (twin T a b).IsTotallyUnimodular := by
  cases given with
  | none tu _ =>
    apply padding tu
    intro i
    cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ j => cases j using Fin.cases with
      | zero => exact .inl rfl
      | succ k => exact .inr ⟨k,rfl⟩
  | edge a u tu _ =>
    apply padding tu
    intro i
    cases i using Fin.cases with
    | zero => exact .inr ⟨0,rfl⟩
    | succ j => cases j using Fin.cases with
      | zero => exact .inl rfl
      | succ k => exact .inr ⟨k.succ,rfl⟩
  | pair _ _ _ _ tu _ => exact tu.submatrix id Sum.inl

theorem tu {A : Table (Fin n) r ℤ} (h : A.proper) :
    A.mat.IsTotallyUnimodular := tuTwin h.1

def target (a : Fin n → ℤ) (j : Fin (r+2)) : Fin (r+2) → ℤ :=
  if a = 0 then 0 else Pi.single j 1

abbrev good (A : Table (Fin n) r ℤ) (x y : Fin n → ℤ) :=
  Board.Valid (⟨A.T,A.a,A.b,x,y⟩ : Board (Fin n) r)

variable {A : Table (Fin n) r ℤ} {x y : Fin n → ℤ}

theorem goals (h : good A x y) :
    A.mat *ᵥ x = target A.a 0 ∧ A.mat *ᵥ y = target A.b (Fin.succ 0) := by
  have left : A.a ⬝ᵥ x = if A.a = 0 then 0 else 1 := by
    split
    · next e => rw [e, zero_dotProduct]
    next e => exact h.left.resolve_left (fun he ↦ e he.1)
  have right : A.b ⬝ᵥ y = if A.b = 0 then 0 else 1 := by
    split
    · next e => rw [e, zero_dotProduct]
    next e => exact h.right.resolve_left (fun he ↦ e he.1)
  suffices ∀ i, (A.mat *ᵥ x) i = target A.a 0 i ∧
      (A.mat *ᵥ y) i = target A.b (Fin.succ 0) i from
    ⟨funext fun i ↦ (this i).1, funext fun i ↦ (this i).2⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    change A.a ⬝ᵥ x = _ ∧ A.a ⬝ᵥ y = _
    rw [left,show A.a ⬝ᵥ y = 0 from h.apart.2]
    simp [target, ite_apply]
  | succ j => cases j using Fin.cases with
    | zero =>
      change A.b ⬝ᵥ x = _ ∧ A.b ⬝ᵥ y = _
      rw [right,show A.b ⬝ᵥ x = 0 from h.apart.1]
      simp [target, ite_apply]
    | succ k =>
      rw [show (A.mat *ᵥ x) k.succ.succ = 0 from congrFun h.kerX k,
          show (A.mat *ᵥ y) k.succ.succ = 0 from congrFun h.kerY k]
      simp [target, ite_apply, Pi.single_apply]
      intro _
      change k.succ.succ ≠ Fin.succ 0
      exact fun e ↦ Fin.succ_ne_zero k (Fin.succ_injective _ e)

theorem rebuild {u v : Fin n → ℤ} (h : good A x y)
    (hu : A.mat *ᵥ u = target A.a 0 ∧ (target A.a (0 : Fin (r+2)) = 0 → u = 0))
    (hv : A.mat *ᵥ v = target A.b (Fin.succ 0) ∧
      (target A.b (Fin.succ 0 : Fin (r+2)) = 0 → v = 0)) : good A u v := by
  have eq := hu.1.trans (goals h).1.symm
  have eq' := hv.1.trans (goals h).2.symm
  refine ⟨h.linked,h.model,funext fun j ↦ (congrFun eq j.succ.succ).trans (congrFun h.kerX j),
    funext fun j ↦ (congrFun eq' j.succ.succ).trans (congrFun h.kerY j),
    ⟨(congrFun eq (Fin.succ 0)).trans h.apart.1,(congrFun eq' 0).trans h.apart.2⟩,?_,?_⟩
  · rcases h.left with ⟨a,_⟩ | a
    · exact .inl ⟨a, hu.2 (ite_eq_left a)⟩
    exact .inr ((congrFun eq 0).trans a)
  rcases h.right with ⟨b,_⟩ | b
  · exact .inl ⟨b,hv.2 (ite_eq_left b)⟩
  exact .inr ((congrFun eq' (Fin.succ 0)).trans b)

end GroupOptimization.GeneralDeltaIP.PortChart.ReadersProof
