import GeneralDeltaChallenges.PanelChart
import GeneralDeltaIP.PortReaderCode.Targets
import GeneralDeltaIP.PortPrivate.Results
import GeneralDeltaIP.PortNumbered.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals.PanelProof

open Matrix PortMap Shore Replication
open scoped Classical

variable {n f t : ℕ} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ}

open PortMinor PortChart.ReadersProof
open private masked masked_tu from GeneralDeltaIP.PortPrivate.Results
open private padding from GeneralDeltaIP.PortReaderCode.Targets

variable {S : Shore.Family n} {p : Fin n → ℕ}

private def big (D : Boards (Domain S) p) : Parts (Domain S) (fun i ↦ p i + 3) 0 :=
  fun i ↦ ⟨Matrix.of (Fin.cons 0 (Fin.cons (D i).a (Fin.cons (D i).b (D i).T))),
    0,0,0,0⟩

private theorem bigTU {D : Boards (Domain S) p} (ok : ∀ i, (D i).Valid) :
    (privateMat (big D) Empty).IsTotallyUnimodular := by
  have eq : privateMat (big D) Empty = masked (big D) Empty Finset.univ := by
    ext i j
    simp [masked]
  rw [eq]
  apply masked_tu
  intro i
  let T : PortChart.Table (Domain S i) (p i) ℤ := ⟨(D i).T,(D i).a,(D i).b⟩
  have h : T.proper := ⟨(ok i).model 0 0 (fun _ ↦ rfl) (fun _ ↦ rfl),(ok i).linked⟩
  apply padding (tu h)
  intro k
  cases k using Fin.cases with
  | zero => exact .inl rfl
  | succ j => exact .inr ⟨j,rfl⟩

private def pick (p : Fin n → ℕ) (z : Fin n × Fin 3) : Rows (fun i ↦ p i + 3) :=
  ⟨z.1, ![Fin.succ 0, Fin.succ (Fin.succ 0), 0] z.2⟩

private theorem receiveRow (D : Boards (Domain S) p) (z : Fin n × Fin 3) (j : Cells S) :
    receive D (.inl z) j = privateMat (big D) Empty (pick p z) j := by
  rcases z with ⟨i,k⟩
  rcases j with ⟨l,j⟩ | j
  · by_cases h : i = l
    · subst l
      fin_cases k <;> simp only [receive,privateMat,pick,big,Matrix.of_apply,
        fromCols_apply_inl,eq_self,ite_true,dite_true] <;> rfl
    simp [receive,privateMat,pick,h]
  exact j.elim

private theorem privateRow (D : Boards (Domain S) p) (r : Rows p) (j : Cells S) :
    privateMat (base D) Empty r j =
      privateMat (big D) Empty ⟨r.1,r.2.succ.succ.succ⟩ j := by
  rcases r with ⟨i,k⟩
  rcases j with ⟨l,j⟩ | j
  · by_cases h : i = l
    · subst l
      simp [privateMat,base,big]
      rfl
    simp [privateMat,h]
  exact j.elim

theorem stack_left {m r : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) (M : Matrix (Fin r) (Fin n) ℤ)
    (i : Fin m) : Gain.stack P M (i.castAdd r) = P i := Fin.append_left P M i

theorem stack_right {m r : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) (M : Matrix (Fin r) (Fin n) ℤ)
    (i : Fin r) : Gain.stack P M (i.natAdd m) = M i := Fin.append_right P M i

theorem stackTU (h : OrientedPanel F A) :
    (Gain.stack F.Y F.M).IsTotallyUnimodular := by
  obtain ⟨S,p,D,e,ok,matchF,_⟩ := h.1
  obtain ⟨ρ,hρ⟩ := matchF.1
  have y : F.Y = (receive D).submatrix (Shore.ports n) e := by
    ext i j
    have eq := (matchF.2.2 (Pi.single i 1)).trans
      ((numbered (D := D) (Shore.ports n) e ρ).2.2 _).symm
    simpa [overQ,panel,vecMul,dotProduct,Pi.single_apply] using congrFun eq j
  let u := fun i : Fin (n*3) ↦ pick p (finProdFinEquiv.symm i)
  let v : Fin f → Rows (fun i ↦ p i + 3) := fun i ↦
    ⟨(ρ i).1,(ρ i).2.succ.succ.succ⟩
  have eq : Gain.stack F.Y F.M =
      (privateMat (big D) Empty).submatrix (Fin.append u v) e := by
    rw [hρ,y]
    ext i j
    cases i using Fin.addCases with
    | left i =>
      rw [stack_left,submatrix_apply,submatrix_apply,Fin.append_left]
      exact receiveRow D (finProdFinEquiv.symm i) (e j)
    | right i =>
      rw [stack_right,submatrix_apply,submatrix_apply,Fin.append_right]
      exact privateRow D (ρ i) (e j)
  rw [eq]
  exact (bigTU ok).submatrix _ _

end GroupOptimization.GeneralDeltaIP.Terminals.PanelProof
