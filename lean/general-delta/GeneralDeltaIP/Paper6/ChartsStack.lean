import GeneralDeltaIP.Paper6.ChartsKernel
import GeneralDeltaIP.PortReader.Results
import GeneralDeltaIP.FlowPrivate.TU

/-! # Total unimodularity of the three possible kernel trace stacks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Charts

open Finset Matrix Binary Polyhedra PortSign PortMinor PortMap
open scoped Classical

variable {n p k r : ℕ} {T : Mat ℤ p n} {A : Mat ℤ r n} {e : Fin p ⊕ Fin k ≃ Fin n}

theorem stack_zero (h : T.IsTotallyUnimodular) :
    (T.fromRows (increments (0 : Mat ℤ 0 n))).IsTotallyUnimodular := by
  apply h.fromRows_unitlike
  intro ne i
  refine ⟨ne.some,0,?_⟩
  funext j
  simp [increments]

theorem stack_one {a : Fin n → ℤ} (h : (PortSign.append T a).IsTotallyUnimodular) :
    (T.fromRows (increments (Matrix.of ![a]))).IsTotallyUnimodular := by
  let f : Fin p ⊕ Fin 2 → Fin (p+1) := Sum.elim Fin.succ (fun _ ↦ 0)
  let s : Fin p ⊕ Fin 2 → ℤˣ := Sum.elim (fun _ ↦ 1) ![1,-1]
  have u := tu_signs (h.submatrix f id) s (fun _ ↦ 1)
  have w : (Matrix.of fun i j ↦ (s i : ℤ) * (PortSign.append T a) (f i) j * ((1:ℤˣ):ℤ)).IsTotallyUnimodular := u
  convert w using 1
  ext (i|i) j
  · simp [s,f,PortSign.append]; rfl
  fin_cases i <;> simp [s,f,PortSign.append,increments] <;> rfl

theorem stack_two {a b : Fin n → ℤ} (h : (layout T a b).IsTotallyUnimodular)
    (full : LinearIndependent ℚ (rat (twin T a b)).row)
    (con : linked (dual (Cap.rowSpace T))) :
    (T.fromRows (increments (Matrix.of ![a,b]))).IsTotallyUnimodular := by
  obtain ⟨x,y,v⟩ := PortMap.reader
    (Given.pair a b (0 : Fin 0 → ℚ) 0 h full) con
  let f : Fin p ⊕ Fin 3 → Fin (p+3) :=
    Sum.elim (fun i ↦ i.succ.succ.succ) ![0, (0:Fin (p+2)).succ,(0:Fin (p+1)).succ.succ]
  have w := (FlowPrivate.rows_tu v).submatrix f id
  convert w using 1
  ext (i|i) j
  · rfl
  fin_cases i <;> simp [f,FlowPrivate.rows,PortSign.append,increments] <;> rfl

theorem stacked (g : Ready T A e) :
    (T.fromRows (increments A)).IsTotallyUnimodular := by
  have c := g.connected
  cases g.localData with
  | none h _ => exact stack_zero h
  | one a h _ => exact stack_one h
  | two a b h f => exact stack_two h f c

theorem kernel_tu (g : Ready T A e) : (kernel T A e).IsTotallyUnimodular := by
  let s : Fin p ⊕ Fin (r+1) → ℤˣ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)
  have b := ((stacked g).submatrix id (e ∘ Sum.inr)).transpose
  have u := tu_signs b (fun _ ↦ 1) s
  let z : (Fin p ⊕ Fin k) ⊕ Fin (r+1) → (Fin p ⊕ Fin (r+1)) ⊕ Fin k :=
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  convert u.fromCols_one.submatrix id z using 1
  ext i ((j|j)|j) <;> simp [kernel,z,s,fromCols,fromRows] <;> rfl

end GroupOptimization.GeneralDeltaIP.Paper.S6.Charts
