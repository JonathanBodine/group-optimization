import GeneralDeltaIP.PanelChart.Code
import GeneralDeltaIP.BitPrograms.Results

/-! # Bounded public heights from the supplied numbered panel -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Matrix PortMap Shore GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin

theorem panelChartExists {n f t : ℕ} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} (ok : OrientedPanel F A) :
    ∃ R, PanelInverse F A R :=
  ⟨_,PanelProof.valid ok⟩

theorem PanelInverse.bound {n f t d : ℕ} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {R : Matrix (Fin (t+f)) (Fin n) ℤ}
    (ok : PanelInverse F A R) {y : Fin n → ℤ} (hy : ∀ j, |y j| ≤ (d : ℤ)) (i : Fin t) :
    |(R *ᵥ y) (i.castAdd f)| ≤ ((n * (heightLimit n * d) : ℕ) : ℤ) := by
  change |∑ j, R (i.castAdd f) j * y j| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, (heightLimit n : ℤ) * d := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (ok.small i j) (hy j) (abs_nonneg _) (by positivity)
    _ = _ := by simp

theorem panelChartBits {Ω : Type} {src : Ω → Value} {n f t : Ω → ℕ}
    {S : ∀ i, Shore.Family (n i)} {p : ∀ i, Fin (n i) → ℕ}
    {D : ∀ i, Boards (Domain (S i)) (p i)} {F : ∀ i, PortMap.Panel (n i) (n i*3) (f i)}
    {A : ∀ i, Matrix (Fin (n i*3)) (Fin (t i)) ℤ}
    (seed : BitData src (fun _ ↦ Seed.seed true))
    (input : BitData src (fun i ↦ Shore.data (S i) (D i) (F i) (A i)))
    (ok : ∀ i, OrientedPanel (F i) (A i)) :
    ∃ R : ∀ i, Matrix (Fin (t i + f i)) (Fin (n i)) ℤ,
      BitData src (fun i ↦ (panelChart (F i) (A i) (R i)).input) ∧
      ∀ i, PanelInverse (F i) (A i) (R i) := by
  refine ⟨_,bitData_iff.mpr ?_,fun i ↦ PanelProof.valid (ok i)⟩
  exact Binary.map (bitData_iff.mp seed) (bitData_iff.mp input) fun _ info ↦
    PanelProof.compile info.fst.len info.snd.snd.fst info.snd.snd.snd ok

theorem suppliedChart {Ω : Type} {src y : Ω → Value} {n : Ω → ℕ}
    {X : ∀ i, DisplayTree.Rational (n i)} {q : ℕ}
    (seed : BitData src (fun _ ↦ Seed.seed true)) (input : BitData src y)
    (ok : ∀ i, Shore.supplied q (n i) (X i) (y i)) :
    ∃ (S : ∀ i, Shore.Family (n i)) (p : ∀ i, Fin (n i) → ℕ)
      (D : ∀ i, Boards (Domain (S i)) (p i)) (f t : Ω → ℕ)
      (F : ∀ i, PortMap.Panel (n i) (n i*3) (f i))
      (A : ∀ i, Matrix (Fin (n i*3)) (Fin (t i)) ℤ)
      (R : ∀ i, Matrix (Fin (t i + f i)) (Fin (n i)) ℤ),
      BitData src (fun i ↦ (panelChart (F i) (A i) (R i)).input) ∧
      ∀ i, PanelInverse (F i) (A i) (R i) ∧ OrientedPanel (F i) (A i) ∧
        X i = (F i).space (A i) ∧ y i = Shore.data (S i) (D i) (F i) (A i) := by
  unfold Shore.supplied at ok
  choose S p D e f t F A valid using ok
  have h (i) : OrientedPanel (F i) (A i) ∧ X i = (F i).space (A i) ∧
      y i = Shore.data (S i) (D i) (F i) (A i) := by
    obtain ⟨_,good,_,hm,sim,g,_,allowed,st,eq,_,_,_,enc⟩ := valid i
    exact ⟨⟨⟨S i,p i,D i,e i,good,hm,allowed⟩,sim,g,st⟩,eq,enc⟩
  have data : BitData src (fun i ↦ Shore.data (S i) (D i) (F i) (A i)) := by
    rwa [← show y = fun i ↦ Shore.data (S i) (D i) (F i) (A i) from funext fun i ↦ (h i).2.2]
  obtain ⟨R,code,hr⟩ := panelChartBits seed data (fun i ↦ (h i).1)
  exact ⟨S,p,D,f,t,F,A,R,code,fun i ↦ ⟨hr i,h i⟩⟩

end GroupOptimization.GeneralDeltaIP.Terminals
