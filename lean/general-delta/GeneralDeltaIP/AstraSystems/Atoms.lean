import GeneralDeltaChallenges.AstraSystems
import GeneralDeltaIP.AstraWalks.Dual
import GeneralDeltaIP.CircuitStep.Results
import GeneralDeltaIP.Paper6.SignedMinor

/-! # Lemma 18.1. Primitive private dependencies and their terminal differences. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open PortSign PortMinor Paper.S6 Gain.Reading


variable {n h t s r q : ℕ} {F : Frame n}
    {M : Matrix (Fin h) (Fin n) ℤ} {P : Matrix (Fin t) (Fin n) ℤ}


open private clearQ from GeneralDeltaIP.AstraWalks.Dual

theorem cast_image (P : Matrix (Fin t) (Fin n) ℤ) (z : Fin n → ℤ) :
    overQ P *ᵥ intVec ℚ z = intVec ℚ (P *ᵥ z) := by
  ext i
  simp [overQ,intVec,mulVec,dotProduct]

theorem integer_atom (tu : M.IsTotallyUnimodular) (x : Fin n → ℚ)
    (a : atom (dependencies (overQ M)) x) {j} (one : x j = 1) :
    ∃ z, Circuits.Circuit (null M) z ∧ intVec ℚ z = x := by
  obtain ⟨d,pos,u,e⟩ := clearQ x
  have hu : M *ᵥ u = 0 := by
    have z : overQ M *ᵥ x = 0 := a.1
    have y : intVec ℚ u = d • x := funext e
    have eq := cast_image M u
    rw [y,mulVec_smul,z,smul_zero] at eq
    ext i
    have f : (0 : ℚ) = ((M *ᵥ u) i : ℚ) := congrFun eq i
    exact_mod_cast f.symm
  have atj : 0 < (Pi.single j (1:ℤ)) ⬝ᵥ u := by
    have : (0 : ℚ) < u j := by rw [e j,one,mul_one];exact pos
    simpa using (show 0 < u j by exact_mod_cast this)
  obtain ⟨z,c,h,k⟩ := Gain.positive_conformal_circuit tu hu atj
  have hz : z j = 1 := by
    have bound := (TrimodularIP.Sites.UnitSpace.of_null tu).unit _ c j
    have : 0 < z j := by simpa using k
    have := (abs_le.mp bound).2
    omega
  have mem : intVec ℚ z ∈ dependencies (overQ M) := by
    change overQ M *ᵥ intVec ℚ z = 0
    rw [cast_image,mem_null.mp c.elementary.mem]
    ext i
    simp [intVec]
  have sub : Function.support (intVec ℚ z) ⊆ Function.support x := by
    intro i hi he
    have zu : u i = 0 := Int.cast_eq_zero (α := ℚ) |>.mp (by simp [e,he])
    have hb := Gain.conformal_circuit_bounds tu c h i
    rw [zu] at hb
    exact hi (by simp [intVec, show z i = 0 by omega])
  obtain ⟨v,eq⟩ := a.2.2 _ mem sub
  have val : v = 1 := by simpa [intVec,hz,one] using (congrFun eq j).symm
  exact ⟨_,c, by rwa [val,one_smul] at eq⟩

theorem Coupled.localize (g : Coupled F) (x : Fin n → ℚ)
    (a : atom (dependencies (overQ F.M)) x) {j} (one : x j = 1) :
    ∃ i, j ∈ F.S i ∧ ∀ k ∉ F.S i, x k = 0 := by
  obtain ⟨i,m,_⟩ := g.partition j
  let y := (F.S i : Set _).indicator x
  have mem : y ∈ dependencies (overQ F.M) := by
    change overQ F.M *ᵥ y = 0
    have hx : overQ F.M *ᵥ x = 0 := a.1
    ext k
    obtain ⟨b,h⟩ := g.privateRows k
    by_cases hb : b = i
    · subst b
      refine Eq.trans ?_ (congrFun hx k)
      simp only [mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l ∈ F.S i
      · simp [y,hl]
      simp [overQ,h l hl]
    simp only [mulVec,dotProduct,Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l ∈ F.S i
    · have miss : l ∉ F.S b := fun v ↦ hb ((g.partition l).unique v hl)
      simp [overQ,h l miss]
    simp [y,hl]
  obtain ⟨d,e⟩ := a.2.2 _ mem (fun k hk he ↦ hk (by simp [y,Set.indicator,he]))
  have val : d = 1 := by simpa [y,m,one] using (congrFun e j).symm
  rw [val,one_smul] at e
  refine ⟨i,m,fun k hk ↦ ?_⟩
  exact (congrFun e k).symm.trans (Set.indicator_of_notMem hk _)

theorem Coupled.emit (g : Coupled F) (x : Fin n → ℚ)
    (a : atom (dependencies (overQ F.M)) x) {j} (one : x j = 1) :
    ∃ i, j ∈ F.S i ∧ ∃ u ∈ F.terminals i, ∃ v ∈ F.terminals i,
      overQ F.P *ᵥ x = intVec ℚ (u - v) := by
  obtain ⟨i,m,sub⟩ := g.localize x a one
  obtain ⟨z,c,rfl⟩ := integer_atom g.tu x a one
  obtain ⟨u,hu,v,hv,e⟩ := g.exports i _ c fun k hk ↦
    Int.cast_eq_zero (α := ℚ) |>.mp (sub k hk)
  exact ⟨i,m,u,hu,v,hv,by rw [cast_image,e]⟩

end GroupOptimization.GeneralDeltaIP.Astra.Systems
