import GeneralDeltaIP.AstraWalks.ThresholdTensor

/-! # Appendix O.4. Freeze a secondary polynomial while keeping the diagonal nonzero. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5
open scoped Classical

variable {d D s b p q : ℕ}

def setting (L : Fin s → Finset (Fin d × Fin b)) (T : Finset (Fin d × Fin s)) :
    Finset (Fin d × Fin s × Fin b) :=
  univ.filter (fun v ↦ (v.1,v.2.1) ∈ T ∧ (v.1,v.2.2) ∈ L v.2.1)

theorem settingUnary (L : Fin s → Finset (Fin d × Fin b)) : UnaryMap (setting L) := by
  rintro ⟨j,i,k⟩
  exact ⟨{(j,i)},by simp,fun X Y h ↦ by simp [setting,h (j,i) (by simp)]⟩

theorem replaceUnary (L : Fin s → Finset (Fin d × Fin b)) (i : Fin s)
    (T : Finset (Fin d × Fin s)) : UnaryMap (fun Y ↦ setting (Function.update L i Y) T) := by
  rintro ⟨j,h,k⟩
  refine ⟨{(j,k)},by simp,fun X Y e ↦ ?_⟩
  by_cases eq : h = i
  · subst h
    simp [setting,e (j,k) (by simp)]
  simp [setting,Function.update_of_ne eq]

def pooled (A : (Fin d → Fin s × Fin b) → ZMod p) (L : Fin s → Finset (Fin d × Fin b))
    (u : Fin d → Fin s) : ZMod p :=
  ∑ v : Fin d → Fin b, if ∀ j, (j,v j) ∈ L (u j) then A (fun j ↦ (u j,v j)) else 0

theorem poolTensor (A : (Fin d → Fin s × Fin b) → ZMod p) (L : Fin s → Finset (Fin d × Fin b))
    (T : Finset (Fin d × Fin s)) : tensor A (setting L T) = tensor (pooled A L) T := by
  let e : ((Fin d → Fin s) × (Fin d → Fin b)) ≃ (Fin d → Fin s × Fin b) :=
    ⟨fun x i ↦ (x.1 i,x.2 i),fun x ↦ (fun i ↦ (x i).1,fun i ↦ (x i).2),
      fun _ ↦ rfl,fun _ ↦ rfl⟩
  unfold tensor
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro u _
  by_cases h : ∀ j, (j,u j) ∈ T
  · simp [e,setting,pooled,h]
  simp [e,setting,forall_and,h]

theorem freezePools [Fact p.Prime] [Fact q.Prime] (ne : p ≠ q) (hd : 1 ≤ d)
    (A : (Fin d → Fin s × Fin b) → ZMod p)
    (diag : ∀ v, A (fun _ ↦ v) ≠ 0) (g : Finset (Fin d × Fin s × Fin b) → ZMod q)
    (deg : Degree D g) (many : threshold ((q-1)*D*(1+d*s)^D) d ≤ b)
    (S : Finset (Fin s)) :
    ∃ L : Fin s → Finset (Fin d × Fin b), (∀ i ∈ S, pooled A L (fun _ ↦ i) ≠ 0) ∧
      (∀ i ∉ S, L i = ∅) ∧ ∀ T, T.card ≤ D → g (setting L T) = g ∅ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ∅,by simp,by simp,by simp [setting]⟩
  | @insert i S hi ih =>
    obtain ⟨L,pass,off,freeze⟩ := ih
    let E := thin (Fin d × Fin s) D
    let f (T : Finset (Fin d × Fin s)) (Y : Finset (Fin d × Fin b)) :=
      g (setting (Function.update L i Y) T)
    let accept (T : Finset (Fin d × Fin s)) (Y : Finset (Fin d × Fin b)) :=
      if f T Y = g ∅ then (1 : ZMod q) else 0
    let Q (Y : Finset (Fin d × Fin b)) := ∏ T ∈ E, accept T Y
    have small : Degree ((q-1)*D*(1+d*s)^D) Q := by
      have h := cubeProd (s := E) (a := accept)
        (fun T _ ↦ cubeMatch (substitution deg (replaceUnary L i T)) (g ∅))
      apply h.weaken
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (by simpa [E] using thinCard (Fin d × Fin s) D)
    have start : Q ∅ ≠ 0 := by
      have eq : Function.update L i ∅ = L := by rw [← off i hi,Function.update_eq_self]
      have r : Q ∅ = 1 := by
        apply prod_eq_one
        intro T ht
        simp [accept,f,eq,freeze T (mem_filter.mp ht).2]
      exact r.trans_ne one_ne_zero
    let B (u : Fin d → Fin b) := A (fun j ↦ (i,u j))
    obtain ⟨Y,nonzero,hit⟩ := tensorSharp ne d hd
      (V := Fin b) (by rwa [Fintype.card_fin]) B Q (fun k ↦ diag (i,k)) small start
    refine ⟨Function.update L i Y,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · simpa [tensor,pooled,B] using nonzero
      simpa [pooled,Function.update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ h))] using pass j h
    · intro j hj
      simp only [mem_insert,not_or] at hj
      rw [Function.update_of_ne hj.1,off j hj.2]
    intro T ht
    by_contra bad
    exact hit (prod_eq_zero (f := fun t ↦ accept t Y)
      (show T ∈ E from mem_filter.mpr ⟨mem_univ _,ht⟩) (ite_eq_right bad))

theorem fixedPools [Fact p.Prime] [Fact q.Prime] (ne : p ≠ q) (hd : 1 ≤ d)
    (A : (Fin d → Fin s × Fin b) → ZMod p)
    (diag : ∀ v, A (fun _ ↦ v) ≠ 0) (g : Finset (Fin d × Fin s × Fin b) → ZMod q)
    (deg : Degree D g) (many : threshold ((q-1)*D*(1+d*s)^D) d ≤ b) :
    ∃ L : Fin s → Finset (Fin d × Fin b), (∀ i, pooled A L (fun _ ↦ i) ≠ 0) ∧
      ∀ T, g (setting L T) = g ∅ := by
  obtain ⟨L,pass,_,fix⟩ := freezePools ne hd A diag g deg many univ
  refine ⟨L,fun i ↦ pass i (mem_univ _),?_⟩
  intro T
  have h : Degree D (fun X ↦ g (setting L X) - g ∅) :=
    ((substitution deg (settingUnary L)).add (Degree.const (-g ∅))).congr
      fun _ ↦ (sub_eq_add_neg _ _).symm
  exact sub_eq_zero.mp (determined h (fun X hx ↦ sub_eq_zero.mpr (fix X hx)) T)

end GroupOptimization.GeneralDeltaIP.AstraWalks
