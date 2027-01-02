import Challenges.DeltaModularIP.Shared.Blocks
import Challenges.DeltaModularIP.Shared.Flows
import Challenges.DeltaModularIP.Shared.PackingGains
import Challenges.DeltaModularIP.Shared.RootInequalities
import Challenges.DeltaModularIP.Shared.Words
import GroupOptimization.DeltaModularIP.MultilinearFormsAgainstTests
import GroupOptimization.DeltaModularIP.Shared.ChartReach
import GroupOptimization.DeltaModularIP.Shared.CommonValuesOnTheCube
import GroupOptimization.DeltaModularIP.Shared.RowSpectrum
import GroupOptimization.GroupConstrainedIP.Lemmas.LinkageData

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles
open private lowMembershipTest from GroupOptimization.DeltaModularIP.Shared.CommonValuesOnTheCube
open Tensor in
private theorem multilinearFormsAgainstATest_aux_bound {d dP l p : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (q : Fin (l+1) → ℕ) (q' : ℕ → ℕ)
    (matchq : ∀ i : Fin (l+1), q' (i.val + 2) = q i)
    (hq : ∀ j, (q j).Prime ∧ q j ≠ p) :
    let bound (ps : List ℕ) := ps.tail.foldl
      (fun u q ↦ u * (8 * (barDegree q d dP u + 1)) ^ d) ((8 * (dP + 1)) ^ d)
    S q' d dP (l+2) ≤ bound (List.ofFn q) := by
  intro bound
  have single (i : Fin (l+1)) (D : ℕ) :
      t d D ≤ (8 * (D + 1)) ^ d :=
    (oneSecondaryTest p (q i) d D hp (hq i).1 (hq i).2.symm hd).2
  induction l with
  | zero =>
    simpa [S, bound, List.ofFn_succ] using single 0 dP
  | succ l ih =>
    let q₀ : Fin (l+1) → ℕ := fun i ↦ q i.castSucc
    have h := ih q₀ (fun i ↦ matchq i.castSucc) (fun i ↦ hq i.castSucc)
      (fun i ↦ single i.castSucc)
    have hs : S q' d dP (l+1+2) = S q' d dP (l+2) *
        t d (barDegree (q (Fin.last (l+1))) d dP (S q' d dP (l+2))) := by
      unfold S
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, List.range'_1_concat, List.foldl_append,
        List.foldl_cons, List.foldl_nil, show 3 + l = (Fin.last (l+1)).val + 2 by
          simp [Nat.add_comm], matchq]
    have hs' : bound (List.ofFn q) = bound (List.ofFn q₀) *
        (8 * (barDegree (q (Fin.last (l+1))) d dP (bound (List.ofFn q₀)) + 1)) ^ d := by
      unfold bound
      rw [List.ofFn_succ, List.tail_cons, List.ofFn_succ', List.concat_eq_append,
        List.foldl_append, List.foldl_cons, List.foldl_nil, List.ofFn_succ (f := q₀), List.tail_cons]
      rfl
    rw [hs, hs']
    refine Nat.mul_le_mul h ((single (Fin.last (l+1)) _).trans ?_)
    unfold barDegree
    gcongr

open Tensor in
/-- Lemma 14.5 (Multilinear forms against a test in another characteristic).
A form with nonzero diagonal and one test, or several tests over distinct other
prime fields, are simultaneously nonzero on a Boolean input above the respective
threshold. In (ii) the nonempty list q enumerates p₂ through pᵣ. -/
theorem multilinearFormsAgainstATest (p d dP s : ℕ) (hp : p.Prime) (hd : 1 ≤ d)
    (A : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin d ↦ Fin s → ZMod p) (ZMod p))
    (hA : ∀ i : Fin s, A (fun _ ↦ Pi.single i 1) ≠ 0) :
    (∀ p' : ℕ, p'.Prime → p' ≠ p → ∀ P : MvPolynomial (Fin d × Fin s) (ZMod p'),
      P.totalDegree ≤ dP → test P ∅ ≠ 0 → (8 * (dP + 1)) ^ d ≤ s →
      ∃ X, formValue A X ≠ 0 ∧ test P X ≠ 0) ∧
    (∀ {l : ℕ} (q : Fin (l + 1) → ℕ), Function.Injective q →
      (∀ j, (q j).Prime ∧ q j ≠ p) →
      ∀ P : ∀ j, MvPolynomial (Fin d × Fin s) (ZMod (q j)),
        (∀ j, (P j).totalDegree ≤ dP ∧ test (P j) ∅ ≠ 0) → tensorBound q d dP ≤ s →
        ∃ X, formValue A X ≠ 0 ∧ ∀ j, test (P j) X ≠ 0) := by
  let B : Form p d s := fun i ↦ A (fun j ↦ Pi.single (i j) 1)
  let supp (x : Input d s) := Finset.univ.filter fun ji : Fin d × Fin s ↦ x ji.1 ji.2 = true
  have evalA (x : Input d s) : formValue A (supp x) = B.eval x := by
    let y (j : Fin d) (i : Fin s) : ZMod p := bit (x j i)
    have hy (j : Fin d) : (fun i ↦ if (j,i) ∈ supp x then (1 : ZMod p) else 0) =
        ∑ i, y j i • (Pi.single i 1 : Fin s → ZMod p) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      simp [y, bit, supp]
    unfold formValue Form.eval
    rw [funext hy]
    refine (A.map_sum (α := fun _ ↦ Fin s) (fun j i ↦ y j i • Pi.single i 1)).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    refine (A.map_smul_univ (fun j ↦ y j (i j)) (fun j ↦ Pi.single (i j) 1)).trans ?_
    simp only [RingHom.id_apply, smul_eq_mul, B, y, mul_comm]
  have evalP {q : ℕ} (P : TestPolynomial q d s) (x : Input d s) :
      test P (supp x) = testValue P x := by
    unfold test testValue cubeEval
    apply congrArg (fun f ↦ MvPolynomial.eval f P)
    funext i
    cases h : x i.1 i.2 <;> simp [supp, bit, Function.uncurry, h]
  have isTest {q : ℕ} {P : TestPolynomial q d s}
      (h : P.totalDegree ≤ dP ∧ test P ∅ ≠ 0) : IsTest dP P := by
    exact ⟨h.1, by simpa [test, Pi.zero_def] using h.2⟩
  constructor
  · intro p' hp' hne P hP h₀ hs
    obtain ⟨suff, ht⟩ := oneSecondaryTest p p' d dP hp hp' hne.symm hd
    obtain ⟨x, hx, hx'⟩ := suff s (ht.trans hs) B P hA (isTest ⟨hP, h₀⟩)
    exact ⟨supp x, by rwa [evalA], by rwa [evalP]⟩
  · intro l q hdist hq P hP hs
    let idx (j : ℕ) : Fin (l+1) := ⟨(j - 2) % (l+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    have hi (i : Fin (l+1)) : idx (i.val + 2) = i := by
      ext
      simp [idx, Nat.mod_eq_of_lt i.isLt]
    have hj (j : ℕ) (hj : j ∈ Set.Icc 2 (l+2)) : (idx j).val + 2 = j := by
      obtain ⟨h₁, h₂⟩ := hj
      simp [idx, Nat.mod_eq_of_lt (show j - 2 < l+1 by omega), Nat.sub_add_cancel h₁]
    have hsize := multilinearFormsAgainstATest_aux_bound (dP := dP) hp hd q
      (fun j ↦ q (idx j)) (fun i ↦ congrArg q (hi i)) hq
    obtain ⟨x, hx, hx'⟩ := secondaryTestsOverSeveralPrimes p (l+2) d dP s hp (by omega)
      hd (fun j ↦ q (idx j)) (fun j _ ↦ hq (idx j))
      (fun i hi' j hj' h ↦ (hj i hi').symm.trans
        ((congrArg (fun a : Fin (l+1) ↦ a.val + 2) (hdist h)).trans (hj j hj')))
      (hsize.trans hs) B hA (fun j ↦ P (idx j)) (fun j _ ↦ isTest (hP (idx j)))
    refine ⟨supp x, by rwa [evalA], fun i ↦ ?_⟩
    rw [evalP]
    have hh : ∀ a, a = i → testValue (P a) x ≠ 0 → testValue (P i) x ≠ 0 :=
      fun a he ↦ he ▸ id
    exact hh _ (hi i) (hx' _ ⟨by omega, by omega⟩)

end GroupOptimization.DeltaModularIP
end
