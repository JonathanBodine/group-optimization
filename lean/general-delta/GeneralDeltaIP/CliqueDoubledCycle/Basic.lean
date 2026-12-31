import GeneralDeltaChallenges.CliqueDoubles
import GeneralDeltaIP.CliqueRepeated.Path

/-! # Cyclic differences and prescribing potentials on disjoint families -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Doubling

open Finset Matrix Function Relations
open scoped Classical

variable {m k n : ℕ}

theorem constant (even : Even m) (b : ZMod 2) : (∑ _ : Fin m, b) = 0 := by
  rw [sum_const, card_univ, Fintype.card_fin]
  obtain ⟨d,eq⟩ := even
  rw [eq,add_smul,CharTwo.add_self_eq_zero]

theorem cyclic (pos : 1 ≤ m) (even : Even m) :
    ∃ next : Fin m → Fin m,
      (∀ (f : Bits (Fin m)) (b : ZMod 2), ∑ i, (f i + f (next i) + b) = 0) ∧
      ∀ (v : Bits (Fin m)), ∑ i, v i = 0 → ∀ b : ZMod 2,
        ∃ f : Bits (Fin m), ∀ i, f i + f (next i) + b = v i := by
  cases m with
  | zero => omega
  | succ m =>
    let next : Fin (m+1) → Fin (m+1) := Fin.lastCases 0 (fun i ↦ i.succ)
    have sum (f : Bits (Fin (m+1))) : ∑ i, (f i + f (next i)) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [next,Fin.lastCases_castSucc,Fin.lastCases_last]
      rw [← Translates.telescope f,add_comm (f (Fin.last m)),CharTwo.add_self_eq_zero]
    refine ⟨next,fun f b ↦ ?_,?_⟩
    · rw [sum_add_distrib,sum,constant even,add_zero]
    intro v hv b
    let w := fun i ↦ v i + b
    have total : ∑ i, w i = 0 := by
      simp only [w,sum_add_distrib,hv,constant even,zero_add]
    obtain ⟨f,read⟩ := Translates.prefixes (fun i : Fin m ↦ w i.castSucc)
    have all (i) : f i + f (next i) = w i := by
      cases i using Fin.lastCases with
      | cast i => simpa only [next,Fin.lastCases_castSucc] using read i
      | last =>
        rw [Fin.sum_univ_castSucc] at total
        simp_rw [← read] at total
        rw [← Translates.telescope f] at total
        simp only [next,Fin.lastCases_last]
        exact (by decide : ∀ a b c : ZMod 2, a + b + c = 0 → b + a = c) _ _ _ total
    refine ⟨f,fun i ↦ ?_⟩
    rw [all]
    exact (by decide : ∀ a b : ZMod 2, a + b + b = a) _ _

theorem choose_bit {a d : Bits (Fin k)} (ne : a ≠ d) (t : ZMod 2) :
    ∃ u, a ⬝ᵥ u + d ⬝ᵥ u = t := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  refine ⟨Pi.single i t,?_⟩
  rw [dotProduct_single,dotProduct_single]
  exact (by decide : ∀ a b t : ZMod 2, a ≠ b → a*t+b*t = t) _ _ _ hi

theorem prescribe (A B : Fin m ↪ Fin n) (dis : ∀ i j, A i ≠ B j)
    (a b : Fin m → Bool → ZMod 2) :
    ∃ p : Bits (Node n), (∀ i j, p (A i,j) = a i j) ∧ ∀ i j, p (B i,j) = b i j := by
  refine ⟨fun z ↦ if z.1 ∈ Set.range A then extend A a 0 z.1 z.2
    else extend B b 0 z.1 z.2,?_,?_⟩
  · intro i j
    simp only [Set.mem_range_self,ite_true,A.injective.extend_apply]
  · intro i j
    have out : B i ∉ Set.range A := by
      rintro ⟨l,eq⟩
      exact dis l i eq
    simp only [ite_eq_right out,B.injective.extend_apply]

end GroupOptimization.GeneralDeltaIP.Clique.Doubling
