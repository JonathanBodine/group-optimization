import GeneralDeltaIP.AstraPricing.Record
import GeneralDeltaIP.AstraPricing.Decode

/-! # Termination and a global bound on calls, tests and arithmetic work -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

namespace Job

variable {k : ℕ} {J : Job k} {X : J.Family} {m : ℕ} {A : Quote k} {x : J.Point}

def budget (J : Job k) (X : J.Family) (j d : ℕ) := 2 * (J.n + J.levels X + j + 2)^d + 1

theorem step_cost {j d : ℕ} {xs : List J.Point} (h : J.Record X xs) (l : m ≤ j) :
    J.charge d m xs ≤ J.budget X j d := by
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (length_le h) _) l) _) _)) _

theorem search (d : ℕ) (h : J.inside X) {M : ℕ} (b : J.mixture (J.filter X M) J.profit)
    (test : J.Point → Bool) (ht : ∀ x ∈ X, test x = true)
    (check : Bool) (ct : 1 < M → ∀ x, test x = true → x ∈ X)
    (oracle : J.Oracle) (o : ∀ i m a, 1 ≤ m → m ≤ M → J.best (J.filter X m) a (oracle i m a))
    (i m : ℕ) (xs : List J.Point) (state : J.Record X xs) (hm : 1 ≤ m) (le : m ≤ M) :
    ∃ j A calls tests work,
      J.Play J.policy oracle test check d i m xs j A calls tests work ∧
      J.certificate X j A.value A.vec ∧ J.solves X (J.result A) ∧
      m ≤ j ∧ j ≤ M ∧ (∀ u, m ≤ u → u < j → ¬J.admits X u) ∧
      calls + xs.length + m ≤ J.levels X + j + 1 ∧ tests + m ≤ j + 1 ∧
      (check = false → tests = 0) ∧ work ≤ calls * J.budget X j d := by
  generalize eq : J.levels X + M - (xs.length + m) = a
  induction a using Nat.strong_induction_on generalizing i m xs with
  | ind a ih =>
    let P := J.policy m xs
    let ans := oracle i m (J.ask P)
    have best := o i m (J.ask P) hm le
    have len := length_le state
    by_cases v : J.violation P ans
    · obtain ⟨x,ex,v⟩ := v
      have k : J.best (J.filter X m) (J.ask P) (some x) := ex ▸ best
      have more := add_level state k v
      have b := length_le more
      have lt : J.levels X + M - ((x :: xs).length + m) < a := by
        simp only [List.length_cons] at b ⊢
        omega
      obtain ⟨j,A,c,t,w,r,p,s,l,u,z,f,g,h0,cost⟩ :=
        ih _ lt (i+1) m (x :: xs) more hm le rfl
      refine ⟨j,A,c+1,t,_,.add ex v r,p,s,l,u,z,?_,g,h0,?_⟩
      · rw [List.length_cons] at f
        omega
      rw [Nat.add_mul,one_mul,add_comm _ (J.budget _ _ _)]
      exact Nat.add_le_add (step_cost state l) cost
    have cert := unviolated best v
    by_cases good : J.admits X m
    · have tight := intercept state cert good
      obtain ⟨endTest,sol⟩ := success h tight ht
      refine ⟨m,P,1,_,_,.finish v endTest,tight,sol,le_rfl,le,fun _ hj lt ↦
        (lt.not_ge hj).elim,by omega,?_,?_,?_⟩
      · split <;> omega
      · intro e
        simp [e]
      rw [one_mul]
      exact step_cost state le_rfl
    have ml : m < M := lt_of_le_of_ne le fun e ↦ good (e.symm ▸ dual h b)
    have neg := failed cert good (ct (hm.trans_lt ml))
    have lt : J.levels X + M - (xs.length + (m+1)) < a := by omega
    obtain ⟨j,A,c,t,w,r,p,s,l,u,z,f,g,h0,cost⟩ :=
      ih _ lt (i+1) (m+1) xs state (by omega) ml rfl
    refine ⟨j,A,c+1,_,_,.next v neg r,p,s,by omega,u,?_,by omega,?_,?_,?_⟩
    · intro a ha la
      rcases ha.eq_or_lt with rfl|e
      · exact good
      exact z _ e la
    · split <;> omega
    · intro e
      simp [e,h0 e]
    rw [Nat.add_mul,one_mul,add_comm _ (J.budget _ _ _)]
    exact Nat.add_le_add (step_cost state (by omega)) cost

end Job

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
