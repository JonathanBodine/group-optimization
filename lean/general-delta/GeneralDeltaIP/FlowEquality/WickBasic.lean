import GeneralDeltaChallenges.FlowEqualityWick
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Laplace expansion for lists, including singular matrices -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Wick

variable {V K : Type} [Field K] {B : V → V → K} {n m : ℕ}

theorem contract_congr (f : V → K) {F G : List V → K} (L : List V)
    (eq : ∀ M : List V, M.length < L.length → M ⊆ L → F M = G M) :
    contract f F L = contract f G L := by
  induction L generalizing F G with
  | nil => rfl
  | cons x L ih =>
    rw [contract,contract,eq L (by simp) (List.subset_cons_self _ _)]
    exact congrArg (_ - ·) (ih fun M lt sub ↦
      eq _ (by simpa using lt) (List.cons_subset_cons _ sub))

theorem contract_right (f : V → K) (F G : List V → K) (c : K) (L : List V) :
    contract f (fun T ↦ c * F T - G T) L =
      c * contract f F L - contract f G L := by
  induction L generalizing F G with
  | nil => simp [contract]
  | cons x L ih =>
    simp only [contract]
    rw [ih (fun T ↦ F (x :: T)) (fun T ↦ G (x :: T))]
    ring

theorem contract_left (f g : V → K) (F : List V → K) (c : K) (L : List V) :
    contract (fun x ↦ f x + c * g x) F L =
      contract f F L + c * contract g F L := by
  induction L generalizing F with
  | nil => simp [contract]
  | cons x L ih =>
    simp only [contract]
    rw [ih]
    ring

theorem anticommute (f g : V → K) (F : List V → K) (L : List V) :
    contract f (contract g F) L + contract g (contract f F) L = 0 := by
  induction L generalizing F with
  | nil => simp [contract]
  | cons x L ih =>
    simp only [contract]
    rw [contract_right,contract_right]
    linear_combination ih (fun M ↦ F (x :: M))

theorem stable {L : List V} (hn : L.length ≤ n) (hm : L.length ≤ m) :
    expand B n L = expand B m L := by
  induction n generalizing L m with
  | zero =>
    cases L <;> cases m <;> simp_all [expand]
  | succ n ih =>
    cases m with
    | zero => cases L <;> simp_all [expand]
    | succ m =>
      cases L with
      | nil => rfl
      | cons x L =>
        rw [expand,expand]
        apply contract_congr
        intro M lt _
        simp only [List.length_cons] at hn hm
        exact ih (by omega) (by omega)

@[simp] theorem pf_nil (B : V → V → K) : pf B [] = 1 := rfl

theorem pf_cons (B : V → V → K) (x : V) (L : List V) :
    pf B (x :: L) = contract (B x) (pf B) L := by
  rw [pf,List.length_cons,expand]
  exact contract_congr _ _ fun M lt _ ↦ stable lt.le le_rfl

theorem contract_zero (f : V → K) (F : List V → K) (L : List V)
    (zero : ∀ x ∈ L, f x = 0) : contract f F L = 0 := by
  induction L generalizing F with
  | nil => rfl
  | cons x L ih =>
    rw [contract,zero x (by simp),ih _ (fun y hy ↦ zero y (List.mem_cons_of_mem _ hy))]
    ring

private theorem factor (f : V → K) (F G : List V → K) (L M : List V) (c : K)
    (zero : ∀ x ∈ M, f x = 0)
    (eq : ∀ T : List V, T.length ≤ L.length → T ⊆ L → F (T ++ M) = G T * c) :
    contract f F (L ++ M) = contract f G L * c := by
  induction L generalizing F G with
  | nil => simp [contract_zero f F M zero,contract]
  | cons x L ih =>
    rw [List.cons_append,contract,contract,eq L (by simp) (List.subset_cons_self _ _)]
    rw [ih (fun T ↦ F (x :: T)) (fun T ↦ G (x :: T))
      (fun T le sub ↦ eq (x :: T) (by simpa using le) (List.cons_subset_cons _ sub))]
    ring

theorem wickProduct : WickProduct := by
  intro K V _ B L M orth
  induction L using (measure List.length).wf.induction with
  | h L ih =>
    cases L with
    | nil => simp
    | cons x L =>
      rw [List.cons_append,pf_cons,pf_cons B x L]
      refine factor _ _ _ _ _ _ (orth x (by simp)) ?_
      intro T le sub
      exact ih T (show T.length < (x :: L).length by simpa using le)
        (fun y hy ↦ orth y (List.mem_cons_of_mem _ (sub hy)))

end GroupOptimization.GeneralDeltaIP.Flow.Wick
