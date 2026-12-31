import GeneralDeltaIP.FlowEquality.WickBasic

/-! # Alternation and elementary changes of the test list -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Wick

variable {V K : Type} [Field K] {B : V → V → K}

private def Alternates (F : List V → K) : Prop :=
  ∀ (L : List V) (x y : V) (M : List V), F (L ++ x :: y :: M) = -F (L ++ y :: x :: M)

private theorem contract_neg (f : V → K) (F : List V → K) (L : List V) :
    contract f (fun T ↦ -F T) L = -contract f F L := by
  induction L generalizing F with
  | nil => simp [contract]
  | cons x L ih =>
    simp only [contract]
    rw [ih (fun T ↦ F (x :: T))]
    ring

private theorem contracted (f : V → K) {F : List V → K} (alt : Alternates F) :
    Alternates (contract f F) := by
  intro L x y M
  induction L generalizing F with
  | nil =>
    have eq : (fun T ↦ F (x :: y :: T)) = (fun T ↦ -F (y :: x :: T)) :=
      funext fun T ↦ alt [] x y T
    simp only [List.nil_append,contract]
    rw [eq,contract_neg]
    ring
  | cons a L ih =>
    have next : Alternates (fun T ↦ F (a :: T)) := fun R ↦ alt (a :: R)
    simp only [List.cons_append,contract]
    rw [ih next,alt L x y M]
    ring

private theorem expand_swap (sk : Skew B) (n : ℕ) : Alternates (expand B n) := by
  induction n with
  | zero =>
    intro L x y M
    cases L <;> simp [expand]
  | succ n ih =>
    intro L x y M
    cases L with
    | cons a L => exact contracted (B a) ih L x y M
    | nil =>
      have pair : ∀ (u : V), (fun T ↦ expand B n (u :: T)) =
          (if n = 0 then fun _ ↦ 0 else contract (B u) (expand B (n-1))) := by
        intro u
        cases n <;> simp [expand]
      simp only [List.nil_append,expand,contract]
      rw [sk x y,pair y,pair x]
      split
      · have zero (f : V → K) : contract f (fun _ ↦ 0) M = 0 := by
          induction M with
          | nil => rfl
          | cons a M ih => rw [contract,ih]; ring
        rw [zero,zero]
        ring
      linear_combination -anticommute (B x) (B y) (expand B (n-1)) M

theorem swap (sk : Skew B) (L : List V) (x y : V) (M : List V) :
    pf B (L ++ x :: y :: M) = -pf B (L ++ y :: x :: M) := by
  unfold pf
  rw [expand_swap sk _ L x y M]
  simp

theorem shift (sk : Skew B) (x : V) (L M : List V) :
    pf B (L ++ x :: M) = (-1 : K)^L.length * pf B (x :: (L ++ M)) := by
  have go (N : List V) (x : V) (L M : List V) :
        pf B (N ++ L ++ x :: M) = (-1 : K)^L.length * pf B (N ++ x :: (L ++ M)) := by
    induction L generalizing N with
    | nil => simp
    | cons z L ih =>
      rw [show N ++ z :: L = (N ++ [z]) ++ L by simp,ih]
      simp only [List.append_assoc,List.singleton_append]
      rw [swap sk N z x _]
      simp [pow_succ]
  exact go [] _ L _

end GroupOptimization.GeneralDeltaIP.Flow.Wick
