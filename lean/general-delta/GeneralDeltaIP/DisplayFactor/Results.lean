import GeneralDeltaChallenges.BasePricing
import GeneralDeltaIP.FactorTable.Results
import TrimodularIP.SearchCode.Compose

/-! # Pricing with a displayed equation space and a gain congruence

Pass the equation matrix, right-hand side and auxiliary display through
unchanged. Extending the group by the gain residues makes the feasible
set of the base instance exactly the relaxed fiber. The same code
therefore handles every box and objective in the query family.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

namespace DisplayFactor

variable {Ω : Type} {E : Encoding} {D R U g : ℕ}

def base (J : Task) (L : Labelling.{0} J.n) : Base :=
  ⟨J.n, J.h, J.T, J.f, L, J.extra⟩

theorem ready {J : Task} {L : Labelling.{0} J.n} (ext : J.Extends L)
    (hr : J.r ≤ R) (hs : J.S ≤ U) (good : Displayed E D g J) :
    (base J L).Ready E D (g * (max 1 U)^R) := by
  refine ⟨good.full, good.cap, ?_, good.display⟩
  change L.m ≤ _
  rw [ext.1]
  exact Nat.mul_le_mul good.order ((Nat.pow_le_pow_left (hs.trans (le_max_right 1 U)) J.r).trans
    (Nat.pow_le_pow_right (le_max_left 1 U) hr))

theorem optimal {J : Task} {L : Labelling.{0} J.n} (ext : J.Extends L)
    (I : Box J.n) (c : Fin J.n → ℤ) (out : Value) :
    (base J L).optimal I c out ↔ J.relaxed I c out := by
  have feasible (x : Fin J.n → ℤ) :
      (base J L).feasible I x ↔ J.fiber.Relaxed I J.S x :=
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ext.2 x
  simp only [Base.optimal, Task.relaxed, ← feasible]
  exact Iff.rfl

theorem encode {src : Ω → Value} {J : Ω → Task} {I : ∀ i, Box (J i).n}
    {c : ∀ i, Fin (J i).n → ℤ} {L : ∀ i, Labelling.{0} (J i).n}
    (arg : Binary src (fun i ↦ (J i).query (I i) (c i)))
    (table : Binary src (fun i ↦ (L i).input)) :
    Binary src (fun i ↦ (base (J i) (L i)).input (I i) (c i)) := by
  have sys := arg.fst.snd.snd.snd.snd
  exact arg.fst.fst.pair ((sys.fst.pair sys.snd.fst).pair (sys.snd.snd.pair (table.pair arg.snd)))

theorem call (price : BasePricing E D) (J : Ω → Task)
    (I : ∀ i, Box (J i).n) (c : ∀ i, Fin (J i).n → ℤ)
    (good : ∀ i, (J i).r ≤ R ∧ 0 < (J i).S ∧ (J i).S ≤ U ∧ Displayed E D g (J i)) :
    Procedure (fun i ↦ (J i).query (I i) (c i)) (fun i ↦ (J i).relaxed (I i) (c i)) := by
  let src := fun i ↦ (J i).query (I i) (c i)
  have arg : Binary src src := Binary.arg (fun i ↦ (J i).data)
    (fun i ↦ .pair (I i).input (.integerVector (c i)))
  let L := fun i ↦ FactorTable.extend (J i) (good i).2.1
  have ext : ∀ i, (J i).Extends (L i) := fun i ↦ FactorTable.correct _ _
  have table : Binary src (fun i ↦ (L i).input) :=
    FactorTable.program (J := J) R U (fun i ↦ (good i).1) (fun i ↦ (good i).2.1)
      (fun i ↦ (good i).2.2.1) arg.fst
  let A := fun i ↦ base (J i) (L i)
  obtain ⟨q, d, e, run⟩ := price (g * (max 1 U)^R)
  have solve : Procedure (fun i ↦ (A i).input (I i) (c i))
      (fun i ↦ (A i).optimal (I i) (c i)) :=
    ⟨q, d, e, fun i ↦ run (A i) (ready (ext i) (good i).1 (good i).2.2.1 (good i).2.2.2)
      (I i) (c i)⟩
  exact (solve.pre (encode (J := J) (I := I) (c := c) (L := L) arg table)).mono
    fun i out ↦ (optimal (ext i) (I i) (c i) out).mp

end DisplayFactor

theorem displayFactor : DisplayFactor := by
  intro E D price Ω J R U g good
  let Ξ := Σ i, Box (J i).n × (Fin (J i).n → ℤ)
  obtain ⟨q, d, e, solve⟩ := DisplayFactor.call price (fun i : Ξ ↦ J i.1)
    (fun i ↦ i.2.1) (fun i ↦ i.2.2) (fun i ↦ good i.1)
  exact ⟨q, d, e, fun i I c ↦ solve ⟨i, I, c⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
