import GeneralDeltaChallenges.Paper5Penalties
import GeneralDeltaIP.Paper5.Reward

/-! # Theorem 5.8 under Paper I's default-label convention

Once a zero-cost default can be chosen by local pattern, the existing
finite-group polynomial transversal applies directly to the sum of defaults.
It does not require an uncrossing hypothesis.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

variable {V J G : Type} [DecidableEq V] [AddCommGroup G]

def byPattern (T : Terms V G J) (j : J) (X : Finset V) : G :=
  if X = ∅ then 0 else
    if h : ∃ a, T.cost j X a 0 then h.choose else 0

def defaultLabel (T : Terms V G J) (j : J) (X : Finset V) : G :=
  byPattern T j (X ∩ T.U j)

theorem defaultFree [Fintype J] {T : Terms V G J} {L : Finset (Finset V)}
    {k : ℕ} {F : Finset V → ℝ} {Z : Set G} (valid : Tables k L F Z T)
    (free : Defaults L T) {X : Finset V} (hx : X ∈ L) (j : J) :
    T.pay j X (defaultLabel T j X) 0 := by
  unfold defaultLabel byPattern Terms.pay
  by_cases e : X ∩ T.U j = ∅
  · simpa [e,Terms.pay] using valid.empty j
  have h : ∃ a, T.cost j (X ∩ T.U j) a 0 := free j X hx
  rw [ite_eq_right e,dite_eq_left h]
  exact h.choose_spec

theorem defaultTransversal : DefaultTransversal := by
  intro g k _ _
  obtain ⟨t,law⟩ := realHit (g := g) (d := k)
  refine ⟨t,?_⟩
  intro G V J _ _ _ _ _ L F Z T size valid hyp
  let a (X : Finset V) := ∑ j, defaultLabel T j X
  have low : Degree k a := by
    apply Degree.sum (f := defaultLabel T)
    intro j _
    apply localDegree (T.U j) _ (valid.size j)
    intro X Y e
    have eq : X ∩ T.U j = Y ∩ T.U j := by
      ext v
      by_cases m : v ∈ T.U j
      · simp [m,e v m]
      simp [m]
    unfold defaultLabel
    simp only [eq]
  apply law size.le valid.reward low
  intro X hx pos eq
  have base : a ∅ = 0 := by simp [a,defaultLabel,byPattern]
  have h := valid.block X hx (fun j ↦ defaultLabel T j X) (fun _ ↦ 0)
    (defaultFree valid (hyp rfl) hx) (by change a X ∈ Z; rw [eq,base]; exact valid.forbidden)
  exact not_le.mpr pos (by simpa using h)

end GroupOptimization.GeneralDeltaIP.Paper.S5
