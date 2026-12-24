import TrimodularIP.Caps.AtMost
import TrimodularIP.Sites.CommonPoint

/-! # The five-site cap bound conditional on Claim 7.F -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}

variable {μ : Fin n → ℝ} {d : ℕ}

theorem globalOverlap (G : Global h μ) : Overlap D F I (overlapBound 234) := by
  obtain ⟨Y,_,hy,hb,hm⟩ := G.scaled
  exact fun _ hc ↦ overlap h (ray_exclusion h.rows G.excludes) rfl hm
    (fun i ↦ (hy i).1) (fun a ↦ hb (.inr a)) hc

def fiveThreshold (d : ℕ) := max 1 (max (2*d) (6 * centerSize d (max (d+1) 10)))

theorem fiveOfOverlap (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hc : Complete h) (hf : FourLeaves h) (ho : Overlap D F I d)
    (hs : fiveThreshold d < I.card) : HasFive h := by
  rw [fiveThreshold,max_lt_iff,max_lt_iff] at hs
  by_contra hn
  obtain ⟨S,ht,hm⟩ := largeHit h hc hs.1 hs.2.2
  obtain ⟨p,A,a,b,hp⟩ := centers h ho (throughThree h hx hc hs.1 hf hn) ht hm
  exact hp.impossible hx ho (noTwoCover ho hs.2.1)
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) (le_max_right _ _)

theorem massLeCard (G : Global h μ) : wt D I μ ≤ I.card := by
  rw [wt_eval]
  simpa using (sum_le_sum (s := I) (g := fun _ ↦ (1:ℝ))
    (fun i _ ↦ (G.common.feasible.1 i).2))

theorem fiveOfFourLeaves (G : Global h μ) (hc : Complete h) (hf : FourLeaves h)
    (hw : (fiveThreshold (overlapBound 234) : ℝ) < wt D I μ) : HasFive h := by
  exact fiveOfOverlap h G.excludes hc hf (globalOverlap G)
    (by exact_mod_cast hw.trans_le (massLeCard G))

end GroupOptimization.TrimodularIP.Caps
