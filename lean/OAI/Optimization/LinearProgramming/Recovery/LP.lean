import OAI.Optimization.LinearProgramming.Recovery.Matrix
import OAI.Optimization.LinearProgramming.Recovery.Slack

/-! The oracle reduction in §2. The output is a vector computed by the algorithm. On the
dual side, sparsity is proved for this very vector, using uniqueness on the recovered line. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery

open Matrix Presentation
open scoped Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m d : ℕ}

def primalPresentation (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) := fromColumns (slackColumns A b)

def dualPresentation (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) := fromKernel (slackColumns A b)ᵀ

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mem_dualPresentation (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (w : Fin (m+1) → K) :
    w ∈ (dualPresentation A b).denote ↔ Aᵀ *ᵥ Fin.tail w = 0 ∧ b ⬝ᵥ Fin.tail w = -w 0 := by
  rw [dualPresentation,transpose_kernel,denote_columns,slackColumns_range]
  simpa using Farkas.slack_orthogonal_iff A b (w 0) (Fin.tail w)

theorem decodePrimal (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (w : Fin (m+1) → K)
    (hw : w ∈ (primalPresentation A b).denote) (hn : 0 ≤ w) (hi : w 0 = 1) :
    ∃ x, Elimination.solve A (b - Fin.tail w) = some x ∧ A *ᵥ x ≤ b := by
  rw [primalPresentation,denote_columns,slackColumns_range] at hw
  obtain ⟨⟨β,u⟩,hu⟩ := hw
  have hβ : β = 1 := (congrFun hu 0).trans hi
  have hAu : A *ᵥ u = b - Fin.tail w := by
    funext j
    have he := congrFun hu j.succ
    change β * b j - (A *ᵥ u) j = w j.succ at he
    change (A *ᵥ u) j = b j - w j.succ
    rw [hβ, one_mul] at he
    linarith only [he]
  obtain ⟨x,hx⟩ := Elimination.solve_complete _ _ ⟨u,hAu⟩
  refine ⟨x,hx,?_⟩
  rw [Elimination.solve_sound _ _ _ hx]
  exact fun j => sub_le_self _ (hn j.succ)

/-- Every normalized multiplier supported inside the returned one represents the same point
of the restricted line. This gives sparsity and minimality for the vector actually returned. -/
theorem sameNormalizedMultiplier (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (w : Fin (m+1) → K)
    (S : Finset (Fin (m+1))) (hw : w ∈ (dualPresentation A b).denote) (hi : w 0 = 1)
    (hz : ∀ j, j ∉ S → w j = 0)
    (hrank : Module.finrank K ((dualPresentation A b).restrict S).denote = 1)
    (z : Fin m → K) (hAz : Aᵀ *ᵥ z = 0) (hbz : b ⬝ᵥ z = -1)
    (hs : Function.support z ⊆ Function.support (Fin.tail w)) : Fin.tail w = z := by
  let z' : Fin (m+1) → K := Fin.cons 1 z
  have hwS := (restrict_spec (dualPresentation A b) S w).mpr ⟨hw,hz⟩
  have hz'S : z' ∈ ((dualPresentation A b).restrict S).denote := by
    apply (restrict_spec _ _ _).mpr
    constructor
    · exact (mem_dualPresentation A b z').mpr (by simpa [z'] using And.intro hAz hbz)
    · intro j
      refine Fin.cases ?_ (fun k hk => ?_) j
      · intro h0
        exact False.elim (one_ne_zero (α := K) (hi.symm.trans (hz 0 h0)))
      · change z k = 0
        by_contra hnon
        exact hs hnon (hz k.succ hk)
  have him : w = z' := marked_line_unique _ 0 hrank hwS hz'S hi rfl
  rw [him]
  funext j
  rfl

theorem decodeDual (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (w : Fin (m+1) → K)
    (S : Finset (Fin (m+1))) (hw : w ∈ (dualPresentation A b).denote) (hn : 0 ≤ w) (hi : w 0 = 1)
    (hz : ∀ j, j ∉ S → w j = 0)
    (hrank : Module.finrank K ((dualPresentation A b).restrict S).denote = 1) :
    0 ≤ Fin.tail w ∧ Aᵀ *ᵥ Fin.tail w = 0 ∧ b ⬝ᵥ Fin.tail w = -1 ∧
      (Finset.univ.filter fun j => Fin.tail w j ≠ 0).card ≤ A.rank + 1 := by
  obtain ⟨hA,hb⟩ := (mem_dualPresentation A b w).mp hw
  rw [hi] at hb
  have hy : 0 ≤ Fin.tail w := fun j => hn j.succ
  refine ⟨hy,hA,hb,?_⟩
  obtain ⟨z,_,hAz,hbz,hcard,hs⟩ := Farkas.sparse_certificate_supported A b (Fin.tail w) hy hA
    (hb.trans_lt neg_one_lt_zero)
  have ht := sameNormalizedMultiplier A b w S hw hi hz hrank z hAz hbz hs
  simpa [ht] using hcard

end Recovery
end LinearProgramming
end Optimization
end OAI
