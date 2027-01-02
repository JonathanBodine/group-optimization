import TrimodularIP.Timing.RowsCode
import TrimodularIP.Timing.Widths

/-!
The short input and reply of the single call.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical



variable {m n r e : ℕ}
    {S : Strip (Fin m) n} {p : Fin r → Fin m} {w : Vec ℤ n}

/-- A bound in terms of any certified bit budget for the compressed costs.
The mathematical existence witness has the sharper bound in `query_width`. -/
theorem packed_width
    (hm : ∀ i j, |S.M i j| ≤ 3) (hl : ∀ i, |S.l i| ≤ 6*(n:ℤ))
    (hw : ∀ j, (w j).natAbs ≤ 2 ^ e) :
    ((ordered S p).encoded (Strip.pad r w)).width ≤ (e + 6*n + 3) + 3 := by
  have he := Nat.lt_two_pow_self (n := e + 6*n + 3)
  refine width_bound ?_ ?_ ?_
  · intro i j
    change (splitMatrix S.M p (finSumFinEquiv.symm i) j).natAbs ≤ _
    have hh := entries S.M hm p (finSumFinEquiv.symm i) j
    rw [← Int.natCast_natAbs] at hh
    omega
  · intro i
    suffices ∀ j, ((S.box p).a j).natAbs ≤ 2 ^ (e + 6*n + 3) from this (finSumFinEquiv.symm i)
    rintro (j|j)
    · have h := hl j
      rw [← Int.natCast_natAbs] at h
      simp only [Strip.box,Sum.elim_inl,Pi.neg_apply,Int.natAbs_neg]
      omega
    simp [Strip.box]
  · intro j
    induction j using Fin.addCases with
    | left j =>
      simp only [Strip.pad,Fin.append_left]
      exact (hw j).trans (Nat.pow_le_pow_right (by decide) (by omega))
    | right j => simp [Strip.pad]

def vectorReply {n : ℕ} : Option (Vec ℤ n) → Value
  | none => noResult
  | some x => withResult (.integerVector x)

theorem unpack_reply {out : Value}
    (h : (ordered S p).reply (Strip.pad r w) out) :
    ∃ o, out = vectorReply o ∧ (S.box p).Optimum (Strip.pad r w) o := by
  rcases h with ⟨ho,hn⟩|⟨x,ho,hx⟩
  · exact ⟨none,ho,(ordered_solution S p w _).mp hn⟩
  exact ⟨some x,ho,(ordered_solution S p w _).mp hx⟩

end GroupOptimization.TrimodularIP.Short.Translation
