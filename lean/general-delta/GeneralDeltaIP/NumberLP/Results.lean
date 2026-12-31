import GeneralDeltaIP.NumberLP.Tables
import GeneralDeltaIP.CertifiedLP.Results
import TrimodularIP.SearchCode.Binary

/-! # Calling the integer LP routine on numbered rows and columns

The right-hand side and objective give separate bounds on both dimensions,
including when an empty matrix would hide the column count.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.NumberLP

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Program TrimodularIP.Margin

theorem solve {Ω : Type} {src : Ω → Value} {I J : Ω → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (L : ∀ i, Numbering (I i)) (R : ∀ i, Numbering (J i))
    (P : ∀ i, FiniteLP.Problem (I i) (J i)) (B : ℕ)
    (arg : Binary src (fun i ↦ ((P i).reindex (L i).e (R i).e).input))
    (small : ∀ i, (P i).Small B) (ok : ∀ i, (P i).Ok) :
    ∃ Z : ∀ i, FiniteLP.Witness (I i) (J i), (∀ i, (P i).Cert (Z i)) ∧
      Binary src (fun i ↦ Value.pair (.pair (.rat (Z i).p) ((R i).weights (Z i).x))
        (.pair (.rat (Z i).q) ((L i).weights (Z i).y))) := by
  obtain ⟨q,d,e,run⟩ := FiniteLP.program B
  have dim := (indexBound arg.snd.snd.fst.len).add (indexBound arg.snd.snd.snd.len)
  obtain ⟨out,code,reply⟩ := subroutine (q := q) (d := d) (e := e) arg dim fun i ↦
    run ((P i).reindex (L i).e (R i).e) (fun r c ↦ small i ((L i).e r) ((R i).e c))
      ((ok i).reindex (L i).e (R i).e)
  choose z cert he using reply
  refine ⟨fun i ↦ (z i).reindex (L i).e (R i).e,
    fun i ↦ FiniteLP.Problem.unindex _ _ (cert i), actCongr code ?_⟩
  intro i
  simp [he, FiniteLP.Witness.output, FiniteLP.Witness.reindex, Numbering.weights]

end GroupOptimization.GeneralDeltaIP.Stable.NumberLP
