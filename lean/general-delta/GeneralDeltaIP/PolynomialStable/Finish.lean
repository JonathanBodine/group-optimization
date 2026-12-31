import GeneralDeltaIP.PolynomialStable.Table
import GeneralDeltaIP.PolynomialDeck.Results

/-! # Competitors of equal polynomial value -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Polynomial

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open TrimodularIP.Program GroupConstrainedIP.Certificates
open Labelled (agrees matchesPrice succeeds sound extend)
open PolyHit

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ} {r g d : ℕ}

theorem finish : Finish := by
  intro n m g d G A L w a b test finds reply
  obtain ⟨l,t,size,deg,law⟩ := test
  refine ⟨reply.1,?_⟩
  intro Y hy
  let B := A.powerset.filter (accepts G A L)
  have mem (T) : T ∈ B ↔ accepts G A L T := by
    unfold B
    rw [mem_filter, mem_powerset]
    exact ⟨And.right, fun h ↦ ⟨h.1,h⟩⟩
  have ne : B.Nonempty := ⟨Y, (mem _).mpr hy⟩
  obtain ⟨S, hs, opt⟩ := exists_max_image B (fun T ↦ ∑ i ∈ T, tilt w i) ne
  have ok := (mem S).mp hs
  have best : wins G A (tilt w) l S := by
    refine ⟨ok.1,ok.2.1,?_⟩
    intro T sub ind eq
    exact opt T ((mem T).mpr ⟨sub,ind,(law _).mpr (eq.trans ((law _).mp ok.2.2))⟩)
  have le : (∑ i ∈ Y, w i) ≤ ∑ i ∈ S, w i :=
    le_of_not_gt fun gt ↦ (opt Y ((mem _).mpr hy)).not_gt ((perturbWeights w S Y).2 gt)
  have win := reply.2 S ok (finds l S size deg best)
  exact ⟨win.1,le.trans win.2⟩

theorem directCode {S : ∀ i, Finset (Fin (n i))}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (ht : Tests src L) (identity : Binary src src) (set : Binary src (fun i ↦ (Numbering.fin (n i)).bits (S i))) :
    ∃ a : ∀ i, Reply (Fin (n i)),
      (∀ i, valid (G i) (A i) (L i) (a i) ∧
        (accepts (G i) (A i) (L i) (S i) → succeeds (w i) (a i) (S i))) ∧
      Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))) := by
  refine ⟨fun i ↦ ⟨accepts (G i) (A i) (L i) (S i), S i⟩,
    fun _ ↦ ⟨id,fun h ↦ ⟨h,le_rfl⟩⟩,?_⟩
  have key := ht.apply id identity (X := S) set
  refine Binary.map arg.fst (arg.pair (set.pair key)) fun _ h ↦ ?_
  exact (((subsetCode h.snd.fst h.fst.snd.snd.fst).conj
    ((independentCode h.fst.snd.fst h.snd.fst).conj h.snd.snd)).iff
      (B := fun i => accepts (G i) (A i) (L i) (S i)) fun _ => Iff.rfl).both h.snd.fst

end GroupOptimization.GeneralDeltaIP.Stable.Polynomial
