import GeneralDeltaIP.NumberLP.Results
import GeneralDeltaChallenges.StableCore

/-! # The lower, upper and ordered-pair blocks of the stable-set LP -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Relax.CoreCode

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}

def rows (n : ℕ) : Numbering (Row (Fin n)) :=
  let L := Numbering.fin n
  L.sum (L.sum (L.prod L))

theorem rowTable (f : ∀ i, Row (Fin (n i)) → Value)
    (size : SP E (fun i ↦ .idx (n i)))
    (lo : SP E (fun i ↦ .vec (n i) fun u ↦ f i (.inl u)))
    (hi : SP E (fun i ↦ .vec (n i) fun u ↦ f i (.inr (.inl u))))
    (grid : SP E (fun i ↦ .vec (n i) fun u ↦ .vec (n i) fun v ↦ f i (.inr (.inr (u,v))))) :
    SP E (fun i ↦ (rows (n i)).table (f i)) := by
  let L := fun i ↦ Numbering.fin (n i)
  let P := fun i ↦ (L i).prod (L i)
  refine NumberLP.sumTable L (fun i ↦ (L i).sum (P i)) f lo ?_
  refine NumberLP.sumTable L P (fun i a ↦ f i (.inr a)) hi ?_
  exact NumberLP.prodTable L L (fun i a ↦ f i (.inr (.inr a))) size grid

theorem unitCode {u v : ∀ i, Fin (n i)} (hu : SP E (fun i ↦ .idx (u i).val))
    (hv : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .rat (unit (u i) (v i) : ℚ)) := by
  refine ((hu.eqFin hv).ite (Run.oneQ E) (Run.zeroQ E)).congr fun i ↦ ?_
  by_cases eq : u i = v i <;> simp [unit, eq]

theorem memCode {u : ∀ i, Fin (n i)}
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (hu : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .bit (decide (u i ∈ A i))) :=
  (bits.get (i := u) hu).congr fun i ↦ by
    apply congrArg Value.bit
    apply congrArg (@decide (u i ∈ A i))
    exact Subsingleton.elim _ _

theorem activeCode {u v : ∀ i, Fin (n i)}
    (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (hu : SP E (fun i ↦ .idx (u i).val))
    (hv : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (active (G i) (A i) (u i) (v i)))) := by
  have edge := (graph.get (i := u) hu).get (i := v) hv
  exact ((memCode bits hu).conj ((memCode bits hv).conj edge)).iff fun _ ↦ Iff.rfl

end GroupOptimization.GeneralDeltaIP.Stable.Relax.CoreCode
