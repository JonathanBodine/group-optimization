import GeneralDeltaIP.AstraSystems.Family
import GeneralDeltaIP.AstraSystems.Diagonal

/-! # Lemma 3.3. Signed packing over disjoint copies and the relabelled projections. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open Approx


variable {n : ℕ}

namespace Bundle

variable {S T : Bundle n} {P Q : Factor n} {out : Fin n → Value}


theorem Good.packing (g : Good out S) : S.packing (∑ P ∈ S, P.q) := by
  intro r v pair bad
  have fails (j : Fin r) := not_forall.mp (bad j)
  choose owner hz using fails
  have into : Set.MapsTo owner (↑(univ : Finset (Fin r))) (↑S.attach) := fun j _ ↦ mem_attach _ _
  have eq := card_eq_sum_card_fiberwise into
  rw [card_univ,Fintype.card_fin] at eq
  rw [eq,← sum_attach S Factor.q]
  refine sum_le_sum fun P _ ↦ ?_
  let J := univ.filter (fun j ↦ owner j = P)
  let e := J.orderEmbOfFin rfl
  let B (i : Fin J.card) := univ.filter fun t ↦ (⟨P,t⟩ : S.Vertex) ∈ v (e i)
  apply (g.legal _ P.property).2.2.2.2 B
  · intro i j ne
    exact disjoint_left.mpr fun t a b ↦ disjoint_left.mp (pair (e.injective.ne ne))
      (mem_filter.mp a).2 (mem_filter.mp b).2
  intro i
  have h := hz (e i)
  rw [(mem_filter.mp (J.orderEmbOfFin_mem rfl i)).2] at h
  exact h

theorem Good.labels (g : Good out S) :
    Injective S.label ∧ Set.range S.label = ↑S.support := by
  have pos (P : ↥S) (i : Fin P.val.m) : P.val.labels i ∈ P.val.carrier :=
    in_carrier.mpr ⟨_,rfl⟩
  constructor
  · rintro ⟨P,i⟩ ⟨Q,j⟩ h
    have eq : P.val.labels i = Q.val.labels j := h
    have eqp : P = Q := Subtype.ext (g.disj _ P.property _ Q.property _
      (pos P i) (eq.symm ▸ pos Q j))
    subst Q
    rw [(g.legal _ P.property).2.1.injective eq]
  ext i
  constructor
  · rintro ⟨⟨P,j⟩,rfl⟩
    exact subset P.property (pos P j)
  intro h
  obtain ⟨P,hP,v⟩ := in_support.mp h
  obtain ⟨j,rfl⟩ := in_carrier.mp v
  exact ⟨⟨⟨P,hP⟩,j⟩,rfl⟩

theorem Good.select (g : Good out S) (b : Bool) : Good out (S.side b) :=
  ⟨fun _ h ↦ g.legal _ (mem_filter.mp h).1,fun _ h _ k ↦
    g.disj _ (mem_filter.mp h).1 _ (mem_filter.mp k).1,
    fun _ h ↦ g.record _ (mem_filter.mp h).1⟩

theorem Good.outside (g : Good out S) {b : Bool} (hP : P ∈ S) (h : P.p ≠ b) :
    Disjoint P.carrier (S.side b).support := by
  refine disjoint_left.mpr fun i hi hs ↦ ?_
  obtain ⟨Q,hQ,hj⟩ := in_support.mp hs
  obtain ⟨m,z⟩ := mem_filter.mp hQ
  exact h ((g.disj _ hP _ m i hi hj) ▸ z)

end Bundle

end GroupOptimization.GeneralDeltaIP.Astra.Systems
