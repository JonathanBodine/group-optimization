import GeneralDeltaIP.AstraMain.Uniform

/-! # Theorem 1.1. Lineality, reduction to row values and recovery

Paper II, Lemma H.1 accepts rational costs and already handles improving
kernel directions. Pass the reversed rational objective to that subroutine
and clear the denominators of its reduced cost in the row-value algorithm. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Labelled

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP.Certificates TrimodularIP.Program TrimodularIP.Lineality Paper.S1

private theorem flipCost {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {c : ∀ i, Fractions (n i)}
    (u : Act E (fun _ ↦ Seed.seed true)) (hc : Act E (fun i ↦ .fractions (c i))) :
    Act E (fun i ↦ .fractions (reverseCost (c i))) := by
  refine mapAct u hc fun D h ↦ ?_
  refine Run.both (P := fun _ _ ↦ True) ?_ h.snd
  refine h.fst.len.vec fun F l hj ↦ ?_
  exact ((h.fst.pull l).entry hj).negQ.congr fun _ ↦ by simp [reverseCost]

theorem max_iff (I : Labelled) (a : Answer I.n) :
    RowAnswer I.L (reverseCost I.c) I.A (fun _ ↦ none) (some ∘ I.b) a ↔ I.Correct a := by
  cases a <;> simp [Correct, Feasible, RowAnswer, Outcome, Rows.within, Rows.recedes,
    evaluate_reverse, and_assoc, and_comm, and_left_comm]

variable {Δ g : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Labelled}

theorem algorithm (hΔ : 1 ≤ Δ) (solve : BoxSolverAt Δ (Δ * g))
    (arg : Act E (fun i ↦ (I i).input)) (h : ∀ i, (I i).Promised Δ g) :
    Computes E fun i out ↦ ∃ a, out = .ipAnswer a ∧ (I i).Correct a := by
  let A := fun i ↦ (I i).A
  let b := fun i ↦ (I i).b
  let s := fun i ↦ (overQ (A i)).rank
  let L := fun i ↦ (I i).L
  let c := fun i ↦ reverseCost (I i).c
  let l := fun i (_ : Fin (I i).m) ↦ (none : Option ℤ)
  let r := fun i ↦ some ∘ b i
  have u : Act E (fun _ ↦ Seed.seed true) := arg.fst
  have a := arg.snd.snd
  have n := a.snd.snd.fst.len
  have dim := (indexBound a.fst.len).add (indexBound n)
  obtain ⟨q,d,e,run⟩ := removingLineality.1 Δ hΔ
  obtain ⟨out,hout,ok⟩ := subroutine (n.pair a.fst) dim fun i ↦ run _ _ (A i) (h i).1
  choose P Q info using ok
  have hf := actCongr hout fun i ↦ (info i).1
  have hc := flipCost (c := fun i ↦ (I i).c) u a.snd.snd
  have ends := Rows.bounds (b := b) u a.snd.fst
  have input : Act E (fun i ↦ factorInput (L i) (c i) (A i) (l i) (r i) (P i) (Q i)) :=
    (arg.snd.fst.pair (a.fst.pair (ends.fst.pair (ends.snd.pair hc)))).pair hf.snd
  have size : Time E.N (fun i ↦ (I i).m + (I i).n + s i + (L i).m) :=
    (dim.add (indexBound hf.fst)).add ((Small.const g).mono (fun i ↦ (h i).2))
  obtain ⟨pre,post,k,program⟩ := Rows.reduceAt g
  obtain ⟨out,hout,ok⟩ := subroutine input size fun i ↦
    program _ _ _ (A i) (P i) (Q i) (L i) (c i) (l i) (r i) (h i).2 rfl
      (info i).2.1 (info i).2.2.1.symm
  unfold LinealityReduction at ok
  choose H w ray saved hq _ _ lift using ok
  have red := actCongr hout fun i ↦ (lift i).1
  have hg (i) : (H i).m ≤ g := by
    obtain ⟨π,hπ,-⟩ := hq i
    have le := Fintype.card_le_of_surjective π hπ
    rw [Rows.card, Rows.card] at le
    exact le.trans (h i).2
  let J := fun i ↦ GeneralDeltaIP.Instance.mk (I i).m (s i) (A i * P i) (b i) (w i).num
  have prom (i) : (J i).Promised Δ :=
    Instance.promised_iff_rankMinors.mpr ⟨(info i).2.2.2.2.1,(info i).2.2.2.1⟩
  have hw : Act E (fun i ↦ .fractions (w i)) := red.snd.snd.snd.snd.snd
  have req : Act E (fun i ↦ (J i).input) := red.snd.snd.fst.pair (a.snd.fst.pair hw.fst)
  obtain ⟨reply,hreply,hvalid⟩ :=
    Rows.full (I := J) (w := w) (L := H) solve u req red.snd.fst hw prom hg
  unfold Rows.answers at hvalid
  choose ans heq valid using hvalid
  have recovery := input.pair (red.fst.pair (actCongr hreply heq))
  obtain ⟨z,hz,ok⟩ := subroutine recovery (wordBound recovery) fun i ↦
    (lift i).2 (ans i) (valid i)
  refine ⟨z,hz,fun i ↦ ?_⟩
  obtain ⟨result,eq,hres,_⟩ := ok i
  exact ⟨result,eq,(max_iff _ _).mp hres⟩

end GroupOptimization.GeneralDeltaIP.Astra.Labelled
