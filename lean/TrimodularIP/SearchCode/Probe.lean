import TrimodularIP.SearchCode.PriceJob
import TrimodularIP.SearchCode.Labels
import TrimodularIP.SearchCode.Compose

/-! # Lemma 3.4, executing the two price probes at every near query -/

noncomputable section
namespace GroupOptimization.TrimodularIP.PriceJob

open Matrix Circuits GroupSFM.Machine GroupConstrainedIP IP Polyhedra Margin
open scoped Classical

variable {Ω : Type} {G : Ω → PriceJob}

def HasRows (J : PriceJob) := ∃ (κ : Type) (F : Matrix κ (Fin J.n) ℝ), MassRows J.D F J.γ

theorem HasRows.tu {J : PriceJob} (h : J.HasRows) : J.D.IsTotallyUnimodular := by
  obtain ⟨_,_,h⟩ := h
  exact h.tu

theorem Fallback.pull (h : Fallback G) {Ξ : Type} (π : Ξ → Ω) :
    Fallback (fun i ↦ G (π i)) := by
  obtain ⟨q,d,e,h⟩ := h
  exact ⟨q,d,e,fun i ↦ h (π i)⟩

theorem probe (h : Fallback G) (hm : ∀ i, (G i).HasRows)
    (c : ∀ i, Fractions (G i).m) (hc : ∀ i, (G i).allowed (c i)) :
    Procedure (fun i ↦ (G i).probedata (c i)) (fun i ↦ (G i).qualifies (c i)) := by
  have arg := Binary.arg (fun i ↦ (G i).src) (fun i ↦ .fractions (c i))
  have seed := arg.fst.fst
  have hD := arg.fst.snd.fst
  have hγ := arg.fst.snd.snd.fst
  obtain ⟨o,ho,hv⟩ := Code.nonzeroBinary seed hD hγ arg.snd (fun i ↦ (hm i).tu)
  let start := fun i ↦ (G i).probedata (c i)
  let input := fun i ↦ Value.pair (start i) (Label.packed (o i))
  refine Procedure.pre (y := input) ?_ (arg.pair ho)
  have saved := Binary.arg start (fun i ↦ Label.packed (o i))
  have seed := saved.fst.fst.fst
  have hD := saved.fst.fst.snd.fst
  have ho := saved.snd
  apply Procedure.branch (C := fun i ↦ (o i).isSome = true) (ho.fst.congr fun i ↦ by simp)
  · have out : Binary input
        (fun i ↦ .pair (.bit false) (.integerVector ((G i).D *ᵥ (o i).getD 0))) := by
      refine Binary.map seed (hD.pair ho.snd) fun E g ↦ ?_
      refine ((Run.no E).both (g.fst.mulVec g.snd)).congr fun i ↦ ?_
      simp [Value.integerVector,mulVec,dotProduct]
      rfl
    refine (out.pull Subtype.val).result fun i ↦ ?_
    obtain ⟨_,_,hr⟩ := hm i.1
    have a := hv i.1
    have e := i.2
    cases he : o i.1 with
    | none => simp [he] at e
    | some y =>
      rw [he] at a
      exact (G i.1).cheap hr (y := y) a
  let π := Subtype.val (p := fun i ↦ ¬(o i).isSome = true)
  have exp (i) : (G (π i)).expensive (c (π i)) := by
    have a := hv (π i)
    have e : ¬(o (π i)).isSome = true := i.2
    cases he : o (π i) with
    | none => rw [he] at a; exact a
    | some y => simp [he] at e
  obtain ⟨q,d,e,hq⟩ := h
  have run : Procedure (fun i ↦ (G (π i)).probedata (c (π i))) (fun i ↦ (G (π i)).accept) :=
    ⟨q,d,e,fun i ↦ hq (π i) _ (hc (π i)) (exp i)⟩
  obtain ⟨v,hv,ok⟩ := Procedure.iff_binary.mp run
  have ans := Binary.map (seed.pull π) ((saved.fst.pull π).seq hv) fun E g ↦ (Run.yes E).both g
  exact ans.result fun i ↦ (G (π i)).success (ok i)

abbrev Requests (G : Ω → PriceJob) :=
  (i : Ω) × {c : Fractions (G i).m // (G i).allowed c}

theorem priceOracle (h : Fallback G) (hm : ∀ i, (G i).HasRows) :
    Problem.FractionOracle (fun i ↦ (G i).problem) := by
  let π := fun i : Requests G ↦ i.1
  obtain ⟨q,d,e,hq⟩ := probe (h.pull π) (fun i ↦ hm i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2)
  refine ⟨q,d,e,fun i c hc ↦ ?_⟩
  change liftQ c.val ∈ (priceLP (G i).x (G i).T).points at hc
  rw [priceLP_points] at hc
  exact hq ⟨i,c,hc⟩

/-- Inner search including both TU optimizations per probe. Only the
expensive (representative and nearby bit assignments) branch is supplied. -/
theorem inner (h : Fallback G) (hm : ∀ i, (G i).HasRows) :
    Procedure (fun i ↦ (G i).src) (fun i ↦ (G i).problem.result) :=
  inner_of_oracle (priceOracle h hm)

end GroupOptimization.TrimodularIP.PriceJob
