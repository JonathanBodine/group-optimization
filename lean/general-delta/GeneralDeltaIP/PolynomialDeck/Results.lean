import GeneralDeltaIP.PolynomialDeck.Flips
import GeneralDeltaIP.PolynomialHits.Results
import GeneralDeltaIP.Catalogue.Request

/-! # A label-independent catalogue for bounded-degree set functions

Only the pin bound depends on the label family. The existing deals and
their encoding use just the graph, the active set and the profits.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP

-- Resolve the private lemma before entering the namespace of the
-- public pinned-set predicate, which has the same name.
open Stable (Graph market alternatives)
open private pinned from GeneralDeltaIP.StableAlternative.Results

private theorem pins_case {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
    {A Y : Finset V} {w : V → ℤ} {K : ℕ} (sub : Y ⊆ A)
    (pins : (market G A w Y).pins K) : alternatives G A w Y K :=
  pinned sub pins

end GroupOptimization.GeneralDeltaIP

namespace GroupOptimization.GeneralDeltaIP.Stable.Polynomial

open Finset
open scoped Classical
open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open private perturbed from GeneralDeltaIP.StableAlternative.Results
open private exact_guess from GeneralDeltaIP.Finds.Results

theorem decksFind (g d : ℕ) : ∃ K : ℕ, ∀ {n m : ℕ} (G : Graph (Fin n))
    (A : Finset (Fin n)) (w : Fin n → ℤ) (a : Fin m → Proposal (Fin n)),
    Deck K G A (tilt w) a → Finds g d G A w a := by
  obtain ⟨t, hit⟩ := PolyHit.polynomialHits g d
  obtain ⟨K, rule⟩ := pinOrGap (t+1) (Nat.succ_pos _)
  refine ⟨K, ?_⟩
  intro n m G A w a deck H _ _ l Y order degree best
  have marketRules := flipRules (hit H order) degree best
  have cases : alternatives G A (tilt w) Y K :=
    (rule _ _ marketRules).elim (pins_case best.1) (perturbed best.1)
  obtain ⟨P, inside, size, fixed | gap⟩ := cases
  · obtain ⟨j, guess⟩ := exact_guess deck inside size Y ∅
    have ind : Independent G (Y ∩ P) :=
      fun _ hi _ hj ↦ best.2.1 (mem_inter.mp hi).1 (mem_inter.mp hj).1
    have upper := fixed _ guess.fixed.1 guess.fixed.2.1 (guess.respects ind)
    have lower := guess.fixed.compare best.1 best.2.1 rfl
    exact ⟨j, .inl ((perturbWeights w _ _).1 (le_antisymm upper lower))⟩
  obtain ⟨U, p, closed, box, beats⟩ := gap
  obtain ⟨j, guess⟩ := exact_guess deck inside size Y U
  exact ⟨j, .inr (priceGap G A Y U (a j).price best.1 best.2.1 closed
    (guess.price Y U rfl rfl p box beats))⟩

theorem findCode (g d r : ℕ) {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i))) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ m : Ω → ℕ, ∃ a : ∀ i, Fin (m i) → Proposal (Fin (n i)),
      (∀ i, Finds g d (G i) (A i) (w i) (a i)) ∧
      Binary src (fun i ↦ catalogue (Numbering.fin (n i)) (a i)) := by
  obtain ⟨K, hit⟩ := decksFind g d
  have tilted := Binary.map arg.fst arg.snd.snd.snd fun _ z ↦ tiltCode (w := w) z
  have start : Binary src (fun i ↦ input (G i) (A i) (tilt (w i))) :=
    arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair tilted))
  obtain ⟨m, a, covers, data⟩ := deckCode (dealCode K r) start pack
  exact ⟨m, a, fun i ↦ hit _ _ _ _ (covers i), data⟩

private structure Task (r : ℕ) where
  n : ℕ
  G : Graph (Fin n)
  A : Finset (Fin n)
  w : Fin n → ℤ
  pack : Pack G A r

theorem catalogueCode : CatalogueCode := by
  intro g d r
  let src := fun i : Task r ↦ input i.G i.A i.w
  have arg : Binary src src := Binary.arg _ _
  obtain ⟨m, a, hit, data⟩ := findCode g d r (n := Task.n) (G := Task.G) (A := Task.A)
    (w := Task.w) arg Task.pack
  obtain ⟨q, u, e, run⟩ := data.finish
  refine ⟨q, u, e, fun {n} G A w pack ↦ ?_⟩
  let i : Task r := ⟨n, G, A, w, pack⟩
  obtain ⟨t, v, he, hn, ht, hb, hv⟩ := run i
  exact ⟨t, v, he, hn, ht, hb, m i, a i, hit i, hv⟩

end GroupOptimization.GeneralDeltaIP.Stable.Polynomial
