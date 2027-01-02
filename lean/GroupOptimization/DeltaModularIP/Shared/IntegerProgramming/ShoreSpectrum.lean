import GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayUnit
import GroupOptimization.DeltaModularIP.Shared.PolyHit.ProtectValue
import GroupOptimization.DeltaModularIP.Shared.Shore.Dual
import GroupOptimization.DeltaModularIP.Shared.Stable.PolynomialStable
import GroupOptimization.DeltaModularIP.Shared.Transfer.Switch
import Mathlib.Data.Nat.Prime.Basic
import GroupOptimization.DeltaModularIP.Shared.Partners.Uniform
import GroupOptimization.DeltaModularIP.Shared.Preference.Turn
import GroupOptimization.DeltaModularIP.Shared.Timed.Paths

/-! # A uniform width bound for unique labelled minors -/

namespace GroupOptimization.DeltaModularIP.Shared

theorem PairDual.uniform : PairDual.Uniform :=
  Partners.fromProposals Alignment.contactBound Alignment.singleTest Preference.proposals

theorem Timed.pathBound : Timed.PathBound := PairDual.fromPairs PairDual.uniform

theorem Border.bounded : Border.Bounded := Timed.fromPaths Timed.pathBound

theorem Strip.uniqueWidth : Strip.UniqueWidth := Border.uniqueFromChart Border.bounded

end GroupOptimization.DeltaModularIP.Shared

/-! # A label-independent catalogue for bounded-degree set functions

Only the pin bound depends on the label family. The existing deals and
their encoding use just the graph, the active set and the profits.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared

-- Resolve the private lemma before entering the namespace of the
-- public pinned-set predicate, which has the same name.
open Stable (Graph market alternatives)
open private pinnedMarket from GroupOptimization.DeltaModularIP.Shared.Stable.LabelRec

private theorem pins_case {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
    {A Y : Finset V} {w : V → ℤ} {K : ℕ} (sub : Y ⊆ A)
    (pins : (market G A w Y).pins K) : alternatives G A w Y K :=
  pinnedMarket sub pins

end GroupOptimization.DeltaModularIP.Shared

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

open Finset
open scoped Classical
open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open private perturbed from GroupOptimization.DeltaModularIP.Shared.Stable.LabelRec
open private exact_guess from GroupOptimization.DeltaModularIP.Shared.Stable.LabelRec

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

theorem catalogueCode :
    ∀ g d r : ℕ, ∃ (q : ICode) (u e : ℕ),
      ∀ {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ),
        Pack G A r → let x := input G A w
        Runs q u e (Gain.cost x) x fun out ↦ ∃ m : ℕ, ∃ a : Fin m → Proposal (Fin n),
          Finds g d G A w a ∧ out = catalogue (Numbering.fin n) a := by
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

end GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

end

/-! # Minor spectra of products of signed spaces

Use primitive presentations for both summands. A nonzero block minor
factors into two powers of two, so its normalized value, a divisor, is
again a power of two. The cap itself multiplies at each join.
-/

namespace GroupOptimization.DeltaModularIP.Shared

open Matrix Module Binary Cap Replication DisplayTree
open ThreeRead (dyadic)
open scoped Classical

namespace Cap.DisjointCap

open private block_rows from GroupOptimization.DeltaModularIP.Shared.Cap.DisjointCap
open private factor_det from GroupOptimization.DeltaModularIP.Shared.Cap.Duality

private theorem power_minor {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)}
    {r : ℕ} {A : Matrix (Fin r) ι ℤ} (pres : Presents A U) (prim : content A = 1)
    (h : dyadic U) (I : Fin r → ι) (nz : magnitude A I ≠ 0) :
    ∃ m : ℕ, magnitude A I = 2^m := by
  apply h
  rw [pres.spectrum_eq]
  exact ⟨nz,I,by simp [normalized,prim]⟩

private theorem dyadic_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    {U : Submodule ℚ (ι → ℚ)} {V : Submodule ℚ (κ → ℚ)}
    (hu : dyadic U) (hv : dyadic V) : dyadic (directSum U V) := by
  obtain ⟨A,hA,primA⟩ := exists_primitive_presentation U
  obtain ⟨B,hB,primB⟩ := exists_primitive_presentation V
  have rows : rowSpace (block A B) = directSum U V := by
    rw [block_rows,hA.2,hB.2]
  have pres : Presents (block A B) (directSum U V) := by
    refine ⟨?_,rows⟩
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
    change _ = finrank ℚ (rowSpace (block A B))
    rw [rows,Binary.finrank_directSum]
  intro d hd
  rw [pres.spectrum_eq] at hd
  obtain ⟨nz,f,rfl⟩ := hd
  have raw := (normalized_ne_zero_iff (block A B) f).mp nz
  have dvd : normalized (block A B) f ∣ magnitude (block A B) f :=
    Dvd.intro_left _ (content_mul_normalized _ _)
  let g := f ∘ finSumFinEquiv
  have eq : ((block A B).submatrix id f).submatrix finSumFinEquiv finSumFinEquiv =
      (fromBlocks A 0 0 B).submatrix id g := by
    ext i j
    simp [block,g]
  rw [magnitude, ← det_submatrix_equiv_self finSumFinEquiv, eq] at raw dvd
  obtain ⟨I,J,he⟩ := factor_det A B g (Int.natAbs_ne_zero.mp raw)
  rw [he] at raw dvd
  obtain ⟨a,ha⟩ := power_minor hA primA hu I (left_ne_zero_of_mul raw)
  obtain ⟨b,hb⟩ := power_minor hB primB hv J (right_ne_zero_of_mul raw)
  rw [ha,hb,← pow_add] at dvd
  obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  exact ⟨m,hm⟩

end Cap.DisjointCap

namespace Shore

private theorem dyadic_join {n : ℕ} (X : Finset (Fin n))
    {V : Rational X.card} {Y : Rational Xᶜ.card} (hv : dyadic V) (hy : dyadic Y) :
    dyadic (assemble X V Y) := by
  rw [assemble,dyadic,← spectrum_copies (Equiv.Set.sumCompl (↑X : Set (Fin n))).surjective,
    copies_cutSum]
  apply Cap.DisjointCap.dyadic_sum
  · rwa [dyadic,spectrum_copies (X.orderIsoOfFin rfl).symm.surjective]
  rwa [dyadic,spectrum_copies (outside X).symm.surjective]

private theorem leaf_spectrum {q n : ℕ} {R : Rational n} {y}
    (h : leaf (signed q) n R y) : rho R ≤ 2^q ∧ dyadic R := by
  rcases h with ⟨rfl,_⟩|⟨_,⟨p,_,ok,_⟩,_⟩
  · have bot : R = ⊥ := eq_bot_iff.mpr fun x _ ↦ funext fun i ↦ Fin.elim0 i
    rw [bot,rho_bot,dyadic,spectrum_bot]
    refine ⟨Nat.one_le_pow q 2 (by decide),?_⟩
    rintro d (rfl : d = 1)
    exact ⟨0,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,bound,powers,_⟩ := ok
  cases p <;> simpa [polar,dyadic] using And.intro bound powers

theorem spectrum :
    open Finset Function in
    open PortMinor Saturation PortMap in
    open PortChart (Bin) in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ q h n R y, products (signed q) h n R y →
      Cap.rho R ≤ 2^(2^h*q) ∧ ThreeRead.dyadic R := by
  intro q h
  induction h with
  | zero =>
    intro n R y data
    simpa using leaf_spectrum (q := q) data
  | succ h ih =>
    intro n R y data
    rcases data with l|⟨X,V,Y,a,b,rfl,hv,hy,_⟩
    · obtain ⟨cap,powers⟩ := leaf_spectrum l
      refine ⟨cap.trans ?_,powers⟩
      exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by positivity))
    obtain ⟨cv,dv⟩ := ih _ _ _ hv
    obtain ⟨cy,dy⟩ := ih _ _ _ hy
    refine ⟨?_,dyadic_join X dv dy⟩
    rw [joinCap,pow_succ,mul_two,add_mul,pow_add]
    exact Nat.mul_le_mul cv cy

end Shore

end GroupOptimization.DeltaModularIP.Shared
