import GroupOptimization.DeltaModularIP.Shared.Stable.WalkCode
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding
import GroupOptimization.RAM.Division
import GroupOptimization.Tape.Tables
import Mathlib.Algebra.Order.Floor.Ring
import TrimodularIP.SearchCode.Problem

/-! # Pins or a bounded perturbation of the active profits -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {G : Graph V}
    {A Y S D P : Finset V} {w p : V → ℤ}

/-- Agreement on active pins makes the symmetric difference avoid
every original pin, since neither set contains inactive vertices. -/
private theorem avoids (sub : Y ⊆ A) (ss : S ⊆ A)
    (agree : S ∩ (P ∩ A) = Y ∩ (P ∩ A)) : Disjoint (flip Y S) P := by
  refine disjoint_left.mpr fun i hi pin ↦ ?_
  rcases mem_union.mp hi with left | right
  · obtain ⟨hy,hs⟩ := mem_sdiff.mp left
    have mem : i ∈ Y ∩ (P ∩ A) := mem_inter.mpr ⟨hy, mem_inter.mpr ⟨pin,sub hy⟩⟩
    rw [← agree] at mem
    exact hs (mem_inter.mp mem).1
  · obtain ⟨hs,hy⟩ := mem_sdiff.mp right
    have mem : i ∈ S ∩ (P ∩ A) := mem_inter.mpr ⟨hs, mem_inter.mpr ⟨pin,ss hs⟩⟩
    rw [agree] at mem
    exact hy (mem_inter.mp mem).1

private theorem change_gain (G : Graph V) (A Y S : Finset V) (w : V → ℤ) :
    (market G A w Y).gain (flip Y S) = (∑ i ∈ S, w i) - ∑ i ∈ Y, w i := by
  have eq := flip_gain Y (flip Y S) w
  rw [flip_twice] at eq
  exact eq.symm

/-- A penalty for removing a member of Y raises its profit. A penalty
for inserting any other vertex lowers its profit. -/
private def adjust (A Y : Finset V) (p : V → ℤ) (i : V) :=
  if i ∈ A then -signed Y p i else 0

private theorem adjusted_price (A Y : Finset V) {W : ℤ}
    (off : ∀ i, i ∉ P → p i = 0) (size : ∀ i, |p i| ≤ 2 * W) :
    priced (P ∩ A) W (adjust A Y p) := by
  constructor
  · intro i h
    by_cases hi : i ∈ A
    · have out : i ∉ P := fun hp ↦ h (mem_inter.mpr ⟨hp,hi⟩)
      simp [adjust, signed, off i out]
    simp [adjust, hi]
  · intro i
    by_cases hi : i ∈ A
    · by_cases hy : i ∈ Y <;> simpa [adjust, signed, hi, hy] using size i
    simpa [adjust, hi] using (abs_nonneg (p i)).trans (size i)

private theorem adjusted_gain (G : Graph V) (Y : Finset V) (w p : V → ℤ) (sub : D ⊆ A) :
    (market G A w Y).net p D = (market G A (w + adjust A Y p) Y).gain D := by
  rw [Market.net, Market.gain, Market.gain, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  by_cases hy : i ∈ Y <;> simp [market, signed, adjust, sub hi, hy] <;> omega

variable [Fintype V] {K : ℕ}

private theorem pinnedMarket (sub : Y ⊆ A) (pins : (market G A w Y).pins K) :
    alternatives G A w Y K := by
  obtain ⟨P, size, opt⟩ := pins
  refine ⟨P ∩ A, inter_subset_right, (card_le_card inter_subset_left).trans size, .inl ?_⟩
  intro S ss ind agree
  have valid : (market G A w Y).F (flip Y S) := ⟨flip_subset sub ss, by rwa [flip_twice]⟩
  have low := opt _ valid (avoids sub ss agree)
  rwa [change_gain, sub_nonpos] at low

private theorem perturbed (sub : Y ⊆ A) (gap : (market G A w Y).gap (budget w) K) :
    alternatives G A w Y K := by
  obtain ⟨P, p, U, size, off, bound, cl, strict⟩ := gap
  refine ⟨P ∩ A, inter_subset_right, (card_le_card inter_subset_left).trans size,
    .inr ⟨U, adjust A Y p, cl, adjusted_price A Y off bound, ?_⟩⟩
  intro S ss ind
  have better := strict (flip Y S) ⟨flip_subset sub ss, by rwa [flip_twice]⟩
  rw [adjusted_gain G Y w p (flip_subset sub ss), adjusted_gain G Y w p cl.1,
    change_gain] at better
  rw [coeff_sum G A]
  omega

theorem stableAlternative :
    open Matrix in
    ∀ g : ℕ, ∃ K : ℕ, ∀ {V H : Type} [DecidableEq V] [Fintype V] [AddCommGroup H] [Fintype H]
      (G : Graph V) (A : Finset V) (w : V → ℤ) (l : V → H) (Y : Finset V),
      Fintype.card H ≤ g → wins G A w l Y → alternatives G A w Y K := by
  intro g
  obtain ⟨K, rule⟩ := pinOrGap (12*g+1) (by omega)
  refine ⟨K, ?_⟩
  intro V H _ _ _ _ G A w l Y size best
  exact (rule _ _ (flipRules g G A w l Y size best)).elim (pinnedMarket best.1) (perturbed best.1)

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # A deck contains a successful guess for every labelled optimum -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {n m : ℕ} {G : Graph (Fin n)} {A P Y U T : Finset (Fin n)} {w : Fin n → ℤ}

theorem makeDeal {S : Fin m → Finset (Fin n)} {Z : Bid.Solution (Fin n) m}
    (fixed : pinned G A w P (Y ∩ P) T)
    (ok : Independent G (Y ∩ P) → T ∩ P = Y ∩ P)
    (rep : Bid.Covers G A w P S)
    (bound : Bid.Bound w (budget w) P (coeff Y U) S Z) :
    Deal G A w P Y U ⟨T, Bid.adjust w Z⟩ := by
  refine ⟨fixed, ok, ?_⟩
  intro B D sameY sameU p box gap
  refine Bid.improve G A P B D w p (coeff Y U) S rep box gap ?_ Z bound
  intro i hi
  have hy : i ∈ B ↔ i ∈ Y := by simpa [hi] using congrArg (fun R ↦ i ∈ R) sameY
  have hu : i ∈ D ↔ i ∈ U := by simpa [hi] using congrArg (fun R ↦ i ∈ R) sameU
  simp [coeff, hy, hu]

/-- A deck need only enumerate the two intersections with the price support. -/
private theorem exact_guess {K : ℕ} {a : Fin m → Proposal (Fin n)}
    (deck : Deck K G A w a) (inside : P ⊆ A) (size : P.card ≤ K) (Y U : Finset (Fin n)) :
    ∃ j, Deal G A w P Y U (a j) := by
  obtain ⟨j, fixed, ok, price⟩ := deck P inside size (Y ∩ P) (U ∩ P)
    ((card_le_card inter_subset_right).trans size)
    ((card_le_card inter_subset_right).trans size)
  simp only [inter_assoc, inter_self] at fixed ok price
  exact ⟨j, fixed, ok, price⟩

theorem decksFind (g : ℕ) : ∃ K : ℕ, ∀ {n m : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n))
    (w : Fin n → ℤ) (a : Fin m → Proposal (Fin n)), Deck K G A (tilt w) a → Finds g G A w a := by
  obtain ⟨K, alternatives⟩ := stableAlternative g
  refine ⟨K, ?_⟩
  intro n m G A w a deck H _ _ l Y order best
  obtain ⟨P, inside, size, fixed | gap⟩ := alternatives G A (tilt w) l Y order best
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

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Implementing pin constraints by a call to the ordinary optimizer -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
  {G : ∀ i, Graph (Fin (n i))} {A P T : ∀ i, Finset (Fin (n i))}
  {w : ∀ i, Fin (n i) → ℤ}

theorem callOrdinary (r : ℕ) (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ S : ∀ i, Finset (Fin (n i)), (∀ i, Optimum (G i) (A i) (w i) (S i)) ∧
      Binary src (fun i ↦ (Numbering.fin (n i)).bits (S i)) := by
  obtain ⟨q,d,e,run⟩ := ordinary r
  have solve : Procedure (fun i ↦ input (G i) (A i) (w i)) (fun i out ↦
      ∃ S, Optimum (G i) (A i) (w i) S ∧ out = (Numbering.fin (n i)).bits S) :=
    ⟨q,d,e,fun i ↦ run _ _ _ (pack i)⟩
  obtain ⟨out,code,spec⟩ := Procedure.iff_binary.mp (solve.pre arg)
  choose S opt eq using spec
  exact ⟨S,opt,code.congr eq⟩

theorem pinnedCode (r : ℕ) (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (pins : Binary src (fun i ↦ (Numbering.fin (n i)).bits (P i)))
    (target : Binary src (fun i ↦ (Numbering.fin (n i)).bits (T i)))
    (pack : ∀ i, Pack (G i) (A i) r) (inside : ∀ i, P i ⊆ A i) (sub : ∀ i, T i ⊆ P i) :
    ∃ S : ∀ i, Finset (Fin (n i)),
      (∀ i, pinned (G i) (A i) (w i) (P i) (T i) (S i) ∧
        (Independent (G i) (T i) → S i ∩ P i = T i)) ∧
      Binary src (fun i ↦ (Numbering.fin (n i)).bits (S i)) := by
  let B := fun i ↦ remainder (G i) (A i) (P i) (T i)
  have bits : Binary src (fun i ↦ (Numbering.fin (n i)).bits (B i)) := by
    refine Binary.map arg.fst (arg.snd.pair (pins.pair target)) fun _ h ↦ ?_
    exact remainderCode h.fst.fst h.fst.snd.fst h.snd.fst h.snd.snd
  have request : Binary src (fun i ↦ input (G i) (B i) (w i)) :=
    arg.fst.pair (arg.snd.fst.pair (bits.pair arg.snd.snd.snd))
  obtain ⟨S,opt,answer⟩ := callOrdinary r request fun i ↦
    Pack.mono (pack i) (remainder_inside _ _ _ _)
  have eq (i : Ω) : (fun a b : Fin (n i) ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin (n i))) := Subsingleton.elim _ _
  refine ⟨fun i ↦ fillPins (G i) (T i) (S i),?_,?_⟩
  · intro i
    have valid := fillPins_spec (inside i) (sub i) (opt i)
    rw [eq i] at valid
    exact valid
  refine Binary.map arg.fst (arg.snd.fst.pair (target.pair answer)) fun _ h ↦ ?_
  have ok := independentCode h.fst h.snd.fst
  have filled := unionCode h.snd.fst h.snd.snd
  have empty : ∀ {E : Env Ω}, SP E (fun i ↦ .idx (n i)) →
      SP E (fun i ↦ (Numbering.fin (n i)).bits ∅) := by
    intro E size
    simp_rw [bits_mask]
    exact size.empty
  refine (ok.ite filled (empty h.snd.fst.len)).congr fun i ↦ ?_
  by_cases valid : Independent (G i) (T i) <;> simp [fillPins,valid]
  rw [eq i]

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Tabulating optimal completions of bounded pin patterns

Intersecting each tuple with the pins makes every request well formed.
If a pattern is infeasible its entry is still independent. Every realizable
pattern occurs because the enumeration contains the pattern itself.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bid

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

theorem covers_of_pinned {V : Type} [DecidableEq V] {m : ℕ}
    {G : Graph V} {A P : Finset V} {w : V → ℤ} {T S : Fin m → Finset V}
    (all : ∀ X ⊆ P, ∃ j, T j = X)
    (solve : ∀ j, pinned G A w P (T j) (S j) ∧
      (Independent G (T j) → S j ∩ P = T j)) :
    Covers G A w P S := by
  refine ⟨fun j ↦ ⟨(solve j).1.1, (solve j).1.2.1⟩, ?_⟩
  intro Y sub ind
  obtain ⟨j, eq⟩ := all (Y ∩ P) inter_subset_right
  have valid : Independent G (T j) := by
    rw [eq]
    exact fun _ hi _ hj ↦ ind (mem_inter.mp hi).1 (mem_inter.mp hj).1
  refine ⟨j, ((solve j).2 valid).trans eq, (solve j).1.2.2 Y sub ind ?_⟩
  have inst : (fun a b : V ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq V) := Subsingleton.elim _ _
  rw [inst, eq]

theorem tableCode (K r : ℕ) {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A P : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (pins : Binary src (fun i ↦ (Numbering.fin (n i)).bits (P i)))
    (pack : ∀ i, Pack (G i) (A i) r) (inside : ∀ i, P i ⊆ A i)
    (size : ∀ i, (P i).card ≤ K) :
    ∃ S : ∀ i, Fin ((n i + 1)^K) → Finset (Fin (n i)),
      (∀ i, Covers (G i) (A i) (w i) (P i) (S i)) ∧
      Binary src (fun i ↦ Value.vec ((n i + 1)^K) fun j ↦ (Numbering.fin (n i)).bits (S i j)) := by
  let m := fun i ↦ (n i + 1)^K
  let T := fun i (j : Fin (m i)) ↦ smallSet (Numbering.fin (n i)) K j ∩ P i
  have count : Binary src (fun i ↦ .idx (m i)) :=
    Binary.map arg.fst pins fun _ data ↦ smallCount K data.len
  have row := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have request := row.fst.seq (arg.pull Sigma.fst)
  have fixed := row.fst.seq (pins.pull Sigma.fst)
  have target : Binary (fun i : Steps m ↦ .pair (src i.1) (.idx i.2.val))
      (fun i : Steps m ↦ (Numbering.fin (n i.1)).bits (T i.1 i.2)) := by
    refine Binary.map request.fst (fixed.pair row.snd) fun E data ↦ ?_
    have guess := smallCode K (L := fun i : Steps m ↦ Numbering.fin (n i.1))
      (a := fun i ↦ i.2) data.fst.len data.snd
    exact interCode guess data.fst
  obtain ⟨S, valid, code⟩ := pinnedCode r request fixed target (fun i ↦ pack i.1)
    (fun i ↦ inside i.1) (fun _ ↦ inter_subset_right)
  refine ⟨fun i j ↦ S ⟨i,j⟩, ?_, Binary.tab count code⟩
  intro i
  refine covers_of_pinned (T := T i) ?_ (fun j ↦ valid ⟨i,j⟩)
  intro X sub
  obtain ⟨j, hj⟩ := smallSet_covers (Numbering.fin (n i)) K X
    ((card_le_card sub).trans (size i))
  exact ⟨j, by simp only [T, hj, inter_eq_left.mpr sub]⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Bid

/-! # Compute one ordinary candidate and one adjusted profit function -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem dealCode (K r : ℕ) : DealCode K r := by
  intro Ω src n G A w P Y U arg pins y u pack inside size
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  have target := Binary.map seed (y.pair pins) fun _ t ↦ interCode (A := Y) (B := P) t.fst t.snd
  obtain ⟨T,ok,out⟩ := pinnedCode r arg pins target pack inside (fun _ ↦ inter_subset_right)
  obtain ⟨S,covers,data⟩ := Bid.tableCode K r arg pins pack inside size
  have score := Binary.map seed (y.pair u) fun _ t ↦ Bid.coeffCode (Y := Y) (U := U) t.fst t.snd
  obtain ⟨Z,bound,profit⟩ := Bid.bidCode Bid.priceProgram Bid.priceBound
    (w := w) seed arg.snd.snd.snd pins score data (fun i ↦ by positivity)
  refine ⟨fun i ↦ ⟨T i, Bid.adjust (w i) (Z i)⟩, ?_, out.pair profit⟩
  exact fun i ↦ makeDeal (ok i).1 (ok i).2 (covers i) (bound i)

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # A candidate list for every group of bounded order

The program does not need the labels. Its input is the graph, the
active region and the profits. The list works for every labelling
simultaneously at the fixed order bound.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem findCode (g r : ℕ) {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i))) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ m : Ω → ℕ, ∃ a : ∀ i, Fin (m i) → Proposal (Fin (n i)),
      (∀ i, Finds g (G i) (A i) (w i) (a i)) ∧
      Binary src (fun i ↦ catalogue (Numbering.fin (n i)) (a i)) := by
  obtain ⟨K,hit⟩ := decksFind g
  have tilted := Binary.map arg.fst arg.snd.snd.snd fun _ z ↦ tiltCode (w := w) z
  have start : Binary src (fun i ↦ input (G i) (A i) (tilt (w i))) :=
    arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair tilted))
  obtain ⟨m,a,covers,data⟩ := deckCode (dealCode K r) start pack
  exact ⟨m,a,fun i ↦ hit _ _ _ _ (covers i),data⟩

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Extending a labelled solution of a branch

The selected vertices contribute the same label and weight to every
candidate in this branch. Subtracting their label gives the target for
the recursive call.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

open Finset GroupSFM GroupConstrainedIP
open scoped Classical

theorem liftReply {n : ℕ} {G : Graph (Fin n)} {A : Finset (Fin n)}
    {L : Labelling.{0} n} {w : Fin n → ℤ} {a : Cut (Fin n)} {b : Reply (Fin n)}
    (inside : a.block ⊆ A) (part : a.chosen ⊆ a.block) (on : enabled G a)
    (opt : optimal G (rest G A a) (less L a.chosen) w b) :
    valid G A L (extend a.chosen b) ∧
      ∀ Y, accepts G A L Y → Y ∩ a.block = a.chosen → succeeds w (extend a.chosen b) Y := by
  have ext := (branchFacts inside part on.2).extend
  have restrict := (branchFacts inside part on.2).restrict
  have dec : (fun a b : Fin n ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
  rw [dec] at ext restrict
  constructor
  · intro ok
    obtain ⟨sub,ind,tag⟩ := opt.1 ok
    obtain ⟨ha,hi,dis⟩ := ext b.chosen sub ind
    refine ⟨ha,hi,?_⟩
    change (∑ i ∈ b.chosen, L.γ i) = L.r - ∑ i ∈ a.chosen, L.γ i at tag
    change (∑ i ∈ a.chosen ∪ b.chosen, L.γ i) = L.r
    rw [sum_union dis, tag, add_comm, sub_add_cancel]
  intro Y hy eq
  obtain ⟨sub,ind⟩ := restrict Y hy.1 hy.2.1 eq
  have le : a.chosen ⊆ Y := eq ▸ inter_subset_left
  have tag : (∑ i ∈ Y \ a.chosen, L.γ i) = L.r - ∑ i ∈ a.chosen, L.γ i :=
    eq_sub_iff_add_eq.mpr ((sum_sdiff le).trans hy.2.2)
  obtain ⟨ok,best⟩ := opt.2 _ ⟨sub,ind,tag⟩
  have dis := (ext b.chosen (opt.1 ok).1 (opt.1 ok).2.1).2.2
  refine ⟨ok,?_⟩
  change (∑ i ∈ Y, w i) ≤ ∑ i ∈ a.chosen ∪ b.chosen, w i
  rw [sum_union dis, add_comm, ← sum_sdiff le]
  exact add_le_add_left best _

end GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

/-! # Computing the residual label and testing a candidate -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

open Finset GroupSFM GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {L : ∀ i, Labelling.{0} (n i)} {S : ∀ i, Finset (Fin (n i))}

private theorem sumCode (labels : SP E (fun i ↦ (L i).input))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (S i))) :
    SP E (fun i ↦ .element (L i).e (∑ j ∈ S i, (L i).γ j)) := by
  simp_rw [bits_mask] at bits
  exact labels.labellingGroup.labelSum labels.snd.fst bits

theorem lessCode (labels : SP E (fun i ↦ (L i).input))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (S i))) :
    SP E (fun i ↦ (less (L i) (S i)).input) := by
  have new := labels.labellingGroup.groupSub (a := fun i ↦ (L i).r)
    (b := fun i ↦ ∑ j ∈ S i, (L i).γ j) labels.snd.snd (sumCode labels bits)
  exact labels.fst.both (labels.snd.fst.both new)

theorem acceptsCode {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    (graph : SP E (fun i ↦ (Numbering.fin (n i)).graph (G i)))
    (active : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (labels : SP E (fun i ↦ (L i).input))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (S i))) :
    SP E (fun i ↦ .bit (decide (accepts (G i) (A i) (L i) (S i)))) := by
  have check := (sumCode labels bits).eqFin
    (i := fun i ↦ (L i).e.symm (∑ j ∈ S i, (L i).γ j))
    (j := fun i ↦ (L i).e.symm (L i).r) labels.snd.snd
  exact ((subsetCode bits active).conj ((independentCode graph bits).conj check)).iff
    fun _ ↦ by simp [accepts]

end GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

/-! # Labelled branch programs

A direct offer stores its acceptance bit together with the proposed set.
A recursive offer combines the answer on the remaining graph with the
chosen pattern, leaving the success bit unchanged.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

open Finset GroupSFM GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {g r : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {L : ∀ i, Labelling.{0} (n i)} {w : ∀ i, Fin (n i) → ℤ}

theorem callLabelled (code : At g r)
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, optimal (G i) (A i) (L i) (w i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨q,d,e,run⟩ := code
  have solve : Procedure (fun i ↦ request (G i) (A i) (L i) (w i)) (fun i out ↦
      ∃ b, optimal (G i) (A i) (L i) (w i) b ∧ out = b.encode (Numbering.fin (n i))) :=
    ⟨q,d,e,fun i ↦ run _ _ _ _ (size i) (pack i)⟩
  obtain ⟨out,h,spec⟩ := Procedure.iff_binary.mp solve
  choose b opt eq using spec
  exact ⟨b,opt,arg.seq (h.congr eq)⟩

theorem directCode {S : ∀ i, Finset (Fin (n i))}
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (set : Binary src (fun i ↦ (Numbering.fin (n i)).bits (S i))) :
    ∃ a : ∀ i, Reply (Fin (n i)),
      (∀ i, valid (G i) (A i) (L i) (a i) ∧
        (accepts (G i) (A i) (L i) (S i) → succeeds (w i) (a i) (S i))) ∧
      Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))) := by
  refine ⟨fun i ↦ ⟨accepts (G i) (A i) (L i) (S i), S i⟩,
    fun _ ↦ ⟨id,fun h ↦ ⟨h,le_rfl⟩⟩,?_⟩
  refine Binary.map arg.fst.fst (arg.pair set) fun _ h ↦ ?_
  exact (acceptsCode h.fst.fst.snd.fst h.fst.fst.snd.snd.fst h.fst.snd h.snd).both h.snd

theorem liftCode (code : At g r) {a : ∀ i, Cut (Fin (n i))}
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (data : Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Pack (G i) (A i) (r+1))
    (sound : ∀ i, (a i).block ⊆ A i ∧ Odd (G i) (a i).block ∧ (a i).chosen ⊆ (a i).block)
    (on : ∀ i, enabled (G i) (a i)) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, valid (G i) (A i) (L i) (b i) ∧
        ∀ Y, accepts (G i) (A i) (L i) Y → Y ∩ (a i).block = (a i).chosen →
          succeeds (w i) (b i) Y) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  have sub : Binary src (fun i ↦ request (G i) (rest (G i) (A i) (a i))
      (less (L i) (a i).chosen) (w i)) := by
    refine Binary.map arg.fst.fst (arg.pair data.snd) fun _ h ↦ ?_
    have graph := h.fst.fst.snd.fst
    have region := remainderCode graph h.fst.fst.snd.snd.fst h.snd.fst h.snd.snd
    have labels := lessCode h.fst.snd h.snd.snd
    exact (h.fst.fst.fst.both (graph.both (region.both h.fst.fst.snd.snd.snd))).both labels
  obtain ⟨b,opt,reply⟩ := callLabelled code sub size fun i ↦
    (branchFacts (sound i).1 (sound i).2.2 (on i).2).pack (pack i) (sound i).2.1
  refine ⟨fun i ↦ extend (a i).chosen (b i),
    fun i ↦ liftReply (sound i).1 (sound i).2.2 (on i) (opt i),?_⟩
  refine Binary.map arg.fst.fst (data.snd.snd.pair reply) fun _ h ↦ ?_
  exact h.snd.fst.both (unionCode h.fst h.snd.snd)

end GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

/-! # Induction interface for one region and its proposed pattern -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)}
    {w : ∀ i, Fin (n i) → ℤ} {r g : ℕ}

def OnCut (g r : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)}
    {w : ∀ i, Fin (n i) → ℤ} {a : ∀ i, Cut (Fin (n i))},
    Binary src (fun i ↦ request (G i) (A i) (L i) (w i)) →
    Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))) →
    (∀ i, (L i).m ≤ g) → (∀ i, Pack (G i) (A i) r) →
    (∀ i, sound (G i) (A i) (a i)) →
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (agrees (a i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i)))

theorem noneEnabled {a : ∀ i, Cut (Fin (n i))}
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (no : ∀ i, ¬ enabled (G i) (a i)) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (agrees (a i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  refine ⟨fun i ↦ failure _,?_,failCode arg.fst.fst (Binary.map arg.fst.fst arg.fst.snd.snd.fst fun _ h ↦ h.len)⟩
  refine fun i ↦ ⟨fun h ↦ h.elim,?_⟩
  rintro Y ok ⟨ready,eq⟩
  have sub : (a i).chosen ⊆ Y := eq ▸ inter_subset_left
  exact (no i ⟨ready, fun _ hu _ hv ↦ ok.2.1 (sub hu) (sub hv)⟩).elim

theorem emptyCut (g : ℕ) : OnCut g 0 := by
  intro Ω src n G A L w a arg _ _ pack valid
  refine noneEnabled arg fun i h ↦ ?_
  obtain ⟨sub,odd,_⟩ := valid i h.1
  exact Pack.no_odd (Pack.mono (pack i) sub) odd

end GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

end

/-! # A list of cuts from an adjusted objective over the full graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)}
    {w : ∀ i, Fin (n i) → ℤ} {r g : ℕ}

/-- The new core may depend on the adjusted prices. The recursive
subproblem below will always use the full active graph and its
original profits. -/
theorem cuts (r : ℕ) {v : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (prices : Binary src (fun i ↦ (Numbering.fin (n i)).weights (v i)))
    (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ m : Ω → ℕ, ∃ a : ∀ i, Fin (m i) → Cut (Fin (n i)),
      (∀ i j, sound (G i) (A i) (a i j)) ∧
      (∀ i Y, accepts (G i) (A i) (L i) Y → goodPrice (G i) (A i) (v i) Y →
        ∃ j, agrees (a i j) Y) ∧
      Binary src (fun i ↦ offers (Numbering.fin (n i)) (a i)) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst
  obtain ⟨x,ok,masks⟩ := Relax.coreCode (G := G) (A := A) seed arg.fst.snd.fst arg.fst.snd.snd.fst prices
  have facts (i) : Relax.CoreFacts (G i) (A i) (v i) (x i) := by
    obtain ⟨opt,μ,p⟩ := ok i
    exact Relax.persistent _ _ _ _ _ opt p
  have masked := Binary.map seed (prices.pair masks.snd) fun _ d ↦
    maskCode (w := v) (A := fun i ↦ Relax.core (x i)) d.fst d.snd
  obtain ⟨k,a,spec,data⟩ := scanCode trialList r (G := G) seed arg.fst.snd.fst masks.snd masked
    (fun i ↦ Pack.mono (pack i) (facts i).core_sub) (fun i ↦ (facts i).supported)
  refine ⟨k,a,?_,?_,data⟩
  · intro i j ready
    obtain ⟨sub,odd,inside⟩ := (spec i).sound j ready
    exact ⟨sub.trans (facts i).core_sub,odd,inside⟩
  intro i Y h good
  obtain ⟨j,on,eq⟩ := goodCapture _ _ _ _ h.1 h.2.1 good _ (ok i).1 (facts i) _ (spec i)
  have dec : (fun a b : Fin (n i) ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin (n i))) := Subsingleton.elim _ _
  rw [dec] at eq
  exact ⟨j,on,eq.symm⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

end

/-! # Recursive calls with the residual target -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)}
    {w : ∀ i, Fin (n i) → ℤ} {r g : ℕ}

theorem cutStep (code : At g r) : OnCut g (r+1) := by
  intro Ω src n G A L w a arg data size pack ok
  let C := fun i ↦ enabled (G i) (a i)
  have flag : Binary src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map arg.fst.fst (arg.fst.snd.fst.pair data) fun _ x ↦ ?_
    exact (x.snd.fst.conj (independentCode (G := G) (P := fun i ↦ (a i).chosen)
      x.fst x.snd.snd.snd)).iff fun _ ↦ Iff.rfl
  let π := Subtype.val (p := C)
  let σ := Subtype.val (p := fun i ↦ ¬ C i)
  obtain ⟨b,hb,good⟩ := liftCode code (arg.pull π) (data.pull π)
    (fun i ↦ size i.1) (fun i ↦ pack i.1) (fun i ↦ ok i.1 i.property.1) (fun i ↦ i.property)
  obtain ⟨c,hc,bad⟩ := noneEnabled (a := fun i ↦ a (σ i)) (arg.pull σ) (fun i ↦ i.property)
  let ans : ∀ i, Reply (Fin (n i)) := fun i ↦ if h : C i then b ⟨i,h⟩ else c ⟨i,h⟩
  refine ⟨ans,?_,Binary.split flag ?_ ?_⟩
  · intro i
    dsimp only [ans]
    split
    · next h =>
      exact ⟨(hb ⟨i,h⟩).1,fun Y hy same ↦ (hb ⟨i,h⟩).2 Y hy same.2⟩
    · next h => exact hc ⟨i,h⟩
  · exact good.congr fun i ↦ by dsimp only [ans]; rw [dite_eq_left i.property]
  exact bad.congr fun i ↦ by dsimp only [ans]; rw [dite_eq_right i.property]

end GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

end

/-! # Optimizing over cuts in response to a good price -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)}
    {w : ∀ i, Fin (n i) → ℤ} {r g : ℕ}

theorem onPrice (search : OnCut g r) {v : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (prices : Binary src (fun i ↦ (Numbering.fin (n i)).weights (v i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (goodPrice (G i) (A i) (v i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨k,a,legal,hit,data⟩ := cuts r arg prices pack
  have count : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst.fst data fun _ d ↦ d.len
  have combine := answerTable (m := k) (fun i j ↦ agrees (a i j)) arg count
  have key := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst.fst (items.pair key.snd)
    (z := fun i ↦ (a i.1 i.2).encode (Numbering.fin (n i.1)))
    fun _ d ↦ d.fst.get (i := fun i ↦ i.2) d.snd
  obtain ⟨b,ok,out⟩ := combine (search base item (fun i ↦ size i.1) (fun i ↦ pack i.1)
    (fun i ↦ legal i.1 i.2))
  exact ⟨b,fun i ↦ ⟨(ok i).1,fun Y h good ↦ (ok i).2 Y h (hit i Y h good)⟩,out⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

end

/-! # Testing the ordinary candidate and exploring the price branch -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)}
    {w : ∀ i, Fin (n i) → ℤ} {r g : ℕ}

theorem oneProposal (search : OnCut g r) {p : ∀ i, Proposal (Fin (n i))}
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (data : Binary src (fun i ↦ (p i).encode (Numbering.fin (n i))))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (matchesPrice (G i) (A i) (p i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  refine answerPair (fun i Y ↦ (p i).set = Y)
    (fun i ↦ goodPrice (G i) (A i) (p i).price) arg ?_ (onPrice search arg data.snd size pack)
  obtain ⟨a,ok,out⟩ := directCode (S := fun i ↦ (p i).set) arg data.fst
  refine ⟨a,fun i ↦ ⟨(ok i).1,?_⟩,out⟩
  rintro Y h rfl
  exact (ok i).2 h

theorem optimize (search : OnCut g r)
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, optimal (G i) (A i) (L i) (w i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨k,p,find,data⟩ := findCode g r (w := w) arg.fst pack
  have count : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst.fst data fun _ d ↦ d.len
  have combine := answerTable (m := k) (fun i j ↦ matchesPrice (G i) (A i) (p i j)) arg count
  have key := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst.fst (items.pair key.snd)
    (z := fun i ↦ (p i.1 i.2).encode (Numbering.fin (n i.1)))
    fun _ d ↦ d.fst.get (i := fun i ↦ i.2) d.snd
  obtain ⟨b,ok,out⟩ := combine (oneProposal search base item (fun i ↦ size i.1) (fun i ↦ pack i.1))
  exact ⟨b,fun i ↦ finish _ _ _ _ _ _ (size i) (find i) (ok i),out⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Labelled

end

/-! # Group-labelled maximum weight stable sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

namespace Labelled

private structure Case (g r : ℕ) where
  n : ℕ
  G : Graph (Fin n)
  A : Finset (Fin n)
  L : Labelling.{0} n
  w : Fin n → ℤ
  order : L.m ≤ g
  pack : Pack G A r

theorem solve {g r : ℕ} (search : OnCut g r) : At g r := by
  by_contra bad
  let D := ICode × ℕ × ℕ
  let acc := fun (i : Case g r) (out : Value) ↦ ∃ a, optimal i.G i.A i.L i.w a ∧
    out = a.encode (Numbering.fin i.n)
  let input := fun i : Case g r ↦ request i.G i.A i.L i.w
  have miss (p : D) : ∃ i : Case g r,
      ¬ Runs p.1 p.2.1 p.2.2 (Gain.cost (input i)) (input i) (acc i) := by
    by_contra h
    exact bad ⟨p.1,p.2.1,p.2.2,fun {n} G A L w order pack ↦
      not_not.mp fun no ↦ h ⟨⟨n,G,A,L,w,order,pack⟩,no⟩⟩
  choose f hf using miss
  let src := fun i ↦ input (f i)
  have arg : Binary src src := Binary.arg _ _
  obtain ⟨a,ok,code⟩ := optimize search (Ω := D) (src := src) (n := fun i ↦ (f i).n)
    (G := fun i ↦ (f i).G) (A := fun i ↦ (f i).A)
    (L := fun i ↦ (f i).L) (w := fun i ↦ (f i).w)
    arg (fun i ↦ (f i).order) (fun i ↦ (f i).pack)
  obtain ⟨q,d,e,run⟩ := code.finish
  let i : D := (q,d,e)
  obtain ⟨t,v,he,hn,ht,hb,hv⟩ := run i
  exact hf i ⟨t,v,he,hn,ht,hb,a i,ok i,hv⟩

end Labelled

theorem labelledPricing :
    open Matrix in
    ∀ g r : ℕ, Labelled.At g r := by
  intro g r
  induction r with
  | zero => exact Labelled.solve (Labelled.emptyCut g)
  | succ r ih => exact Labelled.solve (Labelled.cutStep ih)

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # An integral tangent direction detecting the half-grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Clause (Literal)

namespace Residue

/-- Compare the two fractional parts so that opposite signs exchange the tests. -/
def step (x : ℚ) : ℤ :=
  if Int.fract x < Int.fract (-x) then 1 else
  if Int.fract (-x) < Int.fract x then -1 else 0

theorem bound (x : ℚ) : |step x| ≤ 1 := by
  unfold step
  split_ifs <;> norm_num

theorem neg (x : ℚ) : step (-x) = -step x := by
  unfold step
  rw [neg_neg]
  split_ifs <;> norm_num
  linarith

private theorem shift (x : ℚ) (a : ℤ) : step (x + a) = step x := by
  have eq : -(x + (a : ℚ)) = -x + ((-a : ℤ) : ℚ) := by simp [add_comm]
  unfold step
  rw [eq, Int.fract_add_intCast, Int.fract_add_intCast]

theorem cancel {x y : ℚ} {a : ℤ} (h : x + y = a) : step x + step y = 0 := by
  rw [show y = -x + (a : ℚ) by linarith, shift, neg, add_neg_cancel]

theorem half {x : ℚ} {a : ℤ} (h : 2 * x = a) : step x = 0 := by
  rw [two_mul] at h
  have := cancel h
  omega

theorem integral (a : ℤ) : step a = 0 :=
  half (a := 2 * a) (by simp)

theorem twice {x : ℚ} (h : step x = 0) : ∃ t : ℤ, 2 * x = t := by
  have eq : Int.fract x = Int.fract (-x) := by
    unfold step at h
    split_ifs at h <;> first | contradiction | exact le_antisymm (not_lt.mp ‹_›) (not_lt.mp ‹_›)
  refine ⟨⌊x⌋ - ⌊-x⌋, ?_⟩
  rw [Int.cast_sub]
  unfold Int.fract at eq
  linarith

variable {V : Type}

theorem signed (z : V → ℚ) (i : Literal V) :
    atLit (lifted (step ∘ z)) i = (step (atLit z i) : ℚ) := by
  rcases i with ⟨i, b⟩
  cases b <;> simp [atLit, act, lifted, neg]

theorem directions (C : System V) (d : Literal V → ℤ) (z : V → ℚ) :
    tangent C d z (lifted (step ∘ z)) ∧ tangent C d z (-(lifted (step ∘ z))) := by
  let v := lifted (step ∘ z)
  have opp (i : Literal V) : atLit (-v) i = -atLit v i := by
    rcases i with ⟨i, b⟩
    cases b <;> simp [atLit, act]
  have un (i) (h : atLit z i = (C.upper i : ℚ)) : atLit v i = 0 := by
    rw [signed, h, integral, Int.cast_zero]
  have pr (i j) (h : atLit z i + atLit z j = (C.bound i j : ℚ)) :
      atLit v i + atLit v j = 0 := by
    rw [signed, signed, ← Int.cast_add, cancel h, Int.cast_zero]
  have aux (i) (h : 2 * atLit z i = (d i : ℚ)) : atLit v i = 0 := by
    rw [signed, half h, Int.cast_zero]
  refine ⟨⟨fun i h ↦ (un i h).le, fun i j _ h ↦ (pr i j h).le, fun i h ↦ (aux i h).le⟩,
    ?_, ?_, ?_⟩
  · intro i h
    rw [opp, un i h, neg_zero]
  · intro i j _ h
    rw [opp, opp, ← neg_add, pr i j h, neg_zero]
  · intro i h
    rw [opp, aux i h, neg_zero]

end Residue

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

end

/-! # Half-integrality and uniqueness for separating prices -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Clause (Literal)
open Finset Matrix

variable {n : ℕ} {C : System (Fin n)} {d : Literal (Fin n) → ℤ} {z : Fin n → ℚ}

private theorem box_bounds (h : region C d z) (i : Fin n) :
    -(C.k : ℚ) ≤ z i ∧ z i ≤ C.k := by
  have up (j) : atLit z j ≤ C.k := (h.1 j).trans (by exact_mod_cast C.box j)
  have lo : -z i ≤ C.k := up (i, false)
  exact ⟨neg_le.mp lo, up (i, true)⟩

private theorem step_box (h : region C d z) : restricts C.k (Residue.step ∘ z) := by
  intro i
  change |Residue.step (z i)| ≤ _
  by_cases zero : C.k = 0
  · have bounds := box_bounds h i
    rw [zero, Nat.cast_zero, neg_zero] at bounds
    have eq : z i = ((0 : ℤ) : ℚ) := by simpa using bounds.2.antisymm bounds.1
    rw [eq, Residue.integral]
    simp [zero]
  exact (Residue.bound _).trans (by omega)

private theorem profit_lift (w x : Fin n → ℤ) :
    profit w (lifted x) = ((w ⬝ᵥ x : ℤ) : ℚ) := by
  simp [profit, lifted, dotProduct]

private theorem profit_grid (w x : Fin n → ℤ) :
    profit w (grid x) = ((w ⬝ᵥ x : ℤ) : ℚ) / 2 := by
  simp [profit, grid, dotProduct, sum_div, mul_div_assoc]

theorem halfGridOfTangent (h : (
    open scoped Classical in
    ∀ {V : Type} [Fintype V] (C : System V) (d : Literal V → ℤ) (w : V → ℤ)
      (z v : V → ℚ), best C d w z → tangent C d z v → profit w v ≤ 0)) :
    open scoped Classical in
    ∀ {n : ℕ} (C : System (Fin n)) (d : Literal (Fin n) → ℤ) (w : Fin n → ℤ)
      (z : Fin n → ℚ), separates C.k w → best C d w z →
      ∃ t : Fin n → ℤ, restricts C.k t ∧ z = grid t := by
  intro n C d w z sep opt
  let v := Residue.step ∘ z
  obtain ⟨pos, neg⟩ := Residue.directions C d z
  have up := h C d w z (lifted v) opt pos
  have lo := h C d w z (-(lifted v)) opt neg
  have eq : profit w (-(lifted v)) = -profit w (lifted v) := by
    simp [profit, sum_neg_distrib]
  rw [eq] at lo
  have zero : profit w (lifted v) = 0 := by linarith
  rw [profit_lift] at zero
  have vz : v = 0 := sep v 0 (step_box opt.1) (by intro i; simp) (by simpa using zero)
  have half (i) : ∃ t : ℤ, 2 * z i = t := Residue.twice (congrFun vz i)
  choose t ht using half
  refine ⟨t, ?_, funext fun i ↦ ?_⟩
  · intro i
    have bound : |(t i : ℚ)| ≤ 2 * C.k := by
      rw [← ht i, abs_le]
      constructor <;> linarith [box_bounds opt.1 i]
    exact_mod_cast bound
  · unfold grid
    linarith [ht i]

theorem uniqueOfGrid (h : (
    open scoped Classical in
    ∀ {n : ℕ} (C : System (Fin n)) (d : Literal (Fin n) → ℤ) (w : Fin n → ℤ)
      (z : Fin n → ℚ), separates C.k w → best C d w z →
      ∃ t : Fin n → ℤ, restricts C.k t ∧ z = grid t)) :
    open scoped Classical in
    ∀ {n : ℕ} (C : System (Fin n)) (d : Literal (Fin n) → ℤ) (w : Fin n → ℤ)
      (z y : Fin n → ℚ), separates C.k w → best C d w z → best C d w y → z = y := by
  intro n C d w z y sep bestZ bestY
  have eq := (bestY.2 z bestZ.1).antisymm (bestZ.2 y bestY.1)
  obtain ⟨t, ht, rfl⟩ := h C d w z sep bestZ
  obtain ⟨u, hu, rfl⟩ := h C d w y sep bestY
  rw [profit_grid, profit_grid] at eq
  have same : ((w ⬝ᵥ t : ℤ) : ℚ) = ((w ⬝ᵥ u : ℤ) : ℚ) := by linarith
  exact congrArg grid (sep t u ht hu (Int.cast_injective same))

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

/-! # Reindexing graphs and odd-walk packings by a vertex numbering -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type}

def indexGraph (L : Numbering V) (G : Graph V) : Graph (Fin L.n) :=
  ⟨fun i j ↦ G.adj (L.e i) (L.e j), fun _ _ h ↦ G.sym h⟩

def indexSet (L : Numbering V) (A : Finset V) : Finset (Fin L.n) :=
  A.map L.e.symm.toEmbedding

theorem mem_indexSet {L : Numbering V} {A : Finset V} {i : Fin L.n} :
    i ∈ indexSet L A ↔ L.e i ∈ A := by
  simp [indexSet]

theorem indexGraph_eq (L : Numbering V) (G : Graph V) :
    (Numbering.fin L.n).graph (indexGraph L G) = L.graph G := rfl

theorem indexBits (L : Numbering V) (A : Finset V) :
    (Numbering.fin L.n).bits (indexSet L A) = L.bits A := by
  simp only [Numbering.bits, Numbering.table, mem_indexSet]
  rfl

private theorem mapWalk (L : Numbering V) {G : Graph V} {B : Finset (Fin L.n)}
    {i j : Fin L.n} {b : Bool} {n : ℕ} (h : Walk (indexGraph L G) B 0 i j b n) :
    Walk G (B.map L.e.toEmbedding) 0 (L.e i) (L.e j) b n := by
  induction h with
  | nil hi => exact .nil (mem_map_of_mem _ hi)
  | @step i j k b n hi edge _ ih =>
    exact .step (y := L.e j) (mem_map_of_mem _ hi) edge ih

theorem indexPack (L : Numbering V) {G : Graph V} {A : Finset V} {r : ℕ}
    (p : Pack G A r) : Pack (indexGraph L G) (indexSet L A) r := by
  intro m B sub dis odd
  refine p (fun i ↦ (B i).map L.e.toEmbedding) ?_ ?_ ?_
  · intro i x hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
    exact mem_indexSet.mp (sub i hj)
  · intro i j ne
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hi
    obtain ⟨v, hv, eq⟩ := mem_map.mp hj
    exact disjoint_left.mp (dis ne) hu (L.e.injective eq ▸ hv)
  · intro i
    obtain ⟨x, n, walk⟩ := odd i
    exact ⟨L.e x, n, mapWalk L walk⟩

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # A rectangular LP for signed boxes

Use a row for every ordered pair of literals. If they lie over the same
coordinate, impose the doubled unary bound and the half bound together.
For distinct coordinates the omitted edges are redundant by the box cap.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Clause (Literal)
open Matrix FiniteLP

namespace BoxLP

variable {n : ℕ}

def rows (n : ℕ) := (Numbering.fin n).node.prod (Numbering.fin n).node

def coeff (i : Literal (Fin n)) (k : Fin n) : ℤ :=
  if i.1 = k then act i.2 1 else 0

def entry (i j : Literal (Fin n)) (k : Fin n) : ℤ :=
  coeff i k + (if i.1 = j.1 then coeff i k else coeff j k)

def rhs (C : System (Fin n)) (d : Literal (Fin n) → ℤ) (i j : Literal (Fin n)) : ℤ :=
  if i.1 = j.1 then min (2 * C.upper i) (d i) else C.bound i j

variable (C : System (Fin n)) (d : Literal (Fin n) → ℤ) (w : Fin n → ℤ)

def model : Problem (Fin (rows n).n) (Fin n) where
  A := Matrix.of fun r ↦ let p := (rows n).e r; entry p.1 p.2
  b := fun r ↦ let p := (rows n).e r; rhs C d p.1 p.2
  c := w

theorem small : (model C d w).Small 2 := by
  intro r k
  have range (i : Literal (Fin n)) : -1 ≤ coeff i k ∧ coeff i k ≤ 1 := by
    unfold coeff act
    split_ifs <;> norm_num
  let p := (rows n).e r
  change (entry p.1 p.2 k).natAbs.size ≤ 2
  apply Nat.size_le.mpr
  have := range p.1
  have := range p.2
  unfold entry
  split <;> omega

private theorem eval_one (z : Fin n → ℚ) (i : Literal (Fin n)) :
    ∑ k, (coeff i k : ℚ) * z k = atLit z i := by
  rcases i with ⟨j,b⟩
  rw [Finset.sum_eq_single j]
  · cases b <;> simp [coeff, atLit, act]
  · intro k _ ne
    simp [coeff, ne.symm]
  simp

theorem eval (z : Fin n → ℚ) (r : Fin (rows n).n) :
    ((model C d w).A.map (Int.castRingHom ℚ) *ᵥ z) r =
      let p := (rows n).e r
      if p.1.1 = p.2.1 then 2 * atLit z p.1 else atLit z p.1 + atLit z p.2 := by
  let p := (rows n).e r
  change (∑ k, (entry p.1 p.2 k : ℚ) * z k) = _
  by_cases h : p.1.1 = p.2.1 <;>
    simp only [entry, show (rows n).e r = p from rfl, h, ↓reduceIte, Int.cast_add,
      add_mul, Finset.sum_add_distrib, eval_one, two_mul]

theorem noRay : (model C d w).noRay := by
  intro z hz
  have le (i : Literal (Fin n)) : 2 * atLit z i ≤ 0 := by
    have h := hz ((rows n).e.symm (i,i))
    rw [eval] at h
    simpa using h
  have zero : z = 0 := by
    funext k
    have a : 2 * z k ≤ 0 := le (k,true)
    have b : 2 * -z k ≤ 0 := le (k,false)
    change z k = 0
    linarith
  rw [zero, dotProduct_zero]

theorem feasible (z : Fin n → ℚ) : (model C d w).holds z ↔ region C d z := by
  constructor
  · intro h
    have unary (i : Literal (Fin n)) :
        2 * atLit z i ≤ 2 * (C.upper i : ℚ) ∧ 2 * atLit z i ≤ (d i : ℚ) := by
      have a := h ((rows n).e.symm (i,i))
      rw [eval] at a
      simpa [model, rhs, le_min_iff] using a
    refine ⟨fun i ↦ by linarith [(unary i).1], ?_, fun i ↦ (unary i).2⟩
    intro i j e
    have a := h ((rows n).e.symm (i,j))
    rw [eval] at a
    simpa [model, rhs, e.1] using a
  intro h r
  rw [eval]
  let p := (rows n).e r
  change (if p.1.1 = p.2.1 then 2 * atLit z p.1 else atLit z p.1 + atLit z p.2) ≤
    (rhs C d p.1 p.2 : ℚ)
  unfold rhs
  split
  · simp only [Int.cast_min, Int.cast_mul, Int.cast_ofNat, le_min_iff]
    exact ⟨by linarith [h.1 p.1], h.2.2 p.1⟩
  next ne =>
    by_cases low : C.bound p.1 p.2 < 2 * (C.k : ℤ)
    · exact h.2.1 _ _ ⟨ne,low⟩
    have cap (i) : atLit z i ≤ (C.k : ℚ) := (h.1 i).trans (by exact_mod_cast C.box i)
    have hi : 2 * (C.k : ℚ) ≤ (C.bound p.1 p.2 : ℚ) := by exact_mod_cast le_of_not_gt low
    linarith [cap p.1, cap p.2]

theorem decode (z : Fin n → ℚ) (h : (model C d w).maximizes z) : best C d w z :=
  ⟨(feasible C d w z).mp h.1, fun y hy ↦ h.2 y ((feasible C d w y).mpr hy)⟩

end BoxLP

open BoxLP

theorem bestExists {n : ℕ} (C : System (Fin n)) (d : Literal (Fin n) → ℤ) (w : Fin n → ℤ)
    (h : ∃ x, region C d x) : ∃ z, best C d w z := by
  obtain ⟨q,a,b,run⟩ := FiniteLP.optional 2
  obtain ⟨_,_,_,_,_,_,p,x,_,opt,_⟩ := run (model C d w) (small C d w) (noRay C d w)
  obtain ⟨z,hz⟩ := h
  exact ⟨_, decode C d w _ (opt ⟨z, (BoxLP.feasible C d w z).mpr hz⟩)⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

end

/-! # Encoding box inequalities in literal-pair order -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box.BoxLP

open Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open WalkLP (states statesCount nodeParts atKey)

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
  {u v : ∀ i, Literal (Fin (n i))} {k : ∀ i, Fin (n i)}
  {C : ∀ i, System (Fin (n i))} {d : ∀ i, Literal (Fin (n i)) → ℤ}

private theorem coeffCode (h : SP E (fun i ↦ .idx (n i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (j : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .rat (coeff (u i) (k i))) := by
  obtain ⟨x,b⟩ := nodeParts h p
  have sign := (b.eqFin (WalkLP.side true)).iff (B := fun i ↦ (u i).2 = true)
    fun _ ↦ Numbering.binary.e.symm.injective.eq_iff
  have one := Run.oneQ E
  refine ((x.eqFin j).ite (sign.ite one one.negQ) (Run.zeroQ E)).congr fun i ↦ ?_
  by_cases eq : (u i).1 = k i <;> cases s : (u i).2 <;> simp [coeff, eq, act, s]

private theorem rowCode (h : SP E (fun i ↦ .idx (n i)))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ .integerVector (entry (u i) (v i))) := by
  have same := (nodeParts h p).1.eqFin (nodeParts h q).1
  refine h.vector fun _ l j ↦ ?_
  have a := coeffCode (h.pull l) (p.pull l) j
  have b := coeffCode (h.pull l) (q.pull l) j
  refine ((same.pull l).ite (a.addQ a) (a.addQ b)).congr fun i ↦ ?_
  by_cases eq : (u i.1).1 = (v i.1).1 <;> simp [entry,eq]

theorem matrixCode (h : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ (rows (n i)).table fun p ↦ .integerVector (entry p.1 p.2)) := by
  let L := fun i ↦ states (n i)
  have len := statesCount h
  refine NumberLP.prodTable L L (fun _ p ↦ .integerVector (entry p.1 p.2)) len ?_
  refine len.vec fun F l a ↦ (len.pull l).vec fun U r b ↦ ?_
  have key := atKey (E := F) (fun i ↦ L i.1) a
  exact rowCode (h.pull (r.trans l)) (key.pull r) (atKey (E := U) (fun i ↦ L i.1.1) b)

theorem boundsCode (h : SP E (fun i ↦ .idx (n i)))
    (info : SP E (fun i ↦ data (C i)))
    (lim : SP E (fun i ↦ (states (n i)).weights (d i))) :
    SP E (fun i ↦ (rows (n i)).weights fun p ↦ rhs (C i) (d i) p.1 p.2) := by
  let L := fun i ↦ states (n i)
  have len := statesCount h
  refine NumberLP.prodTable L L (fun i p ↦ .rat (rhs (C i) (d i) p.1 p.2)) len ?_
  refine len.vec fun F l a ↦ (len.pull l).vec fun U r b ↦ ?_
  have p := atKey (E := F) (fun i ↦ L i.1) a
  have q := atKey (E := U) (fun i ↦ L i.1.1) b
  have same := ((nodeParts (h.pull l) p).1.pull r).eqFin (nodeParts (h.pull (r.trans l)) q).1
  have up := (info.snd.fst.pull l).entry a
  have aux := (lim.pull l).entry a
  have pair := (((info.snd.snd.pull l).get (i := fun i ↦ i.2) a).pull r).entry b
  refine (same.ite (((up.addQ up).minQ aux).pull r) pair).congr fun i ↦ ?_
  by_cases eq : ((L i.1.1).e i.1.2).1 = ((L i.1.1).e i.2).1 <;>
    simp [rhs, L, states, WalkLP.vertices] at eq ⊢ <;> simp [eq,two_mul] <;> rfl

end GroupOptimization.DeltaModularIP.Shared.Stable.Box.BoxLP

/-! # Returning vertex sets from a numbered graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V H : Type} {L : Numbering V}

def pushSet (L : Numbering V) (S : Finset (Fin L.n)) := S.map L.e.toEmbedding

theorem in_pushSet {x : Fin L.n} {S : Finset (Fin L.n)} :
    L.e x ∈ pushSet L S ↔ x ∈ S := by
  simp [pushSet]

theorem pushSum [AddCommMonoid H] (w : V → H) (S : Finset (Fin L.n)) :
    ∑ x ∈ pushSet L S, w x = ∑ i ∈ S, w (L.e i) := by
  rw [pushSet, sum_map]
  rfl

theorem pushBits (L : Numbering V) (S : Finset (Fin L.n)) :
    L.bits (pushSet L S) = (Numbering.fin L.n).bits S := by
  unfold Numbering.bits Numbering.table
  congr 1
  funext i
  simp only [in_pushSet]
  congr 2

theorem pushIndependent {G : Graph V} {S : Finset (Fin L.n)} :
    Independent G (pushSet L S) ↔
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ G.adj (L.e x) (L.e y) := by
  constructor
  · exact fun h _ hx _ hy ↦ h (in_pushSet.mpr hx) (in_pushSet.mpr hy)
  intro h x hx y hy
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  exact h ha hb

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Completeness and objective preservation of the decoded assignment -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n : ℕ} (C : System (Fin n)) (L : Labelling.{0} n) (w : Fin n → ℤ)

def numbered (C : System (Fin n)) := indexGraph (points n) (graph C)

def domain (C : System (Fin n)) := indexSet (points n) (active C)

def recover (a : Reply (Fin (points n).n)) : Reply (Fin n) :=
  let S := pushSet (points n) a.chosen
  ⟨a.ok ∧ Complete S,univ.filter fun i ↦ read S i = true⟩

theorem goodSet (S : Finset (Fin (points n).n)) :
    Labelled.accepts (numbered C) (domain C) (labels L) S ↔
      let Y := pushSet (points n) S
      Y ⊆ active C ∧ Independent (graph C) Y ∧ (∑ x ∈ Y, label L.γ x) = L.r := by
  have sub : S ⊆ domain C ↔ pushSet (points n) S ⊆ active C := by
    constructor
    · intro inc x hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact mem_indexSet.mp (inc hj)
    exact fun h _ hi ↦ mem_indexSet.mpr (h (in_pushSet.mpr hi))
  simp only [Labelled.accepts, sub, pushIndependent, pushSum]
  rfl

private theorem lift_set {V : Type} (K : Numbering V) (Y : Finset V) :
    pushSet K (indexSet K Y) = Y := by
  ext x
  obtain ⟨i,rfl⟩ := K.e.surjective x
  rw [in_pushSet, mem_indexSet]

theorem correct {a : Reply (Fin (points n).n)}
    (opt : Labelled.optimal (numbered C) (domain C) (labels L) (prices w) a) :
    answer C w L (recover a) := by
  let Y := pushSet (points n) a.chosen
  have eq : (fun i ↦ decide (i ∈ (recover a).chosen)) = read Y := by
    funext i
    simp [recover,Y]
  unfold answer
  rw [eq]
  constructor
  · rintro ⟨ok,full⟩
    obtain ⟨inc,ind,sum⟩ := (goodSet C L _).mp (opt.1 ok)
    obtain ⟨lab,all,_⟩ := bonus C w L.γ _ ind
    refine ⟨(equivalence C _).mpr ?_,lab.symm.trans sum⟩
    rw [← all full]
    exact ⟨inc,ind⟩
  rintro b ⟨fit,hb⟩
  have slot := (equivalence C b).mp fit
  have test : Labelled.accepts (numbered C) (domain C) (labels L) (indexSet (points n) (select b)) := by
    rw [goodSet]
    simp only [lift_set]
    refine ⟨slot.1,slot.2,?_⟩
    rw [(bonus C w L.γ _ slot.2).1,read_select,hb]
  obtain ⟨ok,le⟩ := opt.2 _ test
  have ind := ((goodSet C L _).mp (opt.1 ok)).2.1
  have cost : ∑ x ∈ select b, reward w x ≤ ∑ x ∈ Y, reward w x := by
    have h := pushSum (L := points n) (reward w) (indexSet (points n) (select b))
    rw [lift_set] at h
    rw [h, show Y = pushSet (points n) a.chosen from rfl, pushSum]
    exact le
  obtain ⟨full,better⟩ := (bonus C w L.γ _ ind).2.2 b cost
  exact ⟨⟨ok,full⟩,better⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause

end

/-! # Extending a balanced coloring to the separate complement vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause

open Finset
open scoped Classical

variable {V : Type} [Fintype V] (B : Finset (Point V))

def originals : Finset V := univ.filter fun i ↦ Sum.inl i ∈ B

/-- If neither original is present, the two detached complements are
ordered by their distinct original indices. -/
private def earlier (i j : V) : Bool :=
  decide (Fintype.equivFin V i < Fintype.equivFin V j)

private theorem distinct {i j : V} (ne : i ≠ j) : earlier i j ≠ earlier j i := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne ne) with h | h
  · simp [earlier, h, h.asymm]
  simp [earlier, h, h.asymm]

private def extend (c : V → Bool) : Point V → Bool
  | .inl i => c i
  | .inr (i,y) =>
    if i ∈ originals B then !(c i)
    else if y.1 ∈ originals B then !(c y.1 == y.2)
    else earlier i y.1

private theorem ref_color (c : V → Bool) (x y : Literal V) (mem : ref x y ∈ B) :
    extend B c (ref x y) =
      if x.1 ∈ originals B then (c x.1 == x.2)
      else if y.1 ∈ originals B then !(c y.1 == y.2)
      else earlier x.1 y.1 := by
  rcases x with ⟨i, b⟩
  cases b with
  | false => simp [ref, extend]
  | true =>
    have h : i ∈ originals B := mem_filter.mpr ⟨mem_univ _, mem⟩
    simp [ref, extend, h]

theorem extend_proper (C : System V) (bal : Balanced C (originals B)) :
    ∃ d, Proper (graph C) B d := by
  obtain ⟨c, proper⟩ := bal
  refine ⟨extend B c, ?_⟩
  intro u hu v hv edge
  rcases edge with link | ⟨x, y, ban, rfl, rfl⟩
  · have opposite (i : V) (hi : Sum.inl i ∈ B) (y : Literal V) :
        extend B c (.inl i) ≠ extend B c (.inr (i,y)) := by
      have h : i ∈ originals B := mem_filter.mpr ⟨mem_univ _, hi⟩
      simp [extend, h]
    rcases u with i | ⟨i, x⟩ <;> rcases v with j | ⟨j, y⟩
    · exact link.elim
    · change i = j at link
      subst j
      exact opposite i hu y
    · change j = i at link
      subst i
      exact (opposite j hv x).symm
    exact link.elim
  rw [ref_color B c x y hu, ref_color B c y x hv]
  by_cases hx : x.1 ∈ originals B
  · by_cases hy : y.1 ∈ originals B
    · simpa only [ite_eq_left hx, ite_eq_left hy] using proper x y hx hy ban
    simp [hx, hy]
  by_cases hy : y.1 ∈ originals B
  · simp [hx, hy]
  simpa [hx, hy] using distinct (C.diff ban)

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause

end

/-! # Odd walks in disjoint regions give disjoint unbalanced projections -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause

open Finset
open scoped Classical

private theorem no_odd {W : Type} {G : Graph W} {B : Finset W} {c : W → Bool}
    (proper : Proper G B c) : ¬ Odd G B := by
  have parity {x y : W} {b : Bool} {l : ℕ} (walk : Walk G B 0 x y b l) :
      b = (c x != c y) := by
    induction walk with
    | nil => simp
    | @step x y z b l hx edge tail ih =>
      have flip : ∀ i j k : Bool, i ≠ j → (!(j != k)) = (i != k) := by decide
      rw [ih]
      exact flip _ _ _ (proper hx tail.start edge)
  rintro ⟨x, l, closed⟩
  simpa using parity closed

theorem preserve :
    open Matrix in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {V : Type} [Fintype V] (C : System V) (r : ℕ),
      Packing C r → Pack (graph C) (active C) r := by
  intro V _ C r packing m B _ disjoint odd
  refine packing (fun i ↦ originals (B i)) ?_ ?_
  · intro i j ne
    exact disjoint_left.mpr fun _ hi hj ↦ disjoint_left.mp (disjoint ne)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · intro i balanced
    obtain ⟨c, proper⟩ := extend_proper (B i) C balanced
    exact no_odd proper (odd i)

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause

/-! # From the doubled grid to an orientation of the changed sites -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Finset
open scoped Classical

open Matrix
open Clause (Literal)

variable {V H : Type} {C : System V} {x t w : V → ℤ} {s : Step V}

theorem near_grid (h : region C (allLimits x) (grid t)) (i : V) :
    |t i - 2 * x i| ≤ 1 := by
  have p := h.2.2 (i, true)
  have m := h.2.2 (i, false)
  simp [atLit, act, grid, allLimits] at p m
  rw [abs_le]
  constructor
  · have b : (-1 : ℚ) ≤ (t i : ℚ) - 2 * (x i : ℚ) := by linarith
    exact_mod_cast b
  have b : (t i : ℚ) - 2 * (x i : ℚ) ≤ 1 := by linarith
  exact_mod_cast b

theorem find_step [Fintype V] (h : region C (allLimits x) (grid t)) :
    ∃ s : Step V, s.close x t := by
  let s : Step V := ⟨univ.filter (fun i ↦ t i ≠ 2 * x i),fun i ↦ decide (2 * x i < t i)⟩
  refine ⟨s,?_⟩
  intro i
  have b := abs_le.mp (near_grid h i)
  simp [s,act]
  split_ifs <;> omega

theorem relax {z : V → ℚ} (h : region C (allLimits x) z) (P : Finset (Literal V)) :
    region C (limits C x P) z := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i
  unfold limits
  split
  · exact h.2.2 i
  have u : atLit z i ≤ (C.k : ℚ) := (h.1 i).trans (by exact_mod_cast C.box i)
  push_cast
  exact mul_le_mul_of_nonneg_left u (by norm_num)

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

end

/-! # Signed changes in tags and profits -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Finset
open scoped Classical

open Matrix
open Clause (Literal)

variable {V H : Type} {C : System V} {x t w : V → ℤ} {s : Step V}

variable [Fintype V]

theorem Step.tag_move [AddCommGroup H] (s : Step V) (S : Finset V) (x : V → ℤ) (l : V → H) :
    tag l (x + s.offset S) = tag l x + ∑ i ∈ S, s.orient l i := by
  simp only [tag, Pi.add_apply, add_smul, sum_add_distrib]
  congr 1
  simp only [Step.offset,ite_smul,zero_smul,← sum_filter]
  refine sum_congr (by simp) fun i _ ↦ ?_
  simp only [Step.orient,act]
  split <;> simp

theorem Step.profit_move (s : Step V) (S : Finset V) (w : V → ℤ) :
    w ⬝ᵥ s.offset S = ∑ i ∈ S, s.orient w i := by
  simp only [dotProduct,Step.offset, mul_ite, mul_zero, ← sum_filter]
  refine sum_congr (by simp) fun i _ ↦ ?_
  simp [act,Step.orient]

theorem Step.back_profit (s : Step V) (S : Finset V) (w : V → ℤ) :
    profit w (fun i ↦ -(s.offset S i : ℚ)) = -((∑ i ∈ S, s.orient w i : ℤ) : ℚ) := by
  rw [← s.profit_move]
  simp [profit, dotProduct, sum_neg_distrib]

theorem Step.split_profit (s : Step V) (w : V → ℤ) (v : V → ℚ) :
    profit w v = profit w (s.still v) + profit (s.orient w) (s.moving v) := by
  unfold profit
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s.D
  · cases h : s.dir i <;> simp [Step.still, Step.moving, Step.orient, act, hi, h]
  simp [Step.still,Step.moving,hi]

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

end

/-! # Splitting a tangent direction along an oriented half step

A tight pair has even total on the doubled grid, so both ends changed
or neither did. The unchanged part therefore preserves the original
tangent inequalities. On the changed part the signs give the rules of
the motion, and retained outward bounds forbid positive components.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Clause (Literal)
open scoped Classical

variable {V : Type} {s : Step V} {x t : V → ℤ}

private theorem split_grid (t : V → ℤ) (i : Literal V) :
    2 * atLit (grid t) i = ((atLit t i : ℤ) : ℚ) := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [atLit, act, grid] <;> ring

private theorem split_close (h : s.close x t) (i : Literal V) :
    atLit t i = 2 * atLit x i +
      (if i.1 ∈ s.D then (if i.2 = s.dir i.1 then 1 else -1) else 0) := by
  rcases i with ⟨i,b⟩
  cases b <;> cases e : s.dir i <;> by_cases hi : i ∈ s.D <;>
    simp [atLit, act, h i, hi, e] <;> omega

private theorem split_parity (h : s.close x t) (i j : Literal V) {b : ℤ}
    (eq : atLit (grid t) i + atLit (grid t) j = (b : ℚ)) :
    i.1 ∈ s.D ↔ j.1 ∈ s.D := by
  have doubled : ((atLit t i : ℤ) : ℚ) + ((atLit t j : ℤ) : ℚ) = 2 * (b : ℚ) := by
    rw [← split_grid, ← split_grid, ← mul_add, eq]
  have total : atLit t i + atLit t j = 2 * b := by exact_mod_cast doubled
  rw [split_close h i, split_close h j] at total
  by_cases hi : i.1 ∈ s.D <;> by_cases hj : j.1 ∈ s.D <;> simp [hi,hj] at total ⊢
  all_goals split_ifs at total <;> omega

private theorem split_still (s : Step V) (v : V → ℚ) (i : Literal V) :
    atLit (s.still v) i = if i.1 ∈ s.D then 0 else atLit v i := by
  by_cases hi : i.1 ∈ s.D <;> simp [atLit, Step.still, hi, act]

private theorem split_negative (s : Step V) (v : V → ℚ) (i : V) :
    atLit v (s.neg i) = -s.orient v i := by
  cases e : s.dir i <;> simp [atLit, Step.neg, Step.orient, act, e]

theorem splitStep :
    open Finset Matrix in
    ∀ {V : Type} (C : System V) (s : Step V) (x t : V → ℤ),
      holds C x → s.close x t → region C (allLimits x) (grid t) →
      ∀ (T : Finset V), T ⊆ s.D →
      ∀ v, tangent C (limits C x (s.pins T)) (grid t) v →
        tangent C (allLimits x) (grid t) (s.still v) ∧
        Motion.permits (s.rules C (grid t)) (s.moving v) ∧
        ∀ i ∈ T, s.moving v i ≤ 0 := by
  intro V C s x t _ close _ T sub v hv
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i eq
    rw [split_still]
    split
    · exact le_rfl
    exact hv.1 i eq
  · intro i j edge eq
    simp only [split_still, split_parity close i j eq]
    split
    · simp
    exact hv.2.1 i j edge eq
  · intro i eq
    rw [split_grid] at eq
    have hi : atLit t i = allLimits x i := by exact_mod_cast eq
    rw [split_close close i, allLimits] at hi
    have changed : i.1 ∈ s.D := by
      by_contra out
      rw [ite_eq_right out] at hi
      omega
    rw [split_still, ite_eq_left changed]
  · intro i out
    exact ite_eq_right out
  · rintro i j ⟨hi,hj,edge,eq⟩
    have le := hv.2.1 _ _ edge eq
    rw [split_negative, ← sub_eq_add_neg] at le
    rw [Step.moving, Step.moving, ite_eq_left hi, ite_eq_left hj]
    exact sub_nonpos.mp le
  · rintro i j ⟨hi,hj,edge,eq⟩
    rw [Step.moving, Step.moving, ite_eq_left hi, ite_eq_left hj]
    exact hv.2.1 _ _ edge eq
  intro i hi
  have pin : s.pos i ∈ s.pins T := Finset.mem_image_of_mem _ hi
  have eq : atLit t (s.pos i) = limits C x (s.pins T) (s.pos i) := by
    rw [split_close close, limits, ite_eq_left pin]
    simp [Step.pos, sub hi]
  rw [Step.moving, ite_eq_left (sub hi)]
  exact hv.2.2 (s.pos i) (by rw [split_grid, eq])

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

/-! # Encoding rewards and labels on the expanded graph

True vertices receive the original weight plus the bonus for an
entire row. Every false copy receives one bonus and the group identity.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause

open GroupSFM GroupSFM.Machine

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}

theorem pricesCode {w : ∀ i, Fin (n i) → ℤ}
    (weights : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .integerVector (prices (w i))) := by
  have bonus : SP E (fun i ↦ .rat (extra (w i))) :=
    ((Bid.budgetCode (w := w) weights).addQ (Run.oneQ E)).congr fun _ ↦ by simp [extra]
  have count := WalkLP.statesCount weights.len
  have shift := count.castQ.mulQ bonus
  refine NumberLP.sumTable (fun i ↦ Numbering.fin (n i)) (fun i ↦ WalkLP.places (n i))
    (fun i u ↦ .rat (reward (w i) u)) ?_ ?_
  · refine weights.len.vec fun _ l j ↦ ?_
    exact (((weights.pull l).entry j).addQ (shift.pull l)).congr fun i ↦ by
      simp [reward, WalkLP.states, WalkLP.vertices, Numbering.node, Numbering.prod,
        Numbering.fin, Numbering.binary]
      rfl
  exact (WalkLP.placesCount weights.len).vec fun _ l _ ↦ bonus.pull l

theorem labelsCode {L : ∀ i, Labelling.{0} (n i)}
    (lab : SP E (fun i ↦ (L i).input)) :
    SP E (fun i ↦ (labels (L i)).input) := by
  have size : SP E (fun i ↦ .idx (n i)) := lab.snd.fst.len
  have tags : SP E (fun i ↦ .labels (L i).e (labels (L i)).γ) := by
    refine NumberLP.sumTable (fun i ↦ Numbering.fin (n i)) (fun i ↦ WalkLP.places (n i))
      (fun i u ↦ .groupIndex (L i).e (label (L i).γ u)) lab.snd.fst ?_
    exact (WalkLP.placesCount size).vec fun _ l _ ↦ lab.labellingGroup.fst.pull l
  exact lab.fst.both (tags.both lab.snd.snd)

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause

/-! # Reading the assignment and testing completeness

An original variable is true exactly when the vertex in the first
block is present. A missing true vertex must have every copy in its row.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Finset (Point (Fin (n i)))}

private theorem present {u : ∀ i, Point (Fin (n i))}
    (bits : SP E (fun i ↦ (points (n i)).bits (S i)))
    (key : SP E (fun i ↦ (points (n i)).key (u i))) :
    SP E (fun i ↦ .bit (decide (u i ∈ S i))) := by
  refine (bits.get (i := fun i ↦ (points (n i)).e.symm (u i)) key).congr fun i ↦ ?_
  simp

theorem readCode (size : SP E (fun i ↦ .idx (n i)))
    (bits : SP E (fun i ↦ (points (n i)).bits (S i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (univ.filter (fun u ↦ read (S i) u = true))) := by
  simp_rw [bits_mask]
  refine size.mask fun _ l j ↦ ?_
  exact (present (u := fun i : Steps n ↦ .inl i.2) (bits.pull l) j).iff fun _ ↦ by simp [read]

private theorem rowComplete {u : ∀ i, Fin (n i)} (size : SP E (fun i ↦ .idx (n i)))
    (bits : SP E (fun i ↦ (points (n i)).bits (S i)))
    (index : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .bit (decide (∀ y, Sum.inl (u i) ∈ S i ∨ Sum.inr (u i,y) ∈ S i))) := by
  let R := fun i ↦ (Numbering.fin (n i)).node
  have count := WalkLP.statesCount size
  have left := present (u := fun i ↦ .inl (u i)) bits index
  refine (count.all (R := fun i t ↦ Sum.inl (u i) ∈ S i ∨ Sum.inr (u i,(R i).e t) ∈ S i)
    ?_).iff fun i ↦ ?_
  · intro F l j
    have k := WalkLP.atKey (E := F) (fun i ↦ R i.1) j
    refine (left.pull l).disj (present (E := F)
      (u := fun i ↦ .inr (u i.1,(R i.1).e i.2)) (bits.pull l) ?_)
    exact (size.pull l).add ((count.pull l).packIndex (index.pull l) k)
  exact ⟨fun h y ↦ by simpa using h ((R i).e.symm y), fun h t ↦ h ((R i).e t)⟩

theorem completeCode (size : SP E (fun i ↦ .idx (n i)))
    (bits : SP E (fun i ↦ (points (n i)).bits (S i))) :
    SP E (fun i ↦ .bit (decide (Complete (S i)))) := by
  refine (size.all (R := fun i u ↦ ∀ y, Sum.inl u ∈ S i ∨ Sum.inr (u,y) ∈ S i)
    ?_).congr fun i ↦ ?_
  · exact fun _ l j ↦ rowComplete (size.pull l) (bits.pull l) j
  exact congrArg Value.bit (congrArg (@decide (Complete (S i))) (Subsingleton.elim _ _))

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause

/-! # Calling the labelled optimizer on the graph of signed bits -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {g r : ℕ}
    {C : ∀ i, System (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
    {L : ∀ i, Labelling.{0} (n i)}

theorem toGraph (data : Binary src (fun i ↦ input (C i) (w i) (L i))) :
    Binary src (fun i ↦ Labelled.request (numbered (C i)) (domain (C i))
      (labels (L i)) (prices (w i))) := by
  refine Binary.map data.fst data fun E d ↦ ?_
  have size : SP E (fun i ↦ .idx (n i)) := d.snd.snd.fst.len
  have adj := graphCode (C := C) size d.snd.fst.snd
  have act := activeCode (C := C) size d.snd.fst.fst
  have pr := pricesCode (w := w) d.snd.snd.fst
  have lab := labelsCode (L := L) d.snd.snd.snd
  simp only [Labelled.request, Stable.input, domain, numbered, indexGraph_eq, indexBits]
  exact (d.fst.both (adj.both (act.both pr))).both lab

theorem fromGraph {a : ∀ i, Reply (Fin (points (n i)).n)}
    (data : Binary src (fun i ↦ input (C i) (w i) (L i)))
    (out : Binary src (fun i ↦ (a i).encode (Numbering.fin (points (n i)).n))) :
    Binary src (fun i ↦ (recover (a i)).encode (Numbering.fin (n i))) := by
  refine Binary.map data.fst (data.snd.snd.fst.pair out) fun E d ↦ ?_
  have size : SP E (fun i ↦ .idx (n i)) := d.fst.len
  have bits : SP E (fun i ↦ (points (n i)).bits (pushSet (points (n i)) (a i).chosen)) :=
    d.snd.snd.congr fun _ ↦ (pushBits ..).symm
  exact ((d.snd.fst.conj (completeCode size bits)).iff
    (B := fun i ↦ (recover (a i)).ok) fun _ ↦ Iff.rfl).both (readCode size bits)

theorem optimize (data : Binary src (fun i ↦ input (C i) (w i) (L i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Packing (C i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)), (∀ i, answer (C i) (w i) (L i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨a,opt,out⟩ := Labelled.callLabelled (labelledPricing g r)
    (n := fun i ↦ (points (n i)).n) (G := fun i ↦ numbered (C i))
    (A := fun i ↦ domain (C i)) (L := fun i ↦ labels (L i)) (w := fun i ↦ prices (w i))
    (toGraph data) size (fun i ↦ indexPack _ (preserve _ r (pack i)))
  exact ⟨fun i ↦ recover (a i),fun i ↦ correct _ _ _ (opt i),fromGraph (a := a) data out⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause

end

/-! # Uniform pricing with a finite group and signed binary constraints -/


/-! # Local and global optimality in the signed box

Tight rows allow every positive step in a tangent direction. Each slack
row allows all sufficiently small positive rational steps. Finiteness
gives a common step, even when the optimum lies on a face.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Clause (Literal)
open Filter Topology Matrix

private theorem tangent_row {x b v : ℚ} (feas : x ≤ b) (tight : x = b → v ≤ 0) :
    ∀ᶠ t : ℚ in 𝓝[>] 0, x + t * v ≤ b := by
  rcases le_or_gt v 0 with h | h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (show 0 < t from ht).le h)).trans feas
  have slack : x < b := feas.lt_of_ne fun e ↦ h.not_ge (tight e)
  have pos : 0 < (b - x) / v := div_pos (sub_pos.mpr slack) h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pos)] with t ht
  have small : t * v < b - x := (lt_div_iff₀ h).mp ht
  linarith

variable {V : Type} [Fintype V]

private theorem tangent_step {C : System V} {d : Literal V → ℤ} {z v : V → ℚ}
    (feas : region C d z) (h : tangent C d z v) :
    ∀ᶠ t : ℚ in 𝓝[>] 0, region C d (z + t • v) := by
  have move (i : Literal V) (t : ℚ) :
      atLit (z + t • v) i = atLit z i + t * atLit v i := by
    rcases i with ⟨i, b⟩
    cases b <;> simp [atLit, act, add_comm]
  have unary (i) : ∀ᶠ t : ℚ in 𝓝[>] 0, atLit (z + t • v) i ≤ (C.upper i : ℚ) := by
    simp_rw [move]
    exact tangent_row (feas.1 i) (h.1 i)
  have pairs (i j) : ∀ᶠ t : ℚ in 𝓝[>] 0, edge C i j →
      atLit (z + t • v) i + atLit (z + t • v) j ≤ (C.bound i j : ℚ) := by
    by_cases e : edge C i j
    · filter_upwards [tangent_row (feas.2.1 i j e) (h.2.1 i j e)] with t ht _
      rw [move, move]
      linarith
    exact Eventually.of_forall fun _ he ↦ (e he).elim
  have extra (i) : ∀ᶠ t : ℚ in 𝓝[>] 0, 2 * atLit (z + t • v) i ≤ (d i : ℚ) := by
    have sign (eq : 2 * atLit z i = (d i : ℚ)) : 2 * atLit v i ≤ 0 := by
      linarith [h.2.2 i eq]
    filter_upwards [tangent_row (feas.2.2 i) sign] with t ht
    rw [move]
    linarith
  exact (eventually_all.mpr unary).and
    ((eventually_all.mpr fun i ↦ eventually_all.mpr (pairs i)).and (eventually_all.mpr extra))

theorem nonpositive :
    open Finset in
    open scoped Classical in
    ∀ {V : Type} [Fintype V] (C : System V) (d : Literal V → ℤ) (w : V → ℤ)
      (z v : V → ℚ), best C d w z → tangent C d z v → profit w v ≤ 0 := by
  intro V _ C d w z v opt h
  obtain ⟨t, ht, pos⟩ := ((tangent_step opt.1 h).and self_mem_nhdsWithin).exists
  have le := opt.2 _ ht
  change (fun i ↦ (w i : ℚ)) ⬝ᵥ (z + t • v) ≤ (fun i ↦ (w i : ℚ)) ⬝ᵥ z at le
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, add_le_iff_nonpos_right] at le
  exact nonpos_of_mul_nonpos_right le (show 0 < t from pos)

theorem sufficient (C : System V) (d : Literal V → ℤ) (w : V → ℤ) (z : V → ℚ)
    (feas : region C d z) (h : ∀ v, tangent C d z v → profit w v ≤ 0) :
    best C d w z := by
  refine ⟨feas, fun y hy ↦ ?_⟩
  have diff (i : Literal V) : atLit (y - z) i = atLit y i - atLit z i := by
    rcases i with ⟨i, b⟩
    cases b <;> simp [atLit, act, sub_eq_add_neg, add_comm]
  have dir : tangent C d z (y - z) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i tight
      rw [diff, tight]
      exact sub_nonpos.mpr (hy.1 i)
    · intro i j e tight
      rw [diff, diff]
      linarith [hy.2.1 i j e]
    intro i tight
    rw [diff]
    linarith [hy.2.2 i]
  have le : (fun i ↦ (w i : ℚ)) ⬝ᵥ (y - z) ≤ 0 := h _ dir
  rw [dotProduct_sub, sub_nonpos] at le
  exact le

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

/-! # Backward closed sets give inward tangent directions -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Clause (Literal)
open scoped Classical

variable {V : Type} {C : System V} {s : Step V} {x t : V → ℤ} {N : Finset V}

private noncomputable def inward (s : Step V) (N : Finset V) (i : V) := -(s.offset N i : ℚ)

/-- Positive inward motion requires a negative literal. -/
private theorem rises (close : s.close x t) (sub : N ⊆ s.D) (i : Literal V)
    (pos : 0 < atLit (inward s N) i) :
    i = s.neg i.1 ∧ i.1 ∈ N ∧ atLit (inward s N) i = 1 ∧
    atLit (grid t) i = ((atLit x i : ℤ) : ℚ) - 1 / 2 := by
  rcases i with ⟨i,b⟩
  by_cases h : i ∈ N
  · have e := close i
    simp only [sub h, ↓reduceIte] at e
    cases b <;> cases hs : s.dir i <;>
      norm_num [atLit, act, inward, Step.offset, h, hs] at pos <;>
      simp [atLit, act, Step.neg, inward, Step.offset, grid, e, h, hs] <;> ring
  simp [atLit, act, inward, Step.offset, h] at pos

/-- A literal displaced above its original value is outward. -/
private theorem outward (close : s.close x t) (N : Finset V) (i : Literal V)
    (pos : ((atLit x i : ℤ) : ℚ) < atLit (grid t) i) :
    i = s.pos i.1 ∧ i.1 ∈ s.D ∧ (i.1 ∈ N → atLit (inward s N) i = -1) := by
  rcases i with ⟨i,b⟩
  by_cases h : i ∈ s.D
  · have e := close i
    simp only [h, ↓reduceIte] at e
    cases b <;> cases hs : s.dir i <;>
      simp [atLit, act, grid, e, hs] at pos <;>
      first | linarith | simp [atLit, act, Step.pos, inward, Step.offset, h, hs]
  cases b <;> simp [atLit, act, grid, close i, h] at pos

private theorem balance (hx : holds C x) (close : s.close x t)
    (back : Motion.backward (s.rules C (grid t)) N) {i j : Literal V}
    (tightij : tight C (grid t) i j) (pos : 0 < atLit (inward s N) i) :
    atLit (inward s N) i + atLit (inward s N) j ≤ 0 := by
  obtain ⟨ineg, hi, one, lower⟩ := rises close back.1 i pos
  have orig : ((atLit x i : ℤ) : ℚ) + (atLit x j : ℤ) ≤ C.bound i j := by
    exact_mod_cast hx.2 i j tightij.1
  obtain ⟨jpos, hj, move⟩ := outward close N j (by linarith [tightij.2])
  have arrow : (s.rules C (grid t)).arrow j.1 i.1 := by
    refine ⟨hj, back.1 hi, ?_⟩
    rw [← jpos, ← ineg]
    exact ⟨(signs C).symm tightij.1, by rw [add_comm, C.symm]; exact tightij.2⟩
  rw [one, move (back.2 _ _ arrow hi)]
  norm_num

theorem backStep :
    open Finset Matrix in
    ∀ {V : Type} (C : System V) (s : Step V) (x t : V → ℤ),
      holds C x → s.close x t → region C (allLimits x) (grid t) →
      ∀ N, Motion.backward (s.rules C (grid t)) N →
        tangent C (allLimits x) (grid t) (fun i ↦ -(s.offset N i : ℚ)) := by
  intro V C s x t hx close _ N back
  change tangent C (allLimits x) (grid t) (inward s N)
  refine ⟨?_, ?_, ?_⟩
  · intro i eq
    by_contra! pos
    have orig : ((atLit x i : ℤ) : ℚ) ≤ C.upper i := by exact_mod_cast hx.1 i
    linarith [(rises close back.1 i pos).2.2.2]
  · intro i j edge eq
    by_cases hi : 0 < atLit (inward s N) i
    · exact balance hx close back ⟨edge, eq⟩ hi
    by_cases hj : 0 < atLit (inward s N) j
    · rw [add_comm]
      exact balance hx close back
        ⟨(signs C).symm edge, by rw [add_comm, C.symm]; exact eq⟩ hj
    exact add_nonpos (le_of_not_gt hi) (le_of_not_gt hj)
  · intro i eq
    by_contra! pos
    unfold allLimits at eq
    push_cast at eq
    linarith [(rises close back.1 i pos).2.2.2]

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

/-! # Safe sets give feasible integer steps

Each rounded signed coordinate lies at most one half above the grid.
An integral pair bound can only be violated if both round up by a half
at a tight pair. If one endpoint moved, the pair then either gives a
conflict or forces the other endpoint to move as well.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Clause (Literal)
open scoped Classical

variable {V : Type} {C : System V} {s : Step V} {x t : V → ℤ} {S : Finset V}

private theorem half (close : s.close x t) (sub : S ⊆ s.D) (i : Literal V) :
    (atLit (H := ℤ) (x + s.offset S) i : ℚ) ≤ atLit (grid t) i + 1 / 2 ∧
      ((atLit (H := ℤ) (x + s.offset S) i : ℚ) = atLit (grid t) i + 1 / 2 →
        i.1 ∈ s.D ∧ (i.1 ∈ S → i = s.pos i.1) ∧ (i.1 ∉ S → i = s.neg i.1)) := by
  rcases i with ⟨v,b⟩
  by_cases moved : v ∈ S
  · have change := sub moved
    cases b <;> cases h : s.dir v <;>
      simp [grid, close v, change, atLit, act, Step.pos, Step.offset, moved, h] <;>
      first | linarith | constructor <;> linarith
  by_cases change : v ∈ s.D
  · cases b <;> cases h : s.dir v <;>
      simp [grid, close v, change, atLit, act, Step.neg, Step.offset, moved, h] <;>
      first | linarith | constructor <;> linarith
  cases b <;> simp [grid, close v, change, atLit, act, Step.offset, moved]

private theorem cannot_move (safe : Motion.safe (s.rules C (grid t)) S)
    {i j : Literal V} (e : tight C (grid t) i j)
    (a : i.1 ∈ s.D ∧ (i.1 ∈ S → i = s.pos i.1) ∧ (i.1 ∉ S → i = s.neg i.1))
    (b : j.1 ∈ s.D ∧ (j.1 ∈ S → j = s.pos j.1) ∧ (j.1 ∉ S → j = s.neg j.1)) :
    i.1 ∉ S := by
  intro hi
  by_cases hj : j.1 ∈ S
  · apply safe.2 i.1 j.1 _ hi hj
    exact ⟨a.1,b.1,by rw [← a.2.1 hi, ← b.2.1 hj]; exact e⟩
  apply hj (safe.1.2 i.1 j.1 _ hi)
  exact ⟨a.1,b.1,by rw [← a.2.1 hi, ← b.2.2 hj]; exact e⟩

theorem safeStep :
    open Finset Matrix in
    ∀ {V : Type} (C : System V) (s : Step V) (x t : V → ℤ),
      holds C x → s.close x t → region C (allLimits x) (grid t) →
      ∀ S, Motion.safe (s.rules C (grid t)) S → holds C (x + s.offset S) := by
  intro V C s x t hx close reg S safe
  have h := half close safe.1.1
  constructor
  · intro i
    by_contra! bad
    have large : (C.upper i : ℚ) + 1 ≤ atLit (H := ℤ) (x + s.offset S) i := by
      exact_mod_cast (show C.upper i + 1 ≤ atLit (x + s.offset S) i by omega)
    linarith [(h i).1, reg.1 i]
  intro i j edge
  by_contra! bad
  have large : (C.bound i j : ℚ) + 1 ≤
      (atLit (H := ℤ) (x + s.offset S) i : ℚ) + atLit (H := ℤ) (x + s.offset S) j := by
    exact_mod_cast (show C.bound i j + 1 ≤
      atLit (x + s.offset S) i + atLit (x + s.offset S) j by omega)
  obtain ⟨hi,ei⟩ := h i
  obtain ⟨hj,ej⟩ := h j
  have bound := reg.2.1 i j edge
  have e : tight C (grid t) i j := ⟨edge,by linarith⟩
  have a := ei (by linarith)
  have b := ej (by linarith)
  have out := cannot_move safe e a b
  have rev : tight C (grid t) j i :=
    ⟨(signs C).symm edge,by rw [C.symm, add_comm]; exact e.2⟩
  have out' := cannot_move safe rev b a
  apply (not_lt_of_ge (hx.2 i j edge))
  simpa [atLit, Step.offset, out, out'] using bad

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

/-! # Certifying a half-integral optimizer with few bounds -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Finset
open scoped Classical

open Matrix
open Clause (Literal)

variable {V H : Type} {C : System V} {x t w : V → ℤ} {s : Step V}

theorem retain :
    ∀ {V H : Type} [Fintype V] [AddCommGroup H] [Fintype H] (C : System V)
      (w : V → ℤ) (l : V → H) (x t : V → ℤ), wins C w l x →
      best C (allLimits x) w (grid t) →
      ∃ P : Finset (Literal V), P.card ≤ 12 * (Fintype.card H - 1) ∧
        best C (limits C x P) w (grid t) := by
  intro V H _ _ _ C w l x t good opt
  obtain ⟨s,close⟩ := find_step opt.1
  let R := s.rules C (grid t)
  have neg (N) (h : Motion.backward R N) : 0 ≤ ∑ i ∈ N, s.orient w i := by
    have le := nonpositive _ _ _ _ _ opt (backStep _ _ _ _ good.1 close opt.1 N h)
    rw [s.back_profit, neg_nonpos] at le
    exact_mod_cast le
  have zero (S) (h : Motion.safe R S) (sum : ∑ i ∈ S, s.orient l i = 0) :
      ∑ i ∈ S, s.orient w i ≤ 0 := by
    have label : tag l (x + s.offset S) = tag l x := by rw [s.tag_move, sum,add_zero]
    have le := good.2 _ (safeStep _ _ _ _ good.1 close opt.1 S h) label
    rw [dotProduct_add, s.profit_move] at le
    omega
  obtain ⟨T,sub,card,hit⟩ := Motion.controls R _ _ neg zero
  refine ⟨s.pins T, card_image_le.trans card, sufficient _ _ _ _ (relax opt.1 _) ?_⟩
  intro v hv
  obtain ⟨fix,mov,bd⟩ := splitStep _ _ _ _ good.1 close opt.1 T sub v hv
  rw [s.split_profit]
  exact add_nonpos (nonpositive _ _ _ _ _ opt fix) (Motion.thresholds R _ _ hit _ mov bd)

theorem halfGrid :
    ∀ {n : ℕ} (C : System (Fin n)) (d : Literal (Fin n) → ℤ) (w : Fin n → ℤ)
      (z : Fin n → ℚ), separates C.k w → best C d w z →
      ∃ t : Fin n → ℤ, restricts C.k t ∧ z = grid t := halfGridOfTangent nonpositive

theorem unique :
    ∀ {n : ℕ} (C : System (Fin n)) (d : Literal (Fin n) → ℤ) (w : Fin n → ℤ)
      (z y : Fin n → ℚ), separates C.k w → best C d w z → best C d w y → z = y := uniqueOfGrid halfGrid

theorem cover :
    ∀ {n : ℕ} {H : Type} [AddCommGroup H] [Fintype H] (C : System (Fin n))
      (w : Fin n → ℤ) (l : Fin n → H) (x : Fin n → ℤ), separates C.k w →
      wins C w l x → (∃ z, best C (allLimits x) w z) →
      ∃ P : Finset (Literal (Fin n)), P.card ≤ 12 * (Fintype.card H - 1) ∧
        ∀ t, best C (limits C x P) w (grid t) → ∀ i, |t i - 2 * x i| ≤ 1 := by
  rintro n H _ _ C w l x sep good ⟨z,opt⟩
  obtain ⟨t,_,rfl⟩ := halfGrid _ _ _ _ sep opt
  obtain ⟨P,bound,new⟩ := retain _ _ _ _ _ good opt
  refine ⟨P,bound,?_⟩
  intro u hu i
  exact near_grid (C := C) (x := x) (t := u)
    ((unique _ _ _ _ _ sep new hu) ▸ opt.1) i

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

end

/-! # Returning a doubled half-grid optimizer

The solver supplies one positive common denominator in either status.
On a nonempty box, separation makes twice every coordinate integral, so
the integer divisions used to recover the doubled grid point are exact.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}

namespace BoxLP

private theorem divide {p : Ω → ℕ} {x : ∀ i, Fin (n i) → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (reply : Binary src (fun i ↦ .pair (.rat (p i)) (.integerVector (x i))))
    (pos : ∀ i, 0 < p i) :
    Binary src (fun i ↦ .integerVector fun j ↦ 2 * x i j / (p i : ℤ)) := by
  refine Binary.integer seed reply fun E silent' h ↦ ?_
  have num : SP E (fun i ↦ .heights fun j ↦ 2 * x i j) := by
    refine h.snd.len.vector fun _ l j ↦ ?_
    have a := (h.snd.pull l).entry j
    exact (a.addQ a).congr fun _ ↦ by simp [two_mul]
  have den : SP E (fun i ↦ .heights fun _ : Fin (n i) ↦ (p i : ℤ)) := by
    refine h.snd.len.vector fun _ l _ ↦ ?_
    exact (h.fst.pull l).congr fun _ ↦ by simp
  have both := num.divArrayPass den silent' fun i _ ↦ by exact_mod_cast pos i
  exact both.share silent' fun _ l a ↦ a.fst.integer (l.silent silent')

private theorem recover {m p : ℕ} {C : System (Fin m)} {d : Literal (Fin m) → ℤ}
    {w x : Fin m → ℤ} (sep : separates C.k w) (pos : 0 < p)
    (opt : best C d w (fun j ↦ (x j : ℚ) / (p : ℚ))) :
    best C d w (grid fun j ↦ 2 * x j / (p : ℤ)) := by
  obtain ⟨t, _, eq⟩ := halfGrid _ _ _ _ sep opt
  have clear (j) : 2 * x j = (p : ℤ) * t j := by
    have h : (x j : ℚ) / (p : ℚ) = (t j : ℚ) / 2 := congrFun eq j
    have cross := (div_eq_div_iff (by exact_mod_cast pos.ne') (by norm_num)).mp h
    rw [mul_comm, mul_comm (t j : ℚ)] at cross
    exact_mod_cast cross
  have exactDiv : (fun j ↦ 2 * x j / (p : ℤ)) = t := by
    funext j
    rw [clear]
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast pos.ne')
  rw [exactDiv, ← eq]
  exact opt

end BoxLP

open BoxLP

theorem gridCode {C : ∀ i, System (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
    {d : ∀ i, Literal (Fin (n i)) → ℤ}
    (seed : Binary src (fun _ ↦ Value.pair (.idx 1) (.rat 1)))
    (info : Binary src (fun i ↦ data (C i)))
    (lim : Binary src (fun i ↦ (Numbering.fin (n i)).node.weights (d i)))
    (cost : Binary src (fun i ↦ .integerVector (w i)))
    (sep : ∀ i, separates (C i).k (w i)) :
    ∃ t : ∀ i, Fin (n i) → ℤ,
      (∀ i, (∃ x, region (C i) (d i) x) → best (C i) (d i) (w i) (grid (t i))) ∧
      Binary src (fun i ↦ .integerVector (t i)) := by
  let P := fun i ↦ model (C i) (d i) (w i)
  have mat := Binary.map seed cost fun _ h ↦ matrixCode (n := n) h.len
  have b := Binary.map seed (cost.pair (info.pair lim)) fun _ h ↦
    boundsCode (C := C) (d := d) h.fst.len h.snd.fst h.snd.snd
  have arg : Binary src (fun i ↦ (P i).input) := seed.pair (mat.pair (b.pair cost))
  obtain ⟨q,a,e,run⟩ := FiniteLP.optional 2
  obtain ⟨out,code,reply⟩ := subroutine (q := q) (d := a) (e := e) arg arg.sized fun i ↦
    run (P i) (small _ _ _) (noRay _ _ _)
  choose p x pos opt he using reply
  refine ⟨_, ?_, divide (p := p) (x := x) seed (actCongr code he) pos⟩
  rintro i ⟨z,hz⟩
  have ok := opt i ⟨z, (BoxLP.feasible _ _ _ _).mpr hz⟩
  exact BoxLP.recover (sep i) (pos i) (decode _ _ _ _ ok)

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

/-! # Rounding up one bit per coordinate -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Finset
open scoped Classical

open Matrix GroupSFM GroupSFM.Machine
open Clause (Literal)

variable {n m : ℕ} {C : System (Fin n)} {x t w : Fin n → ℤ} {L : Labelling.{0} n}

theorem tag_choose {H : Type} [AddCommGroup H] (l : Fin n → H) (t : Fin n → ℤ)
    (b : Fin n → Bool) :
    tag l (choose t b) = tag l (floor t) + Clause.value l b := by
  unfold tag Clause.value
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  cases h : b i <;> simp [choose,option,h,add_smul]

theorem profit_choose (w t : Fin n → ℤ) (b : Fin n → Bool) :
    w ⬝ᵥ choose t b = w ⬝ᵥ floor t + Clause.value w b := by
  unfold dotProduct Clause.value
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  cases h : b i <;> simp [choose,option,h,mul_add]

theorem feasible_choose (C : System (Fin n)) (L : Labelling.{0} n) (t : Fin n → ℤ)
    (b : Fin n → Bool) :
    Clause.feasible (rounding C t) (shift L t) b ↔
      feasible C L (choose t b) ∧ ∀ i, b i = true → t i % 2 = 1 := by
  unfold Clause.feasible feasible
  rw [roundingExact,tag_choose]
  change ((_ ∧ _) ∧ Clause.value L.γ b = L.r - tag L.γ (floor t)) ↔ _
  rw [eq_sub_iff_add_eq',and_right_comm]

theorem fromBits :
    open GroupConstrainedIP in
    ∀ {n : ℕ} (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n)
      (t : Fin n → ℤ) (a : Reply (Fin n)),
      Clause.answer (rounding C t) w (shift L t) a → localBest C w L t (recover t a) := by
  intro n C w L t a opt
  let b := fun i ↦ decide (i ∈ a.chosen)
  refine ⟨fun h ↦ ((feasible_choose _ _ _ _).mp (opt.1 h)).1, ?_⟩
  intro x hx h
  obtain ⟨p,rfl,allowed⟩ := near _ _ h
  obtain ⟨ok,le⟩ := opt.2 p ((feasible_choose _ _ _ p).mpr ⟨hx,allowed⟩)
  refine ⟨ok,?_⟩
  change w ⬝ᵥ choose t p ≤ w ⬝ᵥ choose t b
  rw [profit_choose,profit_choose]
  exact add_le_add_right le _

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

end

/-! # The branch that captures a perturbed optimum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Finset
open scoped Classical

open Matrix GroupSFM GroupSFM.Machine
open Clause (Literal)

variable {n m : ℕ} {C : System (Fin n)} {x t w : Fin n → ℤ} {L : Labelling.{0} n}

theorem bounds (h : holds C x) (i : Fin n) : -(C.k : ℤ) ≤ x i ∧ x i ≤ C.k := by
  have up (j) : atLit x j ≤ C.k := (h.1 j).trans (C.box j)
  exact ⟨neg_le.mp (up (i,false)), up (i,true)⟩

theorem lifted_region (h : holds C x) : region C (allLimits x) (lifted x) := by
  have he (j) : atLit (lifted x) j = ((atLit x j : ℤ) : ℚ) := by
    unfold atLit lifted act; split <;> simp
  refine ⟨fun j ↦ ?_,fun i j e ↦ ?_,fun j ↦ ?_⟩
  · rw [he]
    exact_mod_cast h.1 j
  · rw [he,he]
    exact_mod_cast h.2 i j e
  rw [he,allLimits]
  push_cast
  linarith

theorem tilted (w : Fin n → ℤ) (hx : feasible C L x) :
    ∃ y, feasible C L y ∧ wins C (tilt C.k w) L.γ y ∧ w ⬝ᵥ x ≤ w ⬝ᵥ y := by
  have finite : {z | feasible C L z}.Finite :=
    (Set.Finite.pi (fun _ : Fin n ↦ Set.finite_Icc (-(C.k : ℤ)) (C.k : ℤ))).subset
      (fun _ h i _ ↦ bounds h.1 i)
  have mem (y) : y ∈ finite.toFinset ↔ feasible C L y := Set.Finite.mem_toFinset _
  have xx := (mem x).mpr hx
  obtain ⟨y,hy,opt⟩ := exists_max_image finite.toFinset (fun z ↦ tilt C.k w ⬝ᵥ z) ⟨x,xx⟩
  have ok := (mem y).mp hy
  have small (z) (hz : holds C z) : restricts C.k z := by
    intro i
    have h := bounds hz i
    rw [abs_le]
    omega
  refine ⟨y,ok,⟨ok.1,?_⟩,?_⟩
  · exact fun z h g ↦ opt z ((mem z).mpr ⟨h,g.trans ok.2⟩)
  exact le_of_not_gt fun gt ↦ (opt x xx).not_gt
    ((gridDigits C.k w).2 _ _ (small _ ok.1) (small _ hx.1) gt)

theorem finalize :
    open GroupConstrainedIP in
    ∀ {n m : ℕ} (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n) (g : ℕ)
      (d : Fin m → Literal (Fin n) → ℤ) (t : Fin m → Fin n → ℤ)
      (v : Fin m → Result n) (a : Result n), L.m ≤ g →
      (∀ x, holds C x → ∀ P : Finset (Literal (Fin n)), P.card ≤ 12 * (g - 1) →
        ∃ j, d j = limits C x P) →
      (∀ j, (∃ y, region C (d j) y) → best C (d j) (tilt C.k w) (grid (t j))) →
      (∀ j, localBest C w L (t j) (v j)) → first w v a → correct C w L a := by
  intro n m C w L g d t v a size enum lp localOpt win
  constructor
  · intro ha
    obtain ⟨j,hj⟩ := win.1 ha
    rw [← hj] at ha ⊢
    exact (localOpt j).1 ha
  intro x ok
  obtain ⟨y,good,top,le⟩ := tilted w ok
  have card : Fintype.card L.G ≤ g := by
    rw [Fintype.card_congr L.e.symm, Fintype.card_fin]
    exact size
  have feasibleY := lifted_region good.1
  obtain ⟨P,bound,hit⟩ := cover _ _ _ _ (gridDigits C.k w).1 top
    (bestExists _ _ _ ⟨_,feasibleY⟩)
  obtain ⟨j,hj⟩ := enum _ good.1 P (by omega)
  have branch : best C (limits C y P) (tilt C.k w) (grid (t j)) := by
    rw [← hj]
    exact lp j ⟨_,hj.symm ▸ relax feasibleY P⟩
  obtain ⟨yes,bd⟩ := (localOpt j).2 y good (hit _ branch)
  obtain ⟨ha,cmp⟩ := win.2 j yes
  exact ⟨ha,le.trans (bd.trans cmp)⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

end

/-! # Computing the shifted target in the input group -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Clause (Literal)

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {C : ∀ i, System (Fin (n i))}
    {t w : ∀ i, Fin (n i) → ℤ} {L : ∀ i, Labelling.{0} (n i)} {g r : ℕ}

theorem shiftCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (lab : Binary src (fun i ↦ (L i).input))
    (floors : Binary src (fun i ↦ .integerVector (floor (t i)))) :
    Binary src (fun i ↦ (shift (L i) (t i)).input) := by
  have sub : Binary src (fun i ↦ .element (L i).e (tag (L i).γ (floor (t i)))) :=
    Binary.integer seed (lab.pair floors) fun _ hs h ↦
      h.fst.evaluateZ (x := fun i ↦ floor (t i)) h.snd hs
  refine Binary.map seed (lab.pair sub) fun _ h ↦ ?_
  exact h.fst.fst.both (h.fst.snd.fst.both
    (h.fst.labellingGroup.groupSub (a := fun i ↦ (L i).r)
      (b := fun i ↦ tag (L i).γ (floor (t i))) h.fst.snd.snd h.snd))

theorem recoverCode {a : ∀ i, Reply (Fin (n i))}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (floors : Binary src (fun i ↦ .integerVector (floor (t i))))
    (reply : Binary src (fun i ↦ (a i).encode (Numbering.fin (n i)))) :
    Binary src (fun i ↦ (recover (t i) (a i)).encode) := by
  refine Binary.map seed (floors.pair reply) fun E h ↦ ?_
  have bits : SP E (fun i ↦ .mask (a i).chosen) := by
    have b := h.snd.snd
    simp_rw [bits_mask] at b
    exact b
  refine h.snd.fst.both (Q := fun _ _ ↦ True) ?_
  refine h.fst.len.vec fun D l j ↦ ?_
  have p := (h.fst.pull l).get (i := fun i ↦ i.2) j
  have b := (bits.pull l).mem (i := fun i ↦ i.2) j
  exact (b.ite (p.addQ (Run.oneQ D)) p).congr fun i ↦ by
    by_cases h : i.2 ∈ (a i.1).chosen <;> simp [recover, choose, option,h]

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

end

/-! # One choice of outward bounds -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Clause (Literal)

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {C : ∀ i, System (Fin (n i))}
    {t w : ∀ i, Fin (n i) → ℤ} {L : ∀ i, Labelling.{0} (n i)} {g r : ℕ}

theorem readGrid (arg : Binary src (fun i ↦ input (C i) (w i) (L i)))
    (gridData : Binary src (fun i ↦ .integerVector (t i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Clause.Packing (signs (C i)) r) :
    ∃ a : ∀ i, Result (n i), (∀ i, localBest (C i) (w i) (L i) (t i) (a i)) ∧
      Binary src (fun i ↦ (a i).encode) := by
  have floors := floorCode arg.fst gridData
  have graph := roundingCode arg.fst arg.snd.fst gridData
  have lab := shiftCode (t := t) (L := L) arg.fst arg.snd.snd.snd floors
  obtain ⟨b,h,out⟩ := Clause.optimize (C := fun i ↦ rounding (C i) (t i)) (w := w)
    (L := fun i ↦ shift (L i) (t i)) (arg.fst.pair (graph.pair (arg.snd.snd.fst.pair lab)))
    size (fun i ↦ retainPacking _ _ r (pack i))
  exact ⟨fun i ↦ recover (t i) (b i),fun i ↦ fromBits _ _ _ _ _ (h i),
    recoverCode (a := b) (t := t) arg.fst floors out⟩

theorem one {d : ∀ i, Literal (Fin (n i)) → ℤ}
    (arg : Binary src (fun i ↦ input (C i) (w i) (L i)))
    (lim : Binary src (fun i ↦ (Numbering.fin (n i)).node.weights (d i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Clause.Packing (signs (C i)) r) :
    ∃ (t : ∀ i, Fin (n i) → ℤ) (a : ∀ i, Result (n i)),
      (∀ i, (∃ x, region (C i) (d i) x) → best (C i) (d i) (tilt (C i).k (w i)) (grid (t i))) ∧
      (∀ i, localBest (C i) (w i) (L i) (t i) (a i)) ∧
      Binary src (fun i ↦ (a i).encode) := by
  have prices := Binary.map arg.fst arg fun _ h ↦
    tiltCode (k := fun i ↦ (C i).k) (w := w) h.snd.fst.fst h.snd.snd.fst
  obtain ⟨t,opt,data⟩ := gridCode (C := C) (d := d) arg.fst arg.snd.fst lim prices
    (fun i ↦ (gridDigits _ _).1)
  obtain ⟨a,ok,out⟩ := readGrid arg data size pack
  exact ⟨t,a,opt,ok,out⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

end

/-! # Enumerating literal bounds by small sets of literal and digit pairs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box.Guess

open Finset
open Clause (Literal)
open scoped Classical

def width (k : ℕ) := k + k + 1

def slots (n k : ℕ) := (Numbering.fin n).node.prod (Numbering.fin (width k))

variable {n k : ℕ}

/-- Start with the loose bound and add the correction for each selected digit.
Only sets choosing at most one digit per literal are needed for coverage. -/
def decode (S : Finset (Literal (Fin n) × Fin (width k))) (i : Literal (Fin n)) : ℤ :=
  2 * (k : ℤ) + ∑ j : Fin (width k),
    if (i,j) ∈ S then 2 * ((j.val : ℤ) - k - k) + 1 else 0

def guesses (n k K : ℕ) (j : Fin (((slots n k).n + 1)^K)) :=
  decode (k := k) (smallSet (slots n k) K j)

private theorem digit {C : System (Fin n)} {x : Fin n → ℤ} (ok : holds C x)
    (i : Literal (Fin n)) : ∃ j : Fin (width C.k), (j.val : ℤ) = atLit x i + C.k := by
  have bound (u) := (ok.1 u).trans (C.box u)
  have high := bound i
  have low : -atLit x i ≤ (C.k : ℤ) := by
    have h := bound (i.1, !i.2)
    cases hs : i.2 <;> simpa [atLit, act, hs] using h
  refine ⟨⟨(atLit x i + C.k).toNat, by unfold width; omega⟩, ?_⟩
  simp only
  omega

theorem covers (K : ℕ) (C : System (Fin n)) (x : Fin n → ℤ) (ok : holds C x)
    (P : Finset (Literal (Fin n))) (size : P.card ≤ K) :
    ∃ j, guesses n C.k K j = limits C x P := by
  choose d hd using digit ok
  let S := P.image fun i ↦ (i, d i)
  obtain ⟨j, hj⟩ := smallSet_covers (slots n C.k) K S (card_image_le.trans size)
  refine ⟨j, ?_⟩
  rw [guesses, hj]
  funext i
  have mem (a) : (i,a) ∈ S ↔ i ∈ P ∧ d i = a := by
    constructor
    · intro h
      obtain ⟨b, hb, eq⟩ := mem_image.mp h
      obtain ⟨rfl, h'⟩ := Prod.mk.inj eq
      exact ⟨hb, h'⟩
    · rintro ⟨h, rfl⟩
      exact mem_image_of_mem _ h
  by_cases hi : i ∈ P
  · simp [decode, limits, mem, hi, hd i]
    ring
  simp [decode, limits, mem, hi]

end GroupOptimization.DeltaModularIP.Shared.Stable.Box.Guess

end

/-! # Computing the correction table from a set of digit slots -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box.Guess

open GroupSFM GroupSFM.Machine
open Clause (Literal)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ}
    {S : ∀ i, Finset (Literal (Fin (n i)) × Fin (width (k i)))}

private theorem atSlot {n k : ℕ} (u : Fin (Numbering.fin n).node.n) (j : Fin (width k)) :
    (slots n k).e (Graphic.Grid.pack u j) = ((Numbering.fin n).node.e u, j) :=
  congrArg (Equiv.prodCongr (Numbering.fin n).node.e (Numbering.fin (width k)).e)
    (finProdFinEquiv.symm_apply_apply (u,j))

private theorem corrections (radius : SP E (fun i ↦ .idx (k i)))
    (bits : SP E (fun i ↦ (slots (n i) (k i)).bits (S i)))
    {u : ∀ i, Fin (Numbering.fin (n i)).node.n}
    (key : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ Value.integerVector (fun j : Fin (width (k i)) ↦
      if ((Numbering.fin (n i)).node.e (u i),j) ∈ S i then
        2 * ((j.val : ℤ) - k i - k i) + 1 else 0)) := by
  have side : SP E (fun i ↦ .idx (width (k i))) := (radius.add radius).add (Run.one E)
  unfold Numbering.bits Numbering.table at bits
  refine side.vector fun D l j ↦ ?_
  have index := (side.pull l).packIndex (key.pull l) j
  have test := (bits.pull l).get (i := fun i ↦ Graphic.Grid.pack (u i.1) i.2) index
  have r := (radius.pull l).castQ
  have v := (j.castQ.subQ r).subQ r
  refine (test.holds.ite ((v.addQ v).addQ (Run.oneQ D)) (Run.zeroQ D)).congr fun i ↦ ?_
  by_cases h : ((Numbering.fin (n i.1)).node.e (u i.1),i.2) ∈ S i.1 <;>
    simp [atSlot, h, two_mul]

theorem decodeCode (size : SP E (fun i ↦ .idx (n i))) (radius : SP E (fun i ↦ .idx (k i)))
    (bits : SP E (fun i ↦ (slots (n i) (k i)).bits (S i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).node.weights (decode (k := k i) (S i))) := by
  have count : SP E (fun i ↦ .idx (Numbering.fin (n i)).node.n) := size.mul (Run.const E 2)
  refine count.vector fun D l u ↦ ?_
  have row := corrections (n := fun i ↦ n i.1) (S := fun i ↦ S i.1)
    (u := fun i ↦ i.2) (radius.pull l) (bits.pull l) u
  unfold Value.integerVector Value.rats at row
  have r := (radius.pull l).castQ
  exact ((r.addQ r).addQ row.sumQArray).congr fun _ ↦ by simp [decode, two_mul]

end GroupOptimization.DeltaModularIP.Shared.Stable.Box.Guess

/-! # A polynomial list covering all bounded choices of half bounds -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open GroupSFM GroupSFM.Machine TrimodularIP.Margin
open Clause (Literal)
open Guess
open scoped Classical

theorem guessCode {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {C : ∀ i, System (Fin (n i))} (K : ℕ)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (size : Binary src (fun i ↦ .idx (n i)))
    (arg : Binary src (fun i ↦ data (C i))) :
    ∃ m : Ω → ℕ, ∃ d : ∀ i, Fin (m i) → Literal (Fin (n i)) → ℤ,
      (∀ i, ∀ x, holds (C i) x → ∀ P : Finset (Literal (Fin (n i))), P.card ≤ K →
        ∃ j, d i j = limits (C i) x P) ∧
      Binary src (fun i ↦ .vec (m i) fun j ↦ (Numbering.fin (n i)).node.weights (d i j)) := by
  let L := fun i ↦ slots (n i) (C i).k
  refine ⟨fun i ↦ ((L i).n + 1)^K, fun i ↦ guesses (n i) (C i).k K, fun i ↦ covers K (C i), ?_⟩
  refine Binary.map seed (size.pair arg.fst) fun E h ↦ ?_
  have radius : SP E (fun i ↦ .idx (C i).k) := h.snd
  have side := (radius.add radius).add (Run.one E)
  have count : SP E (fun i ↦ .idx (L i).n) := (h.fst.mul (Run.const E 2)).mul side
  refine (smallCount K count).vec fun D l key ↦ ?_
  have bits := smallCode K (E := D) (L := fun i ↦ L i.1) (a := fun i ↦ i.2) (count.pull l) key
  exact decodeCode (h.fst.pull l) (radius.pull l) bits

end GroupOptimization.DeltaModularIP.Shared.Stable.Box
