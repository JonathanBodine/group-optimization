import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Contract
import GroupOptimization.DeltaModularIP.Shared.PolyHit.MixedDifference
import GroupOptimization.DeltaModularIP.Shared.Stable.LabelRec

/-! # Pins for a supermodular reward on pairs of motions -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Motion

open Finset

/-- The two components need not be disjoint. Removing the overlap
preserves admissibility and weakly increases the reward. -/
structure PairReward {V : Type} [DecidableEq V] (D : Finset V → Finset V → Prop)
    (F : Finset V → Finset V → ℤ) : Prop where
  empty : D ∅ ∅
  union : ∀ ⦃P N Q M⦄, D P N → D Q M → D (P ∪ Q) (N ∪ M)
  inter : ∀ ⦃P N Q M⦄, D P N → D Q M → D (P ∩ Q) (N ∩ M)
  reduce : ∀ ⦃P N⦄, D P N → D (P \ N) (N \ P)
  zero : F ∅ ∅ = 0
  sup : ∀ ⦃P N Q M⦄, D P N → D Q M →
    F P N + F Q M ≤ F (P ∩ Q) (N ∩ M) + F (P ∪ Q) (N ∪ M)
  improve : ∀ ⦃P N⦄, D P N → F P N ≤ F (P \ N) (N \ P)

end GroupOptimization.DeltaModularIP.Shared.Stable.Motion

/-! # Projection below a disjoint maximizing pair -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Motion

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V]
  {D : Finset V → Finset V → Prop} {F : Finset V → Finset V → ℤ}

private theorem PairReward.maximum (h : PairReward D F) :
    ∃ Q M, D Q M ∧ Disjoint Q M ∧ ∀ P N, D P N → F P N ≤ F Q M := by
  let A := univ.filter (fun z : Finset V × Finset V ↦ D z.1 z.2)
  have ne : A.Nonempty := ⟨(∅, ∅), mem_filter.mpr ⟨mem_univ _, h.empty⟩⟩
  obtain ⟨⟨Q, M⟩, mem, best⟩ := A.exists_max_image (fun z ↦ F z.1 z.2) ne
  have ok : D Q M := (mem_filter.mp mem).2
  refine ⟨_, _, h.reduce ok, disjoint_left.mpr ?_, ?_⟩
  · exact fun _ a b ↦ (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  · intro P N adm
    exact (best (P, N) (mem_filter.mpr ⟨mem_univ _, adm⟩)).trans (h.improve ok)

/-- Maximize over the second component below a fixed disjoint maximizer.
Every pair is dominated by a projected subset of its first component. -/
private theorem PairReward.project (h : PairReward D F)
    (inward : ∀ N, D ∅ N → F ∅ N ≤ 0) :
    ∃ L G, PolyHit.Reward L G ∧
      (∀ P ∈ L, ∃ N, D P N ∧ Disjoint P N ∧ G P = (F P N : ℚ)) ∧
      (∀ P N, D P N → ∃ X ∈ L, X ⊆ P ∧ (F P N : ℚ) ≤ G X) := by
  obtain ⟨Q, M, adm, sep, best⟩ := h.maximum
  let below := fun P N ↦ D P N ∧ P ⊆ Q ∧ N ⊆ M
  let L := univ.filter (fun P ↦ ∃ N, below P N)
  have mem (P) : P ∈ L ↔ ∃ N, below P N := by simp [L]
  have empty : below ∅ ∅ := ⟨h.empty, empty_subset _, empty_subset _⟩
  have start := (mem ∅).mpr ⟨∅, empty⟩
  have join {P N R S} (a : below P N) (b : below R S) : below (P ∪ R) (N ∪ S) :=
    ⟨h.union a.1 b.1, union_subset a.2.1 b.2.1, union_subset a.2.2 b.2.2⟩
  have meet {P N R S} (a : below P N) (b : below R S) : below (P ∩ R) (N ∩ S) :=
    ⟨h.inter a.1 b.1, inter_subset_left.trans a.2.1, inter_subset_left.trans a.2.2⟩
  have attain : ∀ P, ∃ N, (P ∈ L → below P N) ∧ ∀ S, below P S → F P S ≤ F P N := by
    intro P
    by_cases active : P ∈ L
    · obtain ⟨S, hs⟩ := (mem _).mp active
      let A := univ.filter (below P)
      have ne : A.Nonempty := ⟨S, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
      obtain ⟨N, ok, opt⟩ := A.exists_max_image (F P) ne
      exact ⟨N, fun _ ↦ (mem_filter.mp ok).2, fun U hu ↦
        opt U (mem_filter.mpr ⟨mem_univ _, hu⟩)⟩
    · exact ⟨∅, fun hp ↦ (active hp).elim,
        fun S hs ↦ (active ((mem _).mpr ⟨S, hs⟩)).elim⟩
  choose n ok opt using attain
  let G := fun P ↦ (F P (n P) : ℚ)
  refine ⟨L, G, ⟨start, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro P R hp hr
    exact (mem _).mpr ⟨_, join (ok P hp) (ok R hr)⟩
  · intro P R hp hr
    exact (mem _).mpr ⟨_, meet (ok P hp) (ok R hr)⟩
  · have eq := le_antisymm (inward _ (ok ∅ start).1) (h.zero ▸ opt ∅ ∅ empty)
    simp [G, eq]
  · intro P R hp hr
    have a := ok P hp
    have b := ok R hr
    have sm := (h.sup a.1 b.1).trans
      (add_le_add (opt _ _ (meet a b)) (opt _ _ (join a b)))
    dsimp [G]
    exact_mod_cast sm
  · intro P hp
    obtain ⟨ad, sub, sub'⟩ := ok P hp
    exact ⟨n P, ad, sep.mono sub sub', rfl⟩
  · intro P N allowed
    have low : below (P ∩ Q) (N ∩ M) := ⟨h.inter allowed adm,
      inter_subset_right, inter_subset_right⟩
    refine ⟨_, (mem _).mpr ⟨_, low⟩, inter_subset_left, ?_⟩
    have gain : F P N ≤ F (P ∩ Q) (N ∩ M) := by
      linarith only [h.sup allowed adm, best _ _ (h.union allowed adm)]
    exact Int.cast_le.mpr (gain.trans (opt _ _ low))

/-- A condition on disjoint pairs yields pins controlling every pair. -/
theorem pairPins :
    ∀ {H : Type} [AddCommGroup H] [Fintype H] {d t : ℕ}, PolyHit.HitAt H d t →
      ∀ {V : Type} [DecidableEq V] [Fintype V] {D : Finset V → Finset V → Prop}
        {F : Finset V → Finset V → ℤ} {l : Finset V → H},
        PairReward D F → PolyHit.Degree d l →
        (∀ P N, D P N → Disjoint P N → l P = l ∅ → F P N ≤ 0) →
        ∃ T : Finset V, T.card ≤ t ∧ ∀ P N, D P N → Disjoint P T → F P N ≤ 0 := by
  intro H _ _ d t hit V _ _ D F l reward degree condition
  obtain ⟨L, G, law, attains, dominates⟩ := reward.project
    (fun N ok ↦ condition ∅ N ok (by simp) rfl)
  have nonpos : ∀ P ∈ L, l P = l ∅ → G P ≤ 0 := by
    intro P hp same
    obtain ⟨N, ok, sep, eq⟩ := attains P hp
    rw [eq]
    exact Int.cast_nonpos.mpr (condition P N ok sep same)
  obtain ⟨T, size, pins⟩ := hit law degree nonpos
  refine ⟨T, size, ?_⟩
  intro P N ok avoids
  obtain ⟨X, hx, sub, gain⟩ := dominates P N ok
  exact Int.cast_nonpos.mp (gain.trans (pins X hx (avoids.mono_left sub)))

end GroupOptimization.DeltaModularIP.Shared.Stable.Motion

/-! # A proposal catalogue for bounded-degree set labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

open Finset GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-- Optimality within the fiber of a set label. -/
def wins {V H : Type} (G : Graph V) (A : Finset V) (w : V → ℤ)
    (l : Finset V → H) (Y : Finset V) : Prop :=
  Y ⊆ A ∧ Independent G Y ∧ ∀ S ⊆ A, Independent G S →
    l S = l Y → (∑ i ∈ S, w i) ≤ ∑ i ∈ Y, w i

/-- One catalogue covers every label within the order and degree bounds. -/
def Finds (g d : ℕ) {n m : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n))
    (w : Fin n → ℤ) (a : Fin m → Proposal (Fin n)) : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Fintype H] (l : Finset (Fin n) → H) (Y : Finset (Fin n)),
    Fintype.card H ≤ g → PolyHit.Degree d l → wins G A (tilt w) l Y →
      ∃ j, (a j).set = Y ∨ goodPrice G A (a j).price Y

end GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

end

/-! # Polynomial labels on closed subsets of a feasible flip -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

open Finset
open scoped Classical
open private gain_le from GroupOptimization.DeltaModularIP.Shared.Stable.ClauseBonus

variable {V H : Type} [DecidableEq V] [Fintype V] [AddCommGroup H]
  {d t : ℕ} {G : Graph V} {A Y : Finset V} {w : V → ℤ} {l : Finset V → H}

/-- Each output bit is either the input bit or its complement. -/
theorem flip_degree (degree : PolyHit.Degree d l) (Y : Finset V) :
    PolyHit.Degree d (fun U ↦ l (flip Y U)) := by
  apply PolyHit.substitution (u := flip Y) degree
  intro i
  refine ⟨{i}, by simp, ?_⟩
  intro U W same
  simp only [flip, mem_union, mem_sdiff, same i (mem_singleton_self i)]

/-- Equal labels imply a valid comparison with the optimum. Applying the
transversal bound to the flipped label controls every profitable closed
subset of the current feasible flip. -/
theorem flipRules (hit : PolyHit.HitAt H d t) (degree : PolyHit.Degree d l)
    (best : wins G A w l Y) : (market G A w Y).Rules (t+1) (budget w) := by
  refine ⟨?_, fun h k ↦ closed.union h k, fun h k ↦ closed.inter h k,
    fun h ↦ closed_of_flip h.1 h.2, fun _ ↦ gain_le .., ?_⟩
  · simp [market, closed]
  intro D real
  let L := univ.filter fun U ↦ U ⊆ D ∧ closed G A Y U
  let F := fun U ↦ ((market G A w Y).gain U : ℚ)
  have mem (U) : U ∈ L ↔ U ⊆ D ∧ closed G A Y U := by simp [L]
  have law : PolyHit.Reward L F := by
    refine ⟨(mem _).mpr (by simp [closed]), ?_, ?_, by simp [F, Market.gain], ?_⟩
    · intro U W hu hw
      obtain ⟨u, cu⟩ := (mem U).mp hu
      obtain ⟨v, cv⟩ := (mem W).mp hw
      exact (mem _).mpr ⟨union_subset u v, cu.union cv⟩
    · intro U W hu hw
      obtain ⟨u, cu⟩ := (mem U).mp hu
      exact (mem _).mpr ⟨inter_subset_left.trans u, cu.inter ((mem W).mp hw).2⟩
    · intro U W _ _
      simp only [F, Market.gain, ← Int.cast_add]
      rw [add_comm (∑ i ∈ U ∩ W, (market G A w Y).g i), sum_union_inter]
  have nonpos : ∀ U ∈ L, l (flip Y U) = l (flip Y ∅) → F U ≤ 0 := by
    intro U hu same
    obtain ⟨sub, cl⟩ := (mem _).mp hu
    have eq : l (flip Y U) = l Y := by simpa [flip] using same
    have bound := best.2.2 _ (flip_subset best.1 cl.1)
      (cl.independent sub best.2.1 real.2) eq
    exact Int.cast_nonpos.mpr ((flip_gain Y U w).symm.trans_le (sub_nonpos.mpr bound))
  obtain ⟨P, size, pins⟩ := hit law (flip_degree degree Y) nonpos
  exact ⟨P, size.trans (Nat.le_succ _), fun U sub cl disj ↦
    Int.cast_nonpos.mp (pins U ((mem U).mpr ⟨sub, cl⟩) disj)⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

/-! # Optimization with a polynomial test on the chosen vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

inductive Checkable (g d : ℕ) {n : ℕ} (L : Finset (Fin n) → Prop) : Prop
  | test {H : Type} [AddCommGroup H] [Fintype H] (l : Finset (Fin n) → H) (a : H)
      (size : Fintype.card H ≤ g) (deg : PolyHit.Degree d l) (law : ∀ S, L S ↔ l S = a)

variable {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n))
  (L : Finset (Fin n) → Prop) (w : Fin n → ℤ)

def accepts (Y : Finset (Fin n)) := Y ⊆ A ∧ Independent G Y ∧ L Y

def valid (a : Reply (Fin n)) := a.ok → accepts G A L a.chosen

def Answer (P : Finset (Fin n) → Prop) (a : Reply (Fin n)) :=
  valid G A L a ∧ ∀ Y, accepts G A L Y → P Y → Labelled.succeeds w a Y

def optimal (a : Reply (Fin n)) :=
  valid G A L a ∧ ∀ Y, accepts G A L Y → Labelled.succeeds w a Y

/-- A single procedure evaluates the predicate on arbitrary candidate sets. -/
def Tests {Ω : Type} {n : Ω → ℕ} (src : Ω → Value)
    (P : ∀ i, Finset (Fin (n i)) → Prop) :=
  BitData (fun i : Σ i, Finset (Fin (n i)) =>
    .pair (src i.1) ((Numbering.fin (n i.1)).bits i.2))
    (fun i => .bit (decide (P i.1 i.2)))

def SolveAt (g d r : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ},
    BitData src (fun i => input (G i) (A i) (w i)) → Tests src L →
    (∀ i, Checkable g d (L i)) → (∀ i, Pack (G i) (A i) r) →
    ∃ a : ∀ i, Reply (Fin (n i)), (∀ i, optimal (G i) (A i) (L i) (w i) (a i)) ∧
      BitData src (fun i => (a i).encode (Numbering.fin (n i)))

end GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

end

/-! # Testing candidates after restrictions and fixed choices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Labelled (agrees matchesPrice succeeds sound extend)
open PolyHit

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ} {r g d : ℕ}

theorem Checkable.fixed {n : ℕ} {L : Finset (Fin n) → Prop} (h : Checkable g d L)
    (A : Finset (Fin n)) : Checkable g d (fun Y => L (A ∪ Y)) := by
  obtain ⟨l,a,hs,hd,hl⟩ := h
  exact .test _ a hs (hd.fixed A) fun _ => hl _

theorem Tests.apply (h : Tests src L) {J : Type} {z : J → Value} (π : J → Ω)
    (base : Binary z (fun i => src (π i))) {X : ∀ i, Finset (Fin (n (π i)))}
    (hx : Binary z (fun i => (Numbering.fin (n (π i))).bits (X i))) :
    Binary z (fun i => .bit (decide (L (π i) (X i)))) :=
  (base.pair hx).seq ((bitData_iff.mp h).pull fun i => ⟨π i,X i⟩)

theorem Tests.seq (h : Tests src L) {J : Type} {z : J → Value} (π : J → Ω)
    (base : Binary z (fun i => src (π i))) : Tests z (fun i => L (π i)) := by
  have key := Binary.arg (fun i : Σ i, Finset (Fin (n (π i))) => z i.1)
    (fun i => (Numbering.fin (n (π i.1))).bits i.2)
  exact bitData_iff.mpr (h.apply (fun i => π i.1) (key.fst.seq (base.pull Sigma.fst)) key.snd)

theorem Tests.fixed (h : Tests src L) (seed : Binary src (fun _ => Seed.seed true))
    {P : ∀ i, Finset (Fin (n i))}
    (hp : Binary src (fun i => (Numbering.fin (n i)).bits (P i))) :
    Tests src (fun i Y => L i (P i ∪ Y)) := by
  have key := Binary.arg (fun i : Σ i, Finset (Fin (n i)) => src i.1)
    (fun i => (Numbering.fin (n i.1)).bits i.2)
  apply bitData_iff.mpr
  apply h.apply Sigma.fst key.fst (X := fun i => P i.1 ∪ i.2)
  exact Binary.map (key.fst.seq (seed.pull Sigma.fst))
    ((key.fst.seq (hp.pull Sigma.fst)).pair key.snd) fun _ d => unionCode d.fst d.snd

end GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

end

/-! # Selecting a reply from polynomially tested alternatives -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Labelled (agrees matchesPrice succeeds sound extend)
open PolyHit

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ} {r g d : ℕ}

open private succeeds_of_above from GroupOptimization.DeltaModularIP.Shared.Stable.ClauseBonus

theorem answerTable (P : ∀ i, Fin (m i) → Finset (Fin (n i)) → Prop)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (count : Binary src (fun i ↦ .idx (m i)))
    (body : ∃ b : ∀ i : Steps m, Reply (Fin (n i.1)),
      (∀ i, Answer (G i.1) (A i.1) (L i.1) (w i.1) (P i.1 i.2) (b i)) ∧
      Binary (fun i : Steps m ↦ Value.pair (src i.1) (.idx i.2.val))
        (fun i ↦ (b i).encode (Numbering.fin (n i.1)))) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (fun Y ↦ ∃ j, P i j Y) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨b, entry, code⟩ := body
  let v := fun i (j : Fin (m i)) ↦ b ⟨i,j⟩
  have data : Binary src (fun i ↦ answers (Numbering.fin (n i)) (v i)) :=
    Binary.tab count code
  obtain ⟨a, spec, out⟩ := firstCode arg.fst arg.snd.snd.snd data
  refine ⟨a, fun i ↦ ⟨?_, ?_⟩, out⟩
  · intro live
    obtain ⟨j, eq⟩ := (spec i).1 live
    rw [← eq] at live ⊢
    exact (entry ⟨i,j⟩).1 live
  · rintro Y ok ⟨j, hit⟩
    exact succeeds_of_above ((spec i).2 j) ((entry ⟨i,j⟩).2 Y ok hit)

theorem answerPair (P Q : ∀ i, Finset (Fin (n i)) → Prop)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (left : ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (P i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))))
    (right : ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (Q i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i)))) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (fun Y ↦ P i Y ∨ Q i Y) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨x, hx, cx⟩ := left
  obtain ⟨y, hy, cy⟩ := right
  obtain ⟨a, spec, out⟩ := pairCode arg.fst arg.snd.snd.snd cx cy
  refine ⟨a, fun i ↦ ⟨?_, ?_⟩, out⟩
  · intro live
    rcases (spec i).1 live with eq | eq
    · rw [eq] at live ⊢
      exact (hx i).1 live
    · rw [eq] at live ⊢
      exact (hy i).1 live
  · rintro Y ok (hit | hit)
    · exact succeeds_of_above (spec i).2.1 ((hx i).2 Y ok hit)
    · exact succeeds_of_above (spec i).2.2 ((hy i).2 Y ok hit)

def OnCut (g d r : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ} {a : ∀ i, Cut (Fin (n i))},
    Binary src (fun i ↦ input (G i) (A i) (w i)) →
    Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))) →
    Tests src L → (∀ i, Checkable g d (L i)) → (∀ i, Pack (G i) (A i) r) →
    (∀ i, sound (G i) (A i) (a i)) →
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (agrees (a i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i)))

theorem noneEnabled {a : ∀ i, Cut (Fin (n i))}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (no : ∀ i, ¬ enabled (G i) (a i)) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (agrees (a i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  refine ⟨fun i ↦ failure _,?_,failCode arg.fst (Binary.map arg.fst arg.snd.snd.fst fun _ h ↦ h.len)⟩
  refine fun i ↦ ⟨fun h ↦ h.elim,?_⟩
  rintro Y ok ⟨ready,eq⟩
  have sub : (a i).chosen ⊆ Y := eq ▸ inter_subset_left
  exact (no i ⟨ready, fun _ hu _ hv ↦ ok.2.1 (sub hu) (sub hv)⟩).elim

theorem emptyCut (g d : ℕ) : OnCut g d 0 := by
  intro Ω src n G A L w a arg _ _ _ pack valid
  refine noneEnabled arg fun i h ↦ ?_
  obtain ⟨sub,odd,_⟩ := valid i h.1
  exact Pack.no_odd (Pack.mono (pack i) sub) odd

end GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

end

/-! # Testing a chosen pattern and recursing on the remaining graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Labelled (agrees matchesPrice succeeds sound extend)
open PolyHit

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ} {r g d : ℕ}

theorem liftReply {n : ℕ} {G : Graph (Fin n)} {A : Finset (Fin n)}
    {L : Finset (Fin n) → Prop} {w : Fin n → ℤ} {a : Cut (Fin n)} {b : Reply (Fin n)}
    (inside : a.block ⊆ A) (part : a.chosen ⊆ a.block) (on : enabled G a)
    (opt : optimal G (rest G A a) (fun X => L (a.chosen ∪ X)) w b) :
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
    obtain ⟨ha,hi,_⟩ := ext b.chosen sub ind
    exact ⟨ha,hi,tag⟩
  intro Y hy eq
  obtain ⟨sub,ind⟩ := restrict Y hy.1 hy.2.1 eq
  have le : a.chosen ⊆ Y := eq ▸ inter_subset_left
  have tag : L (a.chosen ∪ (Y \ a.chosen)) := by rw [union_sdiff_of_subset le]; exact hy.2.2
  obtain ⟨ok,best⟩ := opt.2 _ ⟨sub,ind,tag⟩
  have dis := (ext b.chosen (opt.1 ok).1 (opt.1 ok).2.1).2.2
  refine ⟨ok,?_⟩
  change (∑ i ∈ Y, w i) ≤ ∑ i ∈ a.chosen ∪ b.chosen, w i
  rw [sum_union dis, add_comm, ← sum_sdiff le]
  exact add_le_add_left best _

theorem liftCode (code : SolveAt g d r) {a : ∀ i, Cut (Fin (n i))}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (data : Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))))
    (ht : Tests src L) (size : ∀ i, Checkable g d (L i)) (pack : ∀ i, Pack (G i) (A i) (r+1))
    (sound : ∀ i, (a i).block ⊆ A i ∧ Odd (G i) (a i).block ∧ (a i).chosen ⊆ (a i).block)
    (on : ∀ i, enabled (G i) (a i)) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, valid (G i) (A i) (L i) (b i) ∧
        ∀ Y, accepts (G i) (A i) (L i) Y → Y ∩ (a i).block = (a i).chosen →
          succeeds (w i) (b i) Y) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  have sub : Binary src (fun i ↦ input (G i) (rest (G i) (A i) (a i)) (w i)) := by
    refine Binary.map arg.fst (arg.pair data.snd) fun _ h ↦ ?_
    have graph := h.fst.snd.fst
    have region := remainderCode graph h.fst.snd.snd.fst h.snd.fst h.snd.snd
    exact h.fst.fst.both (graph.both (region.both h.fst.snd.snd.snd))
  obtain ⟨b,opt,out⟩ := code (bitData_iff.mpr sub) (ht.fixed arg.fst data.snd.snd)
    (fun i => (size i).fixed _) fun i ↦
    (branchFacts (sound i).1 (sound i).2.2 (on i).2).pack (pack i) (sound i).2.1
  refine ⟨fun i ↦ extend (a i).chosen (b i),
    fun i ↦ liftReply (sound i).1 (sound i).2.2 (on i) (opt i),?_⟩
  refine Binary.map arg.fst (data.snd.snd.pair (bitData_iff.mp out)) fun _ h ↦ ?_
  exact h.snd.fst.both (unionCode h.fst h.snd.snd)

theorem cutStep (code : SolveAt g d r) : OnCut g d (r+1) := by
  intro Ω src n G A L w a arg data ht size pack ok
  let C := fun i ↦ enabled (G i) (a i)
  have flag : Binary src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map arg.fst (arg.snd.fst.pair data) fun _ x ↦ ?_
    exact (x.snd.fst.conj (independentCode (G := G) (P := fun i ↦ (a i).chosen)
      x.fst x.snd.snd.snd)).iff fun _ ↦ Iff.rfl
  let π := Subtype.val (p := C)
  let σ := Subtype.val (p := fun i ↦ ¬ C i)
  obtain ⟨b,hb,good⟩ := liftCode (L := fun i => L (π i)) code (arg.pull π) (data.pull π) (bitData_iff.mpr ((bitData_iff.mp ht).pull
    (fun i : Σ j, Finset (Fin (n (π j))) => ⟨π i.1,i.2⟩)) : Tests (fun i => src (π i)) (fun i => L (π i)))
    (fun i ↦ size i.1) (fun i ↦ pack i.1) (fun i ↦ ok i.1 i.property.1) (fun i ↦ i.property)
  obtain ⟨c,hc,bad⟩ := noneEnabled (L := fun i ↦ L (σ i)) (a := fun i ↦ a (σ i)) (arg.pull σ) (fun i ↦ i.property)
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

end GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

end

/-! # Finding cuts for a captured optimum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Labelled (agrees matchesPrice succeeds sound extend)
open PolyHit

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ} {r g d : ℕ}

theorem cuts (r : ℕ) {v : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (prices : Binary src (fun i ↦ (Numbering.fin (n i)).weights (v i)))
    (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ m : Ω → ℕ, ∃ a : ∀ i, Fin (m i) → Cut (Fin (n i)),
      (∀ i j, sound (G i) (A i) (a i j)) ∧
      (∀ i Y, accepts (G i) (A i) (L i) Y → goodPrice (G i) (A i) (v i) Y →
        ∃ j, agrees (a i j) Y) ∧
      Binary src (fun i ↦ offers (Numbering.fin (n i)) (a i)) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  obtain ⟨x,ok,masks⟩ := Relax.coreCode (G := G) (A := A) seed arg.snd.fst arg.snd.snd.fst prices
  have facts (i) : Relax.CoreFacts (G i) (A i) (v i) (x i) := by
    obtain ⟨opt,μ,p⟩ := ok i
    exact Relax.persistent _ _ _ _ _ opt p
  have masked := Binary.map seed (prices.pair masks.snd) fun _ d ↦
    maskCode (w := v) (A := fun i ↦ Relax.core (x i)) d.fst d.snd
  obtain ⟨k,a,spec,data⟩ := scanCode trialList r (G := G) seed arg.snd.fst masks.snd masked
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

theorem onPrice (search : OnCut g d r) {v : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (prices : Binary src (fun i ↦ (Numbering.fin (n i)).weights (v i)))
    (ht : Tests src L) (size : ∀ i, Checkable g d (L i)) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (goodPrice (G i) (A i) (v i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨k,a,legal,hit,data⟩ := cuts r (L := L) arg prices pack
  have count : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst data fun _ d ↦ d.len
  have combine := answerTable (m := k) (fun i j ↦ agrees (a i j)) (L := L) arg count
  have key := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst (items.pair key.snd)
    (z := fun i ↦ (a i.1 i.2).encode (Numbering.fin (n i.1)))
    fun _ d ↦ d.fst.get (i := fun i ↦ i.2) d.snd
  obtain ⟨b,ok,out⟩ := combine (search base item (ht.seq Sigma.fst key.fst) (fun i ↦ size i.1) (fun i ↦ pack i.1)
    (fun i ↦ legal i.1 i.2))
  exact ⟨b,fun i ↦ ⟨(ok i).1,fun Y h good ↦ (ok i).2 Y h (hit i Y h good)⟩,out⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

end

/-! # Signed binary constraints with a polynomial test -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause.Tested

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine

variable {n : ℕ} (C : System (Fin n))

def input (w : Fin n → ℤ) : Value :=
  let R := (Numbering.fin n).node
  .pair (.pair (.idx 1) (.rat 1))
    (.pair (.pair (R.bits (allowed C)) (R.graph C.relation)) (.integerVector w))

def bits (b : Fin n → Bool) := univ.filter fun i => b i = true

def answer (w : Fin n → ℤ) (L : Finset (Fin n) → Prop) (a : Reply (Fin n)) :=
  let b := fun i ↦ decide (i ∈ a.chosen)
  (a.ok → Fits C b ∧ L (bits b)) ∧
    ∀ d, Fits C d → L (bits d) → a.ok ∧ value w d ≤ value w b

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause.Tested

end

/-! # Nonnegative rewards for conjunctions in a signed system -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bonus

open Finset
open scoped Classical

open Clause GroupSFM GroupSFM.Machine

structure Scheme (n m : ℕ) where
  reward : Fin m → ℤ
  forbid : Fin m → Literal (Fin n) → Prop

variable {n m : ℕ} (G : Scheme n m)

def Scheme.input : Value := .pair (.idx n) (.pair (.integerVector G.reward)
  (.vec m fun j => (Numbering.fin n).node.table fun p => .bit (decide (G.forbid j p))))

def paid (j : Fin m) (b : Fin n → Bool) := ∀ i, ¬ G.forbid j (i,b i)

def score (b : Fin n → Bool) := ∑ j, if paid G j b then G.reward j else 0

/-- In each balanced region the forbidden literals for one bonus have a common color. -/
def colors (S : Finset (Fin n)) :=
  ∃ c : Fin n → Bool, ∀ j, ∀ x y : Literal (Fin n), x.1 ∈ S → y.1 ∈ S →
    G.forbid j x → G.forbid j y → (c x.1 == x.2) = (c y.1 == y.2)

def Packable (r : ℕ) :=
  ∀ {k : ℕ} (B : Fin k → Finset (Fin n)), Pairwise (fun i j => Disjoint (B i) (B j)) →
    (∀ i, ¬ colors G (B i)) → k ≤ r

def answer (L : Finset (Fin n) → Prop) (a : Reply (Fin n)) :=
  (a.ok → L a.chosen) ∧ ∀ b : Fin n → Bool, L (Tested.bits b) →
    a.ok ∧ score G b ≤ score G (fun i => decide (i ∈ a.chosen))

end GroupOptimization.DeltaModularIP.Shared.Stable.Bonus

end
