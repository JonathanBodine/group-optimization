import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.ShoreSpectrum
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.StableSets.BlockingPositiveSets
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.StableSets.StableSetsWithPackingCertificateHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

variable {H : SimpleGraph (Fin n)} {K : Type} [Ring K]

open oddCyclePackingLP_aux_Proof
open stableSetsWithPackingCertificate_aux_data

namespace simultaneousStableSets_aux_data

open Finset StableBoxApp
open private simultaneousStableSets_aux_digits simultaneousStableSets_aux_range
  simultaneousStableSets_aux_decode
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

private def simultaneousStableSets_aux_bits (S : Finset (Fin n)) (i : Fin n) : ℤ :=
  if i ∈ S then 1 else 0

private theorem simultaneousStableSets_aux_binary (S : Finset (Fin n)) (i : Fin n) :
    0 ≤ simultaneousStableSets_aux_bits S i ∧ simultaneousStableSets_aux_bits S i < 2 := by
  unfold simultaneousStableSets_aux_bits
  split <;> decide

private theorem simultaneousStableSets_aux_perturb (S : Finset (Fin n)) (p : Fin n → ℤ) :
    weight (perturbedProfit p) S =
      simultaneousStableSets_aux_digits 2 (simultaneousStableSets_aux_bits S) + 2^n * weight p S := by
  simp [weight,perturbedProfit,simultaneousStableSets_aux_digits,simultaneousStableSets_aux_bits,
    mul_ite,sum_add_distrib,
    mul_sum,add_comm]

private theorem simultaneousStableSets_aux_strict (p : Fin n → ℤ) (X Y : Finset (Fin n))
    (h : weight p X < weight p Y) :
    weight (perturbedProfit p) X < weight (perturbedProfit p) Y := by
  rw [simultaneousStableSets_aux_perturb, simultaneousStableSets_aux_perturb]
  have x := simultaneousStableSets_aux_range (by decide : (0 : ℤ) < 2)
    (simultaneousStableSets_aux_binary X)
  have y := simultaneousStableSets_aux_range (by decide : (0 : ℤ) < 2)
    (simultaneousStableSets_aux_binary Y)
  have gap := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h)
    (by positivity : (0 : ℤ) ≤ 2^n)
  rw [mul_add,mul_one] at gap
  omega

private theorem simultaneousStableSets_aux_unique (p : Fin n → ℤ) :
    Function.Injective (weight (perturbedProfit p)) := by
  intro X Y eq
  rw [simultaneousStableSets_aux_perturb, simultaneousStableSets_aux_perturb] at eq
  ext i
  have e := simultaneousStableSets_aux_decode (by decide : (0 : ℤ) < 2)
    (simultaneousStableSets_aux_binary X) (weight p X) i
  rw [eq,simultaneousStableSets_aux_decode (by decide) (simultaneousStableSets_aux_binary Y)] at e
  by_cases h : i ∈ X <;> by_cases g : i ∈ Y <;> simp [simultaneousStableSets_aux_bits,h,g] at e ⊢

private theorem simultaneousStableSets_aux_terms [AddCommGroup G] {l : ℕ}
    (f : Fin l → Term n G) (arity : ∀ j, (f j).arity ≤ ν) :
    AritySum ν (fun i X ↦ i ∈ X) (fun X : Finset (Fin n) ↦ ∑ j, (f j).eval X) := by
  refine ⟨l,fun j ↦ (f j).eval, fun _ ↦ rfl, fun j ↦
    ⟨univ.map (f j).vertex,by simpa using arity j,?_⟩⟩
  intro X Y same
  apply congrArg (f j).value
  exact filter_congr fun i hi ↦ eq_iff_iff.mp (same _ (mem_map_of_mem _ hi))

private def simultaneousStableSets_aux_priced (g ν b : ℕ) (H : SimpleGraph (Fin n))
    (p : Fin n → ℤ) (xs : List (Finset (Fin n))) : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
    ∀ ψ : Finset (Fin n) → G, AritySum ν (fun i X ↦ i ∈ X) ψ →
    ∀ r Y, UniqueOptimum H (perturbedProfit p) ψ r Y →
    ∀ (J : Finset (Fin n)) (π : Fin n → ℚ), J.card < 4 * b →
      0 ≤ π → (∀ i ∉ J, π i = 0) →
      (∑ i ∈ J, π i) + 4 * (I H (perturbedProfit p) Y π - (weight (perturbedProfit p) Y : ℚ)) ≤
        𝓜 H (perturbedProfit p) Y ∅ → Y ∈ xs

private theorem simultaneousStableSets_aux_lists {b q : ℕ} (hg : 1 ≤ g) (hν : 1 ≤ ν)
    (hb : BlockingBound g ν b) (pack : OddPackingAtMost H q) {p : Fin n → ℤ}
    {xs : List (Finset (Fin n))} (hit : simultaneousStableSets_aux_priced g ν b H p xs)
    [AddCommGroup G] [Fintype G] (order : Fintype.card G ≤ g)
    (ψ : Finset (Fin n) → G) (label : AritySum ν (fun i X ↦ i ∈ X) ψ) :
    ListsMaxima xs (fun X ↦ H.IsIndepSet ↑X) (weight p) ψ := by
  intro r attainable
  let A := univ.filter fun S : Finset (Fin n) ↦ H.IsIndepSet S ∧ ψ S = r
  have mem (X : Finset (Fin n)) : X ∈ A ↔ H.IsIndepSet X ∧ ψ X = r := by simp [A]
  obtain ⟨X,hX⟩ := attainable
  obtain ⟨Y,hY,best⟩ := A.exists_max_image (weight (perturbedProfit p)) ⟨X,(mem X).mpr hX⟩
  obtain ⟨ind,eq⟩ := (mem Y).mp hY
  have unique : UniqueOptimum H (perturbedProfit p) ψ r Y := by
    refine ⟨ind,eq,fun Z hz same ne ↦ lt_of_le_of_ne (best Z ((mem Z).mpr ⟨hz,same⟩)) ?_⟩
    exact fun he ↦ ne (simultaneousStableSets_aux_unique p he)
  obtain ⟨J,π,size,nn,supp,price⟩ := stableSetPrices hg hν hb H pack p ψ order label r Y unique
  refine ⟨Y, hit order ψ label r Y unique J π size nn supp price,eq,?_⟩
  intro Z hz same
  exact le_of_not_gt fun lt ↦
    (best Z ((mem Z).mpr ⟨hz,same⟩)).not_gt (simultaneousStableSets_aux_strict p Y Z lt)

private def simultaneousStableSets_aux_scan (p : Fin n → ℤ)
    (xs : List (Finset (Fin n))) (ψ : Finset (Fin n) → G) (r : G) (out : Value) : Prop :=
  (out = Value.selection (n := n) none ∧ ∀ X ∈ xs, ψ X ≠ r) ∨
    ∃ X ∈ xs, out = .selection (some X) ∧ ψ X = r ∧
      ∀ Y ∈ xs, ψ Y = r → weight p Y ≤ weight p X

private theorem simultaneousStableSets_aux_solve {p : Fin n → ℤ} {xs : List (Finset (Fin n))}
    {ψ : Finset (Fin n) → G} {r : G} {out : Value} (ind : ∀ X ∈ xs, H.IsIndepSet ↑X)
    (hit : ListsMaxima xs (fun X ↦ H.IsIndepSet ↑X) (weight p) ψ)
    (result : simultaneousStableSets_aux_scan p xs ψ r out) : StableReply H p ψ r out := by
  rcases result with ⟨no,none⟩|⟨X,mem,eq,lab,best⟩
  · refine Or.inl ⟨no,?_⟩
    rintro Y h
    obtain ⟨Z,mz,ez,_⟩ := hit r ⟨Y,h⟩
    exact none Z mz ez
  refine Or.inr ⟨X,eq,⟨ind X mem,lab⟩,?_⟩
  obtain ⟨Z,mz,ez,le⟩ := hit r ⟨X,ind X mem,lab⟩
  exact fun Y h ↦ (le Y h.1 h.2).trans (best Z mz ez)

open Shared Shared.Stable GroupConstrainedIP Certificates
  TrimodularIP.Program TrimodularIP.Margin GroupSFM

local notation "BT" => TrimodularIP.Margin.Binary

/-- Each branch promises coverage only for the optima consistent with its pattern. -/
private def simultaneousStableSets_aux_spec (g ν : ℕ) (B : Graph (Fin n))
    (A : Finset (Fin n)) (w : Fin n → ℤ) (P : Finset (Fin n) → Prop)
    (xs : List (Finset (Fin n))) : Prop :=
  (∀ X ∈ xs, X ⊆ A ∧ Independent B X) ∧
  ∀ {K : Type} [AddCommGroup K] [Fintype K] (f : Finset (Fin n) → K) (Y : Finset (Fin n)),
    Fintype.card K ≤ g → PolyHit.Degree ν f → Stable.Polynomial.wins B A (tilt w) f Y →
    P Y → Y ∈ xs

section

variable {Ω : Type} {src : Ω → Value} {N M : Ω → ℕ}
    {B : ∀ i, Graph (Fin (N i))} {A : ∀ i, Finset (Fin (N i))}
    {w : ∀ i, Fin (N i) → ℤ} {r : ℕ}

private def simultaneousStableSets_aux_search (g ν : ℕ) (src : Ω → Value)
    (B : ∀ i, Graph (Fin (N i))) (A : ∀ i, Finset (Fin (N i)))
    (w : ∀ i, Fin (N i) → ℤ) (P : ∀ i, Finset (Fin (N i)) → Prop) : Prop :=
  ∃ xs : ∀ i, List (Finset (Fin (N i))),
    (∀ i, simultaneousStableSets_aux_spec g ν (B i) (A i) (w i) (P i) (xs i)) ∧
    BT src (fun i ↦ .list .mask (xs i))

private theorem simultaneousStableSets_aux_batch
    (P : ∀ i, Fin (M i) → Finset (Fin (N i)) → Prop)
    (seed : BT src (fun _ ↦ Seed.seed true)) (count : BT src (fun i ↦ .idx (M i)))
    (body : simultaneousStableSets_aux_search g ν
      (fun i : Steps M ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ B i.1) (fun i ↦ A i.1) (fun i ↦ w i.1) (fun i ↦ P i.1 i.2)) :
    simultaneousStableSets_aux_search g ν src B A w (fun i Y ↦ ∃ j, P i j Y) := by
  obtain ⟨xs,ok,out⟩ := body
  let rows : ∀ i, List (List (Finset (Fin (N i)))) := fun i ↦ List.ofFn fun j : Fin (M i) ↦ xs ⟨i,j⟩
  have data : BT src (fun i ↦ .list (.list .mask) (rows i)) :=
    (Binary.tab count out).congr fun i ↦ stableSetsWithPackingCertificate_aux_rows _ _
  refine ⟨fun i ↦ (rows i).flatten,fun i ↦ ⟨?_,?_⟩,
    Binary.map seed data fun _ a ↦ stableSetsWithPackingCertificate_aux_flatten a⟩
  · intro X hx
    obtain ⟨L,hL,mem⟩ := List.mem_flatten.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hL
    exact (ok ⟨i,j⟩).1 X mem
  rintro K _ _ f Y order deg best ⟨j,eq⟩
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,(ok ⟨i,j⟩).2 f Y order deg best eq⟩

private def simultaneousStableSets_aux_rec (g ν r : ℕ) :=
  ∀ {Ω : Type} {src : Ω → Value} {N : Ω → ℕ}
    {B : ∀ i, Graph (Fin (N i))} {A : ∀ i, Finset (Fin (N i))}
    {w : ∀ i, Fin (N i) → ℤ},
    BT src (fun i ↦ Stable.input (B i) (A i) (w i)) →
    (∀ i, Pack (B i) (A i) r) →
    simultaneousStableSets_aux_search g ν src B A w (fun _ _ ↦ True)

private def simultaneousStableSets_aux_step (g ν r : ℕ) :=
  ∀ {Ω : Type} {src : Ω → Value} {N : Ω → ℕ}
    {B : ∀ i, Graph (Fin (N i))} {A : ∀ i, Finset (Fin (N i))}
    {w : ∀ i, Fin (N i) → ℤ} {a : ∀ i, Cut (Fin (N i))},
    BT src (fun i ↦ Stable.input (B i) (A i) (w i)) →
    BT src (fun i ↦ (a i).encode (Numbering.fin (N i))) →
    (∀ i, Pack (B i) (A i) r) → (∀ i, Labelled.sound (B i) (A i) (a i)) →
    simultaneousStableSets_aux_search g ν src B A w (fun i ↦ Labelled.agrees (a i))

private theorem simultaneousStableSets_aux_disabled {a : ∀ i, Cut (Fin (N i))}
    (seed : BT src (fun _ ↦ Seed.seed true))
    (off : ∀ i, ¬ enabled (B i) (a i)) :
    simultaneousStableSets_aux_search g ν src B A w (fun i ↦ Labelled.agrees (a i)) := by
  refine ⟨fun _ ↦ [], fun i ↦ ⟨by simp,?_⟩,
    Binary.map seed seed fun D _ ↦ Run.nil D (fun _ ↦ Value.mask)⟩
  rintro K _ _ f Y _ _ best ⟨on,eq⟩
  have sub : (a i).chosen ⊆ Y := eq ▸ inter_subset_left
  exact (off i ⟨on, fun _ hi _ hj ↦ best.2.1 (sub hi) (sub hj)⟩).elim

private theorem simultaneousStableSets_aux_lift {a : ∀ i, Cut (Fin (N i))}
    (recurse : simultaneousStableSets_aux_rec g ν r)
    (arg : BT src (fun i ↦ Stable.input (B i) (A i) (w i)))
    (data : BT src (fun i ↦ (a i).encode (Numbering.fin (N i))))
    (pack : ∀ i, Pack (B i) (A i) (r+1))
    (legal : ∀ i, Labelled.sound (B i) (A i) (a i))
    (on : ∀ i, enabled (B i) (a i)) :
    simultaneousStableSets_aux_search g ν src B A w (fun i ↦ Labelled.agrees (a i)) := by
  have sub : BT src (fun i ↦ Stable.input (B i) (rest (B i) (A i) (a i)) (w i)) := by
    refine Binary.map arg.fst (arg.pair data.snd) fun _ h ↦ ?_
    have adj := h.fst.snd.fst
    have reg := remainderCode adj h.fst.snd.snd.fst h.snd.fst h.snd.snd
    exact h.fst.fst.both (adj.both (reg.both h.fst.snd.snd.snd))
  have ok (i) := legal i (on i).1
  have facts (i) := branchFacts (ok i).1 (ok i).2.2 (on i).2
  obtain ⟨xs,hit,out⟩ := recurse sub (fun i ↦ (facts i).pack (pack i) (ok i).2.1)
  refine ⟨fun i ↦ (xs i).map ((a i).chosen ∪ ·),fun i ↦ ?_,?_⟩
  · have ext := (facts i).extend
    have restrict := (facts i).restrict
    have dec : (fun a b : Fin (N i) ↦ Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin (N i))) := Subsingleton.elim _ _
    rw [dec] at ext restrict
    constructor
    · intro X hx
      obtain ⟨T,mem,rfl⟩ := List.mem_map.mp hx
      obtain ⟨sub,ind⟩ := (hit i).1 T mem
      obtain ⟨inA,free,_⟩ := ext T sub ind
      exact ⟨inA,free⟩
    rintro K _ _ f Y order deg best ⟨_,same⟩
    obtain ⟨sub,ind⟩ := restrict Y best.1 best.2.1 same
    have le : (a i).chosen ⊆ Y := same ▸ inter_subset_left
    have eq := union_sdiff_of_subset le
    refine List.mem_map.mpr ⟨_, (hit i).2 _ _ order (deg.fixed (a i).chosen)
      ⟨sub,ind,?_⟩ trivial, eq⟩
    intro T st ht sameLabel
    obtain ⟨inA,free,dis⟩ := ext T st ht
    have cmp := best.2.2 _ inA free (sameLabel.trans (congrArg f eq))
    rw [sum_union dis] at cmp
    have sum := sum_sdiff (f := tilt (w i)) le
    omega
  refine Binary.map arg.fst (data.snd.snd.pair out) fun _ h ↦ ?_
  refine h.snd.listMap (f := fun i ↦ ((a i).chosen ∪ ·)) (d := fun _ ↦ Value.mask) ?_
  intro D l entry
  have left := h.fst.pull l
  simp_rw [bits_mask] at left
  exact left.union entry

private theorem simultaneousStableSets_aux_next (recurse : simultaneousStableSets_aux_rec g ν r) :
    simultaneousStableSets_aux_step g ν (r+1) := by
  intro Ω src N B A w a arg data pack legal
  let C := fun i ↦ enabled (B i) (a i)
  have flag : BT src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map arg.fst (arg.snd.fst.pair data) fun _ x ↦ ?_
    exact (x.snd.fst.conj (independentCode (G := B) (P := fun i ↦ (a i).chosen)
      x.fst x.snd.snd.snd)).iff fun _ ↦ Iff.rfl
  let π := Subtype.val (p := C)
  let σ := Subtype.val (p := fun i ↦ ¬ C i)
  obtain ⟨yes,valid,go⟩ := simultaneousStableSets_aux_lift recurse (arg.pull π) (data.pull π)
    (fun i ↦ pack i.1) (fun i ↦ legal i.1) (fun i ↦ i.property)
  obtain ⟨no,empty,skip⟩ := simultaneousStableSets_aux_disabled (g := g) (ν := ν)
    (A := fun i ↦ A (σ i)) (w := fun i ↦ w (σ i)) (B := fun i ↦ B (σ i))
    (a := fun i ↦ a (σ i)) (arg.fst.pull σ) (fun i ↦ i.property)
  let xs : ∀ i, List (Finset (Fin (N i))) := fun i ↦ if h : C i then yes ⟨i,h⟩ else no ⟨i,h⟩
  refine ⟨xs,?_,Binary.split flag ?_ ?_⟩
  · intro i
    dsimp only [xs]
    split
    · exact valid ⟨i,‹_›⟩
    · exact empty ⟨i,‹_›⟩
  · exact go.congr fun i ↦ by dsimp only [xs]; rw [dite_eq_left i.property]
  exact skip.congr fun i ↦ by dsimp only [xs]; rw [dite_eq_right i.property]

/-- Keep every admissible completion of a pin pattern, and all the extensions
obtained by applying the odd-walk search to its adjusted prices. -/
private theorem simultaneousStableSets_aux_offer {p : ∀ i, Proposal (Fin (N i))}
    (step : simultaneousStableSets_aux_step g ν r)
    (arg : BT src (fun i ↦ Stable.input (B i) (A i) (w i)))
    (proposal : BT src (fun i ↦ (p i).encode (Numbering.fin (N i))))
    (pack : ∀ i, Pack (B i) (A i) r) :
    simultaneousStableSets_aux_search g ν src B A w
      (fun i ↦ Labelled.matchesPrice (B i) (A i) (p i)) := by
  -- The priced version of Theorem 15.2 first extracts the fractional core
  -- by persistence (Nemhauser and Trotter, Theorem 2, via Relax.persistent).
  -- Its scanCode then enumerates the nearly alternating cycle patterns.
  obtain ⟨m,a,legal,hit,data⟩ := Stable.Polynomial.cuts r
    (L := fun _ _ ↦ True) (v := fun i ↦ (p i).price) arg proposal.snd pack
  have count : BT src (fun i ↦ .idx (m i)) := Binary.map arg.fst data fun _ d ↦ d.len
  have key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst (items.pair key.snd)
    (z := fun i ↦ (a i.1 i.2).encode (Numbering.fin (N i.1)))
    fun _ d ↦ d.fst.get (i := fun i ↦ i.2) d.snd
  obtain ⟨xs,ok,out⟩ := simultaneousStableSets_aux_batch
    (B := B) (A := A) (w := w) (fun i j ↦ Labelled.agrees (a i j)) arg.fst count
    (step base item (fun i ↦ pack i.1) (fun i ↦ legal i.1 i.2))
  let valid := fun i ↦ (p i).set ⊆ A i ∧ Independent (B i) (p i).set
  let first := fun i ↦ if valid i then (p i).set else ∅
  have safe : BT src (fun i ↦ .mask (first i)) := by
    refine Binary.map arg.fst (arg.snd.pair proposal.fst) fun _ h ↦ ?_
    have test := (subsetCode h.snd h.fst.snd.fst).conj (independentCode h.fst.fst h.snd)
    have b := h.snd
    simp_rw [bits_mask] at b
    exact (test.ite b b.len.empty).congr fun i ↦ by unfold first valid; split <;> rfl
  refine ⟨fun i ↦ first i :: xs i,fun i ↦ ⟨?_,?_⟩,?_⟩
  · intro X mem
    rcases List.mem_cons.mp mem with rfl | h
    · unfold first
      split
      · exact ‹valid i›
      · exact ⟨empty_subset _,fun _ h ↦ (notMem_empty _ h).elim⟩
    exact (ok i).1 _ h
  · intro K _ _ f Y order deg best captured
    rcases captured with eq | good
    · have yes : valid i := by unfold valid; rw [eq]; exact ⟨best.1,best.2.1⟩
      exact List.mem_cons.mpr (.inl (by simp [first,yes,eq]))
    exact List.mem_cons_of_mem _ ((ok i).2 f Y order deg best
      (hit i Y ⟨best.1,best.2.1,trivial⟩ good))
  refine Binary.map arg.fst (safe.pair out) fun D h ↦ ?_
  have row := Run.singleton (A := fun i ↦ Finset (Fin (N i))) (a := first)
    (e := fun _ ↦ Value.mask) h.fst
  exact row.append h.snd

private theorem simultaneousStableSets_aux_deck (step : simultaneousStableSets_aux_step g ν r) :
    simultaneousStableSets_aux_rec g ν r := by
  intro Ω src N B A w arg pack
  obtain ⟨m,p,find,data⟩ := Stable.Polynomial.findCode g ν r (w := w) arg pack
  have count : BT src (fun i ↦ .idx (m i)) := Binary.map arg.fst data fun _ d ↦ d.len
  have key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst (items.pair key.snd)
    (z := fun i ↦ (p i.1 i.2).encode (Numbering.fin (N i.1)))
    fun _ d ↦ d.fst.get (i := fun i ↦ i.2) d.snd
  obtain ⟨xs,ok,out⟩ := simultaneousStableSets_aux_batch
    (B := B) (A := A) (w := w) (fun i j ↦ Labelled.matchesPrice (B i) (A i) (p i j))
    arg.fst count (simultaneousStableSets_aux_offer step base item (fun i ↦ pack i.1))
  exact ⟨xs,fun i ↦ ⟨(ok i).1,fun f Y order deg best _ ↦
    (ok i).2 f Y order deg best (find i f Y order deg best)⟩,out⟩

private theorem simultaneousStableSets_aux_all (g ν r : ℕ) :
    simultaneousStableSets_aux_rec g ν r := by
  induction r with
  | zero =>
    apply simultaneousStableSets_aux_deck
    intro Ω src N B A w a arg _ pack valid
    refine simultaneousStableSets_aux_disabled arg.fst fun i h ↦ ?_
    obtain ⟨sub,odd,_⟩ := valid i h.1
    exact Pack.no_odd (Pack.mono (pack i) sub) odd
  | succ _ ih =>
    exact simultaneousStableSets_aux_deck (simultaneousStableSets_aux_next ih)

end

private theorem simultaneousStableSets_aux_degree [AddCommGroup G]
    {ψ : Finset (Fin n) → G} (h : AritySum ν (fun i X ↦ i ∈ X) ψ) :
    PolyHit.Degree ν ψ := by
  obtain ⟨l,f,eq,locality⟩ := h
  refine (PolyHit.Degree.sum (s := univ) (f := f) ?_).congr fun X ↦ (eq X).symm
  intro i _
  obtain ⟨J,size,dep⟩ := locality i
  exact PolyHit.localDegree J _ size fun X Y he ↦ dep X Y (fun j hj ↦ propext (he j hj))

private theorem simultaneousStableSets_aux_ties (p : Fin n → ℤ)
    (X Y : Finset (Fin n)) (le : weight (perturbedProfit p) X ≤ weight (perturbedProfit p) Y) :
    weight (tilt (Pricing.weights p)) X ≤ weight (tilt (Pricing.weights p)) Y := by
  have comp := stableSetsWithPackingCertificate_aux_order p
  have weak : weight p X ≤ weight p Y := le_of_not_gt fun h ↦
    le.not_gt (simultaneousStableSets_aux_strict p Y X h)
  rcases weak.eq_or_lt with eq|lt
  · have same := le_antisymm ((comp _ _).mpr eq.le) ((comp _ _).mpr eq.ge)
    change weight (perturbedProfit _) _ ≤ weight (perturbedProfit _) _
    rw [simultaneousStableSets_aux_perturb,simultaneousStableSets_aux_perturb,eq] at le
    rw [simultaneousStableSets_aux_perturb,simultaneousStableSets_aux_perturb,same]
    exact add_le_add_left (le_of_add_le_add_right le) _
  exact (simultaneousStableSets_aux_strict _ _ _
    (lt_of_not_ge fun h ↦ lt.not_ge ((comp Y X).mp h))).le

private theorem simultaneousStableSets_aux_pattern {k : ℕ} (b : Fin k → Bool) :
    ∃ i : Fin (2^k), ∀ j : Fin k, i.val.testBit j.val = b j := by
  induction k with
  | zero => exact ⟨⟨0,by decide⟩,fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := ih (fun j ↦ b j.succ)
    have lt : Nat.bit (b 0) i.val < 2^(k+1) := by
      rw [pow_succ]
      cases b 0 <;> simp only [Nat.bit_false,Nat.bit_true] <;> omega
    refine ⟨⟨_,lt⟩,?_⟩
    intro j
    cases j using Fin.cases with
    | zero => exact Nat.testBit_bit_zero ..
    | succ j => exact (Nat.testBit_bit_succ ..).trans (hi j)

section

variable {Ω : Type*} {D : Env Ω} {N M L : Ω → ℕ} {K : Ω → Type}
    {a : ∀ i, Fin (M i) ≃ K i} {X : ∀ i, Finset (Fin (N i))}

/-- A bounded index can be dispatched by a fixed sequence of equality tests. -/
private theorem simultaneousStableSets_aux_lookup {u : Ω → ℕ} {f : ℕ → Ω → Value}
    (code : SP D fun i ↦ .idx (u i)) (k : ℕ) (bound : ∀ i, u i ≤ k)
    (table : ∀ j, SP D (f j)) : SP D fun i ↦ f (u i) i := by
  suffices h : SP D fun i ↦ f (min (u i) k) i from
    h.congr fun i ↦ by rw [min_eq_left (bound i)]
  clear bound
  induction k with
  | zero => simpa using table 0
  | succ k ih =>
    refine ((code.lt (Run.const D (k+1))).ite ih (table (k+1))).congr fun i ↦ ?_
    split
    · rw [min_eq_left (by omega),min_eq_left (by omega)]
    · rw [min_eq_right (by omega)]

private theorem simultaneousStableSets_aux_eval {f : ∀ i, Term (N i) (K i)}
    (arity : ∀ i, (f i).arity ≤ ν) (term : SP D fun i ↦ (f i).input (a i))
    (mask : SP D fun i ↦ .mask (X i)) :
    SP D fun i ↦ .element (a i) ((f i).eval (X i)) := by
  let b := fun i (j : Fin (f i).arity) ↦ decide ((f i).vertex j ∈ X i)
  let R := fun i (t : Fin (2^(f i).arity)) ↦
    ∀ j : Fin (f i).arity, t.val.testBit j.val = b i j
  have ex (i) : ∃ t, R i t := simultaneousStableSets_aux_pattern (b i)
  have key : SP D (fun i ↦ .idx (pick (ex i)).val) := by
    refine term.snd.len.selectIndex (R := R) ex fun E l t ↦ ?_
    refine (term.fst.len.pull l).all
      (R := fun i j ↦ i.2.val.testBit j.val = b i.1 j) fun F r j ↦ ?_
    have read := (term.fst.pull (r.trans l)).get (i := fun i ↦ i.2) j
    have bit : SP F (fun i ↦ .bit (b i.1.1 i.2)) :=
      (mask.pull (r.trans l)).mem (i := fun i : Steps (fun t : Steps (fun u ↦ 2^(f u).arity) ↦
        (f t.1).arity) ↦ (f i.1.1).vertex i.2) read
    have left : SP F (fun i ↦ .bit (i.1.2.val.testBit i.2.val)) := by
      refine simultaneousStableSets_aux_lookup (f := fun t i ↦ .bit (t.testBit i.2.val))
        (t.pull r) (2^ν) (fun i ↦ i.1.2.isLt.le.trans
          (Nat.pow_le_pow_right (by decide) (arity _))) fun t ↦ ?_
      refine simultaneousStableSets_aux_lookup (f := fun j _ ↦ .bit (t.testBit j))
        j ν (fun i ↦ i.2.isLt.le.trans (arity _)) fun j ↦ ?_
      cases t.testBit j
      · exact Run.no F
      · exact Run.yes F
    refine ((left.holds.imp bit).conj (bit.imp left.holds)).iff fun i ↦ ?_
    simp only [b,← iff_iff_implies_and_implies]
    cases i.1.2.val.testBit i.2.val <;> simp
  refine (term.snd.get (i := fun i ↦ pick (ex i)) key).congr fun i ↦ ?_
  have eq : (univ.filter fun j : Fin (f i).arity ↦ (pick (ex i)).val.testBit j.val) =
      univ.filter fun j ↦ (f i).vertex j ∈ X i := by
    ext j
    simp [pick_spec (ex i) j,b]
  simp only [eq, Term.eval,Value.element,Value.groupIndex]

variable [∀ i, AddCommGroup (K i)] {f : ∀ i, Fin (L i) → Term (N i) (K i)}
    {r : ∀ i, K i}

/-- The zero of the group is the unique idempotent in the addition table. -/
private theorem simultaneousStableSets_aux_group
    (ht : SP D (fun i ↦ .fixedTable (a i))) :
    SP D (fun i ↦ .group (a i)) := by
  let R := fun i j ↦ (a i).symm (a i j + a i j) = j
  have ex : ∀ i, ∃ j, R i j := fun i ↦ ⟨(a i).symm 0, by simp [R]⟩
  refine (ht.len.selectIndex (R := R) ex ?_).both ht |>.congr ?_
  · intro E l j
    have row := (ht.pull l).get (i := fun i ↦ i.2) j
    exact (row.get (i := fun i ↦ i.2) j).eqFin j
  intro i
  have h : R i (pick (ex i)) := pick_spec _
  have hz : a i (pick (ex i)) = 0 := by simpa [R, Equiv.symm_apply_eq] using h
  rw [show pick (ex i) = (a i).symm 0 by rw [← hz, Equiv.symm_apply_apply]]
  rfl

private theorem simultaneousStableSets_aux_match
    (arity : ∀ i j, (f i j).arity ≤ ν)
    (ht : SP D (fun i ↦ .group (a i)))
    (terms : SP D (fun i ↦ .vec (L i) fun j ↦ (f i j).input (a i)))
    (target : SP D (fun i ↦ .groupIndex (a i) (r i)))
    (mask : SP D (fun i ↦ .mask (X i))) :
    SP D (fun i ↦ .bit (decide ((∑ j, (f i j).eval (X i)) = r i))) := by
  let v := fun i j ↦ (f i j).eval (X i)
  have hv : SP D (fun i ↦ .vec (L i) fun j ↦ .element (a i) (v i j)) := by
    refine terms.len.vec fun F l j ↦ ?_
    exact simultaneousStableSets_aux_eval (a := fun i ↦ a i.1) (f := fun i ↦ f i.1 i.2)
      (fun i ↦ arity _ _) ((terms.pull l).get (i := fun i ↦ i.2) j) (mask.pull l)
  have sum : SP D (fun i ↦ .element (a i) (∑ j, v i j)) := by
    refine hv.sumArray (G := K) (x := v) (enc := fun i ↦ Value.element (a i))
      ht.fst ⟨?_, .const 0⟩ (fun _ l x y ↦ (ht.pull l).plus x y)
    exact (ht.snd.len.idx_time.pull Sigma.fst).mono fun i ↦
      ((a i.1).symm (upto (v i.1) i.2.val)).isLt
  exact (sum.eqFin (i := fun i ↦ (a i).symm (∑ j, v i j))
    (j := fun i ↦ (a i).symm (r i)) target).iff fun _ ↦ Equiv.apply_eq_iff_eq _

end

private def simultaneousStableSets_aux_winner (p : Fin n → ℤ)
    (xs : List (Finset (Fin n))) (ψ : Finset (Fin n) → G) (r : G) (j : Fin xs.length) :=
  ψ (xs.get j) = r ∧ ∀ k, ψ (xs.get k) = r → weight p (xs.get k) ≤ weight p (xs.get j)

private def simultaneousStableSets_aux_result (p : Fin n → ℤ)
    (xs : List (Finset (Fin n))) (ψ : Finset (Fin n) → G) (r : G) : Value :=
  if h : ∃ j, simultaneousStableSets_aux_winner p xs ψ r j then
    .selection (some (xs.get (pick h))) else Value.selection (n := n) none

private theorem simultaneousStableSets_aux_result_ok (p : Fin n → ℤ)
    (xs : List (Finset (Fin n))) (ψ : Finset (Fin n) → G) (r : G) :
    simultaneousStableSets_aux_scan p xs ψ r (simultaneousStableSets_aux_result p xs ψ r) := by
  unfold simultaneousStableSets_aux_result
  split
  next h =>
    have best := pick_spec h
    refine Or.inr ⟨_,xs.get_mem (pick h),rfl,best.1,?_⟩
    intro Y mem
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact best.2 j
  next h =>
    refine Or.inl ⟨rfl,?_⟩
    intro X mem eq
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    let T := univ.filter fun j ↦ ψ (xs.get j) = r
    obtain ⟨k,hk,max⟩ := T.exists_max_image (fun i ↦ weight p (xs.get i))
      ⟨j,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
    exact h ⟨k,(mem_filter.mp hk).2,fun i hi ↦ max i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

section

variable {Ω : Type*} {D : Env Ω} {N M L : Ω → ℕ} {K : Ω → Type}
    {p : ∀ i, Fin (N i) → ℤ} {X : ∀ i, Finset (Fin (N i))}
    {xs : ∀ i, List (Finset (Fin (N i)))}

private theorem simultaneousStableSets_aux_profit
    (v : SP D (fun i ↦ .integerVector (p i))) (mask : SP D (fun i ↦ .mask (X i))) :
    SP D (fun i ↦ .rat (weight (p i) (X i))) := by
  let c := fun i j ↦ if j ∈ X i then (p i j : ℚ) else 0
  refine (mask.len.sumQ (x := c) ?_).congr fun i ↦ by simp [c,weight]
  intro E l j
  exact ((mask.pull l).mem j).iteQ ((v.pull l).get (i := fun i ↦ i.2) j) (Run.zeroQ E)

private theorem simultaneousStableSets_aux_select
    {ψ : ∀ i, Finset (Fin (N i)) → K i} {r : ∀ i, K i}
    (v : SP D (fun i ↦ .integerVector (p i))) (sets : SP D (fun i ↦ .list .mask (xs i)))
    (matchBits : SP D (fun i ↦ .vec (xs i).length fun j ↦
      .bit (decide (ψ i ((xs i).get j) = r i)))) :
    SP D (fun i ↦ simultaneousStableSets_aux_result (p i) (xs i) (ψ i) (r i)) := by
  let R := fun i ↦ simultaneousStableSets_aux_winner (p i) (xs i) (ψ i) (r i)
  have test : SP D (fun i ↦ .vec (xs i).length fun j ↦ .bit (decide (R i j))) := by
    refine sets.len.vec fun E l j ↦ ?_
    have flag := (matchBits.pull l).get (i := fun i ↦ i.2) j
    have score := simultaneousStableSets_aux_profit (v.pull l)
      ((sets.pull l).listGet (i := fun i ↦ i.2) j)
    refine (flag.conj ((sets.len.pull l).all (R := fun i k ↦
      ψ i.1 ((xs i.1).get k) = r i.1 →
        weight (p i.1) ((xs i.1).get k) ≤ weight (p i.1) ((xs i.1).get i.2)) ?_)).iff fun _ ↦ Iff.rfl
    intro F s k
    have other := simultaneousStableSets_aux_profit (v.pull (s.trans l))
      ((sets.pull (s.trans l)).listGet (i := fun i ↦ i.2) k)
    exact ((matchBits.pull (s.trans l)).get (i := fun i ↦ i.2) k).imp
      ((other.leQ (score.pull s)).iff fun _ ↦ Int.cast_le)
  have live := test.len.any (R := R) fun _ l j ↦ (test.pull l).get (i := fun i ↦ i.2) j
  refine live.branchOn ?_ ?_
  · intro E l
    have index := (test.len.pull l).selectIndex (R := fun i ↦ R i.1) (fun i ↦ i.property)
      fun _ s j ↦ (test.pull (s.trans l)).get (i := fun i ↦ i.2) j
    refine ((Run.yes E).both ((sets.pull l).listGet index)).congr fun i ↦ ?_
    rw [simultaneousStableSets_aux_result,dite_eq_left i.property]
    rfl
  intro E l
  refine ((Run.no E).both (v.len.pull l).empty).congr fun i ↦ ?_
  rw [simultaneousStableSets_aux_result,dite_eq_right i.property]
  rfl

variable [∀ i, AddCommGroup (K i)] {a : ∀ i, Fin (M i) ≃ K i}
    {f : ∀ i, Fin (L i) → Term (N i) (K i)} {r : ∀ i, K i}

private theorem simultaneousStableSets_aux_query
    (arity : ∀ i j, (f i j).arity ≤ ν)
    (v : SP D (fun i ↦ .integerVector (p i))) (sets : SP D (fun i ↦ .list .mask (xs i)))
    (ht : SP D (fun i ↦ .fixedTable (a i)))
    (terms : SP D (fun i ↦ .vec (L i) fun j ↦ (f i j).input (a i)))
    (target : SP D (fun i ↦ .groupIndex (a i) (r i))) :
    SP D (fun i ↦ simultaneousStableSets_aux_result (p i) (xs i)
      (fun X ↦ ∑ j, (f i j).eval X) (r i)) := by
  have group := simultaneousStableSets_aux_group ht
  refine simultaneousStableSets_aux_select v sets (sets.len.vec ?_)
  intro F l j
  exact simultaneousStableSets_aux_match (f := fun i : Steps (fun u ↦ (xs u).length) ↦ f i.1)
    (fun i k ↦ arity _ k)
    (group.pull l) (terms.pull l) (target.pull l) ((sets.pull l).listGet (i := fun i ↦ i.2) j)

end

private structure simultaneousStableSets_aux_instance (q : ℕ) where
  n : ℕ
  H : SimpleGraph (Fin n)
  p : Fin n → ℤ
  pack : OddPackingAtMost H q

private def simultaneousStableSets_aux_source {q : ℕ} (i : simultaneousStableSets_aux_instance q) :=
  start (graphInput i.H i.p)

private theorem simultaneousStableSets_aux_listCode (q g ν b : ℕ) :
    ∃ (code : ICode) (d e k : ℕ) (xs : ∀ i : simultaneousStableSets_aux_instance q,
        List (Finset (Fin i.n))),
      ∀ i, (xs i).length ≤ (i.n+2)^k ∧ (∀ X ∈ xs i, i.H.IsIndepSet ↑X) ∧
        simultaneousStableSets_aux_priced g ν b i.H i.p (xs i) ∧
        Runs code d e i.n (simultaneousStableSets_aux_source i) (· = .ofList .mask (xs i)) := by
  let Ω := simultaneousStableSets_aux_instance q
  let N := fun i : Ω ↦ i.n
  let src := fun i : Ω ↦ simultaneousStableSets_aux_source i
  have hn : Time N N := Small.base
  have words : Time N (fun i ↦ (src i).words) :=
    ((Small.const 4).add (stableSetsWithPackingCertificate_aux_words
      (B := fun i ↦ i.H) (p := fun i ↦ i.p) hn)).add (.const 1)
  let D := make N src words
  have arg : Act D src := Act.arg _ rfl
  obtain ⟨prepared,size⟩ := stableSetsWithPackingCertificate_aux_compress
    (B := fun i : Ω ↦ i.H) (p := fun i ↦ i.p) arg.fst arg.snd
  obtain ⟨xs,ok,out⟩ := simultaneousStableSets_aux_all g ν q
    (B := fun i : Ω ↦ graph i.H) (A := fun _ ↦ univ) (w := fun i ↦ Pricing.weights i.p)
    (Binary.arg _ _) (fun i ↦ stableSetGap_aux_pack i.pack)
  have list := stableSetsWithPackingCertificate_aux_rescale prepared size out
  obtain ⟨k,bound⟩ := Time.bound (indexBound list.len)
  obtain ⟨code,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun i out ↦ out = .ofList .mask (xs i)) list (fun _ ↦ rfl)
  refine ⟨code,d,e,k,xs,fun i ↦ ⟨bound i,fun X h ↦
    stableSetsWithPackingCertificate_aux_ind.mp ((ok i).1 X h).2,?_,run i⟩⟩
  intro K _ _ order ψ label r Y best _ _ _ _ _ _
  refine (ok i).2 ψ Y order (simultaneousStableSets_aux_degree label)
    ⟨subset_univ _,stableSetsWithPackingCertificate_aux_ind.mpr best.1,?_⟩ trivial
  intro X _ ind eq
  apply simultaneousStableSets_aux_ties
  by_cases h : X = Y
  · rw [h]
  exact (best.2.2 X (stableSetsWithPackingCertificate_aux_ind.mp ind)
    (eq.trans best.2.1) h).le

private structure simultaneousStableSets_aux_question (q g ν : ℕ) where
  base : simultaneousStableSets_aux_instance q
  K : Type
  group : AddCommGroup K
  m : ℕ
  l : ℕ
  a : Fin m ≃ K
  f : Fin l → Term base.n K
  r : K
  small : m ≤ g
  arity : ∀ j, (f j).arity ≤ ν

private def simultaneousStableSets_aux_input {q : ℕ} (i : simultaneousStableSets_aux_question q g ν) :=
  letI := i.group
  start (.pair (graphInput i.base.H i.base.p) (.pair (.fixedTable i.a)
    (.pair (.vec i.l fun j ↦ (i.f j).input i.a) (.groupIndex i.a i.r))))

private theorem simultaneousStableSets_aux_vecBound {k : ℕ} {v : Fin k → Value}
    {m w : ℕ} (len : k ≤ m) (size : ∀ j, (v j).words ≤ w) :
    (Value.vec k v).words ≤ m * w + m + 1 := by
  have h := sum_le_sum (s := univ) (fun j _ ↦ size j)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact Nat.succ_le_succ (Nat.add_le_add (h.trans (Nat.mul_le_mul_right _ len)) len)

private theorem simultaneousStableSets_aux_size (q g ν : ℕ) :
    Time (fun i : simultaneousStableSets_aux_question q g ν ↦ i.base.n + i.l)
      (fun i ↦ (simultaneousStableSets_aux_input i).words) := by
  let Ω := simultaneousStableSets_aux_question q g ν
  let s := fun i : Ω ↦ i.base.n + i.l
  have hn : Time s (fun i ↦ i.base.n) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hl : Time s (fun i ↦ i.l) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  let vol := fun (a b : ℕ) ↦ a*b+a+1
  have v {a b : Ω → ℕ} (ha : Time s a) (hb : Time s b) :
      Time s (fun i ↦ vol (a i) (b i)) := ((ha.mul hb).add ha).add (.const 1)
  have pair {a b : Ω → ℕ} (ha : Time s a) (hb : Time s b) :
      Time s (fun i ↦ a i + b i + 1) := (ha.add hb).add (.const 1)
  have adj : Time s (fun i ↦ (graphInput i.base.H i.base.p).words) := by
    simp only [graphInput,Value.words,Value.integerVector,Value.rats_words,
      sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    have arr := (hn.add hn).add (.const 1)
    exact pair (((hn.mul arr).add hn).add (.const 1)) arr
  have term := pair (v (.const ν) hn) (v (.const (2^ν)) (.const g))
  have table := v (.const g) (v (.const g) (.const g))
  refine (pair (.const 4) (pair adj (pair table (pair (v hl term) (.const g))))).mono fun i ↦ ?_
  have idx (z : i.K) : (Value.groupIndex i.a z).words ≤ g :=
    (i.a.symm z).isLt.trans_le i.small
  let := i.group
  have tab : (Value.fixedTable i.a).words ≤ vol g (vol g g) :=
    simultaneousStableSets_aux_vecBound i.small fun _ ↦
      simultaneousStableSets_aux_vecBound i.small fun _ ↦ idx _
  have terms : (Value.vec i.l fun j ↦ (i.f j).input i.a).words ≤
      vol i.l (vol ν i.base.n + vol (2^ν) g + 1) := by
    refine simultaneousStableSets_aux_vecBound le_rfl fun j ↦ Nat.succ_le_succ (Nat.add_le_add ?_ ?_)
    · exact simultaneousStableSets_aux_vecBound (i.arity j) fun k ↦ ((i.f j).vertex k).isLt
    exact simultaneousStableSets_aux_vecBound (Nat.pow_le_pow_right (by decide) (i.arity j))
      fun _ ↦ idx _
  exact Nat.succ_le_succ (Nat.add_le_add le_rfl (Nat.succ_le_succ (Nat.add_le_add le_rfl
    (Nat.succ_le_succ (Nat.add_le_add tab (Nat.succ_le_succ (Nat.add_le_add terms (idx _))))))))

private theorem simultaneousStableSets_aux_solveCode {q : ℕ} (g ν : ℕ)
    {code : ICode} {d e : ℕ}
    {xs : ∀ i : simultaneousStableSets_aux_instance q, List (Finset (Fin i.n))}
    (run : ∀ i, Runs code d e i.n (simultaneousStableSets_aux_source i) (· = .ofList .mask (xs i))) :
    ∃ (solve : ICode) (t b : ℕ), ∀ i : simultaneousStableSets_aux_question q g ν,
      letI := i.group
      Runs solve t b (i.base.n + i.l) (simultaneousStableSets_aux_input i)
        (simultaneousStableSets_aux_scan i.base.p (xs i.base)
          (fun X ↦ ∑ j, (i.f j).eval X) i.r) := by
  let Ω := simultaneousStableSets_aux_question q g ν
  let s := fun i : Ω ↦ i.base.n + i.l
  let src := fun i : Ω ↦ simultaneousStableSets_aux_input i
  let : ∀ i : Ω, AddCommGroup i.K := fun i ↦ i.group
  let D := make s src (simultaneousStableSets_aux_size q g ν)
  have arg : Act D src := Act.arg _ rfl
  have seed : Act D (fun _ ↦ Seed.seed true) := arg.fst
  have graph : Act D (fun i ↦ simultaneousStableSets_aux_source i.base) := seed.pair arg.snd.fst
  have hn : Time D.N (fun i ↦ i.base.n) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  obtain ⟨_,data,eq⟩ := subroutine graph hn fun i ↦ run i.base
  have sets := actCongr data eq
  have result : Act D (fun i ↦ simultaneousStableSets_aux_result i.base.p (xs i.base)
      (fun X ↦ ∑ j, (i.f j).eval X) i.r) := by
    refine mapAct seed ((arg.snd.fst.snd.pair sets).pair arg.snd.snd) fun E h ↦ ?_
    exact simultaneousStableSets_aux_query (a := fun i : Ω ↦ i.a) (f := fun i ↦ i.f)
      (fun i ↦ i.arity) h.fst.fst h.fst.snd h.snd.fst h.snd.snd.fst h.snd.snd.snd
  exact Act.finish (N := s) (src := src) (h := simultaneousStableSets_aux_size q g ν)
    result (fun _ ↦ simultaneousStableSets_aux_result_ok ..)

private theorem simultaneousStableSets_aux_grow {p : ICode} {d e t b s : ℕ} {x : Value}
    {P : Value → Prop} (hd : d ≤ t) (he : e ≤ b) (run : Runs p d e s (start x) P) :
    StrongRun (.code p) t b s x P := by
  obtain ⟨cost,out,exec,calls,time,bits,ok⟩ := run
  rw [one_mul] at time bits
  exact ⟨_,_,.code exec,calls,time.trans (Nat.pow_le_pow_right (by omega) hd),
    bits.trans (Nat.pow_le_pow_right (by omega) he),ok⟩

end simultaneousStableSets_aux_data
open simultaneousStableSets_aux_data

theorem simultaneousStableSets_aux_programs (q g ν : ℕ) (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ (list solve : ICode) (d e : ℕ), ∀ {n : ℕ} (H : SimpleGraph (Fin n)) (p : Fin n → ℤ),
      OddPackingAtMost H q →
      (StrongRun (.code list) d e n (graphInput H p) fun out ↦
        ∃ xs : List (Finset (Fin n)), out = .ofList .mask xs ∧ xs.length ≤ (n + 2)^d ∧
          (∀ X ∈ xs, H.IsIndepSet ↑X) ∧
          ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
            ∀ ψ : Finset (Fin n) → G, AritySum ν (fun i X ↦ i ∈ X) ψ →
              ListsMaxima xs (fun X ↦ H.IsIndepSet ↑X) (weight p) ψ) ∧
      ∀ {G : Type} [AddCommGroup G] {m l : ℕ} (a : Fin m ≃ G) (f : Fin l → Term n G) (r : G),
        m ≤ g → (∀ j, (f j).arity ≤ ν) →
        StrongRun (.code solve) d e (n + l)
          (.pair (graphInput H p) (.pair (.fixedTable a)
            (.pair (.vec l fun i ↦ (f i).input a) (.groupIndex a r))))
          (StableReply H p (fun X ↦ ∑ j, (f j).eval X) r) := by
  obtain ⟨c,block⟩ := blockingPositiveSets g ν hg hν
  have hb : StableBoxApp.BlockingBound g ν (c + 1) := by
    refine ⟨Nat.succ_pos _,?_⟩
    intro E G _ _ _ bound ψ label L f ring change
    obtain ⟨J,size,hit⟩ := (block bound ψ label).1 L f ring change
    exact ⟨J,Nat.le_succ_of_le size,hit⟩
  suffices build :
      ∃ (list solve : ICode) (d e : ℕ), ∀ {n : ℕ} (H : SimpleGraph (Fin n)) (p : Fin n → ℤ),
        OddPackingAtMost H q →
        ∃ xs : List (Finset (Fin n)), xs.length ≤ (n + 2)^d ∧
          (∀ X ∈ xs, H.IsIndepSet ↑X) ∧ simultaneousStableSets_aux_priced g ν (c+1) H p xs ∧
          StrongRun (.code list) d e n (graphInput H p) (· = .ofList .mask xs) ∧
          ∀ {G : Type} [AddCommGroup G] {m l : ℕ} (a : Fin m ≃ G) (f : Fin l → Term n G) (r : G),
            m ≤ g → (∀ j, (f j).arity ≤ ν) →
            StrongRun (.code solve) d e (n + l)
              (.pair (graphInput H p) (.pair (.fixedTable a)
                (.pair (.vec l fun i ↦ (f i).input a) (.groupIndex a r))))
              (simultaneousStableSets_aux_scan p xs (fun X ↦ ∑ j, (f j).eval X) r) by
    obtain ⟨list,solve,d,e,run⟩ := build
    refine ⟨list,solve,d,e,?_⟩
    intro n H p pack
    obtain ⟨xs,size,ind,hit,produce,query⟩ := run H p pack
    constructor
    · obtain ⟨cost,out,exec,calls,time,bits,eq⟩ := produce
      refine ⟨cost,out,exec,calls,time,bits,xs,eq,size,ind,?_⟩
      intro G _ _ order ψ label
      exact simultaneousStableSets_aux_lists hg hν hb pack hit order ψ label
    intro G _ m l a f r hm arity
    obtain ⟨cost,out,exec,calls,time,bits,result⟩ := query a f r hm arity
    let := Fintype.ofEquiv _ a
    have order : Fintype.card G ≤ g := by rw [← Fintype.card_congr a,Fintype.card_fin]; exact hm
    refine ⟨cost,out,exec,calls,time,bits,simultaneousStableSets_aux_solve ind ?_ result⟩
    exact simultaneousStableSets_aux_lists hg hν hb pack hit order _
      (simultaneousStableSets_aux_terms f arity)
  obtain ⟨list,d,e,k,xs,cover⟩ := simultaneousStableSets_aux_listCode q g ν (c+1)
  obtain ⟨solve,t,b,query⟩ := simultaneousStableSets_aux_solveCode g ν
    (xs := xs) (fun i ↦ (cover i).2.2.2)
  refine ⟨list,solve,d+t+k,e+b,?_⟩
  intro n H p pack
  let i : simultaneousStableSets_aux_instance q := ⟨n,H,p,pack⟩
  obtain ⟨size,ind,hit,produce⟩ := cover i
  refine ⟨xs i,size.trans (Nat.pow_le_pow_right (by omega) (by omega)),ind,hit,
    simultaneousStableSets_aux_grow (by omega) (by omega) produce,?_⟩
  intro G inst m l a f r hm arity
  exact simultaneousStableSets_aux_grow (by omega) (by omega)
    (query ⟨i,G,inst,m,l,a,f,r,hm,arity⟩)

end GroupOptimization.DeltaModularIP.StableBox
end
