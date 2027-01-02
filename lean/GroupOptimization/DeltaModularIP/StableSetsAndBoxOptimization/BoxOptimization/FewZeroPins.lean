import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ThreeTerminalsAndTheMinorSet
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.FewZeroPinsHelpers
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.MinorBoundOfSystem

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open ProgramBounds (Fast Solves)

namespace fewZeroPins_aux_Proof

open Shared Shared.Gain Shared.Flow SignedCycles
open minorBoundOfSystem_aux_Proof Finset

variable {S : TUBlocks n} {v r c : ℕ}

private def fewZeroPins_aux_pol (Λ : TerminalList v) (u : Fin v) : ℤ :=
  ((Λ.sign u).getD (1 : ℤˣ) : ℤˣ)

private theorem fewZeroPins_aux_card {i : Fin S.t} (D : Description S i) (hd : D.Valid) :
    (fewZeroPins_aux_sites (S.Λ i)).card ≤ 3 := by
  have incl : (fun u ↦ signedUnit u ((S.Λ i).sign u |>.getD 1)) ''
      (↑(fewZeroPins_aux_sites (S.Λ i)) : Set (Fin S.v)) ⊆ Set.range D.B.a := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hu).2
    have mem : signedUnit u a ∈ (S.Λ i).entries := Or.inr ⟨u, a, ha, rfl⟩
    have h := hd.1.2.1
    split at h
    · rw [h.1] at mem; exact mem.elim
    · simpa [ha, h.2] using mem
  have inj : Function.Injective (fun u ↦ signedUnit u ((S.Λ i).sign u |>.getD 1)) := by
    intro u w eq
    by_contra ne
    have h := congrFun eq u
    simp [signedUnit, ne] at h
  have le := Set.ncard_le_ncard incl (Set.finite_range _)
  rw [← Set.image_univ] at le
  have le := le.trans (Set.ncard_image_le (Set.finite_univ))
  rw [Set.ncard_univ] at le
  rw [Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    Fintype.card_fin] at le
  exact le.trans (Nat.succ_le_succ hd.1.1)

private def fewZeroPins_aux_links (S : TUBlocks n) : Set (Dart (Fin S.v)) :=
  {d | ∃ e, S.linkGraph.Joins e d.tail.1 d.head.1 ∧
    (S.linkGraph.σ e : ℤ) = sgn d.tail.2 * sgn d.head.2}

private theorem fewZeroPins_aux_bool (a : ℤˣ) : ∃ b, sgn b = (a : ℤ) := by
  rcases Int.units_eq_one_or a with h|h <;> subst a
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

private theorem fewZeroPins_aux_export {i : Fin S.t} {x : Fin S.v → ℤ}
    (h : x = 0 ∨ ∃ a ∈ (S.Λ i).entries, ∃ b ∈ (S.Λ i).entries, x = a - b) :
    OnSites (fewZeroPins_aux_sites (S.Λ i)) x ∧ Allowed (fewZeroPins_aux_links S) x ∧
      (mass x = 2 → fewZeroPins_aux_pol (S.Λ i) ⬝ᵥ x = 0) := by
  have unit (u : Fin S.v) (a : ℤˣ) : mass (signedUnit u a) = 1 := by
    simp [mass, signedUnit, apply_ite abs]
    rcases Int.units_eq_one_or a with h|h <;> simp [h]
  have on (u : Fin S.v) (a : ℤˣ) (hu : (S.Λ i).sign u = some a) :
      OnSites (fewZeroPins_aux_sites (S.Λ i)) (signedUnit u a) := by
    intro j hj
    have ne : j ≠ u := fun e ↦ hj (e.symm ▸ fewZeroPins_aux_site _ hu)
    simp [signedUnit, ne]
  have zero : mass (0 : Fin S.v → ℤ) = 0 := by simp [mass]
  rcases h with h|⟨a, ha, b, hb, h⟩ <;> subst x
  · simp [OnSites, Allowed, zero]
  rcases ha with ⟨_, rfl⟩ | ⟨u, a, hu, rfl⟩ <;>
    rcases hb with ⟨_, rfl⟩ | ⟨w, b, hw, rfl⟩
  · simp [OnSites, Allowed, zero]
  · have neg : mass (-signedUnit w b) = 1 := by simpa [mass] using unit w b
    simp only [zero_sub]
    exact ⟨fun j hj ↦ by simp [on w b hw j hj], by simp [Allowed, neg], by simp [neg]⟩
  · simp only [sub_zero]
    exact ⟨on u a hu, by simp [Allowed, unit], by simp [unit]⟩
  by_cases ne : u = w
  · subst w
    obtain rfl := Option.some.inj (hu.symm.trans hw)
    simp [OnSites, Allowed, zero]
  refine ⟨fun j hj ↦ by simp [on u a hu j hj, on w b hw j hj], ⟨?_, ?_⟩, ?_⟩
  · calc
      _ ≤ ∑ j, (|signedUnit u a j| + |signedUnit w b j|) :=
        sum_le_sum fun _ _ ↦ abs_sub _ _
      _ = 2 := by rw [sum_add_distrib]; change mass _ + mass _ = _; rw [unit, unit]; norm_num
  · intro _
    obtain ⟨s, hs⟩ := fewZeroPins_aux_bool a
    obtain ⟨t, ht⟩ := fewZeroPins_aux_bool b
    obtain ⟨e, he, eq⟩ := minorBoundOfSystem_aux_pair hu hw ne
    let d : Dart (Fin S.v) := ⟨(u, s), (w, t), ne⟩
    refine ⟨d, ⟨e, he, ?_⟩, ?_⟩
    · simp [d, eq, hs, ht]
    · ext; simp [Dart.val, atom, d, signedUnit, hs, ht]
  · intro _
    have prod (a : ℤˣ) : (a : ℤ) * a = 1 := congrArg Units.val (Int.units_mul_self a)
    rw [dotProduct_sub]
    simp [dotProduct, signedUnit, mul_ite, fewZeroPins_aux_pol, hu, hw, prod]

private theorem fewZeroPins_aux_wings (hS : SignedCycles.System S)
    {D : ∀ i, Description S i} (hd : Charts S D) :
    ∃ W : Wings (Fin S.t) S.M S.P, W.links = fewZeroPins_aux_links S ∧
      W.sites = (fun i ↦ fewZeroPins_aux_sites (S.Λ i)) ∧
      ∀ j i, W.owner j = i ↔ j ∈ S.part i := by
  choose o ho using hS.2.1
  have eq (j i) : o j = i ↔ j ∈ S.part i := by
    refine ⟨fun h ↦ h ▸ ho j, fun h ↦ ?_⟩
    by_contra ne
    exact disjoint_left.mp (hS.1.2.1 ne) (ho j) h
  refine ⟨⟨o, fun i ↦ fewZeroPins_aux_sites (S.Λ i), fun i ↦ fewZeroPins_aux_pol (S.Λ i),
    fewZeroPins_aux_links S, minorBoundOfSystem_aux_private hS, ?_,
    fun i ↦ fewZeroPins_aux_card _ (hd.2.1 i), ?_, ?_⟩, rfl, rfl, eq⟩
  · intro x hx i
    funext a
    obtain ⟨b, hb⟩ := hS.1.2.2 a
    by_cases hi : b = i
    · subst b
      rw [← hx]
      simp only [mulVec, dotProduct]
      apply sum_congr rfl
      intro j _
      by_cases hj : o j = i
      · simp [portion, hj]
      simp [hb j (mt (eq j i).mpr hj)]
    simp only [mulVec, dotProduct, Pi.zero_apply]
    apply sum_eq_zero
    intro j _
    by_cases hj : o j = i
    · simp [hb j (fun h ↦ hi (((eq _ _).mpr h).symm.trans hj))]
    simp [portion, hj]
  · intro i u
    unfold fewZeroPins_aux_pol
    rcases Int.units_eq_one_or ((S.Λ i).sign u |>.getD 1) with h|h <;> simp [h]
  · intro i z cz own
    obtain ⟨l, y, cy, exp, on⟩ := minorBoundOfSystem_aux_local hS cz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp cy.1
    have nz : z j.val ≠ 0 := by rw [on]; simpa [minorBoundOfSystem_aux_pad] using hj
    have e : l = i := ((eq j.val l).mpr j.property).symm.trans
      (Classical.byContradiction fun h ↦ nz (own _ h))
    subst l
    rw [exp]
    exact fewZeroPins_aux_export (hS.2.2 i y cy)

private theorem fewZeroPins_aux_joint (few : FewWords (kernel (S.M.fromRows S.P)) c) :
    JointLimit S.M S.P c := by
  intro J _ x hx load
  by_contra! h
  have le : Fintype.card (Fin (c+1)) ≤ Fintype.card J := by simpa using Nat.succ_le_of_lt h
  let g := (Function.Embedding.nonempty_of_card_le le).some
  refine few ⟨x ∘ g, ?_, ?_⟩
  · intro i
    obtain ⟨⟨bits, ker⟩, pp, ne⟩ := hx (g i)
    refine ⟨bits, ne, ?_⟩
    have eq : S.M.fromRows S.P *ᵥ x (g i) = 0 := by
      funext a
      cases a with
      | inl a => exact congrFun ker a
      | inr a => exact congrFun pp a
    change overQ (S.M.fromRows S.P) *ᵥ intVec ℚ (x (g i)) = 0
    funext j
    refine ((Int.castRingHom ℚ).map_mulVec _ _ j).symm.trans ?_
    simp [eq]
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro a hi hj
    have hi' := ((hx (g i)).1.1 a).resolve_left hi
    have hj' := ((hx (g j)).1.1 a).resolve_left hj
    have h2 := (sum_le_sum_of_subset_of_nonneg (s := {g i, g j}) (f := fun t ↦ x t a) (subset_univ _)
      (fun t _ _ ↦ (hx t).1.nn a)).trans (load a)
    simp [g.injective.ne ne, hi', hj'] at h2

private theorem fewZeroPins_aux_walk {X : Finset (Flow.State (Fin S.v))}
    (bad : (lift (fewZeroPins_aux_links S)).Bad X) :
    ∃ C : S.linkGraph.Cycle, C.Unbalanced ∧ Set.range C.vertex ⊆ Prod.fst '' (X : Set (Flow.State (Fin S.v))) := by
  let Y := Prod.fst '' (X : Set (Flow.State (Fin S.v)))
  by_contra no
  obtain ⟨s, hs⟩ := threeTerminalsAndTheMinorSet_aux_signed.signs S Y no
  let sign := fun u ↦ if h : u ∈ Y then (s ⟨u,h⟩ : ℤ) else 1
  have step {x y : Flow.State (Fin S.v)} (hx : x ∈ X) (hy : y ∈ X)
      (adj : (lift (fewZeroPins_aux_links S)).adj x y) :
      sign x.1 * sgn x.2 = sign y.1 * sgn y.2 := by
    obtain ⟨d, ⟨e, he, eq⟩, a⟩ := adj
    have prop : S.linkGraph.Joins e x.1 y.1 ∧ (S.linkGraph.σ e : ℤ) = sgn x.2 * sgn y.2 := by
      have opp (b : Bool) : sgn (!b) = -sgn b := by cases b <;> decide
      rcases a with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨he, eq⟩
      · exact ⟨Or.symm he, by simp [Flow.mate, opp, eq, mul_comm]⟩
      · exact ⟨Or.symm he, by rw [eq, mul_comm]⟩
      · exact ⟨he, by simp [Flow.mate, opp, eq]⟩
    have h : x.1 ∈ Y := ⟨x, hx, rfl⟩
    have k : y.1 ∈ Y := ⟨y, hy, rfl⟩
    have rel : sign x.1 * sign y.1 = sgn x.2 * sgn y.2 := by
      simp only [sign, dite_eq_left h, dite_eq_left k]
      exact (congrArg Units.val (hs e ⟨_, h⟩ ⟨_, k⟩ prop.1)).symm.trans prop.2
    have self : sign y.1 * sign y.1 = 1 := by
      simp only [sign, dite_eq_left k]
      exact congrArg Units.val (Int.units_mul_self _)
    have self' : sgn x.2 * sgn x.2 = 1 := by cases x.2 <;> decide
    calc
      _ = sign x.1 * sign y.1 * sign y.1 * sgn x.2 := by rw [mul_assoc (sign x.1), self, mul_one]
      _ = sign y.1 * sgn y.2 * (sgn x.2 * sgn x.2) := by rw [rel]; ring
      _ = _ := by rw [self', mul_one]
  have follow {k x y} (w : (lift (fewZeroPins_aux_links S)).Walk X k x y) :
      x ∈ X ∧ sign x.1 * sgn x.2 = sign y.1 * sgn y.2 := by
    induction w with
    | here h => exact ⟨h, rfl⟩
    | step h adj _ ih => exact ⟨h, (step h ih.1 adj).trans ih.2⟩
  obtain ⟨_, x, _, _, _, hw⟩ := bad
  obtain ⟨hx, eq⟩ := follow hw
  change sign x.1 * sgn x.2 = sign x.1 * sgn (!x.2) at eq
  have ne : sign x.1 ≠ 0 := by simp [sign, show x.1 ∈ Y from ⟨x,hx,rfl⟩]
  have h := mul_left_cancel₀ ne eq
  cases he : x.2 <;> rw [he] at h <;> revert h <;> decide

private theorem fewZeroPins_aux_lift {q : ℕ} (pack : S.linkGraph.PackingAtMost q) :
    (lift (fewZeroPins_aux_links S)).Pack univ q := by
  intro A ha dis
  by_contra! big
  have le : Fintype.card (Fin (q+1)) ≤ Fintype.card A := by simpa using Nat.succ_le_of_lt big
  let f := (Function.Embedding.nonempty_of_card_le le).some
  choose C hc inside using fun i ↦ fewZeroPins_aux_walk (S := S) (ha _ (f i).property).2.2
  refine pack ⟨C, hc, ?_⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  intro v hi hj
  obtain ⟨⟨a,b⟩, h, rfl⟩ := inside i hi
  obtain ⟨⟨u,d⟩, k, eq⟩ := inside j hj
  change u = a at eq
  subst u
  have h' : (a,d) ∈ (f i).val := by
    by_cases bd : b = d
    · rwa [← bd]
    have opp : (!b) = d := by revert bd; cases b <;> cases d <;> decide
    rw [← opp]
    exact (ha _ (f i).property).2.1 (a,b) h
  exact disjoint_left.mp (dis _ (f i).property _ (f j).property
    (fun e ↦ ne (f.injective (Subtype.ext e)))) h' k

private def fewZeroPins_aux_comp (S : TUBlocks n) (u : Fin S.v) :=
  univ.filter (Relation.ReflTransGen (fun a b ↦ ∃ e, S.linkGraph.Joins e a b) u)

private theorem fewZeroPins_aux_same {u w : Fin S.v} {e}
    (h : S.linkGraph.Joins e u w) : fewZeroPins_aux_comp S u = fewZeroPins_aux_comp S w := by
  ext j
  simp only [fewZeroPins_aux_comp, mem_filter, mem_univ, true_and]
  exact ⟨fun hu ↦ .head ⟨e, Or.symm h⟩ hu, fun hw ↦ .head ⟨e, h⟩ hw⟩

private theorem fewZeroPins_aux_start (S : TUBlocks n) (u : Fin S.v) :
    u ∈ fewZeroPins_aux_comp S u := mem_filter.mpr ⟨mem_univ _, .refl⟩

private theorem fewZeroPins_aux_sites_eq {i : Fin S.t} {u w : Fin S.v}
    (hu : u ∈ fewZeroPins_aux_sites (S.Λ i)) (hw : w ∈ fewZeroPins_aux_sites (S.Λ i)) :
    fewZeroPins_aux_comp S u = fewZeroPins_aux_comp S w := by
  by_cases ne : u = w
  · rw [ne]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hu).2
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hw).2
  obtain ⟨_, e, _⟩ := minorBoundOfSystem_aux_pair ha hb ne
  exact fewZeroPins_aux_same e

private theorem fewZeroPins_aux_cycle_comp (C : S.linkGraph.Cycle) (i : Fin C.length) :
    fewZeroPins_aux_comp S (C.vertex i) = fewZeroPins_aux_comp S (C.vertex ⟨0,C.positive⟩) := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    let j : Fin C.length := ⟨i, by omega⟩
    have eq : SignedGraph.next j = ⟨i+1,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [← eq]
    exact (fewZeroPins_aux_same (C.follows j)).symm.trans (ih _)

private theorem fewZeroPins_aux_hit (hS : SignedCycles.System S)
    (C : S.linkGraph.Cycle) :
    ∃ i, ∃ u ∈ fewZeroPins_aux_sites (S.Λ i),
      fewZeroPins_aux_comp S u = fewZeroPins_aux_comp S (C.vertex ⟨0,C.positive⟩) := by
  let j : Fin C.length := ⟨0,C.positive⟩
  let e := C.edge j
  have he := e.property.2
  cases h : e.val.source with
  | inl i =>
    rw [h] at he
    have site : e.val.u ∈ fewZeroPins_aux_sites (S.Λ i) := fewZeroPins_aux_site _ he.1
    refine ⟨i, e.val.u, site, ?_⟩
    change fewZeroPins_aux_comp S (S.linkGraph.left (C.edge j)) = _
    rcases C.follows j with ⟨a,_⟩|⟨a,_⟩ <;> rw [a]
    exact fewZeroPins_aux_cycle_comp C _
  | inr l =>
    rw [h] at he
    obtain ⟨i, hi⟩ := hS.2.1 l
    exact (he.1 i hi).elim

private theorem fewZeroPins_aux_count (hS : SignedCycles.System S)
    (W : Wings (Fin S.t) S.M S.P) (site : W.sites = fun i ↦ fewZeroPins_aux_sites (S.Λ i))
    (owner : ∀ j i, W.owner j = i ↔ j ∈ S.part i)
    (mone : S.M *ᵥ (1 : Fin n → ℤ) = 0) (pone : S.P *ᵥ (1 : Fin n → ℤ) = 0)
    (lim : JointLimit S.M S.P c) (A : Finset (Finset (Fin S.v)))
    (hit : ∀ C ∈ A, ∃ i, ∃ u ∈ fewZeroPins_aux_sites (S.Λ i), fewZeroPins_aux_comp S u = C) :
    A.card ≤ c := by
  let has (C : Finset (Fin S.v)) (i : Fin S.t) := ∃ u ∈ W.sites i, fewZeroPins_aux_comp S u = C
  let blocks (C : Finset (Fin S.v)) := univ.filter (has C)
  let part (i : Fin S.t) := portion W.owner i (1 : Fin n → ℤ)
  let y (C : A) := ∑ i ∈ blocks C.val, part i
  have value (C : A) (j : Fin n) : y C j = if W.owner j ∈ blocks C.val then 1 else 0 := by
    simp [y, part, portion, Finset.sum_apply]
  have bound (i u) (hu : u ∉ W.sites i) : (S.P *ᵥ part i) u = 0 := by
    have w : Flow.Word S.M 1 := ⟨fun _ ↦ Or.inr rfl, mone⟩
    exact W.support (w.portion W i) (portion_part _ _ _) _ hu
  have unique (i C u) (hu : u ∈ W.sites i) (mem : i ∈ blocks C) :
      fewZeroPins_aux_comp S u = C := by
    obtain ⟨w, hw, eq⟩ := (mem_filter.mp mem).2
    rw [site] at hu hw
    exact (fewZeroPins_aux_sites_eq hu hw).trans eq
  have word (C : A) : Flow.Word S.M (y C) ∧ S.P *ᵥ y C = 0 ∧ y C ≠ 0 := by
    refine ⟨⟨fun j ↦ by rw [value]; split <;> simp, ?_⟩, ?_, ?_⟩
    · unfold y
      rw [mulVec_sum]
      exact sum_eq_zero fun i _ ↦ W.privateRows _ mone _
    · funext u
      unfold y
      rw [mulVec_sum, Finset.sum_apply]
      by_cases same : fewZeroPins_aux_comp S u = C.val
      · rw [sum_subset (subset_univ (blocks C.val)) (fun i _ hi ↦
          bound i u (fun hu ↦ hi (mem_filter.mpr ⟨mem_univ _, u, hu, same⟩)))]
        rw [← Finset.sum_apply, ← mulVec_sum, show ∑ i, part i = 1 from portion_sum _ _, pone]
      exact sum_eq_zero fun i hi ↦ bound i u fun hu ↦ same (unique i _ u hu hi)
    · obtain ⟨i, u, hu, eq⟩ := hit _ C.property
      obtain ⟨j, hj⟩ := (hS.1.1 i).1
      have mem : W.owner j ∈ blocks C.val := by
        rw [(owner _ _).mpr hj]
        exact mem_filter.mpr ⟨mem_univ _, u, by rwa [site], eq⟩
      intro zero
      have h := value C j
      simp [zero, mem] at h
  have load (j : Fin n) : ∑ C, y C j ≤ 1 := by
    by_cases ex : ∃ C : A, W.owner j ∈ blocks C.val
    · obtain ⟨C, hc⟩ := ex
      rw [sum_eq_single C, value, ite_eq_left hc]
      · intro D _ ne
        rw [value, ite_eq_right]
        intro hd
        obtain ⟨u, hu, eq⟩ := (mem_filter.mp hd).2
        exact ne (Subtype.ext (eq.symm.trans (unique _ _ _ hu hc)))
      simp
    · push Not at ex
      rw [sum_eq_zero (fun C _ ↦ (value C j).trans (ite_eq_right (ex C)))]
      norm_num
  simpa using lim y word load

private theorem fewZeroPins_aux_packed {D : ℕ} (hS : SignedCycles.System S)
    (W : Wings (Fin S.t) S.M S.P) (site : W.sites = fun i ↦ fewZeroPins_aux_sites (S.Λ i))
    (owner : ∀ j i, W.owner j = i ↔ j ∈ S.part i)
    (mone : S.M *ᵥ (1 : Fin n → ℤ) = 0) (pone : S.P *ᵥ (1 : Fin n → ℤ) = 0)
    (lim : JointLimit S.M S.P c) (budget : ∑ C ∈ components S, exponent S C ≤ D) :
    S.linkGraph.PackingAtMost (D+c) := by
  rintro ⟨Z, neg, dis⟩
  let loc := fun i ↦ fewZeroPins_aux_comp S ((Z i).vertex ⟨0,(Z i).positive⟩)
  let A := univ.image loc
  have small : A.card ≤ c := by
    apply fewZeroPins_aux_count hS W site owner mone pone lim
    intro C hC
    obtain ⟨i, _, rfl⟩ := mem_image.mp hC
    exact fewZeroPins_aux_hit hS (Z i)
  have sub : A ⊆ components S := by
    intro C hC
    obtain ⟨i, _, rfl⟩ := mem_image.mp hC
    exact mem_image.mpr ⟨(Z i).vertex ⟨0,(Z i).positive⟩, mem_univ _, rfl⟩
  have size (C : Finset (Fin S.v)) :
      (univ.filter fun i ↦ loc i = C).card ≤ exponent S C + 1 := by
    let B := univ.filter fun i ↦ loc i = C
    let e := B.orderEmbOfFin rfl
    have le : B.card ≤ packing S C := by
      unfold packing
      apply le_csSup
      · refine ⟨S.v, ?_⟩
        rintro k ⟨Y, _, hd⟩
        let f (i) := (Y i).vertex ⟨0,(Y i).positive⟩
        have inj : Function.Injective f := by
          intro i j eq
          by_contra ne
          exact Set.disjoint_left.mp (hd ne) ⟨_, eq⟩ (Set.mem_range_self _)
        simpa using Fintype.card_le_of_injective _ inj
      · refine ⟨Z ∘ e, ?_, fun _ _ h ↦ dis (e.injective.ne h)⟩
        intro i
        refine ⟨neg _, ?_⟩
        rintro v ⟨j, rfl⟩
        have eq : fewZeroPins_aux_comp S ((Z (e i)).vertex j) = C :=
          (fewZeroPins_aux_cycle_comp _ j).trans (mem_filter.mp (orderEmbOfFin_mem B rfl i)).2
        exact eq ▸ fewZeroPins_aux_start S ((Z (e i)).vertex j)
    change B.card ≤ exponent S C + 1
    simp only [exponent]
    split <;> omega
  have total : D+c+1 ≤ D+c := calc
    _ = ∑ C ∈ A, (univ.filter fun i ↦ loc i = C).card := by
      simpa only [card_univ, Fintype.card_fin] using card_eq_sum_card_image loc univ
    _ ≤ ∑ C ∈ A, (exponent S C + 1) := sum_le_sum fun C _ ↦ size C
    _ ≤ D+c := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      exact Nat.add_le_add ((sum_le_sum_of_subset sub).trans budget) small
  omega

private theorem fewZeroPins_aux_section (S : TUBlocks n) (B : Finset (Fin n))
    (reg : Cap.rho (Cap.rowSpace (restrictCols B S.M) ⊔ Cap.rowSpace (restrictCols B S.P)) ≤ 1)
    (J : Set (Fin n)) [Fintype J] (sub : J ⊆ (B : Set _)) :
    TUKernel (sect (kernel (S.M.fromRows S.P)) J) := by
  let e := B.orderIsoOfFin rfl
  let f := fun j : J ↦ e.symm ⟨j.val, sub j.property⟩
  have inj : Function.Injective f := by
    intro i j h
    exact Subtype.ext (congrArg (Subtype.val : B → Fin n) (e.symm.injective h))
  let π := B.orderEmbOfFin rfl
  have comp : π ∘ f = (Subtype.val : J → Fin n) := funext fun i ↦
    congrArg Subtype.val (e.apply_symm_apply ⟨i.val, sub i.property⟩)
  obtain ⟨a, A, _, pres, tu, _⟩ :=
    Saturation.exists_tu_presentation_of_atMost_one (Cap.rho_le_iff.mp reg)
  have orig : row (S.M.fromRows S.P) = Cap.rowSpace (stack S.M S.P) :=
    StackedBound.span_of_stack _ _
  have eq : Cap.rowSpace A = Cap.rowSpace ((stack S.M S.P).submatrix id π) :=
    pres.2.trans (Flow.read_joint (Complement.stack_space _ _) π).symm
  have project : Cap.rowSpace (A.submatrix id f) =
      Shared.Binary.project (row (S.M.fromRows S.P)) J := by
    have read {r : ℕ} {I K : Type} (T : Matrix (Fin r) I ℤ) (g : K → I) :
        Cap.rowSpace (T.submatrix id g) = Replication.copies (Cap.rowSpace T) g :=
      Replication.span_read _ _
    rw [read, eq, read, Replication.copies_comp, comp, orig]
    rfl
  refine ⟨a, A.submatrix id f, tu.submatrix _ _, ?_⟩
  rw [← minorBoundOfSystem_aux_dual, dual_eq, sect_eq, ← Shared.Binary.dual_project,
    ← project]
  exact Cap.dual_rowSpace _

private theorem fewZeroPins_aux_leave {p : ℕ} {P : Finset (Fin n)} (bound : P.card ≤ p)
    (reg : Cap.rho (Cap.rowSpace (restrictCols (univ \ P) S.M) ⊔
      Cap.rowSpace (restrictCols (univ \ P) S.P)) ≤ 1) :
    LeavesTUKernel (kernel (S.M.fromRows S.P)) p := by
  have sub : (P : Set (Fin n))ᶜ ⊆ ↑(univ \ P) := fun j h ↦ mem_sdiff.mpr ⟨mem_univ _, h⟩
  refine ⟨P, by simpa using bound, ?_, ?_⟩
  · have key (Z : Set (Fin n)) (incl : Zᶜ ⊆ ↑(univ \ P)) :
        TUKernel (sect (kernel (S.M.fromRows S.P)) Zᶜ) :=
      fewZeroPins_aux_section S _ reg _ incl
    exact key P sub
  intro J hj ε
  exact fewZeroPins_aux_signed (fewZeroPins_aux_section S _ reg _ (hj.trans sub)) ε

private theorem fewZeroPins_aux_first (c D : ℕ)
    (reduce : ∀ {n} (S : TUBlocks n), SignedCycles.System S →
      ∃ (U : TUBlocks n) (chart : ∀ i, Description U i), SignedCycles.System U ∧
        U.space true = S.space true ∧ Charts U chart ∧ MinorSet S U) :
    ∃ pins : ℕ, ∀ {n : ℕ} (S : TUBlocks n), SignedCycles.System S →
      let R := kernel (S.M.fromRows S.P)
      1 ∈ R → FewWords R c → μ R ≤ D → LeavesTUKernel R pins := by
  obtain ⟨pins, pin⟩ := Flow.wingPin (D+c) c
  refine ⟨pins, ?_⟩
  intro n S hS R one few cap
  obtain ⟨U, charts, hU, same, valid, spec⟩ := reduce S hS
  change kernel (U.M.fromRows U.P) = R at same
  have budget : ∑ C ∈ components U, exponent U C ≤ D := by
    let p := ∑ C ∈ components U, exponent U C
    have mem : 2 ^ p ∈ spectrum (row (S.M.fromRows S.P)) := by
      change 2 ^ p ∈ spectrum (S.space false)
      rw [spec.1]
      exact ⟨p, le_rfl, rfl⟩
    have le : 2 ^ p ≤ μ (row (S.M.fromRows S.P)) :=
      le_csSup (Cap.spectrum_finite _).bddAbove mem
    have eq : μ R = μ (row (S.M.fromRows S.P)) := by
      unfold R
      rw [← minorBoundOfSystem_aux_dual S, (latticeBasesAndDuality _).2.2.1]
    exact (Nat.lt_two_pow_self (n := p)).le.trans (le.trans (eq.ge.trans cap))
  rw [← same] at one few ⊢
  obtain ⟨W, links, site, owner⟩ := fewZeroPins_aux_wings hU valid
  have all : U.M.fromRows U.P *ᵥ (1 : Fin n → ℤ) = 0 := by
    change overQ (U.M.fromRows U.P) *ᵥ 1 = 0 at one
    have eq : (fun i ↦ ((U.M.fromRows U.P *ᵥ (1 : Fin n → ℤ)) i : ℚ)) =
        overQ (U.M.fromRows U.P) *ᵥ intVec ℚ (1 : Fin n → ℤ) :=
      funext ((Int.castRingHom ℚ).map_mulVec _ _)
    rw [show intVec ℚ (1 : Fin n → ℤ) = 1 by ext; simp [intVec], one] at eq
    simpa [intVec, funext_iff] using eq
  have mo : U.M *ᵥ (1 : Fin n → ℤ) = 0 := funext fun i ↦ congrFun all (.inl i)
  have po : U.P *ᵥ (1 : Fin n → ℤ) = 0 := funext fun i ↦ congrFun all (.inr i)
  have lim : JointLimit U.M U.P c := fewZeroPins_aux_joint (S := U) few
  have packed := fewZeroPins_aux_lift (fewZeroPins_aux_packed hU W site owner mo po lim budget)
  rw [← links] at packed
  obtain ⟨P, size, reg⟩ := pin U.M U.P W packed mo po lim
  exact fewZeroPins_aux_leave (S := U) size reg

end fewZeroPins_aux_Proof

/-- Lemma 18.3 (Few zero pins leave a TU kernel). With ones and few disjoint
words, either a minor bound or a global packing bound gives a uniform pin bound.
The resulting TU kernel persists under further zero pins and column sign changes. -/
theorem fewZeroPins (c : ℕ) (hc : 1 ≤ c) :
    (∀ D : ℕ, 1 ≤ D → ∃ pins : ℕ, ∀ {n : ℕ} (S : TUBlocks n), S.System →
      let R := kernel (S.M.fromRows S.P)
      1 ∈ R → FewWords R c → μ R ≤ D → LeavesTUKernel R pins) ∧
    (∀ q : ℕ, ∃ pins : ℕ, ∀ {n : ℕ} (S : TUBlocks n), S.System →
      let R := kernel (S.M.fromRows S.P)
      1 ∈ R → FewWords R c → S.linkGraph.PackingAtMost q → LeavesTUKernel R pins) := by
  have red {n} (S : TUBlocks n) (h : SignedCycles.System S) :
      ∃ (U : TUBlocks n) (chart : ∀ i, SignedCycles.Description U i), SignedCycles.System U ∧
        U.space true = S.space true ∧ SignedCycles.Charts U chart ∧ SignedCycles.MinorSet S U := by
    obtain ⟨_, _, _, reduce⟩ := threeTerminalsAndTheMinorSet
    obtain ⟨U, charts, _, hU, _, _, same, valid, spec⟩ := reduce S h
    exact ⟨U, charts, hU, same, valid, spec⟩
  constructor
  · intro D _
    obtain ⟨p, pin⟩ := fewZeroPins_aux_Proof.fewZeroPins_aux_first c D red
    exact ⟨p, fun S h ↦ pin S ⟨h.1, h.2.1, h.2.2.2⟩⟩
  · intro q
    obtain ⟨p, pin⟩ := fewZeroPins_aux_Proof.fewZeroPins_aux_first c (2^q) red
    refine ⟨p, ?_⟩
    intro n S h R one few pack
    exact pin S ⟨h.1, h.2.1, h.2.2.2⟩ one few (minorBoundOfSystem q S h pack).2

end GroupOptimization.DeltaModularIP.StableBox
end
