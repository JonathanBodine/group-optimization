import GroupOptimization.DeltaModularIP.Shared.PolyHit.MixedDifference
import GroupOptimization.DeltaModularIP.Shared.Tests

/-! # Common values of polynomial tests on the Boolean cube -/

namespace GroupOptimization.DeltaModularIP

open SignedCycles
open scoped Classical
open MvPolynomial in
/-- Replacing membership bits by one minus the absence bits cannot increase
the degree. Expand only over monomials in the support of the original test. -/
private theorem lowMembershipTest {E K : Type} [DecidableEq E] [Field K]
    (L : Finset (Finset E)) (P : MvPolynomial E K) :
    Positive.Local.Low L P.totalDegree (test P) := by
  let Q := ∑ a ∈ P.support, C (P.coeff a) * ∏ i ∈ a.support, (1 - X i) ^ a i
  refine ⟨Q, totalDegree_finsetSum_le fun a ha ↦ ?_, fun S _ ↦ ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree ha))
    apply Finset.sum_le_sum
    intro i _
    refine (totalDegree_pow _ _).trans ?_
    have h : (1 - X i : MvPolynomial E K).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp)
    simpa using Nat.mul_le_mul_left (a i) h
  · have he (i : E) : (1 : K) - Positive.Local.absent S i = if i ∈ S then 1 else 0 := by
      by_cases hi : i ∈ S <;> simp [Positive.Local.absent, hi]
    unfold test
    rw [eval_eq _ P]
    simp only [Q, map_sum, map_mul, eval_C, map_prod, map_pow, map_sub, map_one, eval_X, he]

open Shared.PolyHit Finset

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {d e : ℕ}

omit [Fintype V] [DecidableEq V] in
private theorem commonValuesOnTheCube_aux_zero {f : Finset V → K} (hf : Degree d f)
    (U : Finset V) (small : ∀ X ⊆ U, X.card ≤ d → f X = 0) : f U = 0 := by
  obtain ⟨a, ha, he⟩ := hf
  have van (X : Finset V) (hX : X ⊆ U) : a X = 0 := by
    induction X using Finset.strongInductionOn with
    | _ X ih =>
      rcases le_or_gt X.card d with h | h
      · have hz := small X hX h
        rw [he, Shared.PolyHit.evaluate, Finset.sum_eq_single_of_mem X
          (Finset.mem_powerset_self _)] at hz
        · exact hz
        intro Y hy hne
        have hs := Finset.mem_powerset.mp hy
        exact ih Y (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne⟩) (hs.trans hX)
      exact ha X h
  rw [he, Shared.PolyHit.evaluate]
  exact sum_eq_zero fun X hX ↦ van X (mem_powerset.mp hX)

private theorem commonValuesOnTheCube_aux_mul {f g : Finset V → K}
    (hf : Degree d f) (hg : Degree e g) : Degree (d+e) (fun X ↦ f X * g X) := by
  obtain ⟨a, ha, he⟩ := hf
  obtain ⟨b, hb, hh⟩ := hg
  let F := fun (A : Finset V) X ↦ if A ⊆ X then a A else 0
  let H := fun (A : Finset V) X ↦ if A ⊆ X then b A else 0
  have ex : Degree (d+e) (fun X ↦ ∑ A : Finset V with A.card ≤ d,
      ∑ B : Finset V with B.card ≤ e, F A X * H B X) := by
    refine Degree.sum fun A hA ↦ Degree.sum fun B hB ↦ ?_
    refine localDegree (A ∪ B) _ ((card_union_le _ _).trans
      (Nat.add_le_add (mem_filter.mp hA).2 (mem_filter.mp hB).2)) ?_
    intro X Y h
    have same (S : Finset V) (hs : S ⊆ A ∪ B) : S ⊆ X ↔ S ⊆ Y :=
      ⟨fun hx i hi ↦ (h i (hs hi)).mp (hx hi), fun hy i hi ↦ (h i (hs hi)).mpr (hy hi)⟩
    simp only [F, H, same A subset_union_left, same B subset_union_right]
  refine ex.congr fun X ↦ ?_
  rw [he, hh, evaluate_short ha, evaluate_short hb, sum_mul]
  simp only [F, H, mul_sum]

private theorem commonValuesOnTheCube_aux_prod {ι : Type} (s : Finset ι)
    (f : ι → Finset V → K) (h : ∀ j ∈ s, Degree d (f j)) :
    Degree (s.card * d) (fun X ↦ ∏ j ∈ s, f j X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Degree.const (V := V) (d := 0) (1 : K))
  | @insert i s hi ih =>
    simp only [card_insert_of_notMem hi, Nat.succ_mul, prod_insert hi]
    exact (commonValuesOnTheCube_aux_mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))
      (h i (mem_insert_self _ _))).congr fun _ ↦ mul_comm _ _

private theorem commonValuesOnTheCube_aux_pool {p : ℕ} [Fact p.Prime] {ι : Type}
    (U : Finset V) (s : Finset ι) (f : ι → Finset V → ZMod p)
    (hf : ∀ j ∈ s, Degree d (f j)) (hsize : s.card * ((p-1) * d) < U.card) :
    ∃ X ⊆ U, X.Nonempty ∧ ∀ j ∈ s, f j X = f j ∅ := by
  let P := fun j X ↦ 1 - (f j X - f j ∅) ^ (p-1)
  have hp (j) (hj : j ∈ s) : Degree ((p-1)*d) (P j) := by
    have hd : Degree d (fun X ↦ f j X - f j ∅) :=
      ((hf j hj).add (Degree.const (-f j ∅))).congr fun _ ↦ (sub_eq_add_neg _ _).symm
    have pow := commonValuesOnTheCube_aux_prod (range (p-1))
      (fun _ X ↦ f j X - f j ∅) (fun _ _ ↦ hd)
    simp only [prod_const, card_range] at pow
    exact ((Degree.const 1).add pow.neg).congr fun _ ↦ (sub_eq_add_neg _ _).symm
  have hh := commonValuesOnTheCube_aux_prod s P hp
  have sub : UnaryMap (fun X ↦ U \ X) := by
    intro i
    exact ⟨{i}, by simp, fun X Y h ↦ by simp [h i (by simp)]⟩
  by_contra! hn
  have hz := commonValuesOnTheCube_aux_zero (substitution hh sub) U (by
    intro X hx hc
    have hu : (U \ X).Nonempty := Finset.sdiff_nonempty.mpr fun he ↦
      hsize.not_ge ((card_le_card he).trans hc)
    obtain ⟨i, hi, ne⟩ := hn _ sdiff_subset hu
    exact prod_eq_zero hi (by simp [P, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr ne)]))
  have hp' : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).one_lt; omega
  simp [P, zero_pow hp'] at hz

private theorem commonValuesOnTheCube_aux_card {t : ℕ} (s : Finset (Finset (Fin t)))
    (hs : ∀ A ∈ s, A.card ≤ d) : s.card ≤ (1+t)^d := by
  let decode (f : Fin d → Option (Fin t)) := univ.filter fun j ↦ ∃ i, f i = some j
  have sub : s ⊆ univ.image decode := by
    intro A ha
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥A ≤ Fintype.card (Fin d) by simpa using hs A ha)
    let w := Function.extend e (fun j : A ↦ some j.val) (fun _ ↦ none)
    refine mem_image.mpr ⟨w, mem_univ _, ?_⟩
    ext j
    simp only [decode, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : ∃ z, e z = i
      · obtain ⟨z, rfl⟩ := h
        rw [show w (e z) = some z.val from e.injective.extend_apply _ _ _] at hi
        exact (Option.some.inj hi) ▸ z.property
      simp [w, h] at hi
    · intro h
      exact ⟨e ⟨j,h⟩, e.injective.extend_apply _ _ _⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp [add_comm]

private theorem commonValuesOnTheCube_aux_select {p t k c B : ℕ} [Fact p.Prime]
    (f : Fin c → Finset V → ZMod p) (hf : ∀ j, Degree d (f j)) (hc : c ≤ k)
    (U : Fin t → Finset V) (hU : ∀ i, (U i).card = B)
    (hB : B = 1 + (p-1) * k * d * (1+t)^d) (D : Finset (Fin t)) :
    ∃ S : Fin t → Finset V, (∀ i ∈ D, S i ⊆ U i ∧ (S i).Nonempty) ∧
      ∀ A ⊆ D, A.card ≤ d → ∀ j, f j (A.biUnion S) = f j ∅ := by
  induction D using Finset.induction_on with
  | empty => exact ⟨U, by simp, by simp⟩
  | @insert i D hi ih =>
    obtain ⟨S, hS, eq⟩ := ih
    let W := D.powerset.filter fun A ↦ A.card ≤ d
    let H (z : Finset (Fin t) × Fin c) (X : Finset V) := f z.2 (z.1.biUnion S ∪ X)
    have hW : W.card ≤ (1+t)^d := commonValuesOnTheCube_aux_card W
      (fun A hA ↦ (mem_filter.mp hA).2)
    have size : (W ×ˢ (univ : Finset (Fin c))).card * ((p-1)*d) < (U i).card := by
      rw [card_product, card_univ, Fintype.card_fin, hU, hB, add_comm 1, Nat.lt_succ_iff]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hW hc)).trans (by apply le_of_eq; ring)
    have deg (z : Finset (Fin t) × Fin c) : Degree d (H z) := by
      refine substitution (u := fun X ↦ z.1.biUnion S ∪ X) (hf z.2) ?_
      exact fun x ↦ ⟨{x}, by simp, fun X Y h ↦ by simp [h x (by simp)]⟩
    obtain ⟨T, ht, ne, pass⟩ := commonValuesOnTheCube_aux_pool (U i) _ H
      (fun z _ ↦ deg z) size
    let S' := Function.update S i T
    have same (A : Finset (Fin t)) (ha : A ⊆ D) : A.biUnion S' = A.biUnion S :=
      Finset.biUnion_congr rfl fun j hj ↦ Function.update_of_ne
        (show j ≠ i from fun h ↦ hi (h ▸ ha hj)) _ _
    refine ⟨S', ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [S'] using And.intro ht ne
      simpa [S', show j ≠ i from fun h ↦ hi (h ▸ hj)] using hS j hj
    intro A hA hd j
    by_cases h : i ∈ A
    · let R := A.erase i
      have hr : R ⊆ D := fun x hx ↦ (mem_insert.mp (hA (mem_erase.mp hx).2)).resolve_left
        (mem_erase.mp hx).1
      have cr : R.card ≤ d := (card_le_card (erase_subset i A)).trans hd
      have hpass := pass (R,j) (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_powerset.mpr hr, cr⟩, mem_univ _⟩)
      have hr' : A.biUnion S' = R.biUnion S ∪ T := by
        calc
          _ = (insert i R).biUnion S' := by rw [show insert i R = A from insert_erase h]
          _ = _ := by rw [biUnion_insert, same R hr, union_comm]; simp [S']
      rw [hr']
      exact hpass.trans (by simpa [H] using eq R hr cr j)
    have ha : A ⊆ D := fun x hx ↦ (mem_insert.mp (hA hx)).resolve_left
      (fun hxi ↦ h (hxi ▸ hx))
    rw [same A ha]
    exact eq A ha hd j

private theorem commonValuesOnTheCube_aux_degree {r : ℕ} (p : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (d k n : ℕ) (hn : cubeBound p d k ≤ n)
    (count : Fin r → ℕ) (hk : ∀ i, count i ≤ k)
    (f : ∀ i, Fin (count i) → Finset (Fin n) → ZMod (p i))
    (hd : ∀ i j, Degree d (f i j)) :
    ∃ X : Finset (Fin n), X.Nonempty ∧ ∀ i j, f i j X = f i j ∅ := by
  induction r generalizing n with
  | zero =>
    have h : 1 ≤ n := by simpa [cubeBound, Transversal.commonCubeLength] using hn
    exact ⟨{⟨0, h⟩}, singleton_nonempty _, fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    let a := Fin.last r
    let _ : Fact (p a).Prime := ⟨hp a⟩
    let q := fun i : Fin r ↦ p i.castSucc
    let t := cubeBound q d k
    let B := 1 + (p a - 1) * k * d * (1+t)^d
    have htn : t * B ≤ n := by
      unfold cubeBound Transversal.commonCubeLength at hn
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append,
        List.foldl_cons, List.foldl_nil] at hn
      exact hn
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin t × Fin B) ≤ Fintype.card (Fin n) by simpa using htn)
    let U := fun i : Fin t ↦ univ.image fun j : Fin B ↦ e (i,j)
    have hu (i) : (U i).card = B := by
      unfold U
      rw [card_image_of_injective _ (show Function.Injective
        (fun j : Fin B ↦ e (i,j)) from fun _ _ h ↦ (Prod.mk.inj (e.injective h)).2)]
      simp
    obtain ⟨S, hs, pass⟩ := commonValuesOnTheCube_aux_select (f a) (hd a)
      (hk a) U hu rfl univ
    have unary : UnaryMap (fun X ↦ X.biUnion S) := by
      intro x
      by_cases h : ∃ i, x ∈ S i
      · obtain ⟨i, hi⟩ := h
        have mem (X : Finset (Fin t)) : x ∈ X.biUnion S ↔ i ∈ X := by
          refine ⟨fun h ↦ ?_, fun h ↦ mem_biUnion.mpr ⟨i,h,hi⟩⟩
          obtain ⟨j, hj, hx⟩ := mem_biUnion.mp h
          obtain ⟨u, _, hu⟩ := mem_image.mp ((hs i (mem_univ i)).1 hi)
          obtain ⟨v, _, hv⟩ := mem_image.mp ((hs j (mem_univ j)).1 hx)
          rwa [(Prod.mk.inj (e.injective (hu.trans hv.symm))).1]
        exact ⟨{i}, by simp, fun X Y h ↦ (mem X).trans
          ((h i (mem_singleton_self _)).trans (mem Y).symm)⟩
      push Not at h
      exact ⟨∅, by simp, fun X Y _ ↦ by simp [h]⟩
    obtain ⟨A, hA, hh⟩ := ih q (fun i ↦ hp i.castSucc) t le_rfl
      (fun i ↦ count i.castSucc) (fun i ↦ hk i.castSucc)
      (fun i j X ↦ f i.castSucc j (X.biUnion S))
      (fun i j ↦ substitution (hd i.castSucc j) unary)
    obtain ⟨i, hi⟩ := hA
    obtain ⟨x, hx⟩ := (hs i (mem_univ _)).2
    refine ⟨A.biUnion S, ⟨x, mem_biUnion.mpr ⟨i, hi, hx⟩⟩, ?_⟩
    intro l
    cases l using Fin.lastCases with
    | cast j => simpa using hh j
    | last =>
      intro j
      have deg := (substitution (hd a j) unary).add (Degree.const (-f a j ∅))
      apply sub_eq_zero.mp
      rw [sub_eq_add_neg]
      exact commonValuesOnTheCube_aux_zero deg A fun X _ hc ↦
        by rw [pass X (subset_univ _) hc j, add_neg_cancel]

/-- Lemma 14.4 (Common values on the cube). For possibly repeated primes,
above the recursive threshold some nonzero Boolean vector preserves every
polynomial's value at zero. Its support is the nonempty set X. -/
theorem commonValuesOnTheCube {r : ℕ} (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime)
    (d₀ k n : ℕ) (hn : cubeBound p d₀ k ≤ n) (count : Fin r → ℕ)
    (hk : ∀ i, count i ≤ k) (f : ∀ i, Fin (count i) → MvPolynomial (Fin n) (ZMod (p i)))
    (hd : ∀ i j, (f i j).totalDegree ≤ d₀) :
    ∃ X : Finset (Fin n), X.Nonempty ∧ ∀ i j, test (f i j) X = test (f i j) ∅ := by
  refine commonValuesOnTheCube_aux_degree p hp d₀ k n hn count hk
    (fun i j ↦ test (f i j)) ?_
  intro i j
  let _ : Fact (p i).Prime := ⟨hp i⟩
  exact (degree_of_low (lowMembershipTest univ (f i j))).weaken (hd i j)

end GroupOptimization.DeltaModularIP
