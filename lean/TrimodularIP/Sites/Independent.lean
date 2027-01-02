import TrimodularIP.Sites.Descent

/-! The elementary Ramsey estimate in Lemma 5.5.
We induct on the forbidden clique size. Either the degree condition
makes every maximal independent set sufficiently large, or there
is a large neighborhood to which the induction hypothesis applies. -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Selection

variable {g h q : ι → ℤ} {J T U : Finset ι} {j : ℤ}

omit [Fintype ι] in
theorem greedy (R : ι → ι → Prop) (hs : ∀ x y, R x y → R y x)
    (hn : ∀ x, ¬ R x x) (T : Finset ι) (d : ℕ)
    (hd : ∀ x ∈ T, (T.filter (R x)).card < d) :
    ∃ P ⊆ T, T.card ≤ P.card * d ∧ ∀ x ∈ P, ∀ y ∈ P, ¬ R x y := by
  let good (P : Finset ι) := ∀ x ∈ P, ∀ y ∈ P, ¬ R x y
  obtain ⟨P,hp,hmax⟩ := exists_max_image (T.powerset.filter good) Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset T),by simp [good]⟩⟩
  obtain ⟨ht,hg⟩ := mem_filter.mp hp
  have hPT := mem_powerset.mp ht
  let N (x : ι) := insert x (T.filter (R x))
  have hc : T ⊆ P.biUnion N := by
    intro x hx
    by_contra h
    have hxp : x ∉ P := fun he ↦ h (mem_biUnion.mpr ⟨x,he,mem_insert_self _ _⟩)
    have hnbr (y : ι) (hy : y ∈ P) : ¬ R y x := fun he ↦ h (mem_biUnion.mpr
      ⟨y,hy,mem_insert_of_mem (mem_filter.mpr ⟨hx,he⟩)⟩)
    have hu : good (insert x P) := by
      intro u hu v hv
      rcases mem_insert.mp hu with rfl | hu1 <;> rcases mem_insert.mp hv with rfl | hv1
      · exact hn _
      · exact fun he ↦ hnbr v hv1 (hs _ _ he)
      · exact hnbr u hu1
      · exact hg u hu1 v hv1
    have := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hPT),hu⟩)
    rw [card_insert_of_notMem hxp] at this
    omega
  refine ⟨P,hPT, (card_le_card hc).trans (card_biUnion_le.trans ?_),hg⟩
  calc
    _ ≤ ∑ _x ∈ P, d := sum_le_sum fun x hx ↦ (card_insert_le _ _).trans (hd x (hPT hx))
    _ = P.card * d := by simp

omit [Fintype ι] in
theorem independent (R : ι → ι → Prop) (hs : ∀ x y, R x y → R y x)
    (hn : ∀ x, ¬ R x x) (T : Finset ι) {m k : ℕ} (hm : 0 < m)
    (ht : m ^ k ≤ T.card)
    (he : ¬ ∃ f : Fin (k+1) → ι, (∀ i, f i ∈ T) ∧ ∀ i j, i ≠ j → R (f i) (f j)) :
    ∃ P ⊆ T, m ≤ P.card ∧ ∀ x ∈ P, ∀ y ∈ P, ¬ R x y := by
  induction k generalizing T with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (by simpa using ht : 0 < T.card)
    exact (he ⟨fun _ ↦ x,fun _ ↦ hx,fun i j hij ↦ (hij (Fin.ext (by omega))).elim⟩).elim
  | succ k ih =>
    by_cases hd : ∀ x ∈ T, (T.filter (R x)).card < m ^ k
    · obtain ⟨P,hp,hc,hg⟩ := greedy R hs hn T _ hd
      rw [pow_succ'] at ht
      exact ⟨P,hp,le_of_mul_le_mul_right (ht.trans hc) (pow_pos hm _),hg⟩
    push Not at hd
    obtain ⟨x,hx,hd⟩ := hd
    have he' : ¬ ∃ f : Fin (k+1) → ι, (∀ i, f i ∈ T.filter (R x)) ∧
        ∀ i j, i ≠ j → R (f i) (f j) := by
      rintro ⟨f,hf,hr⟩
      apply he
      refine ⟨Fin.cons x f,?_,?_⟩
      · intro i
        cases i using Fin.cases
        · exact hx
        · exact (mem_filter.mp (hf _)).1
      intro i j hne
      cases i using Fin.cases <;> cases j using Fin.cases
      · contradiction
      · exact (mem_filter.mp (hf _)).2
      · exact hs _ _ (mem_filter.mp (hf _)).2
      · exact hr _ _ fun h ↦ hne (congrArg Fin.succ h)
    obtain ⟨P,hp,hc,hg⟩ := ih _ hd he'
    exact ⟨P,hp.trans (filter_subset _ _),hc,hg⟩

theorem pair_free (hv : UnitSpace V)
    (he : ∀ q, Circuit V q → 0 ≤ q → (∑ i ∈ T, q i) ≠ 1 ∧ (∑ i ∈ T, q i) ≠ 4)
    (m : ℕ) (hm : m ^ 3 ≤ T.card) :
    ∃ P ⊆ T, m ≤ P.card ∧
      ∀ q, Circuit V q → 0 ≤ q → (∑ i ∈ P, q i) = (∑ i ∈ T, q i) → (∑ i ∈ T, q i) ≠ 2 := by
  let R (a b : ι) := a ≠ b ∧ ∃ x ∈ V, 0 ≤ x ∧ ∀ i ∈ T, x i ≠ 0 ↔ i = a ∨ i = b
  have sym (x y) : R x y → R y x := by
    rintro ⟨hn,z,hz,hp,hs⟩
    exact ⟨hn.symm,z,hz,hp,fun i hi ↦ (hs i hi).trans or_comm⟩
  have no : ¬ ∃ f : Fin (3+1) → ι, (∀ i, f i ∈ T) ∧ ∀ i j, i ≠ j → R (f i) (f j) := by
    rintro ⟨f,hf,h⟩
    exact four_mutually_adjacent hv T he ⟨f,fun i j h' ↦ by
      by_contra hn; exact (h i j hn).1 h',hf,fun i j hij ↦ (h i j hij).2⟩
  by_cases h : m = 0
  · exact ⟨∅,empty_subset _,by simp [h], fun _ _ _ hs ↦ by simp at hs;omega⟩
  obtain ⟨P,hp,hc,hr⟩ := independent R sym (fun _ h ↦ h.1 rfl) T (Nat.pos_of_ne_zero h) hm no
  refine ⟨P,hp,hc,fun q hq hn hs h2 ↦ ?_⟩
  let F (S : Finset ι) := S.filter fun i ↦ q i ≠ 0
  have count (S : Finset ι) : ∑ i ∈ S, q i = ((F S).card : ℤ) := by
    rw [← sum_subset (show F S ⊆ S from filter_subset _ _) (by
      intro i hi hh;by_contra hn;exact hh (mem_filter.mpr ⟨hi,hn⟩))]
    rw [sum_congr rfl (g := fun _ ↦ (1 : ℤ)) (by
      intro i hi
      have := (mem_filter.mp hi).2
      have := (abs_le.mp (hv.unit q hq i)).2
      have : 0 ≤ q i := hn _
      omega)]
    simp
  rw [count,count] at hs
  rw [count] at h2
  have ht : F T = F P := (eq_of_subset_of_card_le (show F P ⊆ F T from filter_subset_filter _ hp) (by omega)).symm
  obtain ⟨x,y,hne,hF⟩ := card_eq_two.mp (show (F P).card = 2 by omega)
  have hf : F P ⊆ P := filter_subset _ _
  apply hr x (hf (by simp [hF])) y (hf (by simp [hF]))
  refine ⟨hne, realVec q, hq.elementary.mem, fun i ↦ by simpa using hn i, fun i hi ↦ ?_⟩
  have hh : i ∈ F T ↔ i = x ∨ i = y := by rw [ht,hF]; simp
  simpa [F,hi] using hh

end Selection
end GroupOptimization.TrimodularIP.Sites
