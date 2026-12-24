import TrimodularIP.Caps.Pattern

/-! # From small witnesses to one row in Claim 7.G and §7.4 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable {m : ℕ} {a : κ} {i : ι}

omit [Fintype ι] in
theorem enumerate (hs : m ≤ S.card) :
    ∃ p : Fin m → ι, Injective p ∧ ∀ j, p j ∈ S := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card S by simpa using hs)
  exact ⟨Subtype.val ∘ f,Subtype.val_injective.comp f.injective,fun i ↦ (f i).property⟩

theorem failure (hs : S ⊆ I) (hn : ¬ Single D F I (J ∪ S))
    (ha : ∀ T ⊆ S, T.card < m → Single D F I (J ∪ T)) :
    ∃ (p : Fin m → ι) (R : Fin m → κ), (∀ i, p i ∈ S) ∧ (∀ i, p i ∈ I) ∧
      (∀ j, Free D I (centered F (R j))) ∧ (∀ j, ∀ i ∈ J, Through D F I (R j) i) ∧
      ∀ j l, Through D F I (R j) (p l) ↔ j ≠ l := by
  let U := S.powerset.filter fun T ↦ ¬ Single D F I (J ∪ T)
  obtain ⟨T,hT,hmin⟩ := exists_min_image U Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hn⟩⟩
  obtain ⟨hT,hno⟩ := mem_filter.mp hT
  have ht := mem_powerset.mp hT
  obtain ⟨p,hp,hi⟩ := enumerate (le_of_not_gt (mt (ha T ht) hno))
  have single (j : Fin m) : Single D F I (J ∪ T.erase (p j)) := by
    by_contra hh
    have hle := hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans ht),hh⟩)
    exact (card_erase_lt_of_mem (hi j)).not_ge hle
  unfold Single at single
  choose R hf hr using single
  refine ⟨p,R,fun i ↦ ht (hi i),fun i ↦ hs (ht (hi i)),hf,
    fun j i h ↦ hr j i (mem_union_left _ h),fun j l ↦ ?_⟩
  constructor
  · rintro hh rfl
    apply hno
    refine ⟨R j,hf j,fun x hx ↦ ?_⟩
    by_cases he : x = p j
    · subst x; exact hh
    exact hr j _ (mem_union.mpr ((mem_union.mp hx).imp_right fun h ↦ mem_erase.mpr ⟨he,h⟩))
  exact fun h ↦ hr j _ (mem_union_right _ (mem_erase.mpr ⟨hp.ne (Ne.symm h),hi l⟩))

theorem fourDeletions [Fintype κ] (h : LocalData D F γ I) (hx : Excludes D F γ)
    {p : Fin 4 → ι} {R : Fin 4 → κ} (hp : ∀ j, p j ∈ I)
    (hf : ∀ j, Free D I (centered F (R j))) (hr : ∀ j l, Through D F I (R j) (p l) ↔ j ≠ l) :
    False := by
  have he : Displays D F I p R deletion := by
    refine ⟨hp,hf,fun j l ↦ ?_⟩
    rw [hr]
    fin_cases j <;> fin_cases l <;> decide
  exact he.deletionImpossible h hx

theorem oneRow [Fintype κ] (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hs : S ⊆ I) (ha : ∀ T ⊆ S, T.card ≤ 3 → Single D F I T) : Single D F I S := by
  by_contra hn
  obtain ⟨p,R,_,hp,hf,_,hr⟩ := failure (m := 4) (J := ∅) hs (by simpa using hn)
    (fun T ht hc ↦ by simpa using ha _ ht (by omega))
  exact fourDeletions h hx hp hf hr

set_option maxHeartbeats 600000 in
theorem oneThrough [Fintype κ] (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hs : S ⊆ I) (hi : i ∈ I)
    (hf : Free D I (centered F a)) (hu : Through D F I a i)
    (hm : ∀ j ∈ S, ¬ Through D F I a j)
    (ha : ∀ T ⊆ S, T.card ≤ 2 → Single D F I (insert i T)) :
    Single D F I (insert i S) := by
  by_contra hn
  obtain ⟨p,R,hs',hp,hr,hj,he⟩ := failure (m := 3) (J := {i}) hs (by simpa using hn)
    (fun T ht hc ↦ by simpa using ha _ ht (by omega))
  have hri (j) := hj j i (mem_singleton_self _)
  have hma (j) := hm _ (hs' j)
  have hd : Displays D F I ![p 0,p 1,p 2,i] ![R 0,R 1,R 2,a] common := by
    constructor
    · intro j; fin_cases j <;> simp [hp,hi]
    · intro j; fin_cases j <;> simp [hr,hf]
    intro j l
    fin_cases j <;> fin_cases l <;> norm_num [common,he,hri,hma,hu]
  exact hd.commonImpossible h hx

end GroupOptimization.TrimodularIP.Caps
