import TrimodularIP.Caps.Loss

/-! # Ordinary caps give exact pair traces at every lift (Claim 7.F) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}
variable {l : ι} {a b e : S} {μ : Fin n → ℝ}


theorem unmarkedHit (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hm : ¬ Marked D I {i,j,k}) (hr : PairRow D F I i j r)
    (hu : Through D F I r k) : Hit h {i,j,k} :=
  (tripleFreeThree hm).hit h hx (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)))
    ⟨r,hr.free,by simp only [forall_mem_insert,mem_singleton,forall_eq];exact ⟨hr.left,hr.right,hu⟩⟩

theorem Ordinary.privatePair (A : Ordinary h S) (hx : Excludes D F γ)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr : PairRow D F I i j r) : ¬ Through D F I r k :=
  fun hu ↦ A.1.triple _ hi _ hj _ hk hij hik hjk (unmarkedHit h hx (A.1.inside hi)
    (A.1.inside hj) (A.1.inside hk)
    (A.2 _ (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)))) hr hu)

theorem Ordinary.leaves (A : Ordinary h S) (hx : Excludes D F γ)
    (hl : l ∈ S) : Leaves D F I (S.erase l) l := by
  refine ⟨A.1.inside hl,(erase_subset _ _).trans A.1.inside,notMem_erase _ _,?_⟩
  intro i hi
  obtain ⟨hil,hi⟩ := mem_erase.mp hi
  obtain ⟨r,hr⟩ := pairRow (A.1.pair l hl i hi hil.symm)
  refine ⟨r,hr.free,hr.left,hr.right,fun j hj hji ↦ ?_⟩
  obtain ⟨hjl,hj⟩ := mem_erase.mp hj
  exact A.privatePair hx hl hi hj hil.symm hjl.symm hji.symm hr

theorem Cap.leafEmpty (A : Cap h S) (hl : l ∈ S) :
    Edgeless (hitGraph h (S.erase l) l) := by
  intro i j hij
  obtain ⟨hil,hi⟩ := mem_erase.mp i.property
  obtain ⟨hjl,hj⟩ := mem_erase.mp j.property
  exact A.triple _ hl _ hi _ hj hil.symm hjl.symm (Subtype.val_injective.ne hij)

/-- The every-lift conclusion, for all sizes at least five. -/
theorem Ordinary.miss (A : Ordinary h S) (hx : Excludes D F γ) (hc : Complete h)
    (hs : 5 ≤ S.card) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hr : PairRow D F I i j r)
    (hu : x ∈ Lifts D I k) : centered F r x = -1/3 := by
  have ht : TripleFree D I S := A.2
  have h4 : 4 ≤ (S.erase k).card := by rw [card_erase_of_mem hk];omega
  have he := (A.leaves hx hk).alwaysEmpty h hx hc (ht.mono (erase_subset _ _)) h4
    (A.1.leafEmpty hk) hu
  let a : S.erase k := ⟨i,mem_erase.mpr ⟨hik,hi⟩⟩
  let b : S.erase k := ⟨j,mem_erase.mpr ⟨hjk,hj⟩⟩
  exact missingValue h hu hr (he a b (mt (congrArg Subtype.val) hij))

theorem Ordinary.exact (A : Ordinary h S) (hx : Excludes D F γ) (hc : Complete h)
    (hs : 5 ≤ S.card) {U : τ → Fin n → ℝ} {v : S → τ} {o : τ}
    (hu : ∀ i : S, U (v i) ∈ Lifts D I i.val) (ho : U o ∈ Lifts D I l) :
    ExactTrace D F I Subtype.val U v o := by
  refine ⟨⟨_,ho⟩,fun i j hij ↦ pairRow
    (A.1.pair _ i.property _ j.property (Subtype.val_injective.ne hij)),?_⟩
  intro i j hij r hr k
  split
  · next hk =>
      rcases hk with rfl|rfl
      · exact universalLift hr.left (hu _)
      exact universalLift hr.right (hu _)
  next hk =>
    push Not at hk
    exact (A.miss hx hc hs i.property j.property k.property (Subtype.val_injective.ne hij)
      (Subtype.val_injective.ne (Ne.symm hk.1)) (Subtype.val_injective.ne (Ne.symm hk.2))
      hr (hu k)).trans (by ring)

end GroupOptimization.TrimodularIP.Caps
