import GeneralDeltaIP.FlowRepair.Basic

/-! # A bounded supply of distinct same-key tables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

variable [Fintype G]

def short (U : Set G) (n : ℕ) : Finset G :=
  univ.filter fun x ↦ ∃ L : List G, L.length ≤ n ∧ (∀ y ∈ L, y ∈ U) ∧ L.sum = x

theorem short_iff {U : Set G} {n : ℕ} {x : G} :
    x ∈ short U n ↔ ∃ L : List G, L.length ≤ n ∧ (∀ y ∈ L, y ∈ U) ∧ L.sum = x := by
  simp [short]

private theorem stable_short (U : Set G) :
    ∃ k < Fintype.card G, short U k = short U (k+1) := by
  by_contra! h
  have grow (n : ℕ) (hn : n ≤ Fintype.card G) : n < (short U n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨0,short_iff.mpr ⟨[],by simp⟩⟩
    | succ n ih =>
      have sub : short U n ⊆ short U (n+1) := by
        intro x hx
        obtain ⟨L,le,m,s⟩ := short_iff.mp hx
        exact short_iff.mpr ⟨L,le.trans (Nat.le_succ _),m,s⟩
      exact lt_of_le_of_lt (ih (by omega))
        (card_lt_card (ssubset_of_subset_of_ne sub (h n hn)))
  exact (card_le_univ _).not_gt (grow _ le_rfl)

private theorem short_words (U : Set G) :
    ∃ H : AddSubgroup G, U ⊆ H ∧ ∀ x ∈ H,
      ∃ L : List G, L.length ≤ Fintype.card G ∧ (∀ y ∈ L, y ∈ U) ∧ L.sum = x := by
  obtain ⟨k,lt,eq⟩ := stable_short U
  let S := short U k
  have z : (0 : G) ∈ S := short_iff.mpr ⟨[],by simp⟩
  have step {x y : G} (hx : x ∈ U) (hy : y ∈ S) : x + y ∈ S := by
    obtain ⟨L,le,m,rfl⟩ := short_iff.mp hy
    unfold S
    rw [eq]
    exact short_iff.mpr ⟨x::L,by simp [le,hx]; exact m⟩
  have add {x y : G} (hx : x ∈ S) (hy : y ∈ S) : x+y ∈ S := by
    obtain ⟨L,len,m,rfl⟩ := short_iff.mp hx
    clear hx len
    induction L with
    | nil => simpa
    | cons x L ih =>
      rw [List.sum_cons,add_assoc]
      exact step (m _ (by simp)) (ih fun _ hh ↦ m _ (by simp [hh]))
  have neg {x : G} (hx : x ∈ S) : -x ∈ S := by
    have reach : S.image (x+·) = S :=
      eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hy ↦ add hx hy)
        (card_image_of_injective _ (add_right_injective x)).ge
    obtain ⟨y,hy,xy⟩ := mem_image.mp (reach.symm ▸ z : (0 : G) ∈ S.image (x+·))
    exact (neg_eq_of_add_eq_zero_right xy).symm ▸ hy
  let H : AddSubgroup G :=
    { carrier := ↑S
      zero_mem' := z
      add_mem' := fun ha hb ↦ add ha hb
      neg_mem' := fun ha ↦ neg ha }
  refine ⟨H,?_,?_⟩
  · intro x hx
    exact (add_zero x) ▸ step hx z
  intro x hx
  change x ∈ S at hx
  obtain ⟨L,le,m,s⟩ := short_iff.mp (show x ∈ S from hx)
  exact ⟨L,le.trans lt.le,m,s⟩

structure Reserve (J : Instance G) (t : ℚ) where
  H : AddSubgroup G
  S : Finset (Fin J.s)
  bound : S.card ≤ (Fintype.card G)^2
  outside : ∀ i ∉ S, J.baseline t H i
  fill : ∀ x ∈ H, ∃ (A : Finset (Fin J.s)) (y : J.Word), A ⊆ S ∧ A.card ≤ Fintype.card G ∧
    (∀ i ∈ A, J.move i (y i) = 0 ∧ (J.reduced i (y i) : ℚ) ≤ t) ∧
    ∑ i ∈ A, J.shift i (y i) = x

theorem reserve (J : Instance G) (t : ℚ) : Nonempty (J.Reserve t) := by
  let g := Fintype.card G
  let O (x : G) := univ.filter fun i ↦ J.offers t i x
  let U : Set G := {x | g ≤ (O x).card}
  choose P sub card using fun x ↦ exists_subset_card_eq (min_le_right g (O x).card)
  let S := univ.biUnion P
  obtain ⟨H,inc,cover⟩ := short_words U
  refine ⟨H,S,?_,?_,?_⟩
  · calc
      S.card ≤ ∑ x, (P x).card := card_biUnion_le
      _ ≤ ∑ _x : G, g := sum_le_sum fun x _ ↦ (card x).le.trans (min_le_left _ _)
      _ = _ := by simp [g,pow_two]
  · intro i hi x hx
    apply inc
    by_contra bad
    have eq : P x = O x :=
      eq_of_subset_of_card_le (sub x) ((card x).trans (min_eq_right
        (le_of_not_ge (show ¬ g ≤ (O x).card from bad)))).ge
    exact hi (mem_biUnion.mpr ⟨x,mem_univ _,eq.symm ▸ mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
  intro x hx
  obtain ⟨L,le,m,rfl⟩ := cover x hx
  clear hx
  change L.length ≤ g at le
  suffices ∃ (A : Finset (Fin J.s)) (y : J.Word), A ⊆ S ∧ A.card ≤ L.length ∧
      (∀ i ∈ A, J.move i (y i) = 0 ∧ (J.reduced i (y i) : ℚ) ≤ t) ∧
      ∑ i ∈ A, J.shift i (y i) = L.sum by
    obtain ⟨A,y,hA,hc,p,q⟩ := this
    exact ⟨A,y,hA,hc.trans le,p,q⟩
  induction L with
  | nil => exact ⟨∅,J.x,by simp⟩
  | cons x L ih =>
    simp only [List.length_cons,List.forall_mem_cons,List.sum_cons] at le m ⊢
    obtain ⟨A,y,hA,hc,p,q⟩ := ih m.2 (by omega)
    have sz : (P x).card = g := (card x).trans (min_eq_left m.1)
    obtain ⟨i,hi,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (P x).card by omega)
    obtain ⟨u,mv,sh,co⟩ := (mem_filter.mp (sub x hi)).2
    have imy : ∀ j ∈ A, Function.update y i u j = y j := fun j hj ↦
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    refine ⟨insert i A,Function.update y i u,insert_subset (mem_biUnion.mpr
      ⟨x,mem_univ _,hi⟩) hA,by rw [card_insert_of_notMem ne]; omega,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa using And.intro mv co
      rw [imy j hj]
      exact p j hj
    rw [sum_insert ne,Function.update_self,sh,← q]
    exact congrArg (x+·) (sum_congr rfl fun j hj ↦ by rw [imy j hj])

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
