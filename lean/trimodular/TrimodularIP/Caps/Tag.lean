import TrimodularIP.Caps.Double

/-! # Sites of singleton label and their exchanges (§7.4) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}
variable {l a b e g : ι}


/-- A singleton label can equivalently be specified by omitting every
pair off its center. This formulation includes the center itself. -/
structure Tag (h : LocalData D F γ I) (S : Finset ι) (i a : ι) : Prop where
  core : i ∈ S
  inside : a ∈ I
  miss : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → j ≠ i → k ≠ i → ¬ Hit h {a,j,k}

theorem Core.tagSelf (A : Core h S) (hi : i ∈ S) : Tag h S i i :=
  ⟨hi,A.ordinary.1.inside hi,fun _ hj _ hk hjk hji hki ↦
    A.ordinary.1.triple _ hi _ hj _ hk hji.symm hki.symm hjk⟩

theorem Core.other (A : Core h S) (i j : ι) : ∃ k ∈ S, k ≠ i ∧ k ≠ j := by
  obtain ⟨k,hk,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset ι).card < S.card by
      have := A.large;have h := card_insert_le i {j};simp only [card_singleton] at h;omega)
  exact ⟨k,hk,by simpa using hn⟩

theorem Tag.eqOfMem (t : Tag h S i a) (A : Core h S) (ha : a ∈ S) : a = i := by
  by_contra hne
  obtain ⟨k,hk,hki,hka⟩ := A.other i a
  apply t.miss _ ha _ hk hka.symm hne hki
  rw [insert_idem]
  exact A.ordinary.1.pair _ ha _ hk hka.symm

theorem Tag.hits (t : Tag h S i a) (A : Core h S) (hc : Complete h)
    (hj : j ∈ S) (hji : j ≠ i) : Hit h {a,i,j} := by
  by_cases ha : a ∈ S
  · rw [t.eqOfMem A ha,insert_idem]
    exact A.ordinary.1.pair _ t.core _ hj hji.symm
  obtain ⟨k,hjk,he⟩ := A.noIsolate hc t.inside ha ⟨j,hj⟩
  have hki : k.val = i := by
    by_contra hn
    exact t.miss _ hj _ k.property (Subtype.val_injective.ne hjk) hji hn he
  change Hit h {a,j,k.val} at he
  rwa [hki,show ({a,j,i} : Finset ι) = {a,i,j} by ext; simp;tauto] at he

theorem Tag.unique (t : Tag h S i a) (u : Tag h S j a) (A : Core h S) (hc : Complete h) :
    i = j := by
  by_contra hn
  obtain ⟨k,hk,hki,hkj⟩ := A.other i j
  exact u.miss _ t.core _ hk hki.symm hn hkj (t.hits A hc hk hki)

def exchange (S : Finset ι) (i a : ι) := insert a (S.erase i)

theorem Tag.fresh (t : Tag h S i a) (A : Core h S) : a ∉ S.erase i :=
  fun ha ↦ (mem_erase.mp ha).1 (t.eqOfMem A (mem_erase.mp ha).2)

theorem Tag.exchangeCore (t : Tag h S i a) (A : Core h S)
    (hx : Excludes D F γ) (hc : Complete h) : Core h (exchange S i a) := by
  have hs : exchange S i a ⊆ I :=
    insert_subset t.inside ((erase_subset _ _).trans A.ordinary.1.inside)
  have he : (exchange S i a).card = S.card := by
    rw [exchange,card_insert_of_notMem (t.fresh A),card_erase_of_mem t.core]
    have := A.large;omega
  have ht : TripleFree D I (insert a S) := by
    by_cases ha : a ∈ S
    · rw [insert_eq_of_mem ha];exact A.ordinary.2
    exact A.addFree hx hc t.inside ha
  refine ⟨⟨⟨hs,fun _ hi _ hj ↦ hc _ (hs hi) _ (hs hj),?_⟩,
    ht.mono (insert_subset_insert a (erase_subset _ _))⟩,he.symm ▸ A.large,?_⟩
  · intro j hj₀ k hk₀ l hl₀ hjk hjl hkl
    rcases mem_insert.mp hj₀ with rfl|hj
    · obtain ⟨hki,hk⟩ := mem_erase.mp ((mem_insert.mp hk₀).resolve_left hjk.symm)
      obtain ⟨hli,hl⟩ := mem_erase.mp ((mem_insert.mp hl₀).resolve_left hjl.symm)
      exact t.miss _ hk _ hl hkl hki hli
    obtain ⟨hji,hj'⟩ := mem_erase.mp hj
    rcases mem_insert.mp hk₀ with rfl|hk
    · obtain ⟨hli,hl⟩ := mem_erase.mp ((mem_insert.mp hl₀).resolve_left hkl.symm)
      rw [show ({j,k,l} : Finset ι) = {k,j,l} by ext;simp;tauto]
      exact t.miss _ hj' _ hl hjl hji hli
    obtain ⟨hki,hk'⟩ := mem_erase.mp hk
    rcases mem_insert.mp hl₀ with rfl|hl
    · rw [show ({j,k,l} : Finset ι) = {l,j,k} by ext;simp;tauto]
      exact t.miss _ hj' _ hk' hjk hji hki
    exact A.ordinary.1.triple _ hj' _ hk' _ (mem_erase.mp hl).2 hjk hjl hkl
  exact fun T hT ↦ (A.maximum _ hT).trans_eq he.symm

theorem Tag.exchangeSame (_t : Tag h S i a) (u : Tag h S i b) :
    Tag h (exchange S i a) a b := by
  refine ⟨mem_insert_self _ _,u.inside,fun j hj k hk hjk hja hka ↦ ?_⟩
  obtain ⟨hji,hj'⟩ := mem_erase.mp ((mem_insert.mp hj).resolve_left hja)
  obtain ⟨hki,hk'⟩ := mem_erase.mp ((mem_insert.mp hk).resolve_left hka)
  exact u.miss _ hj' _ hk' hjk hji hki

end GroupOptimization.TrimodularIP.Caps
