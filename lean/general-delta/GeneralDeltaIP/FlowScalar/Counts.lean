import GeneralDeltaIP.FlowScalar.Layout
import GeneralDeltaIP.FlowScalar.Array

/-! # Ordered slots and the exact trace domain -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar.Layout

open Finset ResiduePatterns FlowPrivate

variable {G : Type} {T : Menu G} (L : Layout)

def block (k : ℕ) : Fin 3 :=
  if k < L.d 0 then 0 else if k < L.d 0 + L.d 1 then 1 else 2

def bucket (S : Finset ℕ) (i : Fin 3) := S.filter fun k ↦ L.block k = i

def key (S : Finset ℕ) : Triple := fun i ↦ L.l i + (L.bucket S i).card

def val (S : Finset ℕ) : ℤ := L.C (L.key S)

theorem block_mono : Monotone L.block := by
  intro a b h
  unfold block
  split_ifs <;> first | decide | omega

theorem partition (S : Finset ℕ) :
    (L.bucket S 0).card + (L.bucket S 1).card + (L.bucket S 2).card = S.card := by
  have h : Set.MapsTo L.block (S : Set ℕ) ((univ : Finset (Fin 3)) : Set (Fin 3)) :=
    fun _ _ ↦ mem_univ _
  simpa [Fin.sum_univ_three,bucket] using (card_eq_sum_card_fiberwise h).symm

theorem key_sum (S : Finset ℕ) (i : Fin 3) :
    L.key S i = L.l i + ∑ k ∈ S, unit (L.block k) i := by
  simp [key,bucket,unit]

variable {L}

theorem Fits.buckets (f : L.Fits T) (i) : (L.bucket (range (L.p+L.m)) i).card = L.d i := by
  rw [f.size]
  fin_cases i
  · have eq : L.bucket (range (L.d 0 + L.d 1 + L.d 2)) 0 = range (L.d 0) := by
      ext k
      simp [bucket,block]
      split_ifs <;> simp <;> omega
    simp [eq]
  · have eq : L.bucket (range (L.d 0 + L.d 1 + L.d 2)) 1 = Ico (L.d 0) (L.d 0 + L.d 1) := by
      ext k
      rw [bucket,mem_filter,mem_range,mem_Ico,block]
      split_ifs <;> simp <;> omega
    simp [eq]
  · have eq : L.bucket (range (L.d 0 + L.d 1 + L.d 2)) 2 = Ico (L.d 0 + L.d 1) (L.d 0 + L.d 1 + L.d 2) := by
      ext k
      rw [bucket,mem_filter,mem_range,mem_Ico,block]
      split_ifs <;> simp <;> omega
    simp [eq]

theorem Fits.admits (f : L.Fits T) {S : Finset ℕ} (h : Slots L.p L.m S) : L.inside (L.key S) := by
  constructor
  · have g := L.partition S
    have := f.balanced
    rw [h.2] at g
    simp only [W,Set.mem_ofPred_eq,key]
    omega
  intro i
  have bound : (L.bucket S i).card ≤ L.d i := by
    rw [← f.buckets]
    exact card_le_card (filter_subset_filter _ h.1)
  unfold key upper
  omega

theorem Fits.select (f : L.Fits T) {q : Triple} (h : L.inside q) :
    ∃ S, Slots L.p L.m S ∧ L.key S = q := by
  have bound (i) : (q i - L.l i).toNat ≤ (L.bucket (range (L.p+L.m)) i).card := by
    rw [f.buckets]
    have g := (h.2 i).2
    unfold upper at g
    omega
  choose A sub size using fun i ↦ exists_subset_card_eq (bound i)
  let S := univ.biUnion A
  have hit (i) : L.bucket S i = A i := by
    ext k
    constructor
    · intro hk
      obtain ⟨a,e⟩ := mem_filter.mp hk
      obtain ⟨j,_,g⟩ := mem_biUnion.mp a
      rw [← e,(mem_filter.mp (sub j g)).2]
      exact g
    exact fun g ↦ mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,g⟩,(mem_filter.mp (sub i g)).2⟩
  have eq : L.key S = q := by
    funext i
    rw [key,hit,size]
    have := (h.2 i).1
    omega
  refine ⟨S,⟨?_,?_⟩,eq⟩
  · intro k hk
    obtain ⟨i,_,g⟩ := mem_biUnion.mp hk
    exact (mem_filter.mp (sub i g)).1
  have zero : q 0 + q 1 + q 2 = 0 := h.1
  rw [← eq] at zero
  unfold key at zero
  have := L.partition S
  have := f.balanced
  omega

end GroupOptimization.GeneralDeltaIP.FlowScalar.Layout
