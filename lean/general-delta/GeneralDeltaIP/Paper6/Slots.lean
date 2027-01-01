import GeneralDeltaIP.Paper6.Prune
import GroupOptimization.Cographic.Remainders

/-! # Remainder slots, with the exact image-size bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Prune

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine Finset
open scoped Classical
open private repeat_mod from GroupOptimization.Cographic.Remainders

variable {m n : ℕ} {G : Type} [AddCommGroup G]

def origin (i : Fin (n*m)) : Fin n := (finProdFinEquiv.symm i).1

def slots (m : ℕ) (c : Vec ℤ n) : Finset (Fin (n*m)) :=
  univ.filter fun i ↦ ((finProdFinEquiv.symm i).2.val : ℤ) < c (origin i) % (m : ℤ)

def row (S : Finset (Fin (n*m))) (j : Fin n) :=
  univ.filter fun t : Fin m ↦ finProdFinEquiv (j,t) ∈ S

def keep (S : Finset (Fin (n*m))) : Vec ℤ n := fun j ↦ (row S j).card

theorem splitSlots (S : Finset (Fin (n*m))) {H : Type} [AddCommMonoid H]
    (f : Fin n → H) :
    ∑ i ∈ S, f (origin i) = ∑ j : Fin n, ∑ _ ∈ row S j, f j := by
  have ve : ∑ i ∈ S, f (origin i) = ∑ i, if i ∈ S then f (origin i) else 0 := by
    rw [← sum_filter]
    simp
  rw [ve]
  simp only [row]
  simp_rw [sum_filter]
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin n × Fin m ≃ _),Fintype.sum_prod_type]
  simp [origin]

theorem keep_total (S : Finset (Fin (n*m))) : ∑ j, keep S j = (S.card : ℤ) := by
  simpa [keep] using (splitSlots S (fun _ ↦ (1 : ℤ))).symm

theorem keep_mono {S T : Finset (Fin (n*m))} (h : S ⊆ T) (j : Fin n) :
    keep S j ≤ keep T j := by
  unfold keep
  apply Int.ofNat_le.mpr
  exact card_le_card fun k hk ↦ mem_filter.mpr ⟨mem_univ _, h (mem_filter.mp hk).2⟩

theorem row_slots (c : Vec ℤ n) (m : ℕ) (j : Fin n) :
    row (slots m c) j = univ.filter fun t : Fin m ↦ (t.val : ℤ) < c j % (m : ℤ) := by
  ext t
  rw [row,mem_filter,slots,mem_filter,mem_filter]
  simp only [origin,mem_univ,true_and,Equiv.symm_apply_apply]

theorem keep_bound (c : Vec ℤ n) (h : ∀ j, 0 ≤ c j) (hm : 0 < m) (j : Fin n) :
    keep (slots m c) j ≤ c j := by
  have hp : (0 : ℤ) < m := by omega
  have hz := Int.emod_nonneg (c j) hp.ne'
  have hl := Int.emod_lt_of_pos (c j) hp
  let i : Fin m := ⟨(c j % (m : ℤ)).toNat,by omega⟩
  have hi : (univ.filter fun t : Fin m ↦ (t.val : ℤ) < c j % (m : ℤ)) = Iio i := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def,i]
    omega
  rw [keep,row_slots,hi,Fin.card_Iio]
  have q := mul_nonneg hp.le (Int.ediv_nonneg (h j) hp.le)
  apply (Int.toNat_of_nonneg hz).trans_le
  have := Int.emod_add_mul_ediv (c j) (m : ℤ)
  omega

def retain (m : ℕ) (c : Vec ℤ n) (a : Fin n → G) : Vec ℤ n :=
  keep (slim (a ∘ origin) (slots m c) (n*m))

theorem retain_ok [Finite G] (e : Fin m ≃ G) (c : Vec ℤ n) (hc : ∀ j, 0 ≤ c j)
    (a : Fin n → G) (H : AddSubgroup G) (ha : ∀ j, a j ∈ H) :
    let t := retain m c a
    (∀ j, 0 ≤ t j ∧ t j ≤ c j) ∧ (∑ j, t j) < (Nat.card H : ℤ) ∧
    ∑ j, t j • a j = ∑ j, c j • a j := by
  let S := slots m c
  let b : Fin (n*m) → G := a ∘ origin
  let T := slim b S (n*m)
  have ht := slim_ok b S (n*m)
  refine ⟨fun j ↦ ⟨Int.natCast_nonneg _,(keep_mono ht.1 j).trans
    (keep_bound c hc (e.symm 0).pos j)⟩,?_,?_⟩
  · change ∑ j, keep T j < _
    rw [keep_total]
    exact_mod_cast short b H (fun _ ↦ ha _) S
  change ∑ j, keep T j • a j = _
  calc
    _ = ∑ i ∈ T, b i := by
      rw [show b = a ∘ origin from rfl]
      simp only [Function.comp_apply,splitSlots,keep,natCast_zsmul,sum_const]
    _ = ∑ i ∈ S, b i := ht.2
    _ = _ := by
      simp only [b,Function.comp_apply,splitSlots,S,row_slots,repeat_mod e]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Prune
