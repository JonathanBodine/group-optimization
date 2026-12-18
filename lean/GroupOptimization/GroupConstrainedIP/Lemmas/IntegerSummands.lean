import GroupOptimization.GroupConstrainedIP.Lemmas.CircuitProximity
import Challenges.GroupConstrainedIP.Lemmas.PrefixData

/-!
# Counting conformal integer summands

For a signed box use coordinatewise bounds on its integral summands.
Only the signs are required for the real circuit decompositions.
-/

noncomputable section

namespace GroupOptimization.GroupConstrainedIP.Stages.Balance

open Finset

variable {ι G : Type*} {s : Finset ι} {B : ℕ}

section Integer

variable {a : ι → ℤ}

/-- After removing a term of the appropriate sign the total remains bounded. -/
private theorem remove [DecidableEq ι] (hs : s.Nonempty)
    (h : ∀ i ∈ s, |a i| ≤ B) (ht : |∑ i ∈ s, a i| ≤ B) :
    ∃ i ∈ s, |∑ j ∈ s.erase i, a j| ≤ B := by
  have good : ∃ i ∈ s, |(∑ j ∈ s, a j) - a i| ≤ B := by
    rcases lt_trichotomy (∑ j ∈ s, a j) 0 with neg | zero | pos
    · obtain ⟨i, hi, hl⟩ : ∃ i ∈ s, a i < 0 := by
        by_contra! no
        exact neg.not_ge (sum_nonneg no)
      have := abs_le.mp (h i hi)
      have := abs_le.mp ht
      exact ⟨i, hi, abs_le.mpr (by omega)⟩
    · obtain ⟨i, hi⟩ := hs
      exact ⟨i, hi, by simpa [zero] using h i hi⟩
    · obtain ⟨i, hi, hl⟩ : ∃ i ∈ s, 0 < a i := by
        by_contra! no
        exact pos.not_ge (sum_nonpos no)
      have := abs_le.mp (h i hi)
      have := abs_le.mp ht
      exact ⟨i, hi, abs_le.mpr (by omega)⟩
  obtain ⟨i, hi, hl⟩ := good
  exact ⟨i, hi, by rwa [sum_erase_eq_sub hi]⟩

/-- Distinct bounded totals of nonempty subsets. The entire set can have
total zero, provided that every nonempty proper subset has nonzero total. -/
private theorem partials (h : ∀ i ∈ s, |a i| ≤ B) (ht : |∑ i ∈ s, a i| ≤ B)
    (hm : ∀ t ⊂ s, t.Nonempty → ∑ i ∈ t, a i ≠ 0) :
    ∃ P ⊆ Icc (-(B : ℤ)) B, P.card = s.card ∧
      ∀ z ∈ P, ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, a i = z := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, empty_subset _, rfl, by simp⟩
    obtain ⟨i, hi, he⟩ := remove hs h ht
    obtain ⟨P, hp, hc, hrep⟩ := ih (s.erase i) (erase_ssubset hi)
      (fun j hj ↦ h j (mem_of_mem_erase hj)) he
      (fun t hts ↦ hm t (Finset.ssubset_of_ssubset_of_subset hts (erase_subset ..)))
    have fresh : ∑ j ∈ s, a j ∉ P := by
      intro hin
      obtain ⟨t, hte, hn, ht'⟩ := hrep _ hin
      have hts := hte.trans (erase_subset ..)
      have hi' : i ∈ s \ t := mem_sdiff.mpr ⟨hi, fun hj ↦ notMem_erase _ _ (hte hj)⟩
      apply hm _ (sdiff_ssubset hts hn) ⟨i, hi'⟩
      rw [sum_sdiff_eq_sub hts, ht', sub_self]
    refine ⟨insert (∑ i ∈ s, a i) P, insert_subset_iff.mpr ⟨mem_Icc.mpr (abs_le.mp ht), hp⟩,
      ?_, ?_⟩
    · rw [card_insert_of_notMem fresh, hc, card_erase_add_one hi]
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨s, subset_rfl, hs, rfl⟩
      obtain ⟨t, hte, hn, he'⟩ := hrep _ hz
      exact ⟨t, hte.trans (erase_subset ..), hn, he'⟩

theorem length (h : ∀ i ∈ s, |a i| ≤ B) (ht : |∑ i ∈ s, a i| ≤ B)
    (hm : ∀ t ⊂ s, t.Nonempty → ∑ i ∈ t, a i ≠ 0) :
    s.card ≤ 2 * B + 1 := by
  obtain ⟨P, hp, hc, _⟩ := partials h ht hm
  have hle := card_le_card hp
  rw [Int.card_Icc] at hle
  omega

/-- One nonempty zero block of bounded size within a zero sum. -/
theorem small_integer (hs : s.Nonempty) (h : ∀ i ∈ s, |a i| ≤ B)
    (hz : ∑ i ∈ s, a i = 0) :
    ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ 2 * B + 1 ∧ ∑ i ∈ t, a i = 0 := by
  classical
  let candidates := s.powerset.filter fun t ↦ t.Nonempty ∧ ∑ i ∈ t, a i = 0
  obtain ⟨t, ht, hmin⟩ := candidates.exists_min_image card
    ⟨s, mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, hs, hz⟩⟩
  obtain ⟨hsub, hn, he⟩ := mem_filter.mp ht
  have hts := mem_powerset.mp hsub
  refine ⟨t, hts, hn, length (fun i hi ↦ h i (hts hi)) (by simp [he]) ?_, he⟩
  intro r hr hrn hrz
  exact (card_lt_card hr).not_ge (hmin r (mem_filter.mpr
    ⟨mem_powerset.mpr (hr.1.trans hts), hrn, hrz⟩))

end Integer

/-- Keep one marked term, then compress the sum of all the other labels. -/
theorem small_group [AddCommGroup G] [Fintype G] {a : ι → G} (hs : s.Nonempty)
    (hz : ∑ i ∈ s, a i = 0) :
    ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ Fintype.card G ∧ ∑ i ∈ t, a i = 0 := by
  classical
  obtain ⟨i, hi⟩ := hs
  obtain ⟨t, ht, he, hc⟩ := GroupConstrainedIP.Decomposition.short_subsum a (s.erase i)
  have hn : i ∉ t := fun h ↦ notMem_erase _ _ (ht h)
  refine ⟨insert i t, insert_subset_iff.mpr ⟨hi, ht.trans (erase_subset ..)⟩,
    insert_nonempty .., ?_, ?_⟩
  · rw [card_insert_of_notMem hn]; exact hc
  · rw [sum_insert hn, he, add_sum_erase _ _ hi, hz]

end GroupOptimization.GroupConstrainedIP.Stages.Balance

namespace GroupOptimization.GroupConstrainedIP.Stages.Balance

open Finset

variable {ι G : Type} [AddCommGroup G] {s : Finset ι} {a : ι → G} {m : ℕ}

/-- A list of small zero blocks and a remainder. The sum identity for
arbitrary data on the indices accounts for all multiplicities. -/
structure Blocks (s : Finset ι) (a : ι → G) (m : ℕ) where
  count : ℕ
  block : Fin count → Finset ι
  rest : Finset ι
  sub : ∀ j, block j ⊆ s
  small : ∀ j, (block j).card ≤ m
  zero : ∀ j, ∑ i ∈ block j, a i = 0
  left : rest ⊆ s
  free : ∀ t ⊆ rest, t.Nonempty → ∑ i ∈ t, a i ≠ 0
  sum : ∀ {A : Type} [AddCommMonoid A] (x : ι → A),
    (∑ j, ∑ i ∈ block j, x i) + ∑ i ∈ rest, x i = ∑ i ∈ s, x i

/-- Repeatedly extract a small nonempty zero block. -/
theorem blocks (h : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, a i) = 0 →
    ∃ u ⊆ t, u.Nonempty ∧ u.card ≤ m ∧ ∑ i ∈ u, a i = 0) :
    Nonempty (Blocks s a m) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases no : ∀ t ⊆ s, t.Nonempty → ∑ i ∈ t, a i ≠ 0
    · refine ⟨⟨0, Fin.elim0, s, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, subset_rfl, no, ?_⟩⟩
      intro A _ x
      simp
    push Not at no
    obtain ⟨t, ht, hn, hz⟩ := no
    obtain ⟨u, hu, hnu, hm, he⟩ := h t ht hn hz
    have hus := hu.trans ht
    obtain ⟨b⟩ := ih (s \ u) (sdiff_ssubset hus hnu)
      (fun r hr ↦ h r (hr.trans sdiff_subset))
    refine ⟨⟨b.count + 1, Fin.cons u b.block, b.rest, ?_, ?_, ?_, b.left.trans sdiff_subset,
      b.free, ?_⟩⟩
    · exact Fin.cases hus (fun j ↦ (b.sub j).trans sdiff_subset)
    · exact Fin.cases hm b.small
    · exact Fin.cases he b.zero
    · intro A _ x
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp_rw [Fin.cons_succ]
      rw [add_assoc, b.sum x, add_comm, sum_sdiff hus]

theorem integer_blocks {w : ι → ℤ} {B : ℕ} (h : ∀ i ∈ s, |w i| ≤ B) :
    Nonempty (Blocks s w (2 * B + 1)) :=
  blocks fun _ ht hn hz ↦ small_integer hn (fun i hi ↦ h i (ht hi)) hz

theorem group_blocks [Fintype G] (s : Finset ι) (a : ι → G) :
    Nonempty (Blocks s a (Fintype.card G)) :=
  blocks fun _ _ hn hz ↦ small_group hn hz

namespace Blocks

variable (b : Blocks s a m)

theorem sum_rest : ∑ i ∈ b.rest, a i = ∑ i ∈ s, a i := by
  simpa [b.zero] using b.sum a

theorem rest_empty (hz : ∑ i ∈ s, a i = 0) : b.rest = ∅ := by
  by_contra hn
  exact b.free _ subset_rfl (nonempty_iff_ne_empty.mpr hn) (b.sum_rest.trans hz)

theorem sum_of_zero {A : Type} [AddCommMonoid A] (hz : ∑ i ∈ s, a i = 0) (x : ι → A) :
    ∑ j, ∑ i ∈ b.block j, x i = ∑ i ∈ s, x i := by
  simpa [b.rest_empty hz] using b.sum x

theorem eval_bound {A : Type} [AddCommGroup A] (x : ι → A) (w : A →+ ℤ)
    {B : ℕ} (h : ∀ i ∈ s, |w (x i)| ≤ B) (j : Fin b.count) :
    |w (∑ i ∈ b.block j, x i)| ≤ ((m * B : ℕ) : ℤ) := by
  rw [map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ b.block j, (B : ℤ) := sum_le_sum fun i hi ↦ h i (b.sub j hi)
    _ = (((b.block j).card * B : ℕ) : ℤ) := by simp
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right B (b.small j)

end Blocks

end GroupOptimization.GroupConstrainedIP.Stages.Balance

namespace GroupOptimization.GroupConstrainedIP.Stages
open Polyhedra Matrix Finset IP OrderedRow
open scoped Classical

variable {n k p : ℕ}

def weight (h : Vec ℤ n) (S : Finset (Fin n)) : ℕ := ∑ j ∈ S, (h j).natAbs

def rowMap (w : Vec ℤ n) : Vec ℤ n →+ ℤ where
  toFun x := w ⬝ᵥ x
  map_zero' := dotProduct_zero _
  map_add' := dotProduct_add _

theorem evaluate_int (w x : Vec ℤ n) : rowMap w x = w ⬝ᵥ x := rfl

section
variable {ι : Type} {z : Vec ℤ n} {c : ι → Vec ℤ n} {s t : Finset ι}

/-- A subcollection of the original circuits is itself a conformal sum. -/
theorem conformal_term (hc : ∀ i ∈ s, Ports.Within (c i) z) {i : ι} (hi : i ∈ s) :
    Ports.Within (c i) (∑ k ∈ s, c k) := by
  classical
  simpa using Ports.conformal_subsum hc (singleton_subset_iff.mpr hi)

end

section
variable {n k L : ℕ} {U : AddSubgroup (Vec ℤ n)} {h z : Vec ℤ n}
variable {v : Fin k → Vec ℤ n}

structure Atom (U : AddSubgroup (Vec ℤ n)) (h : Vec ℤ n) : Prop where
  mem : h ∈ U
  ne : h ≠ 0
  minimal : ∀ z ∈ U, Ports.Within z h → z ≠ 0 → z = h

structure Parts (U : AddSubgroup (Vec ℤ n)) (h : Vec ℤ n) (v : Fin k → Vec ℤ n) : Prop where
  total : (∑ i, v i) = h
  mem : ∀ i, v i ∈ U
  sign : ∀ i, Ports.Within (v i) h

def unit (x : Vec ℤ n) : ℕ := if x = 0 then 0 else 1

def terms (v : Fin k → Vec ℤ n) := ∑ i, unit (v i)

def Budget (U : AddSubgroup (Vec ℤ n)) (h : Vec ℤ n) (L : ℕ) : Prop :=
  ∀ k (v : Fin k → Vec ℤ n), Parts U h v → terms v ≤ L

def Atomic (U : AddSubgroup (Vec ℤ n)) (v : Fin k → Vec ℤ n) : Prop :=
  ∀ i, v i ≠ 0 → Atom U (v i)

theorem add_weight (hv : Parts U h v) : (∑ i, weight (v i) univ) = weight h univ := by
  unfold weight
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have he : (∑ i, v i j) = h j := by rw [← Finset.sum_apply, hv.total]
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_sum, Int.natCast_natAbs]
  rcases le_total 0 (h j) with hj | hj
  · rw [abs_of_nonneg hj, ← he]
    exact sum_congr rfl fun i _ ↦ abs_of_nonneg (by have := hv.sign i j; omega)
  rw [abs_of_nonpos hj, ← he, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ abs_of_nonpos (by have := hv.sign i j; omega)

theorem unit_le (x : Vec ℤ n) : unit x ≤ weight x univ := by
  unfold unit
  split
  · exact Nat.zero_le _
  next hn =>
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    exact le_trans (show 1 ≤ (x j).natAbs by simp only [Pi.zero_apply] at hj; omega)
      (single_le_sum (f := fun i ↦ (x i).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ j))

theorem Parts.le (hv : Parts U h v) : terms v ≤ weight h univ :=
  (sum_le_sum fun i _ ↦ unit_le (v i)).trans_eq (add_weight hv)

theorem reaches (hh : h ∈ U) : ∃ (k : ℕ) (v : Fin k → Vec ℤ n),
    Parts U h v ∧ Budget U h (terms v) := by
  classical
  let P := fun l ↦ ∃ (k : ℕ) (v : Fin k → Vec ℤ n), Parts U h v ∧ terms v = l
  obtain ⟨l, hl⟩ : ∃ l, P l :=
    ⟨_, 1, fun _ ↦ h, ⟨by simp, fun _ ↦ hh, fun _ j ↦ by omega⟩, rfl⟩
  have hm (l) (hl : P l) : l ≤ weight h univ := by
    obtain ⟨k, v, hv, rfl⟩ := hl
    exact hv.le
  obtain ⟨k, v, hv, he⟩ := Nat.findGreatest_spec (hm _ hl) hl
  refine ⟨k, v, hv, fun j w hw ↦ ?_⟩
  rw [he]
  exact Nat.le_findGreatest hw.le ⟨j, w, hw, rfl⟩

theorem Parts.atomic (hv : Parts U h v) (hb : Budget U h (terms v)) : Atomic U v := by
  intro i hi
  refine ⟨hv.mem i, hi, fun z hz hc hn ↦ ?_⟩
  by_contra he
  let y := Function.update v i (v i - z)
  let u : Fin (k + 1) → Vec ℤ n := Fin.cons z y
  have hu : Parts U h u := by
    constructor
    · unfold u
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp_rw [Fin.cons_succ]
      unfold y
      rw [← hv.total, sum_update_of_mem (mem_univ i),
        ← add_assoc, add_sub_cancel, ← add_sum_erase _ _ (mem_univ i)]
      simp [sdiff_singleton_eq_erase]
    · refine Fin.cases hz fun j ↦ ?_
      simp only [u, Fin.cons_succ, y, Function.update_apply]
      split
      · exact U.sub_mem (hv.mem i) hz
      exact hv.mem _
    · refine Fin.cases (fun j ↦ ?_) fun a j ↦ ?_
      · have h1 := hc j
        have h2 := hv.sign i j
        simp only [u, Fin.cons_zero]
        omega
      simp only [u, Fin.cons_succ, y, Function.update_apply]
      split
      · have h1 := hc j
        have h2 := hv.sign i j
        simp only [Pi.sub_apply]
        omega
      exact hv.sign _ _
  have hle := hb _ u hu
  have heq : ∀ j, unit (y j) = unit (v j) := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [y, unit, hi, sub_ne_zero.mpr (Ne.symm he)]
    simp [y, hj]
  simp [terms, u, Fin.sum_univ_succ, heq, show unit z = 1 from ite_eq_right hn] at hle

theorem decomposition (hh : h ∈ U) :
    ∃ (k : ℕ) (v : Fin k → Vec ℤ n), Parts U h v ∧ Atomic U v := by
  obtain ⟨k, v, hv, hb⟩ := reaches hh
  exact ⟨k, v, hv, hv.atomic hb⟩

theorem Atom.budget (ha : Atom U h) : Budget U h 1 := by
  intro k v hv
  have he (i) : unit (v i) • h = v i := by
    by_cases hi : v i = 0
    · simp [unit, hi]
    rw [show unit (v i) = 1 from ite_eq_right hi, one_smul]
    exact (ha.minimal _ (hv.mem i) (hv.sign i) hi).symm
  have hm : terms v • h = h := by rw [terms, sum_smul]; simp_rw [he]; exact hv.total
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha.ne
  have hh := congrFun hm j
  simp only [Pi.smul_apply, nsmul_eq_mul] at hh
  have hk := mul_right_cancel₀ (show h j ≠ 0 from hj) (hh.trans (one_mul _).symm)
  omega

end

section
variable {n k A L : ℕ} {U : AddSubgroup (Vec ℤ n)} {w h z : Vec ℤ n}
variable {v : Fin k → Vec ℤ n}

def Gain (U : AddSubgroup (Vec ℤ n)) (w : Vec ℤ n) (A : ℕ) : Prop :=
  ∀ h, Atom U h → |w ⬝ᵥ h| ≤ A

theorem Budget.sub (hb : Budget U h L) (hh : h ∈ U)
    (hz : z ∈ U) (hc : Ports.Within z h) : Budget U z L := by
  intro k v hv
  let u : Fin (k+1) → Vec ℤ n := Fin.cons (h - z) v
  have hu : Parts U h u := by
    refine ⟨?_, Fin.cases (U.sub_mem hh hz) hv.mem, ?_⟩
    · simp [u, Fin.sum_univ_succ, hv.total]
    refine Fin.cases (fun i ↦ ?_) fun j i ↦ ?_
    · have hi := hc i
      simp only [u, Fin.cons_zero, Pi.sub_apply]
      omega
    have ha := hv.sign j i
    have hi := hc i
    simp only [u, Fin.cons_succ]
    omega
  refine le_trans ?_ (hb _ u hu)
  simp [terms, u, Fin.sum_univ_succ]

theorem Gain.bound (hg : Gain U w A) (hb : Budget U h L) (hh : h ∈ U)
    (hz : z ∈ U) (hc : Ports.Within z h) : |w ⬝ᵥ z| ≤ ((A * L : ℕ) : ℤ) := by
  obtain ⟨k, v, hv, ha⟩ := decomposition hz
  have ht := hb.sub hh hz hc _ _ hv
  rw [← hv.total, dotProduct_sum]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (Int.ofNat_le.mpr (Nat.mul_le_mul_left A ht)))
  rw [terms, mul_sum, Nat.cast_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : v i = 0
  · simp [hi, unit]
  simpa [unit, hi] using hg _ (ha i hi)

theorem block_terms (hv : Parts U h v) (S : Finset (Fin k)) (hs : S.card ≤ L) :
    (∑ i ∈ S, unit (v i)) ≤ L * unit (∑ i ∈ S, v i) := by
  by_cases he : (∑ i ∈ S, v i) = 0
  · have hz (i) (hi : i ∈ S) : v i = 0 := by
      have hc := conformal_term (c := v) (s := S) (fun j _ ↦ hv.sign j) hi
      rw [he] at hc
      ext j
      have := hc j
      simp only [Pi.zero_apply] at this ⊢
      omega
    rw [sum_eq_zero (fun i hi ↦ by simp [hz i hi, unit])]
    exact Nat.zero_le _
  rw [show unit (∑ i ∈ S, v i) = 1 from ite_eq_right he, mul_one]
  exact (sum_le_card_nsmul S _ 1 (by intro i _; unfold unit; split <;> omega)).trans (by simpa)

/-- Pull a length bound back through one extra equation. -/
theorem Gain.earlier (hg : Gain U w A) (hh : h ∈ U ⊓ (rowMap w).ker)
    (hb : Budget (U ⊓ (rowMap w).ker) h L) : Budget U h ((2 * A + 1) * L) := by
  obtain ⟨k, v, hv, hm⟩ := reaches (show h ∈ U from hh.1)
  have ha := hv.atomic hm
  have he : (∑ i, rowMap w (v i)) = 0 := by
    rw [← map_sum, hv.total]
    exact hh.2
  have hl (i : Fin k) (_ : i ∈ univ) : |rowMap w (v i)| ≤ (A : ℤ) := by
    by_cases hi : v i = 0
    · simp [hi]
    rw [evaluate_int]
    exact hg _ (ha i hi)
  obtain ⟨b⟩ := Balance.integer_blocks hl
  let u : Fin b.count → Vec ℤ n := fun j ↦ ∑ i ∈ b.block j, v i
  have hu : Parts (U ⊓ (rowMap w).ker) h u := by
    refine ⟨(b.sum_of_zero he v).trans hv.total, fun j ↦ ?_, fun j ↦ ?_⟩
    · refine ⟨U.sum_mem (fun i _ ↦ hv.mem i), AddMonoidHom.mem_ker.mpr ?_⟩
      unfold u
      rw [map_sum]
      exact b.zero j
    rw [← hv.total]
    exact Ports.conformal_subsum (fun i _ ↦ hv.sign i) (b.sub j)
  intro l t ht
  refine (hm l t ht).trans (le_trans ?_ (Nat.mul_le_mul_left _ (hb _ u hu)))
  rw [terms, terms, ← b.sum_of_zero he (fun i ↦ unit (v i)), mul_sum]
  exact sum_le_sum fun j _ ↦ block_terms hv _ (b.small j)

end

end GroupOptimization.GroupConstrainedIP.Stages
