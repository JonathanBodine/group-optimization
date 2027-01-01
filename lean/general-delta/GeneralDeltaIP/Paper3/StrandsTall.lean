import GeneralDeltaIP.Paper3.StrandsCo

/-!
# Contracting small cocircuits and building long spanning ladders
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


variable {q : ℕ}

theorem rank_ext {E : Type} {U V : Rank E} (h : U.rk = V.rk) : U = V := by
  cases U
  cases V
  cases h
  rfl

theorem center_join {E : Type} (U : Rank E) (J B : Set E) :
    center U (J ∪ B) = center (center U J) B := by rw [center_union,Set.union_comm]

section

variable {E : Type} {U : Rank E} {J B H D : Set E}

variable [Fintype E]

/-- A complementary flat in the contraction contains all previously pinned
labels, so the cocircuit avoids those labels and lifts without modification. -/
theorem Cocut.unpin (h : Cocut (center U J) H B) (sub : J ⊆ H) :
    Cocut U H B ∧ B ⊆ H \ J := by
  have flat := h.flat
  rw [Flat,hull_center] at flat
  have avoid : J ⊆ H \ B := Set.subset_union_right.trans
    ((sub_hull U ((H \ B) ∪ J)).trans flat.subset)
  rw [Set.union_eq_self_of_subset_right avoid] at flat
  refine ⟨⟨h.sub,flat,?_⟩,fun i hi ↦ ⟨h.sub hi,fun hj ↦ (avoid hj).2 hi⟩⟩
  have := Height.pinned_rank U avoid
  have := Height.pinned_rank U sub
  have := h.rank
  omega

namespace Pruning

theorem consume {w k m : ℕ} (sub : J ⊆ H) (cut : Cocut (center U J) H B)
    (large : ∀ B, Cocut U H B → w < width q*k * (D ∩ B).ncard)
    (budget : width q*k * (D ∩ (H \ J)).ncard ≤ m * w) :
    width q*k * (D ∩ (H \ (J ∪ B))).ncard + w < m * w := by
  obtain ⟨original,rest⟩ := cut.unpin sub
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (D ∩ (H \ J)) B
  have hit : D ∩ (H \ J) ∩ B = D ∩ B := by
    rw [Set.inter_assoc,Set.inter_eq_right.mpr rest]
  have left : (D ∩ (H \ J)) \ B = D ∩ (H \ (J ∪ B)) := by
    ext i
    simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_union]
    tauto
  rw [hit,left] at count
  rw [← count,Nat.mul_add] at budget
  have := large B original
  omega

theorem half {k : ℕ} (hk : 2 ≤ k) (cut : Cocut (center U J) H B)
    (low : k * rk (center U J) B ≤ rk (center U J) H) :
    rk (center U J) H ≤ 2 * rk (center U (J ∪ B)) H := by
  rw [center_join]
  have := Height.pinned_rank (center U J) cut.sub
  have := (Nat.mul_le_mul_right _ hk).trans low
  omega

end Pruning

theorem coPrune : CoPrune q := by
  intro E _ U F H J D k m w hk sub layer large budget
  induction m generalizing J with
  | zero =>
    refine ⟨J,sub,layer,?_,by simp⟩
    intro B cut
    have := Pruning.consume sub cut large budget
    rw [zero_mul] at this
    exact (Nat.not_lt_zero _ this).elim
  | succ m ih =>
    by_cases heavy : Heavy (center U J) H k
    · refine ⟨J,sub,layer,heavy,?_⟩
      exact Nat.le_mul_of_pos_left _ (by positivity)
    unfold Heavy at heavy
    push Not at heavy
    obtain ⟨B,cut,low⟩ := heavy
    have next := Pruning.consume sub cut large budget
    rw [Nat.succ_mul m w] at next
    have step := Height.pinned_layer layer cut.sub
    rw [← center_join] at step
    obtain ⟨A,inside,top,heavy,rank⟩ :=
      ih (J ∪ B) (Set.union_subset sub cut.sub) step (by omega)
    refine ⟨A,inside,top,heavy,(Pruning.half hk cut low).trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ rank

end

private theorem append_top {E : Type} {U : Rank E} {G : ℕ → Set E} {t b : ℕ}
    {F : Set E} (lad : Ladder U G t) (low : b ≤ rk U (G 0)) (top : Layer U (G t) F) :
    ∃ G' : ℕ → Set E, Ladder U G' (t+1) ∧ b ≤ rk U (G' 0) ∧ G' (t+1) = F := by
  let G' (i : ℕ) := if i ≤ t then G i else F
  have eq (i : ℕ) (hi : i ≤ t) : G' i = G i := ite_eq_left hi
  have last : G' (t+1) = F := ite_eq_right (by omega)
  refine ⟨G',⟨?_,?_⟩,?_,last⟩
  · rw [eq 0 (Nat.zero_le _)]
    exact lad.start
  · intro i hi
    rw [eq i (by omega)]
    by_cases old : i < t
    · rw [eq (i+1) old]
      exact lad.step i old
    have : i = t := by omega
    rw [this,last]
    exact top
  · rw [eq 0 (Nat.zero_le _)]
    exact low

theorem tall_of_layer (h : CoLayer q) : Tall q := by
  intro n k a t hn hk sparse
  induction t with
  | zero =>
    refine ⟨(n+1)^2,?_⟩
    intro E _ U F _ flat _ rank
    refine ⟨∅,Set.empty_subset _,fun _ ↦ F,?_⟩
    have eq : center U ∅ = U := rank_ext (center_empty U)
    rw [eq]
    exact ⟨⟨flat,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩,rank,rfl⟩
  | succ t ih =>
    obtain ⟨r,ih⟩ := ih
    refine ⟨k * (1 + 2 ^ (width q*a*k) * r) + 1,?_⟩
    intro E _ U F omitBoth flat heavy rank
    obtain ⟨J,H,sub,step,next,estimate⟩ := h n a k hn hk U F omitBoth flat
      (sparse U omitBoth F) (by omega) heavy
    have large : r ≤ rk (center U J) H := by
      by_contra! small
      have le := Nat.mul_le_mul_left k
        (Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ (width q*a*k)) small.le) 1)
      exact (Nat.not_succ_le_self _) (rank.trans (estimate.trans le))
    obtain ⟨I,inside,G,lad,low,top⟩ := ih (center U J) H
      (omitBoth.pin J) step.low next large
    have eq : center U (J ∪ I) = center (center U J) I := center_join _ _ _
    refine ⟨J ∪ I,(Set.union_subset sub inside).trans step.sub,?_⟩
    rw [eq]
    exact append_top lad low (by rw [top]; exact Height.pinned_layer step inside)

theorem coLayer : CoLayer q := by
  intro n a k _ hk E _ U F excluded flat dens pos heavy
  obtain ⟨D,rep⟩ := simplifies U
  obtain ⟨C,hC,minimal⟩ := Set.exists_min_image {C | Cocut U F C}
    (fun C ↦ (D ∩ C).ncard) (Set.toFinite _) (cocut_exists flat pos)
  have best : Lightest U F C D := ⟨hC,minimal⟩
  let H := F \ C
  obtain ⟨rank,J,sub,layer,base⟩ := coStart U F C D k flat rep best heavy
  have high := heavy C hC
  have large (B) (cut : Cocut U H B) : rk U F < width q * k * (D ∩ B).ncard := by
    refine high.trans_le ?_
    rw [mul_comm (width q) k,mul_assoc]
    exact Nat.mul_le_mul_left _ (rank.trans (co_width excluded flat best cut))
  have budget : width q*k * (D ∩ (H \ J)).ncard ≤ width q*a*k * rk U F := by
    have count := Set.ncard_le_ncard (show D ∩ (H \ J) ⊆ D ∩ F from fun _ h ↦ ⟨h.1,h.2.1.1⟩)
    rw [reps_in_flat rep flat] at count
    refine (Nat.mul_le_mul_left _ (count.trans dens)).trans_eq ?_
    ring
  obtain ⟨A,hA,step,highA,bound⟩ := coPrune (q := q) U F H J D k _ _ hk sub layer large budget
  refine ⟨A,H,hA,step,highA,high.le.trans (Nat.mul_le_mul_left k ?_)⟩
  rw [← base,layer.rise,add_comm]
  exact Nat.add_le_add le_rfl bound

theorem tall : Tall q := tall_of_layer coLayer

theorem smallCocircuit : SmallCocircuit q := by
  intro n k hn hk
  obtain ⟨a,_,bound⟩ := density (q := q) n hn
  obtain ⟨r,step⟩ := tall n k a ((q+2) ^ ((n+1)^2) + 1) hn hk bound
  refine ⟨r,?_⟩
  intro E _ U F excluded flat big
  by_contra! heavy
  obtain ⟨J,_,G,lad,h,_⟩ := step U F excluded flat heavy big
  exact (Nat.not_succ_le_self _) (layerBound n _ G _ (excluded.pin J) lad h)

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
