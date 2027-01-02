import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.BlockingSmallMinimalCutsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut
open private GainGraphs.independent_column_selection from GroupOptimization.EP.CharacterCut

section

variable [Fintype J] (D : Network I J)

private theorem blockingSmallMinimalCuts_aux_side (T : Set I) (C : Set J) (h : D.IsCut T C) :
    ∃ F, D.SourceSide T F ∧ D.cap F ≤ C.ncard := by
  let F := {v | D.Reaches C v}
  refine ⟨F,⟨Relation.ReflTransGen.refl,Set.disjoint_left.mpr (fun v hv ht ↦ h.2 v ht hv)⟩,?_⟩
  have sub : (blockingSmallMinimalCuts_aux_rim D F : Set J) ⊆ C := by
    intro e he
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp he).2
    by_contra hn
    exact b (Relation.ReflTransGen.tail a ⟨e,hn,rfl,rfl⟩)
  rw [blockingSmallMinimalCuts_aux_cap,Finset.sum_congr rfl
    (fun i hi ↦ h.1 i (sub hi)),Finset.sum_const,nsmul_eq_mul,mul_one]
  exact ENat.natCast_le_natCast.mpr (by simpa using Set.ncard_le_ncard sub)

private theorem blockingSmallMinimalCuts_aux_submod (F A : Set I) :
    D.cap (F ∩ A) + D.cap (F ∪ A) ≤ D.cap F + D.cap A := by
  unfold Network.cap
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  by_cases a : D.tail e ∈ F <;> by_cases b : D.tail e ∈ A <;>
    by_cases c : D.head e ∈ F <;> by_cases d : D.head e ∈ A <;> simp [a,b,c,d]

private theorem blockingSmallMinimalCuts_aux_least [Fintype I] (T : Set I) (b : ℕ)
    (some : ∃ F, D.SourceSide T F ∧ D.cap F ≤ b) :
    ∃ F, D.SourceSide T F ∧ D.cap F ≤ b ∧
      ∀ A, D.SourceSide T A → D.cap A ≤ D.cap F → F ⊆ A := by
  obtain ⟨X,hX,small⟩ := some
  obtain ⟨M,hm,low⟩ := Set.exists_min_image {F | D.SourceSide T F} D.cap
    (Set.toFinite _) ⟨X,hX⟩
  obtain ⟨F,⟨hs,hf⟩,least⟩ := Set.exists_min_image {F | D.SourceSide T F ∧ D.cap F ≤ D.cap M}
    Set.ncard (Set.toFinite _) ⟨M,hm,le_rfl⟩
  have ub := hf.trans ((low X hX).trans small)
  refine ⟨F,hs,ub,?_⟩
  intro A ha lim
  have hi : D.SourceSide T (F ∩ A) :=
    ⟨⟨hs.1,ha.1⟩,hs.2.mono_left Set.inter_subset_left⟩
  have hu : D.SourceSide T (F ∪ A) :=
    ⟨Or.inl hs.1,Set.disjoint_union_left.mpr ⟨hs.2,ha.2⟩⟩
  have le : D.cap (F ∩ A) ≤ D.cap F := by
    apply (ENat.add_le_add_iff_right (lt_of_le_of_lt ub (ENat.natCast_lt_top _)).ne).mp
    exact (add_le_add_right (hf.trans (low _ hu)) _).trans
      ((blockingSmallMinimalCuts_aux_submod D _ _).trans (add_le_add_right lim _))
  have eq := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
    (least (F ∩ A) ⟨hi,le.trans hf⟩)
  exact eq ▸ (Set.inter_subset_right (s := F) (t := A))

private theorem blockingSmallMinimalCuts_aux_escape (T F : Set I) (hs : D.SourceSide T F)
    (C : Set J) (min : Minimal (D.IsCut T) C) (e : J) (he : e ∈ C) (inside : D.head e ∈ F) :
    ∃ a ∈ blockingSmallMinimalCuts_aux_rim D F, Minimal (D.IsCut (insert (D.tail a) T)) C := by
  by_contra! no
  have access (a) (ha : a ∈ blockingSmallMinimalCuts_aux_rim D F) : D.Reaches C (D.tail a) := by
    by_contra bad
    apply no a ha
    refine ⟨⟨min.1.1,?_⟩,fun Y hy sub ↦ min.2 ⟨hy.1,fun v hv ↦ hy.2 v (Or.inr hv)⟩ sub⟩
    rintro v (rfl|h)
    · exact bad
    exact min.1.2 v h
  have smaller : D.IsCut T (C \ {e}) := by
    refine ⟨fun a ha ↦ min.1.1 _ ha.1,?_⟩
    intro v hv reach
    have stay : ∀ u, D.Reaches (C \ {e}) u → u ∈ F ∨ D.Reaches C u := by
      intro u h
      induction h with
      | refl => exact Or.inl hs.1
      | @tail u v _ edge ih =>
        obtain ⟨a,ha,rfl,rfl⟩ := edge
        by_cases mem : D.head a ∈ F
        · exact Or.inl mem
        have ne : a ≠ e := fun eq ↦ mem (eq.symm ▸ inside)
        have out : a ∉ C := fun h ↦ ha ⟨h,ne⟩
        exact Or.inr (Relation.ReflTransGen.tail
          (ih.elim (fun h ↦ access a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,mem⟩)) id)
          ⟨a,out,rfl,rfl⟩)
    exact (stay v reach).elim (fun h ↦ Set.disjoint_left.mp hs.2 h hv) (min.1.2 v hv)
  exact (min.2 smaller Set.sdiff_subset he).2 rfl

private theorem blockingSmallMinimalCuts_aux_rec [Fintype I] (b n : ℕ) (T : Set I)
    (lower : ∀ F, D.SourceSide T F → D.cap F ≤ b → b < (D.cap F).toNat + n) :
    ∃ O : Finset J, O.card ≤ ∑ k ∈ Finset.range n, b ^ (k+1) ∧
      (∀ e ∈ O, D.capacity e = 1) ∧
      ∀ C : Set J, Minimal (D.IsCut T) C → C.ncard ≤ b →
        ∀ e ∈ C, e ∈ O ∨ ¬ D.Reaches O (D.tail e) := by
  induction n generalizing T with
  | zero =>
    refine ⟨∅,by simp,by simp,?_⟩
    intro C min size
    obtain ⟨F,hs,hf⟩ := blockingSmallMinimalCuts_aux_side D T C min.1
    have small := hf.trans (ENat.natCast_le_natCast.mpr size)
    have lim := ENat.toNat_le_toNat small (ENat.natCast_ne_top b)
    rw [ENat.toNat_natCast] at lim
    exact False.elim ((lower F hs small).not_ge lim)
  | succ n ih =>
    by_cases some : ∃ F, D.SourceSide T F ∧ D.cap F ≤ b
    case neg =>
      refine ⟨∅,by simp,by simp,?_⟩
      intro C min size
      obtain ⟨F,hs,hf⟩ := blockingSmallMinimalCuts_aux_side D T C min.1
      exact False.elim (some ⟨F,hs,hf.trans (ENat.natCast_le_natCast.mpr size)⟩)
    obtain ⟨F,hs,small,least⟩ := blockingSmallMinimalCuts_aux_least D T b some
    let B := blockingSmallMinimalCuts_aux_rim D F
    have cost : ∑ e ∈ B, D.capacity e ≤ b := (blockingSmallMinimalCuts_aux_cap D F) ▸ small
    have unit (e) (he : e ∈ B) : D.capacity e = 1 := by
      have le : D.capacity e ≤ b :=
        (Finset.single_le_sum (f := D.capacity) (fun _ _ ↦ bot_le) he).trans cost
      exact (D.allowed e).resolve_right (lt_of_le_of_lt le (ENat.natCast_lt_top b)).ne
    have card : B.card ≤ b := by
      rw [Finset.sum_congr rfl unit,Finset.sum_const,nsmul_eq_mul,mul_one] at cost
      exact ENat.natCast_le_natCast.mp cost
    have grow (e) (he : e ∈ B) (A) (ha : D.SourceSide (insert (D.tail e) T) A)
        (size : D.cap A ≤ b) : b < (D.cap A).toNat + n := by
      have lt : D.cap F < D.cap A := by
        by_contra! le
        exact Set.disjoint_left.mp ha.2 (least A
          ⟨ha.1,ha.2.mono_right (Set.subset_insert ..)⟩ le (Finset.mem_filter.mp he).2.1)
          (Set.mem_insert _ _)
      have lt' : (D.cap F).toNat < (D.cap A).toNat := by
        apply ENat.natCast_lt_natCast.mp
        rw [ENat.natCast_toNat (lt_of_le_of_lt small (ENat.natCast_lt_top b)).ne,
            ENat.natCast_toNat (lt_of_le_of_lt size (ENat.natCast_lt_top b)).ne]
        exact lt
      have := lower F hs small
      omega
    choose! Y bounds ones shields using fun e he ↦ ih _ (grow e he)
    let O := B ∪ B.biUnion Y
    refine ⟨O,?_,?_,?_⟩
    · apply (Finset.card_union_le _ _).trans
      have bound := (Finset.card_biUnion_le (s := B) (t := Y)).trans (Finset.sum_le_sum bounds)
      rw [Finset.sum_const,smul_eq_mul] at bound
      rw [Finset.sum_range_succ',pow_one,add_comm _ b]
      simp_rw [pow_succ _ (_ + 1),← Finset.sum_mul]
      exact Nat.add_le_add card (bound.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ card))
    · intro e he
      rcases Finset.mem_union.mp he with h|h
      · exact unit _ h
      obtain ⟨i,hi,hy⟩ := Finset.mem_biUnion.mp h
      exact ones i hi e hy
    · intro C min size e he
      refine or_iff_not_imp_left.mpr fun out re ↦ ?_
      have stays (v) (hr : D.Reaches O v) : v ∈ F := by
        induction hr with
        | refl => exact hs.1
        | tail _ edge ih =>
          obtain ⟨a,ha,rfl,rfl⟩ := edge
          by_contra hn
          exact ha (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ih,hn⟩))
      have inside : D.head e ∈ F := by
        by_contra hn
        exact out (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,stays _ re,hn⟩))
      obtain ⟨a,ha,m⟩ := blockingSmallMinimalCuts_aux_escape D T F hs C min e he inside
      have sub : Y a ⊆ O :=
        (Finset.subset_biUnion_of_mem Y ha).trans Finset.subset_union_right
      apply (shields a ha C m size e he).resolve_left (fun h ↦ out (sub h))
      refine Relation.ReflTransGen.mono ?_ _ _ re
      rintro _ _ ⟨i,h,hi⟩
      exact ⟨i,fun h' ↦ h (sub h'),hi⟩

end

/-- Lemma I.16 (Blocking small minimal cuts). A bounded set of unit arcs
contains each arc of each small inclusion-minimal cut or blocks access to
its tail. The set is empty if the minimum capacity exceeds b. -/
theorem blockingSmallMinimalCuts [Fintype I] [Fintype J] (D : Network I J)
    (T₀ : Set I) (hT : D.r ∉ T₀) (b : ℕ) :
    ∃ O : Set J, O.ncard ≤ D.blockingBound T₀ b ∧ (∀ e ∈ O, D.capacity e = 1) ∧
      ∀ «Σ» : Set J, Minimal (D.IsCut T₀) «Σ» → «Σ».ncard ≤ b →
        ∀ e ∈ «Σ», e ∈ O ∨ ¬ D.Reaches O (D.tail e) := by
  let n := if D.mc T₀ ≤ b then b - (D.mc T₀).toNat + 1 else 0
  have lower (F) (hs : D.SourceSide T₀ F) (size : D.cap F ≤ b) : b < (D.cap F).toNat + n := by
    have le : D.mc T₀ ≤ D.cap F := iInf_le_of_le F (iInf_le _ hs)
    have num := ENat.toNat_le_toNat le (lt_of_le_of_lt size (ENat.natCast_lt_top _)).ne
    dsimp [n]
    rw [ite_eq_left (le.trans size)]
    omega
  obtain ⟨O,size,units,out⟩ := blockingSmallMinimalCuts_aux_rec D b n T₀ lower
  refine ⟨O,?_,units,out⟩
  rw [Set.ncard_coe_finset]
  exact size.trans_eq (by unfold n Network.blockingBound; split <;> simp)

end GroupOptimization.DeltaModularIP.Cut
end
