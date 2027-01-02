import GroupOptimization.DeltaModularIP.GraphicHostReduction.FirstConfigurationHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

variable (b : Block)

private def firstConfiguration_aux_tag (i : Fin (firstConfiguration_aux_n b)) :
    Fin b.size ⊕ Finset (Fin b.m) :=
  Sum.map id (fun k : Fin (b.m * b.m) ↦ { (finProdFinEquiv.symm k).1,
    (finProdFinEquiv.symm k).2 }) (finSumFinEquiv.symm i)

private theorem firstConfiguration_aux_cases (c : Fin (firstConfiguration_aux_n b)) :
    (∃ i, c = firstConfiguration_aux_old b i) ∨ ∃ i j, c = firstConfiguration_aux_edge b i j := by
  obtain ⟨i|k,rfl⟩ := (finSumFinEquiv : Fin b.size ⊕ Fin (b.m * b.m) ≃
    Fin (firstConfiguration_aux_n b)).surjective c
  · exact Or.inl ⟨i,rfl⟩
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin b.m × Fin b.m ≃ Fin (b.m * b.m)).surjective k
  exact Or.inr ⟨i,j,rfl⟩

private theorem firstConfiguration_aux_count :
    (firstConfiguration_aux_H b).h ≤ b.size + b.m.choose 2 := by
  let C := firstConfiguration_aux_C b
  let S := firstConfiguration_aux_keep C
  let tag := firstConfiguration_aux_tag b
  have he (i j) : tag (firstConfiguration_aux_edge b i j) = .inr {i,j} := by
    unfold tag firstConfiguration_aux_tag firstConfiguration_aux_edge
    rw [Equiv.symm_apply_apply,Sum.map_inr,Equiv.symm_apply_apply]
  have ho (i) : tag (firstConfiguration_aux_old b i) = .inl i := by
    simp [tag,firstConfiguration_aux_tag,firstConfiguration_aux_old]
  have neg (i j) : C.col (firstConfiguration_aux_edge b i j) =
      -C.col (firstConfiguration_aux_edge b j i) := by
    have h : difference i j = -difference j i := Subtype.ext (neg_sub _ _).symm
    have e : (overQ C).col (firstConfiguration_aux_edge b i j) =
        -(overQ C).col (firstConfiguration_aux_edge b j i) := by
      rw [firstConfiguration_aux_edge_eq,firstConfiguration_aux_edge_eq,h,map_neg]
    ext k
    apply Int.cast_injective (α := ℚ)
    rw [Pi.neg_apply,Int.cast_neg]
    exact congrFun e k
  let T := (Finset.univ : Finset (Fin b.size)).disjSum
    (Finset.univ.powersetCard 2 : Finset (Finset (Fin b.m)))
  have within : ∀ i ∈ S, tag i ∈ T := by
    intro i hi
    rcases firstConfiguration_aux_cases b i with ⟨i,rfl⟩|⟨i,j,rfl⟩
    · simp [ho,T]
    have hn : i ≠ j := by
      rintro rfl
      apply (Finset.mem_filter.mp hi).2.1.1
      ext k
      have h := congrFun (neg i i) k
      rw [Pi.neg_apply] at h
      change C.col _ k = 0
      omega
    simp [T,he,Finset.mem_powersetCard,Finset.card_pair hn]
  have inj : Set.InjOn tag (S : Set (Fin (firstConfiguration_aux_n b))) := by
    intro x hx y hy eq
    rcases firstConfiguration_aux_cases b x with ⟨i,rfl⟩|⟨i,j,rfl⟩ <;>
      rcases firstConfiguration_aux_cases b y with ⟨k,rfl⟩|⟨k,l,rfl⟩ <;>
      simp only [ho,he,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at eq
    · rw [eq]
    have set : ({i,j} : Set (Fin b.m)) = {k,l} := by
      simpa using congrArg (fun t : Finset (Fin b.m) ↦ (t : Set (Fin b.m))) eq
    rcases Set.pair_eq_pair_iff.mp set with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact firstConfiguration_aux_distinct C hx hy (Or.inr (neg _ _))
  change S.card ≤ _
  have h := Finset.card_le_card_of_injOn tag within inj
  simpa [T,Finset.card_powersetCard] using h

end

/-- Lemma F.3 (First configuration). Given a system and block index, compute in polynomial bit time
a configuration with no new columns, dimension rank Mᵢ + m − 1 and at most |Eᵢ| + binom(m, 2) host
vectors. Each column forms a site with no private rows. `b.S.m` counts all private rows of the
input system and `b.m` counts the selected block's terminals. -/
theorem firstConfiguration :
    ∃ (q : Program) (d e : ℕ), ∀ b : Block,
      BitRun q d e (b.n + b.S.m + b.S.v + b.S.t) (.pair b.S.input (.idx b.i.val)) fun out ↦
        ∃ K : Configuration b, out = K.encode ∧ K.newCols = 0 ∧
          K.H.d = (overQ b.M).rank + b.m - 1 ∧ K.H.h ≤ b.size + b.m.choose 2 ∧
          ∀ j, (K.site j).r = 0 ∧ (K.site j).F.card = 1 := by
  let N := fun b : Block ↦ b.n + b.S.m + b.S.v + b.S.t
  have words : Time N (fun b ↦ (firstConfiguration_aux_src b).words) := by
    have hn : Time N (fun b ↦ b.n) := Small.base.mono fun b ↦ by unfold N; omega
    have hm : Time N (fun b ↦ b.S.m) := Small.base.mono fun b ↦ by unfold N; omega
    have hv : Time N (fun b ↦ b.S.v) := Small.base.mono fun b ↦ by unfold N; omega
    have ht : Time N (fun b ↦ b.S.t) := Small.base.mono fun b ↦ by unfold N; omega
    refine WordCost.pair (WordCost.pair (hn.add (.const 1)) (WordCost.pair ?_
      (WordCost.pair ?_ (WordCost.vec ht ?_)))) (WordCost.index ht)
    · exact WordCost.vec hm (WordCost.vec (hn.pull Sigma.fst) (.const 1))
    · exact WordCost.vec hv (WordCost.vec (hn.pull Sigma.fst) (.const 1))
    exact WordCost.pair (WordCost.vec (hn.pull Sigma.fst) (.const 1))
      (WordCost.pair (.const 1) (WordCost.vec (hv.pull Sigma.fst) (.const 3)))
  let E : Env Block := ⟨fun _ ↦ silent,N,firstConfiguration_aux_src,
    fun b B ↦ (start (firstConfiguration_aux_src b)).width ≤ B,words,
    Small.budget fun _ _ h ↦ le_trans (le_max_right _ _) h⟩
  have prog := firstConfiguration_aux_program (b := id) (Run.arg E)
  obtain ⟨q,t,run,⟨a,ht⟩,e,hb⟩ := Seed.Integral.simulated (prog.integer fun _ ↦ rfl)
  refine ⟨.code q,a,e,fun b ↦ ⟨t b,_,.code (run b),(Seed.Integral.noCalls (run b)).1,
    ht b (start (firstConfiguration_aux_src b)).width trivial,hb b _ le_rfl,
    firstConfiguration_aux_K b,rfl,rfl,?_,firstConfiguration_aux_count b,
    fun j ↦ ⟨rfl,Finset.card_singleton j⟩⟩⟩
  change (overQ b.M).rank + (b.m - 1) = (overQ b.M).rank + b.m - 1
  have h : 4 ≤ b.m := b.many
  omega

end GroupOptimization.DeltaModularIP
end
