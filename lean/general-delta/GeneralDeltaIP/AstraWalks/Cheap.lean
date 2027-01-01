import GeneralDeltaIP.AstraWalks.Patch

/-! # Certified cheap surviving subgraphs at the specified recurrence -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open GainGraphs Finset GroupConstrainedIP
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {n e t : ℕ}
  {D : GainMultidigraph (Fin n) (Fin e) G} {C : Fin t → SimpleCycle D}
  {w : Fin t → ℝ} {d : Fin e → ℝ} {a : ℝ} {U : Finset (Fin t)}
  {c g : ℕ}

private theorem windows (H : Contacts C U) (h : Supply C w d a)
    {p : ℝ} (hp : 0 ≤ p) (link : Linked C w U p) (hg : Fintype.card G ≤ g)
    (big : 3*(c+1)*(p + 2*tolerance g c + 1) < ∑ i ∈ H.S, w i) :
    Survives D d a g c := by
  let k := tolerance g c
  have kg : c * Fintype.card G < k := by
    rw [mul_comm]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hg)
  have ck : c < k := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ Fintype.card_pos) kg
  let L : ℝ := p + 2*k + 1
  have pos : 0 < L := by unfold L; positivity
  let l (b : Fin (c+1)) : ℝ := 3 * b.val * L
  let window (b) := H.band w (l b) (l b + 3*L)
  have price (b : Fin (c+1)) :
      ∃ S : Finset (Fin e), (∑ u ∈ S, d u) ≤ 3*k*a ∧ ∀ X : Finset (Fin n), X.card ≤ c →
        Disjoint (window b) X → Witness D (H.R.arcs.toFinset ∪ S) X := by
    have high : l b + 3*L ≤ ∑ i ∈ H.S, w i := by
      apply le_trans _ big.le
      have lb : (b.val : ℝ)+1 ≤ c+1 := by exact_mod_cast b.isLt
      change l b + _ ≤ 3*((c : ℝ)+1)*L
      unfold l
      nlinarith
    have z : 0 ≤ l b := by unfold l; positivity
    have wa := H.full h (l b) (l b + L) z (by linarith) (by linarith)
    have wb := H.full h (l b + L) (l b + 2*L) (by linarith) (by linarith) (by linarith)
    have wc := H.full h (l b + 2*L) (l b + 3*L) (by linarith) (by linarith) high
    apply H.patch h link (i := l b+L) (j := l b+2*L) (by linarith)
      (Fintype.equivFin G).symm kg ck
    all_goals unfold L at *; linarith [show (0 : ℝ) ≤ k by positivity]
  choose S hs ok using price
  let Y := univ.biUnion S
  have paid : ∑ j ∈ Y, d j ≤ (c+1)*(3*k*a) := by
    refine (costFamily h.non S univ).trans ((sum_le_sum (fun b _ ↦ hs b)).trans ?_)
    simp
  have sep {i j : Fin (c+1)} (ij : i < j) (x) (hi : x ∈ window i) (hj : x ∈ window j) : False := by
    have lt := (mem_filter.mp hi).2.2
    have le := (mem_filter.mp hj).2.1
    have ij' : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by exact_mod_cast ij
    unfold l at lt le
    nlinarith
  refine ⟨H.R.arcs.toFinset ∪ Y,(costUnion h.non _ Y).trans ?_,fun X hx ↦ ?_⟩
  · obtain ⟨i,eq⟩ := H.mem
    have cheap : (H.R.arcs.map d).sum < a := eq ▸ h.cheap i
    have b := (costList h.non _).trans_lt cheap
    unfold weightBudget
    push_cast
    unfold k at paid
    linarith
  obtain ⟨b,fresh⟩ := survivesOne (fun b v ↦ v ∈ window b)
    (fun i j ne x hi hj ↦ (lt_or_gt_of_ne ne).elim (fun l ↦ sep l x hi hj)
      (fun l ↦ sep l x hj hi)) X (by simpa using Nat.lt_succ_of_le hx)
  obtain ⟨Q,nz,dis,sub⟩ := ok b X hx (disjoint_left.mpr fun {_} h ↦ fresh _ h)
  exact ⟨Q,nz,dis,fun j hj ↦ (union_subset_union_right
    (show S b ⊆ Y from fun _ h ↦ mem_biUnion.mpr ⟨b,mem_univ _,h⟩)) (sub _ hj)⟩

private theorem certify (h : Supply C w d a) (hg : Fintype.card G ≤ g)
    (s : ℕ) (U : Finset (Fin t)) (big : (detourThreshold g c (s+1) : ℝ) ≤ ∑ i ∈ U, w i) :
    Many C U (s+1) ∨ Survives D d a g c := by
  induction s generalizing U with
  | zero =>
    have ne : U.Nonempty := by
      by_contra! emp
      norm_num [emp,detourThreshold] at big
    obtain ⟨i,hi⟩ := ne
    exact .inl ⟨{i},singleton_subset_iff.mpr hi,by simp,by simp⟩
  | succ s ih =>
    let p : ℝ := detourThreshold g c (s+1)
    by_cases link : Linked C w U p
    · let K : ℝ := 3*(c+1)*(p + 2*tolerance g c + 1)
      have enough : ((s+1 : ℕ) : ℝ)*K < ∑ i ∈ U, w i := by
        rw [detourThreshold] at big
        unfold K p
        push_cast at big ⊢
        linarith
      rcases heavy C w K _ U enough (by unfold K p; positivity) with m|⟨H,b⟩
      · exact .inl m
      exact .inr (windows H h (by unfold p; positivity) link hg b)
    unfold Linked at link
    push Not at link
    obtain ⟨A,ha,B,hb,ma,mb,ab⟩ := link
    rcases ih A ma with left|done
    · rcases ih B mb with right|done
      · exact .inl (combineMany ha hb ab left right)
      exact .inr done
    exact .inr done

theorem cheapSubgraph : CheapSubgraph := by
  intro G _ _ n e t D d a C w g c s non pos _ hg _ hs _ each big load
  cases s with
  | zero => omega
  | succ s =>
    exact certify ⟨non,pos,fun i ↦ (each i).1,fun i ↦ (each i).2.1,fun i ↦ (each i).2.2,load⟩
      hg s _ big

end GroupOptimization.GeneralDeltaIP.AstraWalks
