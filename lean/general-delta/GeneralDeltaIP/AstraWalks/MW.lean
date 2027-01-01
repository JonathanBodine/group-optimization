import GeneralDeltaIP.AstraWalks.Test
import GeneralDeltaIP.AstraWalks.GrowthMW

/-! # The multiplicative-weights trace with at most four times the scaled order rounds -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.MW

open GainGraphs Finset testForFixedSubgroup_aux_Rows
open scoped Classical

variable {n e t B : ℕ} {G : Type} [AddCommGroup G]
  {D : GainMultidigraph (Fin n) (Fin e) G} {d : Fin e → ℚ} {a : ℚ}

private theorem length_nonneg {u : Fin n → ℚ} (h : 0 ≤ u) (B : ℕ) : 0 ≤ lengths B u :=
  fun x ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _) (h x)) (sum_nonneg fun _ _ ↦ h _)

omit [AddCommGroup G] in
private theorem graph_nonneg {u : Fin n → ℚ} (hd : 0 ≤ d) (ha : 0 < a) (hu : 0 ≤ u) :
    0 ≤ Toll.arcLength D d a (lengths B u) :=
  fun _ ↦ add_nonneg (div_nonneg (hd _) ha.le) (length_nonneg hu _ _)

private theorem sums {u : Fin n → ℚ} (hn : 0 < n) (hu : ∀ x, 0 < u x) : 0 < ∑ x, u x :=
  sum_pos (fun i _ ↦ hu i) ⟨⟨0,hn⟩,mem_univ _⟩

private theorem pay (hd : 0 ≤ d) (ha : 0 < a) (hn : 0 < n)
    {u : Fin n → ℚ} (hu : ∀ x, 0 < u x) {C : SimpleCycle D}
    (test : Test D (Toll.arcLength D d a (lengths B u)) (some C)) :
    (C.gain ≠ 0 ∧ (C.arcs.map d).sum < a) ∧
      B * ∑ v ∈ C.verts, u v ≤ ∑ v, u v := by
  obtain ⟨nz,lt⟩ := testCost (graph_nonneg hd ha (fun v ↦ (hu v).le)) test
  have eq (l : List (Fin e)) : (l.map (Toll.arcLength D d a (lengths B u))).sum =
      (l.map d).sum / a + ((l.map D.head).map (lengths B u)).sum := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons,List.sum_cons,ih,Toll.arcLength,add_div]
      ring
  rw [eq,testForFixedSubgroup_aux_toll_sum] at lt
  have pos : 0 ≤ ∑ v ∈ C.verts, lengths B u v :=
    sum_nonneg fun _ _ ↦ length_nonneg (fun i ↦ (hu i).le) B _
  refine ⟨⟨nz,?_⟩,?_⟩
  · apply (div_lt_one ha).mp
    linarith
  have b : ∑ v ∈ C.verts, lengths B u v ≤ 1 := by
    linarith [div_nonneg (Toll.sum_nonneg (fun v ↦ hd v) C.arcs) ha.le]
  simp only [lengths,← sum_div,← mul_sum] at b
  exact (div_le_one (sums hn hu)).mp b

private def Trace (D : GainMultidigraph (Fin n) (Fin e) G) (d : Fin e → ℚ) (a : ℚ) (B : ℕ)
    (C : Fin t → SimpleCycle D) (u : ℕ → Fin n → ℚ) :=
  ∀ i : Fin t, Test D (Toll.arcLength D d a (lengths B (u i))) (some (C i)) ∧
    u (i.val+1) = doubleOn (u i) (C i).verts

private theorem loop [Fintype G] (D : GainMultidigraph (Fin n) (Fin e) G)
    (hd : 0 ≤ d) (ha : 0 < a) (hn : 0 < n) (B T : ℕ) :
    ∃ t ≤ T, ∃ (C : Fin t → SimpleCycle D) (u : ℕ → Fin n → ℚ),
      u 0 = 1 ∧ Trace D d a B C u ∧ (∀ i ≤ t, ∀ v, 0 < u i v) ∧
      ((Toll.ChargesWalks D d a B ⊥ (lengths B (u t)) ∧ t < T ∧
        Test D (Toll.arcLength D d a (lengths B (u t))) none) ∨ t = T) := by
  induction T with
  | zero =>
    exact ⟨0,le_rfl,Fin.elim0,fun _ ↦ 1,rfl,fun i ↦ Fin.elim0 i,
      fun _ _ _ ↦ one_pos,.inr rfl⟩
  | succ T ih =>
    obtain ⟨t,le,C,u,init,run,pos,done|rfl⟩ := ih
    · exact ⟨t,le.trans (Nat.le_succ _),C,u,init,run,pos,.inl ⟨done.1,
        done.2.1.trans (Nat.lt_succ_self _),done.2.2⟩⟩
    have nn : 0 ≤ u t := fun i ↦ (pos t le_rfl i).le
    rcases runTest D (graph_nonneg (D := D) (B := B) hd ha nn) with ⟨test,ok⟩|⟨Q,test⟩
    · refine ⟨t,Nat.le_succ _,C,u,init,run,pos,.inl ⟨⟨⟨length_nonneg nn B,?_⟩,ok⟩,
        Nat.lt_succ_self _,test⟩⟩
      simp only [lengths,← sum_div,← mul_sum,mul_div_cancel_right₀ _ (sums hn (pos _ le_rfl)).ne',
        le_refl]
    let v (i : ℕ) := if i = t+1 then doubleOn (u t) Q.verts else u i
    have before (i) (h : i ≤ t) : v i = u i := ite_eq_right (by omega)
    have last : v (t+1) = doubleOn (u t) Q.verts := ite_eq_left rfl
    refine ⟨t+1,le_rfl,Fin.snoc C Q,v,(before _ (Nat.zero_le _)).trans init,?_,?_,.inr rfl⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa [Fin.snoc_last,last,before] using And.intro test last
      | cast i =>
        simp only [Fin.snoc_castSucc,Fin.val_castSucc,before i i.isLt.le,before (i.val+1) i.isLt]
        exact run i
    intro i hi x
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · rw [last]
      unfold doubleOn
      split <;> linarith [pos t le_rfl x]
    rw [before i (by omega)]
    exact pos i (by omega) _

theorem multiplicative : Multiplicative := by
  intro G _ _ n e D d a P hd ha hp
  by_cases hn : 0 < n
  · obtain ⟨t,le,C,u,init,run,pos,ok⟩ := loop D hd ha hn (4*P) (4*P*n)
    refine ⟨t,le,C,u,init,run,?_⟩
    rcases ok with done|eq
    · exact .inl ⟨done.1,.inr done.2⟩
    have h (i : Fin t) := pay hd ha hn (pos i i.isLt.le) (run i).1
    exact .inr ⟨eq,fun i ↦ (h i).1,frequency hp eq init (fun i ↦ (run i).2) (fun i ↦ (h i).2)⟩
  have emp : IsEmpty (Fin n) := ⟨fun v ↦ hn (Nat.zero_lt_of_lt v.isLt)⟩
  refine ⟨0,Nat.zero_le _,Fin.elim0,fun _ ↦ 1,rfl,fun i ↦ Fin.elim0 i,
    .inl ⟨⟨⟨isEmptyElim,by simp⟩,fun W ↦ isEmptyElim W.start⟩,.inl (by omega)⟩⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.MW
