import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.DisjointWitnessesHelpers
import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.ParallelChainsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

variable {V E : Type}

open Cutwidth

variable [Fintype V] [Fintype E]

open Finset

variable [DecidableEq V]

variable {H' : SignedGraph V E} {a q b : ℕ}

open Shared.Flow GainGraphs
open private Shared.Flow.Equality.telescope from GroupOptimization.DeltaModularIP.Shared.Flow.Equality

variable {C : (underlying H').ConnectedComponent}

variable {C : (underlying H').ConnectedComponent}

open private GainGraphs.duplicate_tails from GroupOptimization.EP.GainGraph

section

omit [Fintype V] [Fintype E]

variable {j m n : ℕ}

private def parallelChains_aux_inv (p : Equiv.Perm (Fin n)) :=
  (univ : Finset (Fin n × Fin n)).filter fun t ↦ t.1 < t.2 ∧ p t.2 < p t.1

private theorem parallelChains_aux_swap (p : Equiv.Perm (Fin (j+1))) (h : ¬ StrictMono p) :
    ∃ i : Fin j, (parallelChains_aux_inv ((Equiv.swap i.castSucc i.succ).trans p)).card <
      (parallelChains_aux_inv p).card := by
  rw [Fin.strictMono_iff_lt_succ] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  let a := i.castSucc
  let b := i.succ
  let e := Equiv.swap a b
  have ab : a.val+1 = b.val := rfl
  have lt : p b < p a := lt_of_le_of_ne hi (p.injective.ne (by omega : b ≠ a))
  have mem : (a,b) ∈ parallelChains_aux_inv p := mem_filter.mpr ⟨mem_univ _,Fin.castSucc_lt_succ,lt⟩
  refine ⟨i,lt_of_le_of_lt ?_ (card_erase_lt_of_mem mem)⟩
  apply card_le_card_of_injOn (Equiv.prodCongr e e) _ (Equiv.prodCongr e e).injective.injOn
  rintro ⟨x,y⟩ hxy
  obtain ⟨_,hxy,hp⟩ := mem_filter.mp hxy
  change x < y at hxy
  change p (e y) < p (e x) at hp
  change (e x,e y) ∈ _
  have ex : ¬ (x = a ∧ y = b) := by
    rintro ⟨rfl,rfl⟩
    simp [e] at hp
    exact hp.not_ge lt.le
  refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,?_,hp⟩⟩
  · intro eq
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    have xx : x = b := e.injective (u.trans (Equiv.swap_apply_right a b).symm)
    have yy : y = a := e.injective (v.trans (Equiv.swap_apply_left a b).symm)
    omega
  change e x < e y
  simp only [e,Equiv.swap_apply_def]; split_ifs <;> omega

omit [DecidableEq V] in
private theorem parallelChains_aux_span {n} (o : ℤˣ) {S T : Set (Fin n)}
    (s : S.OrdConnected) (t : T.OrdConnected) (d : Disjoint S T)
    {x y} (hx : x ∈ S) (hy : y ∈ T) (h : Before o x y) :
    ∀ a ∈ S, ∀ b ∈ T, Before o a b := by
  unfold Before at *
  split at h
  · rename_i e
    simp only [e,ite_true]
    exact disjointWitnesses_aux_order s t d hx hy h.le
  rename_i e
  simp only [e,ite_false]
  exact fun _ ha _ hb ↦ disjointWitnesses_aux_order t s d.symm hy hx h.le _ hb _ ha

omit [DecidableEq V] in
private theorem parallelChains_aux_order (τ : EulerTour H' C)
    {T : Fin (j+1) → Set (Fin τ.n)} (o : Fin (j+1) → ℤˣ)
    (ho : ∀ i : Fin j, Compatible τ (T i.castSucc) (T i.succ) (o i.castSucc) (o i.succ))
    {z z' : Chain τ T} (d : ∀ i, Disjoint (z.span i) (z'.span i))
    (h : Before (o 0) (z.arrival 0) (z'.arrival 0)) :
    ∀ i, ∀ x ∈ z.span i, ∀ y ∈ z'.span i, Before (o i) x y := by
  intro i
  induction i using Fin.induction with
  | zero =>
    exact parallelChains_aux_span _ Set.ordConnected_uIcc Set.ordConnected_uIcc (d _)
      Set.left_mem_uIcc Set.left_mem_uIcc h
  | succ i ih =>
    exact parallelChains_aux_span _ Set.ordConnected_uIcc Set.ordConnected_uIcc (d _)
      Set.left_mem_uIcc Set.left_mem_uIcc
      (((ho i).2 _ _ _ _ (z.link i) (z'.link i)).mp
        (ih _ Set.right_mem_uIcc _ Set.right_mem_uIcc))

/-- Use one interior chain per adjacent exchange. The incidence sum records
the two exposed ends of each route, since the signs cancel at each switch. -/
private theorem parallelChains_aux_route {m : ℕ} (τ : EulerTour H' C)
    {T : Fin (j+1) → Set (Fin τ.n)} (o : Fin (j+1) → ℤˣ)
    (ho : ∀ i : Fin j, Compatible τ (T i.castSucc) (T i.succ) (o i.castSucc) (o i.succ))
    (X Y : Fin (j+1) → Fin τ.n) (hxy : ∀ i, Before (o i) (X i) (Y i))
    (hd : Pairwise fun i j ↦ Disjoint (Set.uIcc (X i) (Y i)) (Set.uIcc (X j) (Y j)))
    (Z : Fin m → Chain τ T)
    (start : ∀ u i, ∀ x ∈ (Z u).span i, Before (o i) (X i) x)
    (stop : ∀ u i, ∀ x ∈ (Z u).span i, Before (o i) x (Y i))
    (ord : ∀ u v, u < v → ∀ i, ∀ x ∈ (Z u).span i, ∀ y ∈ (Z v).span i, Before (o i) x y)
    (p : Equiv.Perm (Fin (j+1))) (size : (parallelChains_aux_inv p).card ≤ m) :
    ∃ W : Fin (j+1) → Finset (Fin τ.n), (Pairwise fun i j ↦ Disjoint (W i) (W j)) ∧
      (∀ i, ∀ x ∈ W i, ∃ l, x ∈ parallelChains_aux_seg (X l) (Y l)) ∧
      ∀ i v, ∑ x ∈ W i, H'.incidence v (τ.e x) =
        (o i : ℤ) * parallelChains_aux_val τ v (X i) -
        (o (p i) : ℤ) * parallelChains_aux_val τ v (Y (p i)) := by
  have inside {a b x : Fin τ.n} (hx : x ∈ parallelChains_aux_seg a b) : x ∈ Set.uIcc a b :=
    ⟨(mem_Ioc.mp hx).1.le,(mem_Ioc.mp hx).2⟩
  by_cases mono : StrictMono p
  · refine ⟨fun i ↦ parallelChains_aux_seg (X i) (Y i), ?_, fun i x hx ↦ ⟨i,hx⟩,
      fun i v ↦ by rw [mono.apply_eq (x := i)]; exact parallelChains_aux_flow τ v (hxy i)⟩
    exact fun i j h ↦ disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp (hd h) (inside a) (inside b)
  obtain ⟨a,lt⟩ := parallelChains_aux_swap p mono
  cases m with
  | zero => omega
  | succ m =>
    let e := Equiv.swap a.castSucc a.succ
    let B (i) := if i = a.succ then (Z 0).arrival i else (Z 0).departure i
    have hb (i) : B i ∈ (Z 0).span i := by
      unfold B; split
      · exact Set.left_mem_uIcc
      exact Set.right_mem_uIcc
    have h₁ i := start 0 i _ (hb i)
    have h₂ i := stop 0 i _ (hb i)
    have sub (i) : Set.uIcc (B i) (Y i) ⊆ Set.uIcc (X i) (Y i) := by
      have l := h₁ i
      have r := h₂ i
      simp only [Before] at l r
      change Set.Icc (min (B i) (Y i)) (max (B i) (Y i)) ⊆ Set.Icc (min (X i) (Y i)) (max (X i) (Y i))
      apply Set.Icc_subset_Icc
      all_goals simp only [min_def,max_def]; split_ifs at * <;> omega
    have rem : (parallelChains_aux_inv (e.trans p)).card ≤ m := Nat.le_of_lt_succ (lt.trans_le size)
    obtain ⟨W,dw,sw,flow⟩ := parallelChains_aux_route τ o ho B Y h₂
      (fun i j ne ↦ (hd ne).mono (sub i) (sub j)) (fun u : Fin m ↦ Z u.succ)
      (fun u i x hx ↦ ord 0 _ (Fin.succ_pos u) i _ (hb i) _ hx)
      (fun u ↦ stop _) (fun u v h ↦ ord _ _ (Fin.succ_lt_succ_iff.mpr h)) (e.trans p) rem
    let A (i) := parallelChains_aux_seg (X i) (B i)
    have parts (i) : A i ⊆ parallelChains_aux_seg (X i) (Y i) ∧
        parallelChains_aux_seg (B i) (Y i) ⊆ parallelChains_aux_seg (X i) (Y i) ∧
        Disjoint (A i) (parallelChains_aux_seg (B i) (Y i)) := by
      have l := h₁ i
      have r := h₂ i
      simp only [Before] at l r
      simp only [A,parallelChains_aux_seg,Finset.subset_iff,disjoint_left,mem_Ioc,min_def,max_def]
      split_ifs at * <;> refine ⟨?_,?_,?_⟩ <;> intros <;> omega
    have cross (i j) : Disjoint (A i) (W j) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨l,hl⟩ := sw j x hy
      by_cases h : i = l
      · subst l; exact disjoint_left.mp (parts i).2.2 hx hl
      exact Set.disjoint_left.mp (hd h) (inside ((parts i).1 hx)) (inside ((parts l).2.1 hl))
    refine ⟨fun i ↦ A i ∪ W (e i),?_,?_,?_⟩
    · intro i j ne
      exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨disjoint_left.mpr fun _ hi hj ↦
        Set.disjoint_left.mp (hd ne) (inside ((parts i).1 hi)) (inside ((parts j).1 hj)),cross _ _⟩,
        disjoint_union_right.mpr ⟨(cross _ _).symm,dw (e.injective.ne ne)⟩⟩
    · intro i x hx
      rcases mem_union.mp hx with h|h
      · exact ⟨i,(parts i).1 h⟩
      obtain ⟨l,hl⟩ := sw _ _ h
      exact ⟨l,(parts l).2.1 hl⟩
    intro i v
    have eq : (o i : ℤ) * parallelChains_aux_val τ v (B i) =
        (o (e i) : ℤ) * parallelChains_aux_val τ v (B (e i)) := by
      have same := parallelChains_aux_sign τ (ho a) ((Z 0).link a) v
      have ne : a.castSucc ≠ a.succ := Fin.castSucc_lt_succ.ne
      by_cases h : i = a.castSucc
      · subst i; simpa [e,B,ne] using same
      by_cases g : i = a.succ
      · subst i; simpa [e,B,ne] using same.symm
      rw [show e i = i from Equiv.swap_apply_of_ne_of_ne h g]
    rw [sum_union (cross _ _),flow]
    unfold A
    rw [parallelChains_aux_flow τ v (h₁ i),eq]
    simp only [Equiv.trans_apply,e,Equiv.swap_apply_self]
    abel
termination_by m

private theorem parallelChains_aux_gaps (τ : EulerTour H' C)
    (L R : Fin (j+1) → Fin τ.n) (le : ∀ i, L i ≤ R i)
    (hd : Pairwise fun i k ↦ Disjoint (Set.Icc (L i) (R i)) (Set.Icc (L k) (R k))) :
    ∃ (N : Equiv.Perm (Fin (j+1))) (G : Fin (j+1) → Finset (Fin τ.n)),
      (∀ i, (G i).Nonempty) ∧ (Pairwise fun i k ↦ Disjoint (G i) (G k)) ∧
      (∀ i k, Disjoint (G i) (Ioc (L k) (R k))) ∧
      ∀ i v, ∑ x ∈ G i, H'.incidence v (τ.e x) =
        parallelChains_aux_val τ v (R i) - parallelChains_aux_val τ v (L (N i)) := by
  obtain ⟨p,ord⟩ := disjointWitnesses_aux_sort (fun i ↦ Set.Icc (L i) (R i))
    (fun i ↦ Set.nonempty_Icc.mpr (le i)) (fun _ ↦ Set.ordConnected_Icc) hd
  let N := p.symm.trans ((finRotate (j+1)).trans p)
  have earlier (i k) (h : p.symm i < p.symm k) : R i < L k := by
    simpa using ord _ _ h _ (Set.right_mem_Icc.mpr (le _)) _ (Set.left_mem_Icc.mpr (le _))
  have weak (i k) (h : p.symm i ≤ p.symm k) : R i ≤ R k ∧ L i ≤ L k := by
    rcases h.eq_or_lt with eq|lt
    · rw [p.symm.injective eq]; exact ⟨le_rfl,le_rfl⟩
    exact ⟨(earlier _ _ lt).le.trans (le k),(le i).trans (earlier _ _ lt).le⟩
  have step (i) : (p.symm (N i)).val =
      if p.symm i = Fin.last j then 0 else (p.symm i).val+1 := by
    simp only [N,Equiv.trans_apply,Equiv.symm_apply_apply,coe_finRotate]
  have wrap i (h : p.symm i = Fin.last j) (k) :
      L (N i) ≤ L k ∧ R k ≤ R i := by
    have eq := step i
    rw [ite_eq_left h] at eq
    exact ⟨(weak _ _ (by omega : p.symm (N i) ≤ p.symm k)).2,
      (weak _ _ (by rw [h]; exact Fin.le_last _ : p.symm k ≤ p.symm i)).1⟩
  have next i (h : p.symm i ≠ Fin.last j) (k) (lt : p.symm i < p.symm k) : L (N i) ≤ L k :=
    (weak _ _ (by have eq := step i; rw [ite_eq_right h] at eq; omega : p.symm (N i) ≤ p.symm k)).2
  have gap i (h : p.symm i ≠ Fin.last j) : R i < L (N i) := by
    have eq := step i
    rw [ite_eq_right h] at eq
    exact earlier _ _ (by omega)
  let G i := if p.symm i = Fin.last j then (Ioc (L (N i)) (R i))ᶜ else Ioc (R i) (L (N i))
  have ne i : (G i).Nonempty := by
    unfold G; split
    · exact ⟨L (N i),by simp⟩
    rename_i h
    exact ⟨L (N i),mem_Ioc.mpr ⟨gap i h,le_rfl⟩⟩
  have dj i k (lt : p.symm i < p.symm k) : Disjoint (G i) (G k) := by
    have hn : p.symm i ≠ Fin.last j := ne_of_lt (lt.trans_le (Fin.le_last _))
    have h₁ := (next i hn k lt).trans (le k)
    unfold G
    rw [ite_eq_right hn]
    by_cases h : p.symm k = Fin.last j
    · have h₂ := (wrap k h i).1.trans (le i)
      rw [ite_eq_left h]
      exact disjoint_left.mpr fun x hx hy ↦ mem_compl.mp hy (Ioc_subset_Ioc h₂ h₁ hx)
    rw [ite_eq_right h]
    exact disjoint_left.mpr fun _ hx hy ↦ (mem_Ioc.mp hy).1.not_ge ((mem_Ioc.mp hx).2.trans h₁)
  refine ⟨N,G,ne,fun i k h ↦ (lt_or_gt_of_ne (p.symm.injective.ne h)).elim
    (dj i k) (fun lt ↦ (dj k i lt).symm),?_,?_⟩
  · intro i k
    unfold G; split
    · rename_i h
      exact disjoint_left.mpr fun x hx hy ↦ mem_compl.mp hx
        (Ioc_subset_Ioc (wrap i h k).1 (wrap i h k).2 hy)
    rename_i h
    intro s hs ht
    apply le_bot_iff.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have a := mem_Ioc.mp (hs hx)
    have b := mem_Ioc.mp (ht hx)
    rcases lt_or_ge (p.symm i) (p.symm k) with lt|ge
    · exact b.1.not_ge (a.2.trans (next i h k lt))
    exact a.1.not_ge (b.2.trans (weak _ _ ge).1)
  intro i v
  have hsum (x y) (h : x ≤ y) := alternatingEulerTours_aux_sum τ v x y h
  simp only [sum_map] at hsum
  unfold G; split
  · rename_i h
    have hz : ∑ x, H'.incidence v (τ.e x) = 0 := by
      rw [← Equiv.sum_comp (finRotate τ.n) (fun i ↦ H'.incidence v (τ.e i))]
      simp only [alternatingEulerTours_aux_rotate,alternatingEulerTours_aux_diff,sum_sub_distrib]
      rw [← funext (@alternatingEulerTours_aux_rotate τ.n),
        Equiv.sum_comp (finRotate τ.n) (fun i ↦ if v = τ.v i then (τ.d i : ℤ) else 0),sub_self]
    have t := sum_add_sum_compl (Ioc (L (N i)) (R i)) (fun i ↦ H'.incidence v (τ.e i))
    rw [hsum _ _ ((wrap i h i).1.trans (le i)),hz] at t
    exact (eq_neg_of_add_eq_zero_right t).trans (neg_sub ..)
  exact hsum _ _ (gap i (by assumption)).le

/-- Match gaps joining two starts with gaps joining two ends. Each matched pair
gets a common color, and each remaining gap gets its own. Matching starts to
ends of the same color gives the permutation used to close the routes. -/
private theorem parallelChains_aux_colors (N : Equiv.Perm (Fin n)) (o : Fin n → ℤˣ) :
    ∃ (g : Fin n → Fin n) (p : Equiv.Perm (Fin n)), n ≤ 2 * (univ.image g).card ∧
      ∀ i, (if o i = 1 then g (N.symm i) else g i) =
        (if o (p i) = 1 then g (p i) else g (N.symm (p i))) := by
  classical
  let A := univ.filter fun i ↦ o i = 1 ∧ o (N i) ≠ 1
  let B := univ.filter fun i ↦ o i ≠ 1 ∧ o (N i) = 1
  have count (f : Fin n → ℤ) :
      (∑ i ∈ A, f i) - (∑ i ∈ B, f i) =
      (∑ i, if o i = 1 then f i else 0) - (∑ i, if o (N i) = 1 then f i else 0) := by
    unfold A B
    rw [sum_filter,sum_filter,← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp_all only [and_self,
      and_false,false_and,true_and,not_false_eq_true,sub_self] <;> tauto
  have size : A.card = B.card := by
    have h := count (fun _ ↦ 1)
    rw [Equiv.sum_comp N (fun i ↦ if o i = 1 then (1 : ℤ) else 0),sub_self] at h
    simpa using sub_eq_zero.mp h
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa using size)
  let g i := if h : i ∈ A then (e ⟨i,h⟩).val else i
  have inj (i j) (hi : i ∈ A) (hj : j ∈ A) (eq : g i = g j) : i = j := by
    simp only [g,dite_eq_left hi,dite_eq_left hj] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  have bound : n ≤ 2 * (univ.image g).card := by
    apply le_trans (show n ≤ (univ : Finset (Fin n)).card by simp)
    apply card_le_mul_card_image univ 2
    intro b _
    let D := univ.filter fun i ↦ g i = b
    have small (P : Fin n → Prop) [DecidablePred P] (h : ∀ i j, P i → P j → g i = g j → i = j) :
        (D.filter P).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨u,v⟩ := mem_filter.mp hi
      obtain ⟨w,z⟩ := mem_filter.mp hj
      exact h i j v z ((mem_filter.mp u).2.trans (mem_filter.mp w).2.symm)
    change D.card ≤ 2
    rw [← card_filter_add_card_filter_not (s := D) (fun i ↦ i ∈ A)]
    exact Nat.add_le_add (small _ inj) (small _ (fun i j hi hj h ↦ by simpa [g,hi,hj] using h))
  let s i := if o i = 1 then g (N.symm i) else g i
  let t i := if o i = 1 then g i else g (N.symm i)
  have same (c) : Fintype.card {i // s i = c} = Fintype.card {i // t i = c} := by
    let f i : ℤ := if g i = c then 1 else 0
    have eq : ∑ i ∈ A, f i = ∑ i ∈ B, f i := by
      rw [← sum_finset_coe f A,← sum_finset_coe f B]
      apply Fintype.sum_equiv e
      intro i
      have hb := (mem_filter.mp (e i).property).2.1
      have h : (e i).val ∉ A := fun h ↦ hb (mem_filter.mp h).2.1
      simp [f,g,i.property,h]
    have bal := count f
    rw [eq,sub_self] at bal
    have factor (i) :
        (if s i = c then (1 : ℤ) else 0) - (if t i = c then 1 else 0) =
        (f i - 2 * (if o i = 1 then f i else 0)) -
        (f (N.symm i) - 2 * (if o (N (N.symm i)) = 1 then f (N.symm i) else 0)) := by
      rw [N.apply_symm_apply]
      by_cases h : o i = 1 <;> simp only [s,t,h,ite_true,ite_false,f] <;> ring
    have zero : (∑ i, ((if s i = c then (1 : ℤ) else 0) - (if t i = c then 1 else 0))) = 0 := by
      simp_rw [factor]
      rw [sum_sub_distrib,Equiv.sum_comp N.symm (fun i ↦
        f i - 2 * (if o (N i) = 1 then f i else 0)),sum_sub_distrib,sum_sub_distrib,
        ← mul_sum,← mul_sum,sub_eq_zero.mp bal.symm,sub_self]
    rw [sum_sub_distrib,sum_boole,sum_boole] at zero
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact_mod_cast sub_eq_zero.mp zero
  let F (c) := Fintype.equivOfCardEq (same c)
  exact ⟨g,Equiv.ofFiberEquiv F,bound,fun i ↦ (Equiv.ofFiberEquiv_map F i).symm⟩

private theorem parallelChains_aux_close (τ : EulerTour H' C)
    (pack : WordPackingAtMost H' m) (large : 2*m < j+1)
    (X Y : Fin (j+1) → Fin τ.n) (o : Fin (j+1) → ℤˣ)
    (hxy : ∀ i, Before (o i) (X i) (Y i))
    (hd : Pairwise fun i k ↦ Disjoint (Set.uIcc (X i) (Y i)) (Set.uIcc (X k) (Y k)))
    (route : ∀ p : Equiv.Perm (Fin (j+1)),
      ∃ W : Fin (j+1) → Finset (Fin τ.n), (Pairwise fun i j ↦ Disjoint (W i) (W j)) ∧
      (∀ i, ∀ x ∈ W i, ∃ l, x ∈ parallelChains_aux_seg (X l) (Y l)) ∧
      ∀ i v, ∑ x ∈ W i, H'.incidence v (τ.e x) =
        (o i : ℤ) * parallelChains_aux_val τ v (X i) -
        (o (p i) : ℤ) * parallelChains_aux_val τ v (Y (p i))) : False := by
  classical
  let L i := min (X i) (Y i)
  let R i := max (X i) (Y i)
  obtain ⟨N,G,ne,dg,cross,flow⟩ := parallelChains_aux_gaps τ L R (fun _ ↦ min_le_max) hd
  obtain ⟨g,p,bound,match'⟩ := parallelChains_aux_colors N o
  let s i := if o i = 1 then g (N.symm i) else g i
  let t i := if o i = 1 then g i else g (N.symm i)
  obtain ⟨W,dw,sw,flux⟩ := route p
  let D c := univ.filter fun i ↦ g i = c
  let F c := univ.filter fun i ↦ s i = c
  let U c := (D c).biUnion G ∪ (F c).biUnion W
  have dis (i k) : Disjoint (G i) (W k) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨l,hl⟩ := sw _ _ hy
    exact disjoint_left.mp (cross i l) hx hl
  have sep {c d} (h : c ≠ d) : Disjoint (U c) (U d) := by
    simp only [U,disjoint_union_left,disjoint_union_right,disjoint_biUnion_left,
      disjoint_biUnion_right,D,F,mem_filter,mem_univ,true_and]
    grind [Pairwise,Disjoint.symm]
  have word (c) (hc : c ∈ univ.image g) : H'.Word ((U c).map τ.e) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    obtain ⟨x,hx⟩ := ne i
    refine ⟨⟨τ.e x,mem_map.mpr ⟨_,mem_union_left _ (mem_biUnion.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,hx⟩),rfl⟩⟩,?_⟩
    intro v
    have d : Disjoint ((D (g i)).biUnion G) ((F (g i)).biUnion W) := by
      simp only [disjoint_biUnion_left,disjoint_biUnion_right]
      intros; apply dis
    unfold U
    rw [sum_map,sum_union d,sum_biUnion (fun _ _ _ _ h ↦ dg h),
      sum_biUnion (fun _ _ _ _ h ↦ dw h)]
    unfold D F
    rw [sum_filter,sum_filter]
    let val := parallelChains_aux_val τ v
    let left i' := if g i' = g i then val (L (N i')) else 0
    let term k := if t k = g i then (o k : ℤ) * val (Y k) else 0
    have balance k : (if g k = g i then ∑ x ∈ G k, H'.incidence v (τ.e x) else 0) +
        (if s k = g i then ∑ x ∈ W k, H'.incidence v (τ.e x) else 0) =
        left (N.symm k) - left k + term k - term (p k) := by
      have h := hxy k
      rw [flow,flux]
      have eq : t (p k) = s k := (match' k).symm
      simp only [left,term,N.apply_symm_apply,eq,val]
      rcases Int.units_eq_one_or (o k) with ho|ho
      · simp [Before,ho] at h
        simp only [L,R,min_eq_left h.le,max_eq_right h.le,s,t,ho,ite_true,
          Units.val_one,one_mul]
        split_ifs <;> ring
      simp [Before,ho] at h
      simp [L,R,min_eq_right h.le,max_eq_left h.le,s,t,ho]
      split_ifs <;> ring
    rw [← sum_add_distrib]
    simp_rw [balance]
    rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,Equiv.sum_comp N.symm left,
      Equiv.sum_comp p term,sub_self,zero_add,sub_self]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (m+1)) (β := ↥(univ.image g))
    (by simp only [Fintype.card_coe,Fintype.card_fin]; omega)
  exact pack ⟨fun i ↦ (U (f i)).map τ.e, fun i ↦ word _ (f i).property,
    fun i j h ↦ (disjoint_map _).mpr (sep fun eq ↦ h (f.injective (Subtype.ext eq)))⟩

omit [DecidableEq V] in
private theorem parallelChains_aux_arr (τ : EulerTour H' C)
    {T : Fin (j+1) → Set (Fin τ.n)} (hj : 0 < j) (z : Chain τ T) (i) :
    z.arrival i ∈ T i := by
  cases i using Fin.cases with
  | zero =>
    rw [z.first]
    exact (z.link ⟨0,hj⟩).1
  | succ i => exact (z.link i).2.1

end

/-- Lemma L.5 (Parallel chains). On tracks satisfying Lemma L.4(ii), no list of
c_list distinct tracks carries c_ch parallel chains, even after further cutting. -/
theorem parallelChains (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    (𝓣 : Finset (Set (Fin τ.n))) (h𝓣 : Tracks τ 𝓣) (ho : Orderly τ 𝓣)
    {j : ℕ} (hj : j + 1 = cList a b) (T : Fin (j + 1) → Set (Fin τ.n))
    (hT : ∀ i, T i ∈ 𝓣) (hd : Function.Injective T) :
    ¬ ∃ ζ : Fin (cCh a b) → Chain τ T, Parallel ζ := by
  classical
  rintro ⟨ζ,par⟩
  have pos : 0 < j := by unfold cList aPlus at hj; omega
  let d := Nat.choose (j+1) 2
  have hch : cCh a b = d + 2 := by unfold cCh d; rw [hj]
  let f := finCongr hch.symm
  let z (i : Fin (d+2)) := ζ (f i)
  obtain ⟨o,first,comp⟩ := parallelChains_aux_orient τ ho hT (z 0)
  obtain ⟨p,ord⟩ := disjointWitnesses_aux_sort (fun i ↦ (z i).span 0)
    (fun _ ↦ ⟨_,Set.left_mem_uIcc⟩) (fun _ ↦ Set.ordConnected_uIcc)
    (fun _ _ h ↦ par _ (f.injective.ne h))
  let Z i := z (p i)
  have order (u v) (lt : u < v) := parallelChains_aux_order τ o comp
    (z := Z u) (z' := Z v) (fun i ↦ par i (f.injective.ne (p.injective.ne lt.ne)))
    (by rw [first]; exact ord u v lt _ Set.left_mem_uIcc _ Set.left_mem_uIcc)
  let X := (Z 0).arrival
  let Y := (Z (Fin.last (d+1))).arrival
  have hxy i : Before (o i) (X i) (Y i) := order _ _ (Fin.last_pos) i _
    Set.left_mem_uIcc _ Set.left_mem_uIcc
  have sub (i) : Set.uIcc (X i) (Y i) ⊆ T i := (h𝓣.1 _ (hT i)).2.1.uIcc_subset
    (parallelChains_aux_arr τ pos _ _) (parallelChains_aux_arr τ pos _ _)
  have dj : Pairwise fun i k ↦ Disjoint (Set.uIcc (X i) (Y i)) (Set.uIcc (X k) (Y k)) :=
    fun i k h ↦ (h𝓣.2.1 (hT i) (hT k) (hd.ne h)).mono (sub i) (sub k)
  apply parallelChains_aux_close τ hH.words (by unfold cList at hj; omega : 2*aPlus a b < j+1)
    X Y o hxy dj
  intro π
  apply parallelChains_aux_route τ o comp X Y hxy dj
    (fun i : Fin d ↦ Z i.castSucc.succ)
  · exact fun u i x hx ↦ order _ _ (Fin.succ_pos _) i _ Set.left_mem_uIcc x hx
  · exact fun u i x hx ↦ order _ _ (show u.castSucc.succ < Fin.last (d+1) from
      Nat.succ_lt_succ u.isLt) i x hx _ Set.left_mem_uIcc
  · exact fun u v h ↦ order _ _ (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr h))
  · let D := ((univ : Finset (Fin (j+1))) ×ˢ univ).filter (fun t : Fin (j+1) × Fin (j+1) ↦ t.1 < t.2)
    have sz : D.card = d := by unfold D d; rw [card_product_filter_lt,card_univ,Fintype.card_fin]
    exact (card_le_card (show parallelChains_aux_inv π ⊆ D from fun _ h ↦ mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,(mem_filter.mp h).2.1⟩)).trans sz.le

end GroupOptimization.DeltaModularIP
end
