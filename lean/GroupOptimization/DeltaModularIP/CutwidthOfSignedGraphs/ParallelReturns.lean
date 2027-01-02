import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.OrderlyContactsHelpers
import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.ParallelChains
import GroupOptimization.DeltaModularIP.Shared.Packet.Bracket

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

open Shared.Packet

variable {j k m n : ℕ}

private def parallelReturns_aux_rank (o : ℤˣ) (x : Fin n) : ℤ :=
  if o = 1 then x.val else -(x.val : ℤ)

private theorem parallelReturns_aux_before (o : ℤˣ) (x y : Fin n) :
    parallelReturns_aux_rank o x < parallelReturns_aux_rank o y ↔ Before o x y := by
  unfold parallelReturns_aux_rank Before
  split <;> omega

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem parallelReturns_aux_trim (τ : EulerTour H' C)
    {T : Fin (j+1) → Set (Fin τ.n)} (o : Fin (j+1) → ℤˣ) (first : o 0 = 1)
    (comp : ∀ i : Fin j, Compatible τ (T i.castSucc) (T i.succ) (o i.castSucc) (o i.succ))
    (Z : Fin m → Fin k → Chain τ T) (par : ∀ u, Parallel (Z u))
    (inc : ∀ u, StrictMono fun r ↦ (Z u r).arrival 0)
    (sep : ∀ u v, u < v → ∀ r s, (Z u r).arrival 0 < (Z v s).arrival 0) :
    ∀ i : Fin (j+1), delivered
      (fun u r ↦ parallelReturns_aux_rank (o i) ((Z u r).arrival i))
      (fun u r ↦ parallelReturns_aux_rank (o i) ((Z u r).departure i)) i.val := by
  -- Rank each track in its compatible orientation. Trimming the two extremes
  -- of each packet at a step preserves separation on the next track.
  let A i u r := parallelReturns_aux_rank (o i) ((Z u r).arrival i)
  let B i u r := parallelReturns_aux_rank (o i) ((Z u r).departure i)
  have carry i (h : sorted (A i) i.val) : delivered (A i) (B i) i.val := by
    apply trim
    · intro u
      have dir : directs (@parallelReturns_aux_rank τ.n (o i)) := by
        unfold directs parallelReturns_aux_rank
        by_cases h : o i = 1
        · left; intro x y lt; simp [h]; omega
        right; intro x y lt; simp [h]; omega
      apply scaled _ (fun r ↦ (Z u r).arrival i) (fun r ↦ (Z u r).departure i) dir
      intro r s ne
      have d := Set.disjoint_left.mp (par u i ne)
      by_contra! bad
      let x := max (min ((Z u r).arrival i) ((Z u r).departure i))
        (min ((Z u s).arrival i) ((Z u s).departure i))
      exact d (a := x) ⟨le_max_left ..,max_le min_le_max bad.1⟩
        ⟨le_max_right ..,max_le bad.2 min_le_max⟩
    · exact fun _ _ _ hr hs lt ↦ (h.1 _ _ _ hr hs lt).le
    exact fun _ _ lt _ _ hr hs ↦ (h.2 _ _ lt _ _ hr hs).le
  intro i
  induction i using Fin.induction with
  | zero =>
    apply carry
    constructor
    · intro u r s _ _ lt
      simpa [A,first,parallelReturns_aux_rank] using inc u lt
    intro u v lt r s _ _
    simpa [A,first,parallelReturns_aux_rank] using sep u v lt r s
  | succ i ih =>
    apply carry
    have prev : sorted (B i.castSucc) (i.val+1) := depart _ _ _ ih
    have move u v r s : B i.castSucc u r < B i.castSucc v s →
        A i.succ u r < A i.succ v s := by
      simp only [A,B,parallelReturns_aux_before]
      exact ((comp i).2 _ _ _ _ ((Z u r).link i) ((Z v s).link i)).mp
    exact ⟨fun u r s hr hs lt ↦ move _ _ _ _ (prev.1 _ _ _ hr hs lt),
      fun u v lt r s hr hs ↦ move _ _ _ _ (prev.2 _ _ lt _ _ hr hs)⟩

omit [Fintype V] [Fintype E] in
private theorem parallelReturns_aux_words (τ : EulerTour H' C)
    (pack : WordPackingAtMost H' a) {𝓣} (ht : Tracks τ 𝓣)
    (T : Fin j → Set (Fin τ.n)) (hT : ∀ i, T i ∈ 𝓣) (inj : Function.Injective T)
    (o : Fin j → ℤˣ) (N : Equiv.Perm (Fin j)) (hj : 0 < j)
    (X Y : Fin (a+1) → Fin j → Fin τ.n)
    (mem : ∀ u i, X u i ∈ T i ∧ Y u i ∈ T i)
    (dir : ∀ u, (∀ i, Before (o i) (X u i) (Y u i)) ∨
      (∀ i, Before (o i) (Y u i) (X u i)))
    (cross : ∀ u v, u < v → ∀ i, ∀ x ∈ Set.uIcc (X u i) (Y u i),
      ∀ y ∈ Set.uIcc (X v i) (Y v i), Before (o i) x y)
    (contact : ∀ u i v, (o i : ℤ) * parallelChains_aux_val τ v (Y u i) =
      (o (N i) : ℤ) * parallelChains_aux_val τ v (X u (N i))) : False := by
  classical
  let F u i := parallelChains_aux_seg (X u i) (Y u i)
  let W u := univ.biUnion (F u)
  have inside {u i x} (h : x ∈ F u i) : x ∈ Set.uIcc (X u i) (Y u i) :=
    ⟨(mem_Ioc.mp h).1.le,(mem_Ioc.mp h).2⟩
  have track {u i x} (h : x ∈ F u i) : x ∈ T i :=
    (ht.1 _ (hT i)).2.1.uIcc_subset (mem u i).1 (mem u i).2 (inside h)
  have sep {u v i k} (ne : i ≠ k) : Disjoint (F u i) (F v k) :=
    disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp
      (ht.2.1 (hT _) (hT _) (inj.ne ne)) (track hx) (track hy)
  have dis {u v} (lt : u < v) : Disjoint (W u) (W v) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hy
    by_cases h : i = k
    · subst k
      have := cross _ _ lt i x (inside hi) x (inside hk)
      simp [Before] at this
    exact disjoint_left.mp (sep h) hi hk
  apply pack
  refine ⟨fun u ↦ (W u).map τ.e,?_,fun i j ne ↦ (disjoint_map _).mpr
    ((lt_or_gt_of_ne ne).elim dis (fun h ↦ (dis h).symm))⟩
  intro u
  constructor
  · let i : Fin j := ⟨0,hj⟩
    have lt : min (X u i) (Y u i) < max (X u i) (Y u i) := by
      rcases dir u with h|h <;> specialize h i <;>
        simp only [Before,min_def,max_def] at * <;> split_ifs at * <;> omega
    exact ⟨_,mem_map.mpr ⟨_,mem_biUnion.mpr ⟨i,mem_univ _,mem_Ioc.mpr ⟨lt,le_rfl⟩⟩,rfl⟩⟩
  intro v
  unfold W
  rw [sum_map,sum_biUnion (fun _ _ _ _ h ↦ sep h)]
  let g (i) := (o i : ℤ) * parallelChains_aux_val τ v (X u i)
  rcases dir u with h|h
  · have step i : ∑ x ∈ F u i, H'.incidence v (τ.e x) = g i - g (N i) := by
      rw [parallelChains_aux_flow τ v (h i),contact]
    simp_rw [step]
    rw [sum_sub_distrib,Equiv.sum_comp N g,sub_self]
  have step i : ∑ x ∈ F u i, H'.incidence v (τ.e x) = g (N i) - g i := by
    unfold F parallelChains_aux_seg
    rw [min_comm,max_comm]
    exact (parallelChains_aux_flow τ v (h i)).trans (by rw [contact])
  simp_rw [step]
  rw [sum_sub_distrib,Equiv.sum_comp N g,sub_self]

private theorem parallelReturns_aux_between {x y z w : Fin n} (o : ℤˣ)
    (a : Before o x z) (b : Before o x w) (c : Before o y z) (d : Before o y w) :
    ∀ r ∈ Set.uIcc x y, ∀ s ∈ Set.uIcc z w, Before o r s := by
  intro r hr s hs
  rw [Set.mem_uIcc] at hr hs
  unfold Before at *
  split_ifs at * <;> omega

omit [Fintype V] [Fintype E] in
private theorem parallelReturns_aux_packet (τ : EulerTour H' C)
    (pack : WordPackingAtMost H' a) (ha : 1 ≤ a) {𝓣} (ht : Tracks τ 𝓣) (ho : Orderly τ 𝓣)
    {T : Fin (j+2) → Set (Fin τ.n)} (hT : ∀ i, T i ∈ 𝓣)
    (Z : Fin (a+1) → Fin k → Chain τ T) (hk : k = 3*(j+1)+2)
    (ret : ∀ u, ParallelReturns (Z u))
    (inc : ∀ u, StrictMono fun r ↦ (Z u r).arrival 0)
    (sep : ∀ u v, u < v → ∀ r s,
      max ((Z u r).arrival 0) ((Z u r).arrival (Fin.last _)) <
      min ((Z v s).arrival 0) ((Z v s).arrival (Fin.last _))) : False := by
  let l := Fin.last (j+1)
  let r₀ : Fin k := ⟨0,by omega⟩
  obtain ⟨o,first,comp⟩ := parallelChains_aux_orient τ ho hT (Z 0 r₀)
  have tr := parallelReturns_aux_trim τ o first comp Z (fun u ↦ (ret u).2.2.2.1) inc
    (fun u v h r s ↦ (le_max_left ..).trans_lt ((sep _ _ h r s).trans_le (min_le_left ..)))
  let N := finRotate (j+1)
  let rev (u : Fin (a+1)) := (Z u r₀).departure 0 < (Z u r₀).arrival l
  have direction u (i r : Fin k) :
      if rev u then (Z u i).departure 0 < (Z u r).arrival l
      else (Z u r).arrival l < (Z u i).departure 0 := by
    obtain ⟨L,R,⟨_,_,_,cut⟩,p|p⟩ := (ret u).2.2.2.2
    · rw [ite_eq_left (show rev u from cut _ (p r₀).1 _ (p r₀).2)]
      exact cut _ (p i).1 _ (p r).2
    rw [ite_eq_right (show ¬rev u from (cut _ (p r₀).2 _ (p r₀).1).not_gt)]
    exact cut _ (p r).2 _ (p i).1
  let f (u : Fin (a+1)) (i : Fin (j+1)) : Fin k :=
    ⟨if rev u then j+2+(j-i.val) else j+2+i.val,by split <;> omega⟩
  have live' (u i) (t : Fin (j+2)) : live (f u i) (t.val+1) := by
    simp only [live,f]; split <;> omega
  have live₀ (u i) (t : Fin (j+2)) : live (f u i) t.val := by
    have := live' u i t; unfold live at *; omega
  have last : o l = 1 := by
    let v : Fin (a+1) := ⟨1,by omega⟩
    have lt : (0 : Fin (a+1)) < v := by exact Nat.zero_lt_one
    have h := (tr l).2 0 v lt _ _ (live' 0 0 l) (live' v 0 l)
    have p := (le_max_left ..).trans_lt (h.trans_le (min_le_left ..))
    rw [parallelReturns_aux_before] at p
    have q := (le_max_right ..).trans_lt
      ((sep _ _ lt (f 0 0) (f v 0)).trans_le (min_le_right ..))
    by_contra ne
    exact q.not_gt (by simpa [Before,ne] using p)
  let X (u : Fin (a+1)) (i : Fin (j+1)) :=
    (Z u (f u (N.symm i))).arrival (N.symm i).succ
  let Y (u : Fin (a+1)) (i : Fin (j+1)) := (Z u (f u i)).departure i.castSucc
  have n₁ (i : Fin j) : N i.castSucc = i.succ := finRotate_of_lt i.isLt
  have n₀ : N (Fin.last j) = 0 := finRotate_last
  have nx (i : Fin (j+1)) : T (N i).castSucc = T i.succ ∧ o (N i).castSucc = o i.succ := by
    cases i using Fin.lastCases with
    | last =>
      rw [n₀]
      exact ⟨(ret 0).2.1,first.trans last.symm⟩
    | cast i => rw [n₁]; exact ⟨rfl,rfl⟩
  have x₀ (u) : X u 0 = (Z u (f u (Fin.last j))).arrival l := by
    unfold X; rw [N.symm_apply_eq.mpr n₀.symm]; rfl
  have x₁ (u) (i : Fin j) :
      X u i.succ = (Z u (f u i.castSucc)).arrival i.succ.castSucc := by
    unfold X; rw [N.symm_apply_eq.mpr (n₁ i).symm]; rfl
  apply parallelReturns_aux_words τ pack ht (fun i : Fin (j+1) ↦ T i.castSucc)
    (fun i ↦ hT _) (ret 0).2.2.1 (fun i ↦ o i.castSucc) N (Nat.succ_pos _) X Y
  · intro u i
    refine ⟨?_,((Z u (f u i)).link i).1⟩
    have h := (nx (N.symm i)).1
    rw [N.apply_symm_apply] at h
    rw [h]
    exact ((Z u _).link _).2.1
  · intro u
    have step (i : Fin j) :
        if rev u then Before (o i.succ.castSucc) (Y u i.succ) (X u i.succ)
        else Before (o i.succ.castSucc) (X u i.succ) (Y u i.succ) := by
      rw [x₁]
      have h (r s) (lt : f u r < f u s) :=
        (tr i.succ.castSucc).1 u _ _ (live₀ u r _) (live₀ u s _) lt
      split
      · rename_i g
        have p := h i.succ i.castSucc (by simp only [f,g,ite_true,Fin.lt_def,Fin.val_succ, Fin.val_castSucc]; omega)
        exact (parallelReturns_aux_before ..).mp
          ((le_max_right ..).trans_lt (p.trans_le (min_le_left ..)))
      rename_i g
      have p := h i.castSucc i.succ (by simp only [f,g,ite_false,Fin.lt_def,Fin.val_succ, Fin.val_castSucc]; omega)
      exact (parallelReturns_aux_before ..).mp
        ((le_max_left ..).trans_lt (p.trans_le (min_le_right ..)))
    have z := direction u (f u 0) (f u (Fin.last j))
    by_cases g : rev u
    · right
      intro i
      cases i using Fin.cases with
      | zero => rw [x₀]; simpa [Before,first,Y,g] using z
      | succ i => simpa [g] using step i
    left
    intro i
    cases i using Fin.cases with
    | zero => rw [x₀]; simpa [Before,first,Y,g] using z
    | succ i => simpa [g] using step i
  · intro u v h i
    cases i using Fin.cases with
    | zero =>
      rw [x₀,x₀]
      have s (r t) := sep u v h (f u r) (f v t)
      simp only [max_lt_iff,lt_min_iff] at s
      simp only [Y,Fin.castSucc_zero,← Chain.first,first]
      apply parallelReturns_aux_between <;> simp only [Before,ite_true,l]
      · exact (s _ _).2.2
      · exact (s _ _).1.2
      · exact (s _ _).2.1
      exact (s _ _).1.1
    | succ i =>
      rw [x₁,x₁]
      have s (r t) := (tr i.succ.castSucc).2 _ _ h _ _
        (live' u r _) (live' v t _)
      simp only [max_lt_iff,lt_min_iff,parallelReturns_aux_before] at s
      exact parallelReturns_aux_between _ (s _ _).1.1 (s _ _).2.1 (s _ _).1.2 (s _ _).2.2
  intro u i v
  unfold X Y
  rw [N.symm_apply_apply,(nx i).2]
  exact parallelChains_aux_sign τ (comp i) ((Z u _).link i) v

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem parallelReturns_aux_restrict (τ : EulerTour H' C)
    {T : Fin (j+2) → Set (Fin τ.n)} {ζ : Fin k → Chain τ T} (h : Parallel ζ)
    (i : Fin (m+2) → Fin (j+2)) (l : Fin (m+1) → Fin (j+1)) (seg : Segment i l)
    (U : Fin (m+2) → Set (Fin τ.n)) (sub : ∀ t, T (i t) ⊆ U t)
    (inj : ∀ t, Set.InjOn τ.v (U t)) :
    ∃ z : Fin k → Chain τ U, Parallel z ∧
      (∀ u, (z u).departure 0 = (ζ u).departure (i 0)) ∧
      ∀ u, (z u).arrival (Fin.last _) = (ζ u).arrival (i (Fin.last _)) := by
  let a u t := if t = 0 then (ζ u).departure (i t) else (ζ u).arrival (i t)
  let b u t := if t = Fin.last (m+1) then (ζ u).arrival (i t) else (ζ u).departure (i t)
  have link u (t : Fin (m+1)) : Contact τ (U t.castSucc) (U t.succ) (b u t.castSucc) (a u t.succ) := by
    have h := (ζ u).link (l t)
    rw [← seg.left,← seg.right] at h
    simp only [a,b,ite_eq_right (Fin.castSucc_lt_last t).ne,ite_eq_right (Fin.succ_pos t).ne']
    exact ⟨sub _ h.1,sub _ h.2.1,h.2.2⟩
  let z (u) : Chain τ U := {
    arrival := a u
    departure := b u
    first := by simp [a,b]
    last := by simp [a,b]
    distinct := by
      intro t he
      have h := link u t
      exact h.2.2.1 (inj _ h.1 (he.symm ▸ h.2.1) h.2.2.2)
    link := link u }
  have small (u t) : (z u).span t ⊆ (ζ u).span (i t) := by
    apply Set.OrdConnected.uIcc_subset Set.ordConnected_uIcc
    · change a u t ∈ _
      unfold a; split
      · exact Set.right_mem_uIcc
      exact Set.left_mem_uIcc
    change b u t ∈ _
    unfold b; split
    · exact Set.left_mem_uIcc
    exact Set.right_mem_uIcc
  exact ⟨z,fun t u v ne ↦ (h _ ne).mono (small u t) (small v t),
    by simp [z,b], by simp [z,a]⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem parallelReturns_aux_cut {P : Set (Fin n)} {x y : Fin (k+1) → Fin n}
    (mem : ∀ i, x i ∈ P ∧ y i ∈ P) (lt : ∀ i j, x i < y j) :
    ∃ L R, Cut P L R ∧ ∀ i, x i ∈ L ∧ y i ∈ R := by
  obtain ⟨u,_,hu⟩ := exists_max_image univ x (univ_nonempty)
  let L := {a ∈ P | a ≤ x u}
  let R := {a ∈ P | x u < a}
  have h (i) : x i ∈ L ∧ y i ∈ R := ⟨⟨(mem i).1,hu i (mem_univ _)⟩, (mem i).2,lt _ _⟩
  refine ⟨L,R,⟨⟨_,(h 0).1⟩,⟨_,(h 0).2⟩,?_,fun _ ha _ hb ↦ ha.2.trans_lt hb.2⟩,h⟩
  ext; simp [L,R]; grind

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem parallelReturns_aux_return (τ : EulerTour H' C)
    {T : Fin (j+2) → Set (Fin τ.n)} {ζ : Fin (k+1) → Chain τ T}
    (par : Parallel ζ) (simpleT : simple T)
    (diff : (∀ i l, (ζ i).departure 0 < (ζ l).arrival (Fin.last _)) ∨
      (∀ i l, (ζ l).arrival (Fin.last _) < (ζ i).departure 0)) : ParallelReturns ζ := by
  have mem (i) : (ζ i).departure 0 ∈ T 0 ∧ (ζ i).arrival (Fin.last _) ∈ T 0 := by
    refine ⟨((ζ i).link 0).1,?_⟩
    rw [simpleT.1]
    exact ((ζ i).link (Fin.last j)).2.1
  refine ⟨?_,simpleT.1,simpleT.2,par,?_⟩
  · cases j with
    | zero => exact ((ζ 0).distinct 0 simpleT.1).elim
    | succ => omega
  rcases diff with h|h
  · obtain ⟨L,R,c,p⟩ := parallelReturns_aux_cut mem h
    exact ⟨L,R,c,.inl p⟩
  obtain ⟨L,R,c,p⟩ := parallelReturns_aux_cut (fun i ↦ (mem i).symm) (fun i j ↦ h j i)
  exact ⟨L,R,c,.inr fun i ↦ (p i).symm⟩

open private Shared.Packet.increasing from GroupOptimization.DeltaModularIP.Shared.Packet.Bracket

omit [Fintype V] [Fintype E] in
private theorem parallelReturns_aux_hit (τ : EulerTour H' C)
    (pack : WordPackingAtMost H' a) (ha : 1 ≤ a) {𝓣} (ht : Tracks τ 𝓣) (ho : Orderly τ 𝓣)
    (T : Fin (j+2) → Set (Fin τ.n)) (hT : ∀ i, T i ∈ 𝓣) :
    ∃ R : Finset (Fin τ.n), R.card ≤ a ∧
      ∀ {r} (z : Fin r → Chain τ T), ParallelReturns z → 3*(j+1)+2 ≤ r →
      ∀ S : Set (Fin τ.n), S.OrdConnected →
      (∀ u, (z u).departure 0 ∈ S ∧ (z u).arrival (Fin.last _) ∈ S) →
      ∃ x ∈ R, x ∈ S := by
  classical
  let d := 3*(j+1)+2
  let D := univ.filter fun p : Fin τ.n × Fin τ.n ↦ p.1 ≤ p.2 ∧
    ∃ z : Fin d → Chain τ T, ParallelReturns z ∧ (StrictMono fun i ↦ (z i).arrival 0) ∧
      ∀ i, (z i).arrival 0 ∈ Set.Icc p.1 p.2 ∧ (z i).arrival (Fin.last _) ∈ Set.Icc p.1 p.2
  obtain ⟨A,sub,sep,hit⟩ := Shared.Piercing.earliest Prod.fst Prod.snd D
    (fun p hp ↦ (mem_filter.mp hp).2.1)
  have le (p) (h : p ∈ A) := (mem_filter.mp (sub h)).2.1
  have sz : A.card ≤ a := by
    by_contra! h
    have inj : Set.InjOn Prod.fst (A : Set (Fin τ.n × Fin τ.n)) := by
      intro i hi l hl eq
      by_contra ne
      exact Set.disjoint_left.mp (sep hi hl ne) (Set.left_mem_Icc.mpr (le i hi))
        (by rw [eq]; exact Set.left_mem_Icc.mpr (le l hl))
    obtain ⟨f,hf,inc⟩ := Shared.Packet.increasing A Prod.fst inj
      (show a+1 ≤ A.card from h)
    choose Z ret mono cover using fun u ↦ (mem_filter.mp (sub (hf u))).2.2
    apply parallelReturns_aux_packet τ pack ha ht ho hT Z rfl ret mono
    intro u v lt i l
    have diff : f u ≠ f v := fun eq ↦ (inc lt).ne (congrArg Prod.fst eq)
    have gap : (f u).2 < (f v).1 := lt_of_not_ge fun h ↦
      Set.disjoint_left.mp (sep (hf u) (hf v) diff) ⟨(inc lt).le,h⟩ (Set.left_mem_Icc.mpr (le _ (hf v)))
    exact (max_le (cover u i).1.2 (cover u i).2.2).trans_lt
      (gap.trans_le (le_min (cover v l).1.1 (cover v l).2.1))
  refine ⟨A.image Prod.snd,card_image_le.trans sz,?_⟩
  intro r z ret big S hS mem
  have inj : Function.Injective (fun i ↦ (z i).arrival 0) := by
    intro i l eq
    by_contra ne
    exact Set.disjoint_left.mp (ret.2.2.2.1 0 ne)
      (show (z i).arrival 0 ∈ (z i).span 0 from Set.left_mem_uIcc)
      (by change (z i).arrival 0 = (z l).arrival 0 at eq; rw [eq]; exact Set.left_mem_uIcc)
  obtain ⟨f,_,inc⟩ := Shared.Packet.increasing univ _ inj.injOn
    (show d ≤ (univ : Finset (Fin r)).card by simpa [d] using big)
  have fi : Function.Injective f := fun _ _ eq ↦ inc.injective
    (congrArg (fun i ↦ (z i).arrival 0) eq)
  have family : ParallelReturns (z ∘ f) := by
    obtain ⟨h₁,h₂,h₃,h₄,L,R,c,s⟩ := ret
    refine ⟨h₁,h₂,h₃,fun i _ _ h ↦ h₄ i (fi.ne h),L,R,c,?_⟩
    exact s.imp (fun g i ↦ g (f i)) (fun g i ↦ g (f i))
  have ne : S.Nonempty := ⟨_,(mem ⟨0,by omega⟩).1⟩
  obtain ⟨x,hx,min⟩ := Set.exists_min_image S id (Set.toFinite _) ne
  obtain ⟨y,hy,max⟩ := Set.exists_max_image S id (Set.toFinite _) ne
  have hm : (x,y) ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _, min _ hy,z ∘ f,family,inc,?_⟩
    intro i
    have a := (mem (f i)).1
    rw [← (z (f i)).first] at a
    have b := (mem (f i)).2
    exact ⟨⟨min _ a,max _ a⟩,min _ b,max _ b⟩
  obtain ⟨p,hp,c⟩ := hit _ hm
  exact ⟨_,mem_image_of_mem _ hp,hS.out hx hy c⟩

private def parallelReturns_aux_few (τ : EulerTour H' C)
    (𝓣 : Finset (Set (Fin τ.n))) (s : ℕ) : Prop :=
  ∀ {j r : ℕ}, j < s → ∀ T : Fin (j+2) → Set (Fin τ.n), (∀ i, T i ∈ 𝓣) →
    ∀ z : Fin r → Chain τ T, ParallelReturns z → r < 3*(j+1)+2

omit [Fintype V] [Fintype E] in
private theorem parallelReturns_aux_simultaneous (τ : EulerTour H' C)
    (pack : WordPackingAtMost H' a) (ha : 1 ≤ a) {𝓣} (ht : Tracks τ 𝓣) (ho : Orderly τ 𝓣)
    (j : ℕ) :
    ∃ R : Finset (Fin τ.n), R.card ≤ a * 𝓣.card^(j+1) ∧
      ∀ (T : Fin (j+2) → Set (Fin τ.n)), (∀ i, T i ∈ 𝓣) →
      ∀ {r} (z : Fin r → Chain τ T), ParallelReturns z → 3*(j+1)+2 ≤ r →
      ∀ S : Set (Fin τ.n), S.OrdConnected →
      (∀ u, (z u).departure 0 ∈ S ∧ (z u).arrival (Fin.last _) ∈ S) →
      ∃ x ∈ R, x ∈ S := by
  classical
  let L (p : Fin (j+1) → 𝓣) := Fin.snoc (α := fun _ ↦ Set (Fin τ.n)) (fun i ↦ (p i).val) (p 0).val
  have mem (p) (i : Fin (j+2)) : L p i ∈ 𝓣 := by
    cases i using Fin.lastCases <;> simp [L]
  choose F sz hit using fun p ↦ parallelReturns_aux_hit τ pack ha ht ho _ (mem p)
  refine ⟨univ.biUnion F, (card_biUnion_le_card_mul univ F a (fun p _ ↦ sz p)).trans
    (by simp [mul_comm]),?_⟩
  intro T hT r z ret big S hs keep
  let p i : 𝓣 := ⟨T (Fin.castSucc i),hT _⟩
  have eq : T = L p := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [L,p,ret.2.1]
    | cast i => simp [L,p]
  have aux : ∀ (U : Fin (j+2) → Set (Fin τ.n)), U = L p →
      ∀ z : Fin r → Chain τ U, ParallelReturns z →
      (∀ u, (z u).departure 0 ∈ S ∧ (z u).arrival (Fin.last _) ∈ S) → ∃ x ∈ univ.biUnion F, x ∈ S := by
    rintro _ rfl z ret k
    obtain ⟨x,hx,h⟩ := hit p z ret big S hs k
    exact ⟨_,mem_biUnion.mpr ⟨_,mem_univ _,hx⟩,h⟩
  exact aux T eq z ret keep

omit [Fintype V] [Fintype E] in
private theorem parallelReturns_aux_advance (τ : EulerTour H' C)
    (pack : WordPackingAtMost H' a) (ha : 1 ≤ a) {𝓣} (ht : Tracks τ 𝓣) (ho : Orderly τ 𝓣)
    (prev : parallelReturns_aux_few τ 𝓣 j) :
    ∃ U, Refines τ U 𝓣 ∧ U.card ≤ 𝓣.card + 2*a*𝓣.card^(j+1) ∧
      parallelReturns_aux_few τ U (j+1) := by
  classical
  obtain ⟨R,sz,hit⟩ := parallelReturns_aux_simultaneous τ pack ha ht ho j
  obtain ⟨U,ref,bound,single⟩ := orderlyContacts_aux_cut τ ht R
  refine ⟨U,ref,bound.trans (Nat.add_le_add_left (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ sz) _),?_⟩
  choose! g hg sub using ref.2
  intro m r le T hT z ret
  cases r with
  | zero => omega
  | succ r =>
    have loop : simple T := ⟨ret.2.1,ret.2.2.1⟩
    have old i := hg _ (hT i)
    have inc i := sub _ (hT i)
    by_cases good : simple (g ∘ T)
    · obtain ⟨w,par,left,right⟩ := parallelReturns_aux_restrict τ ret.2.2.2.1 id id
        ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩ (g ∘ T) inc (fun i ↦ (ht.1 _ (old i)).2.2)
      simp only [id_eq] at left right
      have fam : ParallelReturns w := by
        apply parallelReturns_aux_return τ par good
        obtain ⟨L,Q,⟨_,_,_,lt⟩,cross⟩ := ret.2.2.2.2
        simp only [left,right]
        exact cross.imp (fun h i l ↦ lt _ (h i).1 _ (h l).2)
          (fun h i l ↦ lt _ (h l).2 _ (h i).1)
      rcases (Nat.le_of_lt_succ le).eq_or_lt with rfl|less
      · by_contra! big
        have keep (u) : (w u).departure 0 ∈ T 0 ∧ (w u).arrival (Fin.last _) ∈ T 0 := by
          rw [left,right]
          refine ⟨((z u).link 0).1,?_⟩
          rw [loop.1]; exact ((z u).link (Fin.last _)).2.1
        obtain ⟨x,hx,hm⟩ := hit _ old w fam big (T 0) (ref.1.1 _ (hT _)).2.1 keep
        have eq (u) := single _ (hT 0) x hm hx _ (keep u).1
        let i : Fin (r+1) := ⟨1,by omega⟩
        apply Set.disjoint_left.mp (par 0 (show (0 : Fin (r+1)) ≠ i by simp [i]))
          (show x ∈ (w 0).span 0 from (eq 0) ▸ Set.right_mem_uIcc)
        exact (eq i) ▸ Set.right_mem_uIcc
      exact prev less _ old w fam
    obtain ⟨s,lt,i,l,seg,ne,small⟩ := shorter g T loop good
    obtain ⟨w,par,left,right⟩ := parallelReturns_aux_restrict τ ret.2.2.2.1 i l seg
      (g ∘ T ∘ i) (fun t ↦ inc _) (fun t ↦ (ht.1 _ (old _)).2.2)
    have a (u) : (w u).departure 0 ∈ T (i 0) := by
      rw [left,show i 0 = _ from seg.left 0]
      exact ((z u).link _).1
    have b (u) : (w u).arrival (Fin.last _) ∈ T (i (Fin.last _)) := by
      rw [right,show i (Fin.last _) = _ from seg.right (Fin.last s)]
      exact ((z u).link _).2.1
    have d := ref.1.2.1 (hT _) (hT _) ne
    have h₁ := (ref.1.1 _ (hT (i 0))).2.1
    have h₂ := (ref.1.1 _ (hT (i (Fin.last _)))).2.1
    have fam : ParallelReturns w := by
      apply parallelReturns_aux_return τ par small
      rcases le_total ((w 0).departure 0) ((w 0).arrival (Fin.last _)) with h|h
      · exact .inl fun x y ↦ disjointWitnesses_aux_order h₁ h₂ d (a 0) (b 0) h _ (a x) _ (b y)
      exact .inr fun x y ↦ disjointWitnesses_aux_order h₂ h₁ d.symm (b 0) (a 0) h _ (b y) _ (a x)
    have lim := prev (show s < j by omega) _ (fun t ↦ old _) w fam
    omega

omit [Fintype V] [Fintype E] in
private theorem parallelReturns_aux_stages (τ : EulerTour H' C)
    (pack : WordPackingAtMost H' a) (ha : 1 ≤ a) {𝓣} (ht : Tracks τ 𝓣) (ho : Orderly τ 𝓣)
    (bound : 𝓣.card ≤ k) (n : ℕ) :
    ∃ U, Refines τ U 𝓣 ∧
      U.card ≤ (List.range' 2 n).foldl (fun u i ↦ u + 2*a*u^i) k ∧
      parallelReturns_aux_few τ U (n+1) := by
  induction n with
  | zero =>
    refine ⟨𝓣,⟨ht,fun t h ↦ ⟨t,h,Set.Subset.rfl⟩⟩,bound,?_⟩
    intro j r lt T _ z ret
    have := ret.1
    omega
  | succ n ih =>
    obtain ⟨S,hs,sz,prev⟩ := ih
    obtain ⟨U,hu,card,few⟩ := parallelReturns_aux_advance τ pack ha hs.1
      (orderlyContacts_aux_refine τ ht ho hs) prev
    refine ⟨U,⟨hu.1,?_⟩,?_,few⟩
    · intro T h
      obtain ⟨A,hA,t⟩ := hu.2 _ h
      obtain ⟨B,hB,s⟩ := hs.2 _ hA
      exact ⟨_,hB,t.trans s⟩
    rw [List.range'_1_concat,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,show 2+n = n+1+1 by omega]
    exact card.trans (Nat.add_le_add sz (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sz _)))

private theorem parallelReturns_aux_long (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    {𝓣} (ht : Tracks τ 𝓣) (ho : Orderly τ 𝓣) {T : Fin (j+2) → Set (Fin τ.n)}
    (hT : ∀ i, T i ∈ 𝓣) {z : Fin k → Chain τ T} (ret : ParallelReturns z)
    (big : cList a b ≤ j+1) : k < cCh a b := by
  let m := 2 * aPlus a b - 1
  have len : m+2 = cList a b := by unfold m cList aPlus; omega
  let i := Fin.castLE (show m+2 ≤ j+2 by omega)
  let l := Fin.castLE (show m+1 ≤ j+1 by omega)
  have seg : Segment i l := ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
  have inj : Function.Injective (T ∘ i) := by
    let g := Fin.castLE (show m+2 ≤ j+1 by omega)
    intro x y eq
    have h : g x = g y := ret.2.2.1 (a₁ := g x) (a₂ := g y) eq
    exact Fin.ext (congrArg (@Fin.val (j+1)) h)
  obtain ⟨w,par,_⟩ := parallelReturns_aux_restrict τ ret.2.2.2.1 i l seg (T ∘ i)
    (fun _ ↦ Set.Subset.rfl) (fun t ↦ (ht.1 _ (hT _)).2.2)
  by_contra! h
  apply parallelChains hH τ 𝓣 ht ho len _ (fun t ↦ hT _) inj
  exact ⟨fun u ↦ w (Fin.castLE h u),fun t _ _ ne ↦ par t (fun he ↦ ne
    (Fin.ext (congrArg (@Fin.val k) he)))⟩

end

/-- Lemma L.6 (Parallel returns). Starting with the at most k₁ orderly tracks
of Lemma L.4(ii), cut further into at most c_tr tracks so that each family of
parallel returns has fewer than c_ret members. -/
theorem parallelReturns (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    (𝓣 : Finset (Set (Fin τ.n))) (h𝓣 : Tracks τ 𝓣) (ho : Orderly τ 𝓣)
    (hk : 𝓣.card ≤ k₁ a q b) :
    ∃ 𝓣', Refines τ 𝓣' 𝓣 ∧ 𝓣'.card ≤ cTr a q b ∧ FewParallelReturns τ 𝓣' a b := by
  obtain ⟨U,ref,bound,few⟩ := parallelReturns_aux_stages τ hH.words (le_max_left ..)
    h𝓣 ho hk (cList a b - 2)
  refine ⟨U,ref,bound,?_⟩
  intro j r T hT z ret
  cases j with
  | zero => have := ret.1; omega
  | succ j =>
    unfold cRet
    by_cases big : cList a b ≤ j+1
    · have := parallelReturns_aux_long hH τ ref.1 (orderlyContacts_aux_refine τ h𝓣 ho ref)
        hT ret big
      omega
    have := few (by omega : j < cList a b - 2 + 1) T hT z ret
    omega

end GroupOptimization.DeltaModularIP
end
