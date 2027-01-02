import GroupOptimization.DeltaModularIP.OrderedPartitions
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.CutwidthAndBalancing.Boundary
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ProximityForSignedFlowsWithTablesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace cutwidthAndBalancing_aux_test

open Finset Function cutwidthAndBalancing_aux_deletions

variable {n m q : ℕ} {H : SignedGraph (Fin n) (Fin m)} {X : Finset (Fin n)}

private lemma fixed {α : Type} [Fintype α] (f : Finset α → Finset α)
    (h : ∀ S, S ⊆ f S) (B : Finset α) (t : ℕ) (ht : Fintype.card α ≤ t) :
    f (f^[t] B) = f^[t] B := by
  by_contra ne
  have grow (j : ℕ) (hj : j ≤ t) : f^[j] B ⊂ f^[j+1] B := by
    rw [iterate_succ_apply']
    refine ⟨h _,fun sub ↦ ne ?_⟩
    have same := Subset.antisymm sub (h _)
    rw [← Nat.sub_add_cancel hj, iterate_add_apply, iterate_fixed same, same]
  have inc (j : ℕ) (hj : j ≤ t + 1) : j ≤ (f^[j] B).card := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (card_lt_card (grow j (by omega))))
  exact (Nat.not_succ_le_self t) ((inc _ le_rfl).trans ((card_le_univ _).trans ht))

/-- Remove a vertex when one of its two states has no remaining outgoing arc. -/
private def exits (H : SignedGraph (Fin n) (Fin m)) (S : Finset (Fin n)) (v : Fin n)
    (z : ℤˣ) : Prop :=
  ∃ e, (v = H.left e ∧ z = H.ε e ∧ H.right e ∉ S) ∨
       (v = H.right e ∧ z = H.ε' e ∧ H.left e ∉ S)

private def prune (H : SignedGraph (Fin n) (Fin m)) (S : Finset (Fin n)) :=
  S ∪ univ.filter fun v ↦ ¬ (exits H S v 1 ∧ exits H S v (-1))

private lemma prune_mono (H : SignedGraph (Fin n) (Fin m)) (S : Finset (Fin n)) :
    S ⊆ prune H S := subset_union_left

private lemma orbit {A : Type} [Finite A] (f : A → A) (a : A) :
    ∃ (k : ℕ) (_ : 0 < k) (v : Fin k ↪ A), ∀ i, f (v i) = v (SignedGraph.next i) := by
  have dup : ∃ i j : ℕ, i < j ∧ f^[i] a = f^[j] a := by
    obtain ⟨i,j,h,g⟩ := Finite.exists_ne_map_eq_of_infinite fun k ↦ f^[k] a
    rcases lt_or_gt_of_ne h with l|l
    · exact ⟨i,j,l,g⟩
    exact ⟨j,i,l,g.symm⟩
  obtain ⟨i,j,ij,eq⟩ := dup
  let x := f^[i] a
  have per : IsPeriodicPt f (j-i) x := by
    change f^[j-i] (f^[i] a) = _
    rw [← iterate_add_apply,Nat.sub_add_cancel ij.le]
    exact eq.symm
  let k := minimalPeriod f x
  let v := fun r : Fin k ↦ f^[r.val] x
  have inj : Injective v := fun s t h ↦ Fin.ext (iterate_injOn_Iio_minimalPeriod
    (f := f) (x := x) s.isLt t.isLt h)
  refine ⟨k,per.minimalPeriod_pos (by omega),⟨v,inj⟩,fun r ↦ ?_⟩
  change f (f^[r.val] x) = f^[(r.val+1)%minimalPeriod f x] x
  rw [iterate_mod_minimalPeriod_eq,iterate_succ_apply']

private lemma stripped (hl : Loopless H) (hq : H.PackingAtMost q) (hit : Hit H X) :
    (prune H)^[n] X = univ := by
  obtain ⟨s,hs⟩ := switching hl hit
  let S := (prune H)^[n] X
  have stable : prune H S = S := fixed _ (prune_mono H) X _ (by simp)
  have sub (j) : X ⊆ (prune H)^[j] X := by
    induction j with
    | zero => exact Subset.rfl
    | succ j ih => rw [iterate_succ_apply']; exact ih.trans (prune_mono ..)
  let A := {x : Fin n × ℤˣ // x.1 ∉ S}
  have step (x : A) : ∃ (y : A) (e : Fin m), H.CoverArc e x.val y.val := by
    have ok : exits H S x.val.1 1 ∧ exits H S x.val.1 (-1) := by
      by_contra bad
      apply x.property
      have sub' : prune H S ⊆ S := stable.le
      exact sub' (mem_union_right S (mem_filter.mpr ⟨mem_univ _,bad⟩))
    have ok' : exits H S x.val.1 x.val.2 := by
      rcases Int.units_eq_one_or x.val.2 with h|h
      · rw [h]; exact ok.1
      rw [h]; exact ok.2
    obtain ⟨e,⟨u,v,hy⟩|⟨u,v,hy⟩⟩ := ok'
    · exact ⟨⟨(H.right e,-H.ε' e),hy⟩,e,.inl ⟨Prod.ext u v,rfl⟩⟩
    exact ⟨⟨(H.left e,-H.ε e),hy⟩,e,.inr ⟨Prod.ext u v,rfl⟩⟩
  choose f edge link using step
  refine eq_univ_iff_forall.mpr fun v ↦ ?_
  by_contra hv
  obtain ⟨k,hk,w,t⟩ := orbit f ⟨(v,1),hv⟩
  let C : Words.DirectedCycle H :=
    ⟨k,hk,w.trans (Function.Embedding.subtype _),fun i ↦ edge (w i),
      fun i ↦ by have c := link (w i); rw [t] at c; exact c⟩
  exact noCycle hl hq hit hs C fun i hi ↦ (w i).property (sub n hi)

private lemma word_exits (hl : Loopless H) {F : Finset (Fin m)} (word : H.Word F)
    (sub : ∀ e ∈ F, H.left e ∉ X ∧ H.right e ∉ X)
    (v : Fin n) (touch : ∃ e ∈ F, v = H.left e ∨ v = H.right e) (z : ℤˣ) :
    exits H X v z := by
  by_contra h
  have neg (e) (he : e ∈ F) : (z : ℤ) * H.incidence v e =
      if v = H.left e ∨ v = H.right e then -1 else 0 := by
    have l (hv : v = H.left e) : z = -H.ε e := by
      have ne : z ≠ H.ε e := fun p ↦ h ⟨e,.inl ⟨hv,p,(sub e he).2⟩⟩
      rcases Int.units_eq_one_or z with a|a <;> rcases Int.units_eq_one_or (H.ε e) with b|b <;>
        simp [a,b] at ne ⊢
    have r (hv : v = H.right e) : z = -H.ε' e := by
      have ne : z ≠ H.ε' e := fun p ↦ h ⟨e,.inr ⟨hv,p,(sub e he).1⟩⟩
      rcases Int.units_eq_one_or z with a|a <;> rcases Int.units_eq_one_or (H.ε' e) with b|b <;>
        simp [a,b] at ne ⊢
    by_cases a : v = H.left e
    · have b : v ≠ H.right e := a ▸ hl e
      rcases Int.units_eq_one_or (H.ε e) with s|s <;>
        simp only [SignedGraph.incidence,Matrix.of_apply,ite_eq_left a,ite_eq_right b,l a,s,
          ite_eq_left (Or.inl a : v = H.left e ∨ v = H.right e)] <;> norm_num
    by_cases b : v = H.right e
    · rcases Int.units_eq_one_or (H.ε' e) with s|s <;>
        simp only [SignedGraph.incidence,Matrix.of_apply,ite_eq_right a,ite_eq_left b,r b,s,
          ite_eq_left (Or.inr b : v = H.left e ∨ v = H.right e)] <;> norm_num
    simp [SignedGraph.incidence,a,b]
  have lt : ∑ e ∈ F, (z : ℤ) * H.incidence v e < 0 := by
    obtain ⟨e,he,u⟩ := touch
    refine sum_neg' (fun e he ↦ ?_) ⟨e,he,?_⟩
    · rw [neg e he]; split <;> decide
    rw [neg e he,ite_eq_left u]
    decide
  rw [← mul_sum,word.2,mul_zero] at lt
  exact lt.false

private lemma no_word (hl : Loopless H) (empty : (prune H)^[n] X = univ)
    {F : Finset (Fin m)} (word : H.Word F)
    (sub : ∀ e ∈ F, H.left e ∉ X ∧ H.right e ∉ X) : False := by
  have stay (j : ℕ) : ∀ e ∈ F, H.left e ∉ (prune H)^[j] X ∧ H.right e ∉ (prune H)^[j] X := by
    induction j with
    | zero => exact sub
    | succ j ih =>
      intro e he
      have out (v) (hv : v = H.left e ∨ v = H.right e) (ho : v ∉ (prune H)^[j] X) :
          v ∉ (prune H)^[j+1] X := by
        rw [iterate_succ_apply']
        intro h
        have both := word_exits hl word ih v ⟨e,he,hv⟩
        exact (mem_filter.mp ((mem_union.mp h).resolve_left ho)).2 ⟨both 1,both (-1)⟩
      exact ⟨out _ (.inl rfl) (ih e he).1,out _ (.inr rfl) (ih e he).2⟩
  obtain ⟨e,he⟩ := word.1
  exact (stay n e he).1 (empty.symm ▸ mem_univ _)

private lemma signed {s : Fin n → ℤˣ} (hs : Switches H X ∅ s) (e : Fin m)
    (l : H.left e ∉ X) (r : H.right e ∉ X) :
    H.σ e = s (H.left e) * s (H.right e) := by
  have h := hs e (notMem_empty _) l r
  rcases Int.units_eq_one_or (s (H.left e)) with a|a <;>
    rcases Int.units_eq_one_or (s (H.right e)) with b|b <;>
    rcases Int.units_eq_one_or (H.ε e) with c|c <;>
    rcases Int.units_eq_one_or (H.ε' e) with d|d <;>
      simp [SignedGraph.switch,SignedGraph.σ,a,b,c,d] at h ⊢

private lemma hit_of_test (hl : Loopless H) {s : Fin n → ℤˣ}
    (hs : Switches H X ∅ s) (empty : (prune H)^[n] X = univ) : Hit H X := by
  intro C hC
  by_contra! out
  have off (i) : H.left (C.edge i) ∉ X ∧ H.right (C.edge i) ∉ X := by
    rcases C.follows i with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> exact ⟨out _,out _⟩
  rcases hC with neg|word
  · have eq (i) : H.σ (C.edge i) = s (C.vertex i) * s (C.vertex (SignedGraph.next i)) := by
      rw [signed hs _ (off i).1 (off i).2]
      rcases C.follows i with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
      exact mul_comm ..
    let p := Equiv.ofBijective (@SignedGraph.next C.length)
      proximityForSignedFlowsWithTables_aux_moves.next_inj.bijective_of_finite
    have same : ∏ i, s (C.vertex (SignedGraph.next i)) = ∏ i, s (C.vertex i) :=
      Equiv.prod_comp p (fun i ↦ s (C.vertex i))
    unfold SignedGraph.Cycle.Unbalanced at neg
    simp only [eq,prod_mul_distrib,same] at neg
    rcases Int.units_eq_one_or (∏ i, s (C.vertex i)) with a|a <;> simp [a] at neg
  refine no_word hl empty word fun e he ↦ ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact off i

/-- Propagate a root and its switching sign through each component. -/
private def link (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n))
    (u v : Fin n) (e : Fin m) := u ∉ X ∧ v ∉ X ∧ H.Joins e u v

private def adj (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n))
    (u v : Fin n) := u = v ∨ ∃ e, link H X u v e

private def parity (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n))
    (u v : Fin n) : ℤˣ :=
  if ∃ e, link H X u v e ∧ H.σ e = -1 then -1 else 1

private abbrev Lab (n : ℕ) := Fin n → Fin n × ℤˣ

private lemma opt (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n))
    (s : Lab n) (v : Fin n) : ∃ u, adj H X u v ∧ ∀ w, adj H X w v → (s u).1 ≤ (s w).1 := by
  let A := univ.filter fun w ↦ adj H X w v
  obtain ⟨u,hu,low⟩ := exists_min_image A (fun w ↦ (s w).1)
    ⟨v,mem_filter.mpr ⟨mem_univ _,.inl rfl⟩⟩
  exact ⟨u,(mem_filter.mp hu).2,fun w hw ↦ low w (mem_filter.mpr ⟨mem_univ _,hw⟩)⟩

private def advance (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n))
    (s : Lab n) (v : Fin n) : Fin n × ℤˣ :=
  let u := GroupSFM.Machine.pick (opt H X s v)
  ((s u).1,(s u).2 * parity H X u v)

private def labels (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n)) (j : ℕ) :=
  (advance H X)^[j] (fun v ↦ (v,1))

private def root (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n)) (v : Fin n) :=
  (labels H X (n*n) v).1

private def color (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n)) (v : Fin n) :=
  (labels H X (n*n) v).2

private lemma along {v u : Fin n} (h : adj H X u v) (j) :
    (labels H X (j+1) v).1 ≤ (labels H X j u).1 := by
  unfold labels
  rw [iterate_succ_apply']
  exact (GroupSFM.Machine.pick_spec (opt H X (labels H X j) v)).2 u h

private lemma adjacent {v u : Fin n} (h : adj H X u v) : adj H X v u := by
  rcases h with h|⟨e,l,r,t⟩
  · exact .inl h.symm
  exact .inr ⟨e,r,l,Or.symm t⟩

private lemma root_eq {v u : Fin n} (h : adj H X u v) : root H X u = root H X v := by
  let f := fun j i ↦ (labels H X j i).1
  let P := fun j ↦ ∀ v, f (j+1) v = f j v
  have eq (j) (hj : P j) {u v} (e : adj H X u v) : f j u = f j v :=
    le_antisymm ((hj u).symm.trans_le (along (adjacent e) j)) ((hj v).symm.trans_le (along e j))
  have stable (j) (hj : P j) : P (j+1) := by
    intro v
    let u := GroupSFM.Machine.pick (opt H X (labels H X (j+1)) v)
    have a := (GroupSFM.Machine.pick_spec (opt H X (labels H X (j+1)) v)).1
    have same : f (j+1) u = f (j+1) v := by rw [hj,hj,eq j hj a]
    change (labels H X (j+1+1) v).1 = _
    unfold labels
    rw [iterate_succ_apply']
    exact same
  suffices P (n*n) from eq _ this h
  let w (j) := ∑ v, (f j v).val
  have bound : w 0 ≤ n*n := by
    calc
      _ ≤ ∑ _ : Fin n, n := sum_le_sum fun i _ ↦ (f 0 i).isLt.le
      _ = _ := by simp
  have decr (j) (hj : ¬ P j) : w (j+1) < w j := by
    obtain ⟨v,hv⟩ := not_forall.mp hj
    have down (i) : f (j+1) i ≤ f j i := along (.inl rfl : adj H X i i) j
    exact sum_lt_sum (fun i _ ↦ down i) ⟨v,mem_univ _,lt_of_le_of_ne (down v) (fun h ↦ hv (Fin.ext h))⟩
  by_contra no
  have many (j) (hj : j ≤ n*n) : ¬ P j ∧ w j + j ≤ w 0 := by
    have bad (k : ℕ) : P j → P (j+k) := by
      intro t
      induction k with
      | zero => exact t
      | succ k ih => exact stable _ ih
    have b : ¬ P j := fun h ↦ no (by simpa only [Nat.add_sub_of_le hj] using bad (n*n-j) h)
    refine ⟨b,?_⟩
    clear b bad
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have fail : ¬ P j := by
        intro hh
        have aux (k : ℕ) : P (j+k) := by
          induction k with
          | zero => exact hh
          | succ k ih => exact stable _ ih
        exact no (by simpa only [Nat.add_sub_of_le (show j ≤ n*n by omega)] using aux (n*n-j))
      have := decr j fail
      specialize ih (by omega)
      omega
  have := (many (n*n) le_rfl).2
  have := decr _ no
  omega

private lemma root_class {α : Type} (f : Fin n → α)
    (step : ∀ u v, adj H X u v → f u = f v) (v : Fin n) :
    f (root H X v) = f v := by
  suffices ∀ j v, f (labels H X j v).1 = f v from this _ _
  intro j
  induction j with
  | zero => exact fun v ↦ rfl
  | succ j ih =>
    intro v
    unfold labels
    rw [iterate_succ_apply']
    exact (ih _).trans (step _ _ (GroupSFM.Machine.pick_spec (opt H X (labels H X j) v)).1)

private lemma parity_eq {s : Fin n → ℤˣ} (hs : Switches H X ∅ s)
    {u v : Fin n} (a : adj H X u v) : parity H X u v = s u * s v := by
  have sig (e) (h : link H X u v e) : H.σ e = s u * s v := by
    rcases h with ⟨l,r,⟨x,y⟩|⟨x,y⟩⟩
    · rw [signed hs e (x ▸ l) (y ▸ r),x,y]
    rw [signed hs e (x ▸ r) (y ▸ l),x,y,mul_comm]
  unfold parity
  split
  · rename_i h
    obtain ⟨e,he,eq⟩ := h
    exact eq.symm.trans (sig _ he)
  rename_i no
  rcases a with rfl|⟨e,he⟩
  · rcases Int.units_eq_one_or (s u) with h|h <;> simp [h]
  exact ((Int.units_eq_one_or (s u * s v)).resolve_right
    fun h ↦ no ⟨e,he,(sig _ he).trans h⟩).symm

private lemma switched {s : Fin n → ℤˣ} (hs : Switches H X ∅ s) :
    Switches H X ∅ (color H X) := by
  have aux (j) (v) : (labels H X j v).2 = s (labels H X j v).1 * s v := by
    induction j generalizing v with
    | zero =>
      change (1 : ℤˣ) = s v * s v
      rcases Int.units_eq_one_or (s v) with h|h <;> simp [h]
    | succ j ih =>
      let u := GroupSFM.Machine.pick (opt H X (labels H X j) v)
      have hu : adj H X u v := (GroupSFM.Machine.pick_spec (opt H X (labels H X j) v)).1
      unfold labels
      rw [iterate_succ_apply']
      change (labels H X j u).2 * parity H X u v = s (labels H X j u).1 * s v
      rw [ih,parity_eq hs hu]
      rcases Int.units_eq_one_or (s u) with h|h <;> simp [h]
  intro e he l r
  have eq := root_eq (H := H) (X := X) (u := H.left e) (v := H.right e)
    (.inr ⟨e,l,r,.inl ⟨rfl,rfl⟩⟩)
  have col (v) : color H X v = s (root H X v) * s v := aux _ _
  have t := hs e he l r
  simp only [SignedGraph.switch,col,eq,mul_assoc] at t ⊢
  rw [t,mul_neg]

private def test (H : SignedGraph (Fin n) (Fin m)) (X : Finset (Fin n)) :=
  Switches H X ∅ (color H X) ∧ (prune H)^[n] X = univ

private lemma test_iff (hl : Loopless H) (hq : H.PackingAtMost q) :
    test H X ↔ Hit H X := by
  refine ⟨fun h ↦ hit_of_test hl h.1 h.2,fun h ↦ ?_⟩
  obtain ⟨s,hs⟩ := switching hl h
  exact ⟨switched hs,stripped hl hq h⟩

section

open GroupSFM cutwidthAndBalancing_aux_round

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
  {H : ∀ i, SignedGraph (Fin (n i)) (Fin (m i))}
  {v w : ∀ i, Fin (n i)} {e : ∀ i, Fin (m i)}
  {X : ∀ i, Finset (Fin (n i))}

private lemma sameSign {x y : Ω → ℤˣ}
    (p : SP E (fun i ↦ .bit (decide (x i = -1))))
    (q : SP E (fun i ↦ .bit (decide (y i = -1)))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  refine ((p.imp q).conj (q.imp p)).iff fun i ↦ ?_
  rcases Int.units_eq_one_or (x i) with a|a <;>
    rcases Int.units_eq_one_or (y i) with b|b <;> simp [a,b]

private lemma exitsCode (a : SP E (fun i ↦ graphInput (H i)))
    (s : SP E (fun i ↦ .mask (X i))) (p : SP E (fun i ↦ .idx (v i).val))
    (z : ℤˣ) :
    SP E (fun i ↦ .bit (decide (exits (H i) (X i) (v i) z))) := by
  have hz : SP E (fun _ ↦ .bit (decide (z = -1))) := by
    by_cases h : z = -1
    · simpa [h] using Run.yes E
    simpa [h] using Run.no E
  refine (a.snd.len.any (R := fun i e ↦
    (v i = (H i).left e ∧ z = (H i).ε e ∧ (H i).right e ∉ X i) ∨
    (v i = (H i).right e ∧ z = (H i).ε' e ∧ (H i).left e ∉ X i))
    fun D l j ↦ ?_).iff fun _ ↦ Iff.rfl
  let left := fun i : Steps m ↦ (H i.1).left i.2
  let right := fun i : Steps m ↦ (H i.1).right i.2
  have t := (a.snd.pull l).get (i := Sigma.snd) j
  have x := (p.pull l).eqFin (j := left) t.fst.fst
  have y := (p.pull l).eqFin (j := right) t.fst.snd
  have u := (s.pull l).mem (i := left) t.fst.fst
  have r := (s.pull l).mem (i := right) t.fst.snd
  exact (x.conj ((sameSign (hz.pull l) t.snd.fst).conj r.neg)).disj
    (y.conj ((sameSign (hz.pull l) t.snd.snd).conj u.neg))

private lemma pruneCode (a : SP E (fun i ↦ graphInput (H i)))
    (s : SP E (fun i ↦ .mask (X i))) :
    SP E (fun i ↦ .mask (prune (H i) (X i))) := by
  refine s.union (Q := fun _ _ ↦ True) (a.fst.mask fun D l j ↦ ?_)
  have h := exitsCode (a.pull l) (s.pull l) j
  exact ((h 1).conj (h (-1))).neg.iff fun i ↦ by rw [mem_filter]; simp

private lemma stripCode (a : SP E (fun i ↦ graphInput (H i)))
    (s : SP E (fun i ↦ .mask (X i))) :
    SP E (fun i ↦ .bit (decide ((prune (H i))^[n i] (X i) = univ))) := by
  have val : SP E (fun i ↦ .mask ((prune (H i))^[n i] (X i))) := by
    refine a.fst.fold (s := fun i k ↦ .mask ((prune (H i))^[k] (X i))) s
      (Storage.masks a.fst.idx_time) fun _ l _ t ↦ ?_
    exact (pruneCode (a.pull l) t).congr fun _ ↦ by rw [iterate_succ_apply']
  refine (a.fst.univ.subset val).iff fun i ↦ ?_
  exact ⟨fun h ↦ Subset.antisymm (subset_univ _) h,fun h ↦ h ▸ Subset.rfl⟩

private lemma linkCode (a : SP E (fun i ↦ graphInput (H i)))
    (s : SP E (fun i ↦ .mask (X i))) (p : SP E (fun i ↦ .idx (v i).val))
    (q : SP E (fun i ↦ .idx (w i).val)) (k : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (link (H i) (X i) (v i) (w i) (e i)))) := by
  have t := (a.snd.get (i := e) k).fst
  have x : SP E (fun i ↦ .idx ((H i).left (e i)).val) := t.fst
  have y : SP E (fun i ↦ .idx ((H i).right (e i)).val) := t.snd
  exact ((s.mem p).neg.conj ((s.mem q).neg.conj
    (((x.eqFin p).conj (y.eqFin q)).disj ((x.eqFin q).conj (y.eqFin p))))).iff fun _ ↦ Iff.rfl

private lemma adjCode (a : SP E (fun i ↦ graphInput (H i)))
    (s : SP E (fun i ↦ .mask (X i))) (p : SP E (fun i ↦ .idx (v i).val))
    (q : SP E (fun i ↦ .idx (w i).val)) :
    SP E (fun i ↦ .bit (decide (adj (H i) (X i) (v i) (w i)))) := by
  refine ((p.eqFin q).disj (Q := fun _ _ ↦ True) (a.snd.len.any
    (R := fun i e ↦ link (H i) (X i) (v i) (w i) e) fun _ l j ↦ ?_)).iff fun _ ↦ Iff.rfl
  exact linkCode (a.pull l) (s.pull l) (p.pull l) (q.pull l) j

private lemma parityCode (a : SP E (fun i ↦ graphInput (H i)))
    (s : SP E (fun i ↦ .mask (X i))) (p : SP E (fun i ↦ .idx (v i).val))
    (q : SP E (fun i ↦ .idx (w i).val)) :
    SP E (fun i ↦ .bit (decide (parity (H i) (X i) (v i) (w i) = -1))) := by
  have neg : SP E (fun i ↦ .bit (decide
      (∃ e, link (H i) (X i) (v i) (w i) e ∧ (H i).σ e = -1))) := by
    refine a.snd.len.any fun _ l j ↦ ?_
    have z := ((a.snd.pull l).get (i := Sigma.snd) j).snd
    refine ((linkCode (a.pull l) (s.pull l) (p.pull l) (q.pull l) j).conj
      (sameSign z.fst z.snd)).iff fun ⟨i,e⟩ ↦ ?_
    rcases Int.units_eq_one_or ((H i).ε e) with x|x <;>
      rcases Int.units_eq_one_or ((H i).ε' e) with y|y <;> simp [SignedGraph.σ,x,y]
  exact neg.iff fun i ↦ by
    unfold parity
    split <;> rename_i h <;> simp [h]

private def labCode {n : ℕ} (s : Lab n) :=
  Value.vec n fun v ↦ .pair (.idx (s v).1.val) (.bit (decide ((s v).2 = -1)))

private lemma advanceCode {S : ∀ i, Lab (n i)} (a : SP E (fun i ↦ graphInput (H i)))
    (s : SP E (fun i ↦ .mask (X i))) (t : SP E (fun i ↦ labCode (S i))) :
    SP E (fun i ↦ labCode (advance (H i) (X i) (S i))) := by
  refine a.fst.vec fun D l j ↦ ?_
  let f := fun i : Steps n ↦ opt (H i.1) (X i.1) (S i.1) i.2
  have k : SP D (fun i ↦ .idx (Machine.pick (f i)).val) := by
    refine (a.fst.pull l).selectIndex f fun F r u ↦ ?_
    let z := r.trans l
    have hu := adjCode (a.pull z) (s.pull z) u (j.pull r)
    refine hu.conj (Q := fun _ _ ↦ True) ((a.fst.pull z).all fun _ g w ↦ ?_)
    let y := g.trans z
    have hw := adjCode (a.pull y) (s.pull y) w (j.pull (g.trans r))
    have b := (((t.pull z).get (i := Sigma.snd) u).fst.pull g).le
      (((t.pull y).get (i := Sigma.snd) w).fst)
    exact hw.imp b
  have picked := (t.pull l).get (i := fun i ↦ Machine.pick (f i)) k
  exact picked.fst.both (productSign picked.snd (parityCode (a.pull l) (s.pull l) k j))

private lemma labelsCode (a : SP E (fun i ↦ graphInput (H i))) (s : SP E (fun i ↦ .mask (X i))) :
    SP E (fun i ↦ labCode (labels (H i) (X i) (n i * n i))) := by
  let states := fun i j ↦ labCode (labels (H i) (X i) j)
  have init : SP E (fun i ↦ states i 0) := by
    refine a.fst.vec fun D _ j ↦ j.both (Q := fun _ _ ↦ True) ?_
    exact (Run.no D).congr fun _ ↦ by simp [labels]
  have store : Storage E (fun i ↦ n i * n i) states (fun _ _ _ ↦ True) := by
    constructor
    · have hn := a.fst.idx_time.pull (Sigma.fst : Steps (fun i ↦ n i * n i) → Ω)
      exact WordCost.vec hn (WordCost.pair (WordCost.index (hn.pull Sigma.fst)) (.const 1))
    · refine (Small.const 0).mono fun _ ↦ ?_
      simp [states,labCode,Value.width]
  refine (a.fst.mul a.fst).fold init store fun D l _ h ↦ ?_
  exact (advanceCode (a.pull l) (s.pull l) h).congr fun _ ↦ by
    unfold states labels
    rw [iterate_succ_apply']

private lemma colorCode (a : SP E (fun i ↦ graphInput (H i))) (s : SP E (fun i ↦ .mask (X i))) :
    SP E (fun i ↦ switchOutput (color (H i) (X i))) := by
  have t := labelsCode a s
  exact a.fst.vec fun _ l j ↦ ((t.pull l).get (i := Sigma.snd) j).snd

private lemma testCode (a : SP E (fun i ↦ graphInput (H i))) (s : SP E (fun i ↦ .mask (X i))) :
    SP E (fun i ↦ .bit (decide (test (H i) (X i)))) := by
  have b := badCode a (colorCode a s)
  have sw : SP E (fun i ↦ .bit (decide (Switches (H i) (X i) ∅ (color (H i) (X i))))) := by
    have run := a.snd.len.all (R := fun i e ↦
        (H i).left e ∉ X i → (H i).right e ∉ X i → e ∉ bad (H i) (color (H i) (X i)))
      fun D l j ↦ by
        have t := ((a.snd.pull l).get (i := Sigma.snd) j).fst
        have x := (s.pull l).mem (i := fun i : Steps m ↦ (H i.1).left i.2) t.fst
        have y := (s.pull l).mem (i := fun i : Steps m ↦ (H i.1).right i.2) t.snd
        exact x.neg.imp (y.neg.imp ((b.pull l).mem j).neg)
    exact run.iff fun i ↦ by simp only [Switches,bad,mem_filter,mem_univ,true_and,not_not,
      notMem_empty,not_false_eq_true,forall_const]
  exact (sw.conj (stripCode a s)).iff fun _ ↦ Iff.rfl

end

variable {a b w : ℕ}

private def outside (p : Equiv.Perm (Fin n)) (Z : Finset (Fin n)) (i : Fin n) :=
  univ.filter fun v ↦ i < p v ∨ ∃ z, z ∈ Z ∧ p v ≤ z

private def mark (H : SignedGraph (Fin n) (Fin m)) (p : Equiv.Perm (Fin n))
    (Z : Finset (Fin n)) (i : Fin n) :=
  if test H (outside p Z i) then Z else insert i Z

private def marks (H : SignedGraph (Fin n) (Fin m)) (p : Equiv.Perm (Fin n)) :
    ℕ → Finset (Fin n)
  | 0 => ∅
  | j+1 => if h : j < n then mark H p (marks H p j) ⟨j,h⟩ else marks H p j

private lemma marks_succ (H : SignedGraph (Fin n) (Fin m)) (p : Equiv.Perm (Fin n))
    (i : Fin n) : marks H p (i.val+1) = mark H p (marks H p i.val) i := by
  rw [marks,dite_eq_left i.isLt]

private lemma marks_le (H : SignedGraph (Fin n) (Fin m)) (p : Equiv.Perm (Fin n)) :
    Monotone (marks H p) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rw [marks]
  split
  · unfold mark
    split
    · exact le_rfl
    exact subset_insert ..
  exact le_rfl

private lemma earlier (H : SignedGraph (Fin n) (Fin m)) (p : Equiv.Perm (Fin n))
    {j : ℕ} {z : Fin n} (hz : z ∈ marks H p j) : z.val < j := by
  induction j with
  | zero => simp [marks] at hz
  | succ j ih =>
    rw [marks] at hz
    split at hz
    · unfold mark at hz
      split at hz
      · exact Nat.lt_succ_of_lt (ih hz)
      rcases mem_insert.mp hz with rfl|h
      · exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt (ih h)
    exact Nat.lt_succ_of_lt (ih hz)

private lemma marked (hl : Loopless H) (hq : H.PackingAtMost q) (p : Equiv.Perm (Fin n))
    {U : Set (Fin n)} (hu : object H U) :
    ∃ z ∈ marks H p n, (∃ x ∈ U, p x ≤ z) ∧ ∃ y ∈ U, z ≤ p y := by
  obtain ⟨C,rfl,hC⟩ := hu
  obtain ⟨i,_,high⟩ := exists_max_image univ (fun i ↦ p (C.vertex i))
    ⟨⟨0,C.positive⟩,mem_univ _⟩
  let z := p (C.vertex i)
  by_cases yes : test H (outside p (marks H p z.val) z)
  · obtain ⟨j,h⟩ := (test_iff hl hq).mp yes C hC
    obtain ⟨u,hu,le⟩ := (mem_filter.mp h).2.resolve_left (not_lt_of_ge (high j (mem_univ _)))
    exact ⟨u,marks_le H p z.isLt.le hu,⟨_,Set.mem_range_self j,le⟩,_,Set.mem_range_self i,
      Nat.le_of_lt (earlier H p hu)⟩
  have new : z ∈ marks H p (z.val+1) := by
    rw [marks_succ,mark,ite_eq_right yes]
    exact mem_insert_self ..
  exact ⟨z,marks_le H p z.isLt new,⟨_,Set.mem_range_self i,le_rfl⟩,_,Set.mem_range_self i,le_rfl⟩

private lemma disjoint_markers (hl : Loopless H) (hq : H.PackingAtMost q)
    (p : Equiv.Perm (Fin n)) (j : ℕ) :
    ∃ D : Finset (Set (Fin n)), (∀ U ∈ D, object H U) ∧
      (↑D : Set (Set (Fin n))).Pairwise Disjoint ∧ (marks H p j).card ≤ D.card ∧
      ∀ U ∈ D, ∃ z ∈ marks H p j, ∀ v ∈ U, p v ≤ z := by
  induction j with
  | zero => exact ⟨∅,by simp [marks]⟩
  | succ j ih =>
    rw [marks]
    split
    · rename_i lt
      let i : Fin n := ⟨j,lt⟩
      let Z := marks H p j
      unfold mark
      split
      · exact ih
      rename_i no
      have bad : ¬ Hit H (outside p Z i) := mt (test_iff hl hq).mpr no
      unfold Hit at bad
      push Not at bad
      obtain ⟨C,hC,out⟩ := bad
      obtain ⟨D,objs,dis,sz,upper⟩ := ih
      let T := Set.range C.vertex
      have apart (U) (hu : U ∈ D) : Disjoint T U := by
        obtain ⟨z,hz,h⟩ := upper _ hu
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨k,rfl⟩ hv
        exact out k (mem_filter.mpr ⟨mem_univ _,.inr ⟨z,hz,h _ hv⟩⟩)
      have fresh : T ∉ D := by
        intro h
        let k : Fin C.length := ⟨0,C.positive⟩
        exact Set.disjoint_left.mp (apart T h) (Set.mem_range_self k) (Set.mem_range_self k)
      refine ⟨insert T D,?_,?_,?_,?_⟩
      · intro U hu
        rcases mem_insert.mp hu with rfl|h
        · exact ⟨C,rfl,hC⟩
        exact objs _ h
      · intro U hu V hv ne
        rcases mem_insert.mp hu with rfl|h
        · rcases mem_insert.mp hv with rfl|g
          · exact (ne rfl).elim
          exact apart _ g
        rcases mem_insert.mp hv with rfl|g
        · exact (apart _ h).symm
        exact dis h g ne
      · rw [card_insert_of_notMem fresh]
        exact (card_insert_le ..).trans (Nat.add_le_add_right sz 1)
      intro U hu
      rcases mem_insert.mp hu with rfl|h
      · refine ⟨i,mem_insert_self ..,?_⟩
        rintro _ ⟨k,rfl⟩
        exact le_of_not_gt fun a ↦ out k (mem_filter.mpr ⟨mem_univ _,.inl a⟩)
      obtain ⟨z,hz,h⟩ := upper _ h
      exact ⟨z,mem_insert_of_mem hz,h⟩
    exact ih

private def block (H : SignedGraph (Fin n) (Fin m)) (p : Equiv.Perm (Fin n)) (z : Fin n) :=
  let A := crossing H p (z.val+1)
  insert (p.symm z) (A.image H.left ∪ A.image H.right)

private def remove (H : SignedGraph (Fin n) (Fin m)) (p : Equiv.Perm (Fin n)) :=
  (marks H p n).biUnion (block H p)

private lemma sites (hl : Loopless H) (hb : Bounded H a q b) {p : Equiv.Perm (Fin n)}
    (small : SignedCycles.width H p ≤ w) :
    (remove H p).card ≤ (1+2*w)*(a+q) ∧ Hit H (remove H p) := by
  obtain ⟨D,objs,dis,sz,upper⟩ := disjoint_markers hl hb.2.1 p n
  let Z := marks H p n
  let A (z : Fin n) := crossing H p (z.val+1)
  let F (z : Fin n) := insert (p.symm z) ((A z).image H.left ∪ (A z).image H.right)
  have count (z) (_ : z ∈ Z) : (F z).card ≤ 1+2*w := by
    have h : (A z).card ≤ w := crossSize small _ z.isLt
    refine (card_insert_le ..).trans (le_trans (Nat.add_le_add_right ((card_union_le ..).trans
      (Nat.add_le_add (card_image_le.trans h) (card_image_le.trans h))) _) ?_)
    omega
  refine ⟨(card_biUnion_le_card_mul _ _ _ count).trans ?_,?_⟩
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ (sz.trans (packs hb D objs dis))
  intro C hc
  have hC : object H (Set.range C.vertex) := ⟨C,rfl,hc⟩
  obtain ⟨z,hz,⟨_,⟨i,rfl⟩,hi⟩,_,⟨j,rfl⟩,hj⟩ := marked hl hb.2.1 p hC
  by_contra! avoid
  have notin (k) : C.vertex k ∉ F z := fun h ↦ avoid _ (mem_biUnion.mpr ⟨z,hz,h⟩)
  have lt : z < p (C.vertex j) := lt_of_le_of_ne hj (fun eq ↦
    notin j (mem_insert.mpr (.inl (by rw [eq,Equiv.symm_apply_apply]))))
  let pred (x : Fin n) := (p x).val < z.val+1
  have step (k) : pred (C.vertex k) = pred (C.vertex (SignedGraph.next k)) := by
    have outside : C.edge k ∉ A z := by
      intro h
      apply notin k
      apply mem_insert_of_mem
      rcases C.follows k with ⟨eq,_⟩|⟨_,eq⟩
      · exact mem_union_left _ (mem_image.mpr ⟨_,h,eq⟩)
      exact mem_union_right _ (mem_image.mpr ⟨_,h,eq⟩)
    have iff : pred (H.left (C.edge k)) ↔ pred (H.right (C.edge k)) :=
      Classical.byContradiction fun no ↦ outside (mem_filter.mpr ⟨mem_univ _,no⟩)
    rcases C.follows k with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] at iff
    · exact propext iff
    exact propext iff.symm
  have d : pred (C.vertex j) := (constant (fun k ↦ pred (C.vertex k)) step i j) ▸
    (show pred (C.vertex i) from Nat.lt_succ_of_le hi)
  exact lt.not_ge (Nat.le_of_lt_succ d)

private def encoded {n : ℕ} (p : Equiv.Perm (Fin n)) :=
  Value.vec n fun v ↦ .idx (p v).val

private def answer (H : SignedGraph (Fin n) (Fin m)) (p : Equiv.Perm (Fin n)) :=
  let X := remove H p
  let s := switchOutput (color H X)
  Value.pair (encoded p) (.pair (.pair (.mask X) s) (.pair (.mask (X.biUnion (incident H))) s))

private lemma answer_ok (hl : Loopless H) (hb : Bounded H a q b) {f : Equiv.Perm (Fin n)}
    (optimal : SignedCycles.width H f ≤ cutwidth H) (bd : cutwidth H ≤ w) :
    CutwidthOutput H a q w (answer H f) ∧ CanBalance H (2*w*(1+2*w)*(a+q)) := by
  let X := remove H f
  let s := color H X
  have least (p) : SignedCycles.width H f ≤ SignedCycles.width H p :=
    optimal.trans (inf'_le _ (mem_univ p))
  obtain ⟨sz,hit⟩ := sites hl hb optimal
  have hs : Switches H X ∅ s := ((test_iff hl hb.2.1).mpr hit).1
  have fixedSign (v) (hv : v ∈ X) : s v = 1 := by
    suffices ∀ j, (labels H X j v).2 = 1 from this (n*n)
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      let u := GroupSFM.Machine.pick (opt H X (labels H X j) v)
      have hu : u = v := (GroupSFM.Machine.pick_spec (opt H X (labels H X j) v)).1.resolve_right
        fun ⟨_, h⟩ ↦ h.2.1 hv
      unfold labels
      rw [iterate_succ_apply']
      change (labels H X j u).2 * parity H X u v = 1
      rw [hu, ih]
      simp [parity, link, hv]
  have no := acyclic hl hb.2.1 hit hs
  obtain ⟨no',hs',meet⟩ := edges hs no
  let F := X.biUnion (incident H)
  have exactEdges : F = univ.filter (fun e ↦ H.left e ∈ X ∨ H.right e ∈ X) := by
    ext e
    simp only [F, mem_biUnion, incident, mem_filter, mem_univ, true_and]
    grind
  have few : F.card ≤ 2 * cutwidth H * (1 + 2 * cutwidth H) * (a + q) := by
    refine (card_biUnion_le_card_mul X (incident H) _ (fun v _ ↦ degree hl optimal v)).trans ?_
    rw [mul_comm, mul_assoc (2 * cutwidth H)]
    exact Nat.mul_le_mul_left _ sz
  refine ⟨⟨f, X, F, s, rfl, optimal.trans bd, least, sz, no, hs, exactEdges, few, no', hs',
    fixedSign⟩,
    F, few.trans ?_, fun C h ↦ meet C (hit C (.inl h))⟩
  gcongr

private lemma existence (hl : Loopless H) (hb : Bounded H a q b)
    (width : ∃ p, SignedCycles.width H p ≤ w) :
    CanBalance H (2*w*(1+2*w)*(a+q)) := by
  obtain ⟨p,small⟩ := width
  obtain ⟨f, _, eq⟩ := exists_mem_eq_inf' univ_nonempty (SignedCycles.width H)
  have bd : cutwidth H ≤ w := (inf'_le (SignedCycles.width H) (mem_univ p)).trans small
  exact (answer_ok hl hb (f := f) eq.ge bd).2

section

open GroupSFM

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
  {H : ∀ i, SignedGraph (Fin (n i)) (Fin (m i))}
  {p : ∀ i, Equiv.Perm (Fin (n i))} {v w : ∀ i, Fin (n i)}
  {X : ∀ i, Finset (Fin (n i))}

private lemma outsideCode (o : SP E (fun i ↦ encoded (p i)))
    (s : SP E (fun i ↦ .mask (X i))) (t : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .mask (outside (p i) (X i) (v i))) := by
  refine o.len.mask fun D l j ↦ ?_
  have q := (o.pull l).get (i := Sigma.snd) j
  have prev := (s.len.pull l).any (R := fun (i : Steps n) z ↦ z ∈ X i.1 ∧ p i.1 i.2 ≤ z)
    fun _ r k ↦ ((s.pull (r.trans l)).mem k).conj ((q.pull r).le k)
  exact (((t.pull l).lt q).disj prev).iff fun _ ↦ by
    rw [outside,mem_filter, and_iff_right (mem_univ _)]
    exact Iff.rfl

private lemma marksCode (a : SP E (fun i ↦ graphInput (H i))) (o : SP E (fun i ↦ encoded (p i))) :
    SP E (fun i ↦ .mask (marks (H i) (p i) (n i))) := by
  refine a.fst.fold (s := fun i j ↦ .mask (marks (H i) (p i) j)) a.fst.empty
    (Storage.masks a.fst.idx_time) fun D l j s ↦ ?_
  have flag := testCode (a.pull l) (outsideCode (o.pull l) s j)
  refine (flag.ite s (s.insert j)).congr fun i ↦ ?_
  rw [marks_succ,mark]
  split <;> rfl

private lemma inBlock {n m : ℕ} (H : SignedGraph (Fin n) (Fin m))
    (p : Equiv.Perm (Fin n)) (v z : Fin n) :
    v ∈ block H p z ↔ p v = z ∨
      ∃ e, (¬ (p (H.left e) ≤ z ↔ p (H.right e) ≤ z)) ∧ (H.left e = v ∨ H.right e = v) := by
  simp only [block,crossing,mem_insert,mem_union,mem_image,mem_filter,mem_univ,true_and,
    Nat.lt_succ_iff,Fin.le_def,Equiv.eq_symm_apply]
  grind

private lemma blockCode (a : SP E (fun i ↦ graphInput (H i))) (o : SP E (fun i ↦ encoded (p i)))
    (x : SP E (fun i ↦ .idx (v i).val)) (z : SP E (fun i ↦ .idx (w i).val)) :
    SP E (fun i ↦ .bit (decide (v i ∈ block (H i) (p i) (w i)))) := by
  have edge := a.snd.len.any (R := fun i e ↦
    (¬ (p i ((H i).left e) ≤ w i ↔ p i ((H i).right e) ≤ w i)) ∧
      ((H i).left e = v i ∨ (H i).right e = v i)) fun D l j ↦ by
    have t := ((a.snd.pull l).get (i := Sigma.snd) j).fst
    let left := fun i : Steps m ↦ (H i.1).left i.2
    let right := fun i : Steps m ↦ (H i.1).right i.2
    have L := ((o.pull l).get (i := left) t.fst).le (z.pull l)
    have R := ((o.pull l).get (i := right) t.snd).le (z.pull l)
    have meet := (t.fst.eqFin (i := left) (x.pull l)).disj (t.snd.eqFin (i := right) (x.pull l))
    refine ((((L.imp R).conj (R.imp L)).neg).conj meet).iff fun _ ↦ ?_
    simp only [Fin.le_def,left,right]
    tauto
  exact (((o.get (i := v) x).eqFin z).disj edge).iff fun i ↦ (inBlock _ _ _ _).symm

private lemma removeCode (a : SP E (fun i ↦ graphInput (H i))) (o : SP E (fun i ↦ encoded (p i))) :
    SP E (fun i ↦ .mask (remove (H i) (p i))) := by
  have Z := marksCode a o
  refine o.len.mask fun _ l j ↦ ?_
  have t := (o.len.pull l).any (R := fun (i : Steps n) z ↦ z ∈ marks (H i.1) (p i.1) (n i.1) ∧
      i.2 ∈ block (H i.1) (p i.1) z) fun _ r k ↦ by
    let f := r.trans l
    exact ((Z.pull f).mem k).conj (blockCode (a.pull f) (o.pull f) (j.pull r) k)
  exact t.iff fun _ ↦ mem_biUnion.symm

private lemma answerCode (a : SP E (fun i ↦ graphInput (H i))) (o : SP E (fun i ↦ encoded (p i))) :
    SP E (fun i ↦ answer (H i) (p i)) := by
  have X := removeCode a o
  have s := colorCode a X
  have F : SP E (fun i ↦ .mask ((remove (H i) (p i)).biUnion (incident (H i)))) := by
    refine a.snd.len.mask fun D l j ↦ ?_
    have t := ((a.snd.pull l).get (i := Sigma.snd) j).fst
    have u := (X.pull l).mem (i := fun i : Steps m ↦ (H i.1).left i.2) t.fst
    have v := (X.pull l).mem (i := fun i : Steps m ↦ (H i.1).right i.2) t.snd
    refine (u.disj v).iff fun i ↦ ?_
    simp only [mem_biUnion,incident,mem_filter,mem_univ,true_and]
    grind
  exact o.both ((X.both s).both (F.both s))

end
end cutwidthAndBalancing_aux_test

namespace cutwidthAndBalancing_aux_order

open Finset GroupSFM cutwidthAndBalancing_aux_test cutwidthAndBalancing_aux_deletions

variable {n m w : ℕ} {H : SignedGraph (Fin n) (Fin m)}

private def key (H : SignedGraph (Fin n) (Fin m)) := root H ∅

private def cut (H : SignedGraph (Fin n) (Fin m)) (S : Finset (Fin n)) :=
  univ.filter fun e ↦ ¬ (H.left e ∈ S ↔ H.right e ∈ S)

private def Valid (H : SignedGraph (Fin n) (Fin m)) (w : ℕ) (S : Finset (Fin n)) :=
  (cut H S).card ≤ w ∧ ∀ u v, u ∈ S → v ∉ S → key H u ≤ key H v

private lemma same (H : SignedGraph (Fin n) (Fin m)) (e) :
    key H (H.left e) = key H (H.right e) :=
  root_eq (.inr ⟨e,notMem_empty _,notMem_empty _,.inl ⟨rfl,rfl⟩⟩)

private lemma agree {S T : Finset (Fin n)} (h : cut H S = cut H T) (v : Fin n) :
    (key H v ∈ S ↔ key H v ∈ T) ↔ (v ∈ S ↔ v ∈ T) := by
  apply Iff.of_eq
  refine root_class (H := H) (X := ∅) (fun u ↦ u ∈ S ↔ u ∈ T) ?_ v
  rintro u w (rfl|⟨e,_,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
  · rfl
  all_goals
    have k : e ∈ cut H S ↔ e ∈ cut H T := by rw [h]
    simp only [cut,mem_filter,mem_univ,true_and] at k
    exact propext (by tauto)

private lemma determined {S T : Finset (Fin n)} (h : cut H S = cut H T)
    (hs : Valid H w S) (ht : Valid H w T) {x : Fin n} (xs : x ∈ S) (xt : x ∈ T)
    (s : ∀ v ∈ S, key H v ≤ key H x) (t : ∀ v ∈ T, key H v ≤ key H x) : S = T := by
  have eq := (agree h x).mpr (iff_of_true xs xt)
  have c (v) (e : key H v = key H x) : v ∈ S ↔ v ∈ T :=
    (agree h v).mp (e.symm ▸ eq)
  ext v
  constructor
  · intro hv
    by_contra hn
    exact hn ((c v (le_antisymm (s v hv) (ht.2 x v xt hn))).mp hv)
  intro hv
  by_contra hn
  exact hn ((c v (le_antisymm (t v hv) (hs.2 x v xs hn))).mpr hv)

private lemma record (H : SignedGraph (Fin n) (Fin m)) (S : Finset (Fin n)) :
    ∃ a : Option (Fin n), (a = none → S = ∅) ∧
      ∀ x, a = some x → x ∈ S ∧ ∀ v ∈ S, key H v ≤ key H x := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨none,fun _ ↦ h,by simp⟩
  obtain ⟨x,hx,high⟩ := S.exists_max_image (key H) h
  exact ⟨some x,by simp [hx]; exact high⟩

private lemma encodeCut (F : Finset (Fin m)) (h : F.card ≤ w) :
    ∃ a : Fin w → Option (Fin m), ∀ e, e ∈ F ↔ ∃ i, a i = some e := by
  let a (i : Fin w) := if g : i.val < F.card then some (F.equivFin.symm ⟨i.val,g⟩).val else none
  refine ⟨a,fun e ↦ ⟨fun he ↦ ?_,?_⟩⟩
  · let j := F.equivFin ⟨e,he⟩
    refine ⟨j.castLE h,?_⟩
    simp [a,j]
  rintro ⟨i,hi⟩
  unfold a at hi
  split at hi
  · rename_i g
    exact Option.some.inj hi ▸ (F.equivFin.symm ⟨i.val,g⟩).property
  contradiction

private lemma size {L : List (Finset (Fin n))} (h : L.Nodup)
    (ok : ∀ S ∈ L, Valid H w S) : L.length ≤ (n+1) * (m+1)^w := by
  choose a ha hb using fun S : L.toFinset ↦ record H S.val
  choose f hf using fun S : L.toFinset ↦
    encodeCut _ (ok _ (List.mem_toFinset.mp S.property)).1
  let g := fun S : L.toFinset ↦ (a S,f S)
  have inj : Function.Injective g := by
    intro S T he
    obtain ⟨p,q⟩ := Prod.mk.inj he
    have eq : cut H S.val = cut H T.val := by
      ext e
      rw [hf,hf,q]
    apply Subtype.ext
    cases z : a S with
    | none => exact (ha _ z).trans (ha _ (p.symm.trans z)).symm
    | some x =>
      obtain ⟨u,us⟩ := hb _ x z
      obtain ⟨v,vt⟩ := hb _ x (p.symm.trans z)
      exact determined eq (ok _ (List.mem_toFinset.mp S.property))
        (ok _ (List.mem_toFinset.mp T.property)) u v us vt
  have b := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,List.toFinset_card_of_nodup h] at b
  simpa [Fintype.card_fun] using b

/-- Begin at the whole graph and mark all prefixes that can be completed,
one removal at a time. Repeated masks occur only once in the next list. -/
private def extend (H : SignedGraph (Fin n) (Fin m)) (w : ℕ) (L : List (Finset (Fin n))) :=
  ((L ++ L.flatMap (fun S ↦ (List.finRange n).map (fun v ↦ S.erase v))).filter
    (fun S ↦ decide (Valid H w S))).dedup

private def reachable (H : SignedGraph (Fin n) (Fin m)) (w j : ℕ) :=
  (extend H w)^[j] [univ]

private lemma mem_next {S : Finset (Fin n)} {j : ℕ} :
    S ∈ reachable H w (j+1) ↔ Valid H w S ∧
      (S ∈ reachable H w j ∨ ∃ T ∈ reachable H w j, ∃ v, T.erase v = S) := by
  rw [reachable,Function.iterate_succ_apply']
  simp [extend,reachable,and_comm]
  tauto

private lemma full (H : SignedGraph (Fin n) (Fin m)) (w : ℕ) : Valid H w univ := by
  simp [Valid,cut]

private lemma listed (H : SignedGraph (Fin n) (Fin m)) (w j : ℕ) :
    (reachable H w j).Nodup ∧ ∀ S ∈ reachable H w j, Valid H w S := by
  cases j with
  | zero => simpa [reachable] using full H w
  | succ j =>
    refine ⟨?_,fun _ h ↦ (mem_next.mp h).1⟩
    rw [reachable,Function.iterate_succ_apply',extend]
    exact List.nodup_dedup _

private lemma stay (H : SignedGraph (Fin n) (Fin m)) (w : ℕ) {S : Finset (Fin n)}
    {i j : ℕ} (le : i ≤ j) (h : S ∈ reachable H w i) : S ∈ reachable H w j := by
  induction le with
  | refl => exact h
  | step _ ih => exact mem_next.mpr ⟨(listed _ _ _).2 _ ih,.inl ih⟩

private lemma parent {S : Finset (Fin n)} {j : ℕ} (h : S ∈ reachable H w j)
    (ne : S ≠ univ) : ∃ v, v ∉ S ∧ insert v S ∈ reachable H w j := by
  induction j with
  | zero => simp [reachable,ne] at h
  | succ j ih =>
    have old (t : S ∈ reachable H w j) : ∃ v, v ∉ S ∧ insert v S ∈ reachable H w (j+1) := by
      obtain ⟨v,nv,hv⟩ := ih t
      exact ⟨v,nv,stay H w (Nat.le_succ j) hv⟩
    rcases (mem_next.mp h).2 with h|⟨T,hT,v,e⟩
    · exact old h
    by_cases hv : v ∈ T
    · rw [← e]
      exact ⟨v,notMem_erase _ _,by rw [insert_erase hv]; exact stay H w (Nat.le_succ j) hT⟩
    rw [erase_eq_of_notMem hv] at e
    exact old (e ▸ hT)

private def Down (H : SignedGraph (Fin n) (Fin m)) (p : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :=
  ∀ u v, u ∈ S → v ∉ S → key H u ≤ key H v ∧ (key H u = key H v → p u < p v)

private lemma top (H : SignedGraph (Fin n) (Fin m)) (p : Equiv.Perm (Fin n))
    {S : Finset (Fin n)} (ne : S.Nonempty) :
    ∃ x ∈ S, ∀ u ∈ S, key H u ≤ key H x ∧ (key H u = key H x → p u ≤ p x) := by
  obtain ⟨y,hy,hi⟩ := S.exists_max_image (key H) ne
  obtain ⟨x,hx,high⟩ := (S.filter fun u ↦ key H u = key H y).exists_max_image p
    ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  obtain ⟨xs,eq⟩ := mem_filter.mp hx
  exact ⟨x,xs,fun u hu ↦ ⟨(hi u hu).trans_eq eq.symm,
    fun h ↦ high _ (mem_filter.mpr ⟨hu,h.trans eq⟩)⟩⟩

private lemma down_valid {p : Equiv.Perm (Fin n)} (small : SignedCycles.width H p ≤ w)
    {S : Finset (Fin n)} (d : Down H p S) : Valid H w S := by
  refine ⟨?_,fun u v hu hv ↦ (d u v hu hv).1⟩
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp [cut]
  obtain ⟨x,hx,highest⟩ := top H p ne
  have sep (u v : Fin n) (hu : u ∈ S) (hv : v ∉ S) (eq : key H u = key H v) :
      (p u).val < (p x).val+1 ∧ ¬ (p v).val < (p x).val+1 := by
    have e := le_antisymm (highest u hu).1 ((d x v hx hv).1.trans_eq eq.symm)
    exact ⟨Nat.lt_succ_of_le ((highest u hu).2 e),Nat.not_lt.mpr
      ((d x v hx hv).2 (e.symm.trans eq))⟩
  refine le_trans (card_le_card ?_) (crossSize small ((p x).val+1) (p x).isLt)
  intro e he
  have diff := (mem_filter.mp he).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases h : H.left e ∈ S
  · obtain ⟨a,b⟩ := sep _ _ h (fun g ↦ diff (iff_of_true h g)) (same H e)
    exact fun t ↦ b (t.mp a)
  have k : H.right e ∈ S := Classical.byContradiction fun g ↦ diff (iff_of_false h g)
  obtain ⟨a,b⟩ := sep _ _ k h (same H e).symm
  exact fun t ↦ b (t.mpr a)

private lemma empty_mem {p : Equiv.Perm (Fin n)} (small : SignedCycles.width H p ≤ w) :
    ∅ ∈ reachable H w n := by
  have build (j : ℕ) (hj : j ≤ n) : ∃ S ∈ reachable H w j, Down H p S ∧ S.card+j = n := by
    induction j with
    | zero => exact ⟨univ,by simp [reachable],by simp [Down],by simp⟩
    | succ j ih =>
      obtain ⟨S,hS,d,sz⟩ := ih (by omega)
      obtain ⟨x,hx,high⟩ := top H p (S := S) (card_pos.mp (by omega))
      have d' : Down H p (S.erase x) := by
        intro u v hu hv
        obtain ⟨ne,h⟩ := mem_erase.mp hu
        by_cases e : v = x
        · subst v
          exact ⟨(high u h).1,fun z ↦ lt_of_le_of_ne ((high u h).2 z) (p.injective.ne ne)⟩
        exact d _ _ h (fun g ↦ hv (mem_erase.mpr ⟨e,g⟩))
      refine ⟨_,mem_next.mpr ⟨down_valid small d',.inr ⟨S,hS,x,rfl⟩⟩,d',?_⟩
      rw [card_erase_of_mem hx]
      omega
  obtain ⟨S,h,_,size⟩ := build n le_rfl
  rwa [show S = ∅ from card_eq_zero.mp (by omega)] at h

private def bestWidth (H : SignedGraph (Fin n) (Fin m)) :=
  SignedCycles.cutwidth H

private lemma min_width (H : SignedGraph (Fin n) (Fin m)) (p : Equiv.Perm (Fin n)) :
    bestWidth H ≤ SignedCycles.width H p := inf'_le _ (mem_univ p)

private lemma solved (H : SignedGraph (Fin n) (Fin m)) :
    ∅ ∈ reachable H (bestWidth H) n := by
  obtain ⟨p,_,eq⟩ := exists_mem_eq_inf' univ_nonempty (SignedCycles.width H)
  exact empty_mem (p := p) eq.ge

private lemma limit (H : SignedGraph (Fin n) (Fin m)) : bestWidth H ≤ m := by
  refine (min_width H (Equiv.refl _)).trans ?_
  unfold SignedCycles.width Cutwidth.width
  exact Finset.sup_le fun _ _ ↦ (card_le_univ _).trans_eq (Fintype.card_fin _)

/-- At a successful width, reconstruct a chain from its extendible prefixes. -/
private def push (L : List (Finset (Fin n))) (S : Finset (Fin n)) :=
  if h : ∃ v, v ∉ S ∧ insert v S ∈ L then insert (Machine.pick h) S else S

private def chain (H : SignedGraph (Fin n) (Fin m)) (w j : ℕ) :=
  (push (reachable H w n))^[j] ∅

private lemma chain_ok (h : ∅ ∈ reachable H w n) (j : ℕ) (hj : j ≤ n) :
    chain H w j ∈ reachable H w n ∧ (chain H w j).card = j := by
  induction j with
  | zero => exact ⟨h,card_empty⟩
  | succ j ih =>
    obtain ⟨t,c⟩ := ih (by omega)
    have ne : chain H w j ≠ univ := fun e ↦ by rw [e,card_univ,Fintype.card_fin] at c; omega
    have ex := parent t ne
    rw [chain,Function.iterate_succ_apply']
    change push _ (chain H w j) ∈ _ ∧ (push _ (chain H w j)).card = _
    rw [push,dite_eq_left ex]
    exact ⟨(Machine.pick_spec ex).2,by rw [card_insert_of_notMem (Machine.pick_spec ex).1,c]⟩

private lemma choose (h : ∅ ∈ reachable H w n) (i : Fin n) :
    ∃ v, v ∉ chain H w i.val ∧ insert v (chain H w i.val) ∈ reachable H w n := by
  obtain ⟨t,c⟩ := chain_ok h i.val i.isLt.le
  exact parent t fun e ↦ by rw [e,card_univ,Fintype.card_fin] at c; omega

private def vertex (h : ∅ ∈ reachable H w n) (i : Fin n) := Machine.pick (choose h i)

private lemma add (h : ∅ ∈ reachable H w n) (i : Fin n) :
    chain H w (i.val+1) = insert (vertex h i) (chain H w i.val) := by
  rw [chain,Function.iterate_succ_apply']
  exact dite_eq_left (choose h i)

private lemma increasing (H : SignedGraph (Fin n) (Fin m)) (w : ℕ) : Monotone (chain H w) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  unfold chain
  rw [Function.iterate_succ_apply']
  unfold push
  split
  · exact subset_insert ..
  exact le_rfl

private lemma before (h : ∅ ∈ reachable H w n) (i : Fin n) (j : ℕ) :
    vertex h i ∈ chain H w j ↔ i.val < j := by
  constructor
  · intro he
    by_contra! ge
    exact (Machine.pick_spec (choose h i)).1 (increasing H w ge he)
  intro lt
  apply increasing H w (show i.val + 1 ≤ j from lt)
  rw [add h i]
  exact mem_insert_self ..

private def permutation (h : ∅ ∈ reachable H w n) : Equiv.Perm (Fin n) :=
  (Equiv.ofBijective (vertex h) (Function.Injective.bijective_of_finite (by
    intro i j e
    have b := before h j i.val
    have t := before h i j.val
    rw [e] at t
    rw [← e] at b
    have u : ¬ i.val < j.val := fun h' ↦ (lt_irrefl _) ((before h j j.val).mp (t.mpr h'))
    have v : ¬ j.val < i.val := fun h' ↦ (lt_irrefl _) ((before h i i.val).mp (b.mpr h'))
    exact Fin.ext (by omega)))).symm

private lemma width_le (h : ∅ ∈ reachable H w n) : SignedCycles.width H (permutation h) ≤ w := by
  rw [← cutwidthAndBalancing_aux_layout.ranks]
  refine Finset.sup_le fun j hj ↦ ?_
  have valid := (listed H w n).2 _ (chain_ok h j (Nat.le_of_lt_succ (mem_range.mp hj))).1
  have eq (v : Fin n) : (permutation h v).val < j ↔ v ∈ chain H w j := by
    rw [← before h]
    exact iff_of_eq (congrArg (fun x ↦ x ∈ chain H w j) ((permutation h).symm_apply_apply v))
  simp_rw [eq]
  exact valid.1

private lemma min_succ (H : SignedGraph (Fin n) (Fin m)) (j : ℕ) :
    let t := min j (bestWidth H)
    min (j+1) (bestWidth H) = if ∅ ∈ reachable H t n then t else t+1 := by
  intro t
  split
  · rename_i h
    have le := (min_width H _).trans (width_le h)
    unfold t at *
    omega
  rename_i h
  have lt : t ≠ bestWidth H := fun e ↦ h (e.symm ▸ solved H)
  unfold t at *
  omega

section

open private OrderedPartitions.directedAcyclicGraph_aux_dedup
  OrderedPartitions.directedAcyclicGraph_aux_filter from GroupOptimization.DeltaModularIP.OrderedPartitions

variable {Ω : Type} {E : Env Ω} {n m w : Ω → ℕ}
  {H : ∀ i, SignedGraph (Fin (n i)) (Fin (m i))}
  {S : ∀ i, Finset (Fin (n i))}
  {L : ∀ i, List (Finset (Fin (n i)))}

private lemma cutCode (a : SP E (fun i ↦ graphInput (H i))) (s : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .mask (cut (H i) (S i))) := by
  refine a.snd.len.mask fun D l j ↦ ?_
  have t := ((a.snd.pull l).get (i := Sigma.snd) j).fst
  have x := (s.pull l).mem (i := fun i : Steps m ↦ (H i.1).left i.2) t.fst
  have y := (s.pull l).mem (i := fun i : Steps m ↦ (H i.1).right i.2) t.snd
  refine ((x.imp y).conj (y.imp x)).neg.iff fun _ ↦ ?_
  simp only [cut,mem_filter,mem_univ,true_and]
  tauto

private lemma validCode (a : SP E (fun i ↦ graphInput (H i))) (t : SP E (fun i ↦ .idx (w i)))
    (s : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .bit (decide (Valid (H i) (w i) (S i)))) := by
  have keys := labelsCode a a.fst.empty
  have chk := a.fst.all (R := fun i u ↦ ∀ v, u ∈ S i → v ∉ S i →
      key (H i) u ≤ key (H i) v) fun D l j ↦ by
    refine (a.fst.pull l).all fun _ r k ↦ ?_
    let g := r.trans l
    have x := (((keys.pull l).get (i := Sigma.snd) j).fst.pull r)
    have y := ((keys.pull g).get (i := Sigma.snd) k).fst
    exact (((s.pull l).mem j).pull r).imp (((s.pull g).mem k).neg.imp (x.le y))
  exact (((cutCode a s).card.le t).conj chk).iff fun _ ↦ Iff.rfl

private lemma extendCode (a : SP E (fun i ↦ graphInput (H i))) (t : SP E (fun i ↦ .idx (w i)))
    (h : SP E (fun i ↦ .list .mask (L i))) :
    SP E (fun i ↦ .list .mask (extend (H i) (w i) (L i))) := by
  have all := h.flatList (enc := fun _ ↦ Value.mask)
    (f := fun i S ↦ (List.finRange (n i)).map (fun v ↦ S.erase v))
    fun D l u ↦ (a.fst.finRange.pull l).listMap
      (d := fun _ ↦ Value.mask) (f := fun i v ↦ ((L i.1).get i.2).erase v)
      fun _ r j ↦ (u.pull r).erase j
  exact OrderedPartitions.directedAcyclicGraph_aux_dedup a.fst (OrderedPartitions.directedAcyclicGraph_aux_filter
    (p := fun i S ↦ decide (Valid (H i) (w i) S)) (h.append all)
    fun _ l s ↦ validCode (a.pull l) (t.pull l) s)

private lemma reachCode (a : SP E (fun i ↦ graphInput (H i))) (t : SP E (fun i ↦ .idx (w i)))
    (bound : ∀ i, (m i + 1) ^ w i ≤ E.N i) :
    SP E (fun i ↦ .list .mask (reachable (H i) (w i) (n i))) := by
  let states := fun i j ↦ Value.list Value.mask (reachable (H i) (w i) j)
  have store : Storage E n states (fun _ _ _ ↦ True) := by
    have hn := a.fst.idx_time
    have len : Time (fun i : Steps n ↦ E.N i.1)
        (fun i ↦ (reachable (H i.1) (w i.1) i.2.val).length) := by
      refine (((hn.add (.const 1)).mul Small.base).pull Sigma.fst).mono fun i ↦ ?_
      obtain ⟨nodup,ok⟩ := listed (H i.1) (w i.1) i.2.val
      exact (size nodup ok).trans (Nat.mul_le_mul_left _ (bound i.1))
    constructor
    · have words := ((hn.add hn).add (.const 1)).pull (Sigma.fst : Steps n → Ω)
      exact (((len.mul words).add len).add (.const 1)).mono fun i ↦
        Value.list_words (enc := Value.mask) (w := n i.1+n i.1+1) (fun _ _ ↦ by simp)
    exact (Small.const 0).mono fun _ ↦ Value.list_width fun _ _ ↦ by simp
  refine a.fst.fold (a.fst.univ.singleton (e := fun _ ↦ Value.mask)) store fun _ l _ h ↦ ?_
  exact (extendCode (a.pull l) (t.pull l) h).congr fun _ ↦ by
    unfold states reachable
    rw [Function.iterate_succ_apply']

private lemma member (l : SP E (fun i ↦ .list .mask (L i))) (s : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .bit (decide (S i ∈ L i))) := by
  have f := l.len.any (R := fun i k ↦ S i = (L i).get k) fun _ r j ↦ by
    have x := s.pull r
    have y := (l.pull r).listGet (i := Sigma.snd) j
    exact ((x.subset y).conj (y.subset x)).iff fun _ ↦ Subset.antisymm_iff.symm
  exact f.iff fun i ↦ by rw [List.mem_iff_get]; exact exists_congr fun _ ↦ eq_comm

private lemma widthCode (a : SP E (fun i ↦ graphInput (H i)))
    (bound : ∀ i, (m i+1) ^ bestWidth (H i) ≤ E.N i) :
    SP E (fun i ↦ .idx (bestWidth (H i))) := by
  let t := fun i j ↦ min j (bestWidth (H i))
  let s := fun i j ↦ Value.idx (t i j)
  have store : Storage E m s (fun _ _ _ ↦ True) := by
    constructor
    · exact (a.snd.len.idx_time.pull Sigma.fst).mono fun i ↦
        Nat.succ_le_of_lt ((min_le_left ..).trans_lt i.2.isLt)
    exact .const 0
  have run : SP E (fun i ↦ s i (m i)) := by
    refine a.snd.len.fold ((Run.zero E).congr fun _ ↦ by simp [s,t]) store fun D l j k ↦ ?_
    have b (i : Steps m) : (m i.1 + 1)^t i.1 i.2.val ≤ D.N i := by
      rw [l.dim]
      exact (Nat.pow_le_pow_right (by omega) (min_le_right ..)).trans (bound i.1)
    have yes := member (reachCode (a.pull l) k b) (a.fst.empty.pull l)
    refine (yes.ite k (k.add (Run.one D))).congr fun i ↦ ?_
    unfold s t
    rw [min_succ]
    split <;> rfl
  exact run.congr fun i ↦ by simp only [s,t,min_eq_right (limit _)]

private lemma vertexCode {j : ∀ i, Fin (n i)}
    (h : ∀ i, ∅ ∈ reachable (H i) (w i) (n i))
    (l : SP E (fun i ↦ .list .mask (reachable (H i) (w i) (n i))))
    (s : SP E (fun i ↦ .mask (chain (H i) (w i) (j i).val))) :
    SP E (fun i ↦ .idx (vertex (h i) (j i)).val) := by
  refine s.len.selectIndex (fun i ↦ choose (h i) (j i)) fun D r k ↦ ?_
  have t := s.pull r
  exact (t.mem k).neg.conj (member (l.pull r) (t.insert k))

private lemma chainCode {j : ∀ i, Fin (n i)}
    (h : ∀ i, ∅ ∈ reachable (H i) (w i) (n i))
    (a : SP E (fun i ↦ .idx (n i)))
    (l : SP E (fun i ↦ .list .mask (reachable (H i) (w i) (n i))))
    (t : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .mask (chain (H i) (w i) (j i).val)) := by
  refine t.fold (s := fun i k ↦ .mask (chain (H i) (w i) k)) a.empty
    (Storage.masks a.idx_time) fun D r _ s ↦ ?_
  let k := fun i : Steps (fun u ↦ (j u).val) ↦ i.2.castLE (j i.1).isLt.le
  have next := vertexCode (j := k) (fun i ↦ h i.1) (l.pull r) s
  exact (s.insert next).congr fun i ↦ congrArg Value.mask (add (h i.1) (k i)).symm

private lemma orderCode (a : SP E (fun i ↦ graphInput (H i)))
    (bound : ∀ i, (m i+1) ^ bestWidth (H i) ≤ E.N i) :
    SP E (fun i ↦ encoded (permutation (solved (H i)))) := by
  have l := reachCode a (widthCode a bound) bound
  let p := fun i ↦ permutation (solved (H i))
  refine a.fst.vec fun D r j ↦ ?_
  let R := fun (i : Steps n) (k : Fin (n i.1)) ↦ vertex (solved (H i.1)) k = i.2
  have ex (i : Steps n) : ∃ k, R i k := ⟨p i.1 i.2,(p i.1).symm_apply_apply _⟩
  refine ((a.fst.pull r).selectIndex ex ?_).congr fun i ↦ ?_
  · intro F t k
    let g := t.trans r
    have pref := chainCode (E := F) (j := fun i ↦ i.2) (fun i ↦ solved (H i.1.1))
      (a.fst.pull g) (l.pull g) k
    exact (vertexCode (E := F) (j := fun i ↦ i.2) (fun i ↦ solved (H i.1.1)) (l.pull g) pref).eqFin (j.pull t)
  exact congrArg (fun v : Fin (n i.1) ↦ Value.idx v.val) ((p i.1).symm.injective
    ((Machine.pick_spec (ex i)).trans ((p i.1).symm_apply_apply i.2).symm))

end

private structure Data where
  n : ℕ
  m : ℕ
  H : SignedGraph (Fin n) (Fin m)

private def scale (i : Data) := (i.n+i.m+2)^(bestWidth i.H+1)

private lemma inputs : Time scale (fun i ↦ (graphInput i.H).words) := by
  have le (i : Data) : i.n + i.m + 2 ≤ scale i :=
    Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hn : Time scale Data.n := Small.base.mono fun i ↦ le_trans (by omega) (le i)
  have hm : Time scale Data.m := Small.base.mono fun i ↦ le_trans (by omega) (le i)
  exact WordCost.pair (hn.add (.const 1)) (WordCost.vec hm
    (WordCost.pair (WordCost.pair (WordCost.index (hn.pull Sigma.fst))
      (WordCost.index (hn.pull Sigma.fst))) (.const 3)))

private lemma power (a t b d D : ℕ) (le : d ≤ D) {k w : ℕ} (kw : k ≤ w) :
    ((a+t+2)^(k+1)+b+2)^d ≤ (a+t+b+2)^(2*D*(w+1)) := by
  let B := a+t+b+2
  have h : 2 ≤ B := by unfold B; omega
  have mid : 2 ≤ B^(w+1) := h.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have first : (a+t+2)^(k+1) ≤ B^(w+1) :=
    (Nat.pow_le_pow_left (show a+t+2 ≤ B by unfold B; omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have second : b+2 ≤ B^(w+1) :=
    (show b+2 ≤ B by unfold B; omega).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have both : (a+t+2)^(k+1)+b+2 ≤ (B^(w+1))^2 := by
    rw [sq]
    exact le_trans (b := 2*B^(w+1)) (by omega) (Nat.mul_le_mul_right _ mid)
  rw [show 2*D*(w+1) = (w+1)*2*D by ring,pow_mul,pow_mul]
  exact (Nat.pow_le_pow_left both _).trans (Nat.pow_le_pow_right (by positivity) le)

private lemma solve :
    ∃ (order : Program) (C : ℕ), ∀ a q b : ℕ, let w := cutwidthAndBalancing_aux_layout.ω (a,q,b)
      ∀ {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)), Loopless H → Bounded H a q b →
        BitRun order (C * (cutwidth H + 1)) (C * (cutwidth H + 1)) (n + m) (graphInput H)
          (CutwidthOutput H a q w) := by
  let D : Env Data := ⟨fun _ ↦ silent,scale,fun i ↦ graphInput i.H,
    fun i b ↦ (graphInput i.H).width ≤ b,inputs,Small.budget fun _ _ h ↦ h⟩
  have bound (i : Data) : (i.m+1) ^ bestWidth i.H ≤ D.N i := by
    change _ ≤ (i.n+i.m+2)^(bestWidth i.H+1)
    exact (Nat.pow_le_pow_left (show i.m+1 ≤ i.n+i.m+2 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have arg : SP D (fun i ↦ graphInput i.H) := Run.arg D
  have ans := answerCode arg (orderCode arg bound)
  obtain ⟨p,c,x,z,⟨d,t⟩,e,bit⟩ := finalHost_aux_seed (E := D) (fun _ ↦ rfl) ans
  refine ⟨p,2 * max d e,?_⟩
  intro a q b w n m H hl hb
  let i : Data := ⟨n,m,H⟩
  obtain ⟨r,hr⟩ := cutwidthAndBalancing_aux_layout.upper H hl hb
  have best : bestWidth H ≤ w := (min_width H r).trans hr
  have low := width_le (solved H)
  let B := (start (graphInput H)).width
  refine ⟨c i,_,x i,z i,?_,?_,(answer_ok hl hb low best).1⟩
  · exact (t i B trivial).trans (power n m B _ _ (le_max_left _ _) le_rfl)
  exact (bit i B (le_max_right ..)).trans (power n m B _ _ (le_max_right _ _) le_rfl)

end cutwidthAndBalancing_aux_order

private lemma cutwidthAndBalancing_aux_directed {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] (H : SignedGraph V E) (hd : Directed H) : TU H.incidence := by
  let a := Fintype.equivFin V
  let b := Fintype.equivFin E
  let G : Polyhedra.Digraph (Fintype.card V) (Fintype.card E) := {
    tail := fun i ↦ a (if H.ε (b.symm i) = 1 then H.right (b.symm i) else H.left (b.symm i))
    head := fun i ↦ a (if H.ε (b.symm i) = 1 then H.left (b.symm i) else H.right (b.symm i)) }
  have eq : H.incidence = G.incidence.submatrix a b := by
    ext v e
    have ev : H.ε' e = -H.ε e := by rw [hd e,neg_neg]
    rcases Int.units_eq_one_or (H.ε e) with h|h <;>
      simp [SignedGraph.incidence,Polyhedra.Digraph.incidence,G,ev,h,eq_comm] <;>
      split_ifs <;> norm_num
  rw [eq]
  exact (Polyhedra.incidence_tu G).submatrix _ _

/-- Proposition 13.7 (Cutwidth and balancing). Directed incidence is TU. Both algorithms
receive only H. The first finds an optimal order, both deletion sets and a common switching
in (2 + |V| + |E|)^{O(ω′+1)} bit operations. The cutwidth ω′ ≤ ω(a,q,b) gives both deletion
bounds. The balancing algorithm deletes at most 8k+64k² edges for every sufficient k.
The input contains only indices and bits, so the initial register width is constant and
the `BitRun` bound for balancing is strongly polynomial. -/
theorem cutwidthAndBalancing :
    (∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (H : SignedGraph V E),
      Loopless H → Directed H → TU H.incidence) ∧
    ∃ (ω cbal : ℕ × ℕ × ℕ → ℕ) (order balance : Program) (C d e : ℕ),
      Computable ω ∧ Computable cbal ∧
      (∀ a q b : ℕ, let w := ω (a, q, b)
        let k := 2 * w * (1 + 2 * w) * (a + q)
        cbal (a, q, b) = 8 * k + 64 * k ^ 2 ∧
        ∀ {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)), Loopless H → Bounded H a q b →
          BitRun order (C * (cutwidth H + 1)) (C * (cutwidth H + 1)) (n + m) (graphInput H)
            (CutwidthOutput H a q w) ∧ CanBalance H k) ∧
      ∀ {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)) (k : ℕ), Loopless H → CanBalance H k →
        BitRun balance d e (n + m) (graphInput H) (BalanceOutput H k) := by
  refine ⟨fun H _ hd ↦ cutwidthAndBalancing_aux_directed H hd, ?_⟩
  let ω := cutwidthAndBalancing_aux_layout.ω
  obtain ⟨balance,d,e,solve⟩ := cutwidthAndBalancing_aux_round.solve
  obtain ⟨order,C,run⟩ := cutwidthAndBalancing_aux_order.solve
  refine ⟨ω,cutwidthAndBalancing_aux_layout.deletion,order,balance,C,d,e,
    cutwidthAndBalancing_aux_layout.numeric.to_comp,
    cutwidthAndBalancing_aux_layout.deletion_numeric.to_comp,?_,?_⟩
  · intro a q b w k
    refine ⟨rfl,?_⟩
    intro n m H hl hb
    exact ⟨run a q b H hl hb,cutwidthAndBalancing_aux_test.existence hl hb
      (cutwidthAndBalancing_aux_layout.upper H hl hb)⟩
  intro n m H k hl hk
  obtain ⟨c,out,exec,z,t,b,corr⟩ := solve H hl
  refine ⟨c,out,exec,z,t.trans ?_,b,corr k hk⟩
  exact Nat.pow_le_pow_left (by omega) _

end GroupOptimization.DeltaModularIP
end
