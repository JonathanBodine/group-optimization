import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.DisjointWitnessesHelpers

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

section

omit [Fintype V] [Fintype E]

open scoped Classical

private theorem disjointWitnesses_aux_rectangle (τ : EulerTour H' C)
    {k : ℕ} (I J : Fin (2*k) → Set (Fin τ.n)) (o s : Bool)
    (left : ∀ i j, i < j → ∀ a ∈ I i, ∀ b ∈ I j, a < b)
    (right : ∀ i j, i < j → ∀ a ∈ J i, ∀ b ∈ J j, a < b)
    (ord : ∀ i j, ∀ x ∈ I i, ∀ y ∈ J j, if o then x < y else y < x)
    (con : ∀ i j, ∃ x ∈ I i, ∃ y ∈ J j, τ.v x = τ.v y ∧ (τ.d x = τ.d y ↔ s = true))
    (pack : WordPackingAtMost H' (k-1)) (pos : 0 < k) : False := by
  classical
  let lo (i : Fin k) : Fin (2*k) := ⟨2*i.val,by omega⟩
  let hi (i : Fin k) : Fin (2*k) := ⟨2*i.val+1,by omega⟩
  have lt (i) : lo i < hi i := Nat.lt_succ_self _
  have step {i j} (h : i < j) : hi i < lo j := by change 2*i.val+1 < 2*j.val; omega
  have choosePair (i : Fin k) : ∃ x ∈ I (lo i), ∃ x' ∈ I (hi i), ∃ y ∈ J (lo i), ∃ y' ∈ J (hi i),
      (τ.v x = τ.v y' ∧ τ.v x' = τ.v y ∧ τ.d x = τ.d y' ∧ τ.d x' = τ.d y) ∨
      (τ.v x = τ.v y ∧ τ.v x' = τ.v y' ∧ τ.d x ≠ τ.d y ∧ τ.d x' ≠ τ.d y') := by
    cases s
    · obtain ⟨x,hx,y,hy,v,d⟩ := con (lo i) (lo i)
      obtain ⟨x',hx',y',hy',v',d'⟩ := con (hi i) (hi i)
      exact ⟨_,hx,_,hx',_,hy,_,hy',Or.inr ⟨v,v',by simpa using d,by simpa using d'⟩⟩
    obtain ⟨x,hx,y',hy',v,d⟩ := con (lo i) (hi i)
    obtain ⟨x',hx',y,hy,v',d'⟩ := con (hi i) (lo i)
    exact ⟨_,hx,_,hx',_,hy,_,hy',Or.inl ⟨v,v',d.mpr rfl,d'.mpr rfl⟩⟩
  choose x hx x' hx' y hy y' hy' link using choosePair
  have sep (i j) : Disjoint (Set.Icc (x i) (x' i)) (Set.Icc (y j) (y' j)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨a,b⟩ ⟨c,d⟩
    have h := ord _ _ _ (hx' i) _ (hy j)
    have g := ord _ _ _ (hx i) _ (hy' j)
    cases o <;> simp at g h <;> omega
  let W i := (Ioc (x i) (x' i)).map τ.e ∪ (Ioc (y i) (y' i)).map τ.e
  have word (i) : H'.Word (W i) := disjointWitnesses_aux_word τ
    (left _ _ (lt i) _ (hx i) _ (hx' i)) (right _ _ (lt i) _ (hy i) _ (hy' i)) (sep i i) (link i)
  have dj {i j} (h : i < j) : Disjoint (W i) (W j) := by
    have h₁ := left _ _ (step h) _ (hx' i) _ (hx j)
    have h₂ := right _ _ (step h) _ (hy' i) _ (hy j)
    have cross (i j) : Disjoint (Ioc (x i) (x' i)) (Ioc (y j) (y' j)) :=
      disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp (sep i j)
        ⟨(mem_Ioc.mp a).1.le,(mem_Ioc.mp a).2⟩ ⟨(mem_Ioc.mp b).1.le,(mem_Ioc.mp b).2⟩
    simp only [W,disjoint_union_left,disjoint_union_right,disjoint_map]
    refine ⟨⟨?_,(cross j i).symm⟩,cross i j,?_⟩ <;>
      simp only [disjoint_left,mem_Ioc] <;> intros <;> omega
  apply pack
  let f := finCongr (show k-1+1 = k by omega)
  refine ⟨W ∘ f,fun i ↦ word _,fun i j hij ↦ ?_⟩
  exact (lt_or_gt_of_ne (f.injective.ne hij)).elim dj fun h ↦ (dj h).symm

omit [DecidableEq V] in
private theorem disjointWitnesses_aux_internal (τ : EulerTour H' C)
    {S : Set (Fin τ.n)} {e : E} (he : e ∈ internalEdges τ S) :
    e ∈ τ.e '' S ∧ H'.left e ∈ τ.v '' S ∧ H'.right e ∈ τ.v '' S := by
  obtain ⟨i,hi,hj,_,rfl⟩ := he
  refine ⟨⟨_,hj,rfl⟩,?_⟩
  have h := τ.step i
  simp only [SignedGraph.CoverArc,SignedGraph.mate,Prod.mk.injEq] at h
  rcases h with ⟨⟨p,_⟩,q,_⟩|⟨⟨p,_⟩,q,_⟩
  · exact ⟨⟨_,hi,p⟩,_,hj,q⟩
  exact ⟨⟨_,hj,q⟩,_,hi,p⟩

end

omit [Fintype V] [Fintype E] in
private theorem disjointWitnesses_aux_charge (τ : EulerTour H' C) (X : Set (Fin τ.n))
    (h : Witness τ X) :
    (∃ W, H'.Word W ∧ (W : Set E) ⊆ τ.e '' X) ∨
    ∃ (Z : H'.Cycle) (I : Bool → Set (Fin τ.n)), Z.Unbalanced ∧
      (∀ b, (I b).OrdConnected ∧ I b ⊆ X) ∧
      ∀ v ∈ Set.range Z.vertex, ∃ b, v ∈ τ.v '' I b := by
  obtain ⟨S,T,_,hs,ht,_,rfl,g⟩ := h
  rcases g with ⟨W,hw,sub⟩|⟨Z,hz,sub⟩
  · left
    refine ⟨_,hw,fun e he ↦ ?_⟩
    rcases sub he with a|a
    · exact Set.image_mono Set.subset_union_left (disjointWitnesses_aux_internal τ a).1
    exact Set.image_mono Set.subset_union_right (disjointWitnesses_aux_internal τ a).1
  right
  refine ⟨Z,fun b ↦ if b then S else T,hz,?_,?_⟩
  · rintro (_|_)
    · exact ⟨ht,Set.subset_union_right⟩
    exact ⟨hs,Set.subset_union_left⟩
  rintro _ ⟨i,rfl⟩
  have aux {U} (a : Z.edge i ∈ internalEdges τ U) : Z.vertex i ∈ τ.v '' U := by
    obtain ⟨_,p,q⟩ := disjointWitnesses_aux_internal τ a
    rcases Z.follows i with h|h
    · rwa [← h.1]
    rwa [← h.2]
  rcases sub (Set.mem_range_self i) with a|a
  · exact ⟨true,aux a⟩
  exact ⟨false,aux a⟩

omit [Fintype V] in
private theorem disjointWitnesses_aux_ramsey (hH : BalancedEnds H' a q b)
    (τ : EulerTour H' C) {m : ℕ} (Z : Fin m → H'.Cycle)
    (I : Fin m → Bool → Set (Fin τ.n)) (hz : ∀ i, (Z i).Unbalanced)
    (hc : ∀ i u, (I i u).OrdConnected)
    (hd : ∀ i j, i ≠ j → ∀ u v, Disjoint (I i u) (I j v))
    (hv : ∀ i x, x ∈ Set.range (Z i).vertex → ∃ u, x ∈ τ.v '' I i u)
    (large : 18 ^ (17 * max (qPlus q b + 1) (4 * (aPlus a b + 1)) + 1) ≤ m) :
    False := by
  classical
  -- The exceptional color marks disjoint cycles. A contact records the two
  -- interval choices, the order of the positions and agreement of the signs.
  let K := Option (Bool × Bool × Bool × Bool)
  let R (i j : Fin m) : K → Prop
    | none => Disjoint (Set.range (Z i).vertex) (Set.range (Z j).vertex)
    | some (u,v,o,s) => ∃ x ∈ I i u, ∃ y ∈ I j v, τ.v x = τ.v y ∧
        (τ.d x = τ.d y ↔ s = true) ∧ (if o then x < y else y < x)
  have existsCol (i j) (h : i < j) : ∃ c, R i j c := by
    by_cases dis : Disjoint (Set.range (Z i).vertex) (Set.range (Z j).vertex)
    · exact ⟨none,dis⟩
    rw [Set.disjoint_left] at dis
    push Not at dis
    obtain ⟨z,hi,hj⟩ := dis
    obtain ⟨u,x,hx,ex⟩ := hv i z hi
    obtain ⟨v,y,hy,ey⟩ := hv j z hj
    have ne : x ≠ y := fun eq ↦ Set.disjoint_left.mp (hd i j h.ne u v) hx (eq.symm ▸ hy)
    refine ⟨some (u,v,decide (x < y),decide (τ.d x = τ.d y)),x,hx,y,hy,ex.trans ey.symm,
      by simp,?_⟩
    simp; omega
  let col (i j) := if h : i < j then (existsCol i j h).choose else (none : K)
  let n := max (qPlus q b + 1) (4 * (aPlus a b + 1))
  have hn : qPlus q b + 1 ≤ n := le_max_left ..
  let k := aPlus a b + 1
  have hk : 4 * k ≤ n := le_max_right ..
  obtain ⟨p,c,same⟩ := Shared.Clique.Extraction.select (n := n-1) col
    (by rw [show Fintype.card K = 17 by simp [K],Nat.sub_add_cancel (by omega)]; exact large)
  have rel (i j) (h : i < j) : R (p i) (p j) c := by
    rw [← same i j h]
    unfold col
    rw [dite_eq_left (p.strictMono h)]
    exact (existsCol _ _ (p.strictMono h)).choose_spec
  rcases c with _|⟨u,v,o,s⟩
  · let f := Fin.castLEOrderEmb (show qPlus q b + 1 ≤ n-1+1 by omega)
    apply hH.cycles
    refine ⟨fun i ↦ Z (p (f i)),fun i ↦ hz _,fun i j hij ↦ ?_⟩
    rcases lt_or_gt_of_ne hij with lt|gt
    · exact rel _ _ (f.strictMono lt)
    exact Disjoint.symm (rel _ _ (f.strictMono gt))
  let A (i : Fin (2*k)) := p ⟨i.val,by omega⟩
  let B (i : Fin (2*k)) := p ⟨2*k+i.val,by omega⟩
  have injA : Function.Injective A := fun _ _ h ↦ Fin.ext
    (congrArg (@Fin.val (n-1+1)) (p.injective h))
  have injB : Function.Injective B := fun _ _ h ↦ Fin.ext
    (Nat.add_left_cancel (congrArg (@Fin.val (n-1+1)) (p.injective h)))
  have con (i j : Fin (2*k)) : ∃ x ∈ I (A i) u, ∃ y ∈ I (B j) v, τ.v x = τ.v y ∧
      (τ.d x = τ.d y ↔ s = true) ∧ (if o then x < y else y < x) :=
    rel ⟨i.val,by omega⟩ ⟨2*k+j.val,by omega⟩ (by change i.val < 2*k+j.val; omega)
  obtain ⟨f,hf⟩ := disjointWitnesses_aux_sort (fun i ↦ I (A i) u)
    (fun i ↦ by obtain ⟨x,hx,_⟩ := con i i; exact ⟨_,hx⟩) (fun _ ↦ hc _ _)
    (fun _ _ h ↦ hd _ _ (injA.ne h) _ _)
  obtain ⟨g,hg⟩ := disjointWitnesses_aux_sort (fun i ↦ I (B i) v)
    (fun i ↦ by obtain ⟨_,_,y,hy,_⟩ := con i i; exact ⟨_,hy⟩) (fun _ ↦ hc _ _)
    (fun _ _ h ↦ hd _ _ (injB.ne h) _ _)
  apply disjointWitnesses_aux_rectangle τ (fun i ↦ I (A (f i)) u)
    (fun i ↦ I (B (g i)) v) o s hf hg _ _ hH.words (Nat.succ_pos _)
  · intro i j x hx y hy
    obtain ⟨z,hz,w,hw,_,_,h⟩ := con (f i) (g j)
    have ne : A (f i) ≠ B (g j) := (p.strictMono
      (show (⟨(f i).val,_⟩ : Fin (n-1+1)) < ⟨2*k+(g j).val,_⟩ from
        (show (f i).val < 2*k+(g j).val by omega))).ne
    have dis := hd _ _ ne u v
    cases o
    · exact disjointWitnesses_aux_order (hc _ _) (hc _ _) dis.symm hw hz
        (le_of_lt h) _ hy _ hx
    exact disjointWitnesses_aux_order (hc _ _) (hc _ _) dis hz hw (le_of_lt h) _ hx _ hy
  · intro i j
    obtain ⟨x,hx,y,hy,a,b,_⟩ := con (f i) (g j)
    exact ⟨x,hx,y,hy,a,b⟩

/-- Lemma L.3 (Disjoint witnesses). Fix an alternating Euler tour of a component
of H⁺. Fewer than c_wit pairwise disjoint witnesses can occur on it. -/
theorem disjointWitnesses (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    (𝓕 : Finset (Set (Fin τ.n))) (h𝓕 : ∀ X ∈ 𝓕, Witness τ X)
    (hd : (𝓕 : Set (Set (Fin τ.n))).Pairwise Disjoint) :
    𝓕.card < cWit a q b := by
  classical
  let P (X : Set (Fin τ.n)) := ∃ W, H'.Word W ∧ (W : Set E) ⊆ τ.e '' X
  let A := 𝓕.filter P
  let B := 𝓕.filter fun X ↦ ¬ P X
  have bound : A.card ≤ aPlus a b := by
    by_contra! h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (aPlus a b + 1)) (β := ↥A) (by simpa)
    choose W hw sub using fun i ↦ (show P (f i) from (mem_filter.mp (f i).property).2)
    apply hH.words
    refine ⟨W,hw,fun i j hij ↦ disjoint_left.mpr fun e hi hj ↦ ?_⟩
    obtain ⟨x,hx,rfl⟩ := sub i hi
    obtain ⟨y,hy,eq⟩ := sub j hj
    exact Set.disjoint_left.mp (hd (mem_filter.mp (f i).property).1
      (mem_filter.mp (f j).property).1 (fun h ↦ hij (f.injective (Subtype.ext h)))) hx
      (τ.e.injective eq ▸ hy)
  by_contra! h
  let f := B.equivFin.symm
  have mem (i) := (mem_filter.mp (f i).property).1
  choose Z I hz hc hv using fun i ↦
    (disjointWitnesses_aux_charge τ _ (h𝓕 _ (mem i))).resolve_left
      (mem_filter.mp (f i).property).2
  apply disjointWitnesses_aux_ramsey hH τ Z I hz (fun i u ↦ (hc i u).1) _ hv
  · have size : A.card + B.card = 𝓕.card := card_filter_add_card_filter_not P
    unfold cWit at h
    dsimp only at h
    omega
  intro i j hij u v
  exact (hd (mem i) (mem j) (fun h ↦ hij (f.injective (Subtype.ext h)))).mono
    (hc i u).2 (hc j v).2

end GroupOptimization.DeltaModularIP
end
