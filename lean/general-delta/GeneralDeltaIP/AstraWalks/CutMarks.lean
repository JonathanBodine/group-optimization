import GeneralDeltaIP.AstraWalks.Obstruction

/-! # Charging greedy cuts to disjoint obstructions -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails.Search
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {n m w a q k : ℕ} {F : Fin m → Dart (Fin n)} {r : Fin n → ℕ} {i j : Fin n}

def band (r : Fin n → ℕ) (B : Finset (Fin n)) (k : ℕ) (v : Fin n) :=
  r v ≤ k ∧ ∀ j ∈ B, j.val < r v

def window (F : Fin m → Dart (Fin n)) (r : Fin n → ℕ) (B : Finset (Fin n)) (k : ℕ) :=
  univ.filter fun i ↦ band r B k (F i).tail.1 ∧ band r B k (F i).head.1

def push (F : Fin m → Dart (Fin n)) (r : Fin n → ℕ) (B : Finset (Fin n)) (k : ℕ) :=
  B ∪ univ.filter fun i ↦ i.val = k ∧ ¬ Good F (window F r B k)

def marks (F : Fin m → Dart (Fin n)) (r : Fin n → ℕ) : ℕ → Finset (Fin n)
  | 0 => ∅
  | t+1 => push F r (marks F r t) t

def block (F : Fin m → Dart (Fin n)) (r : Fin n → ℕ) (k : ℕ) :=
  window F r (marks F r k) k

theorem mem_marks : i ∈ marks F r k ↔ i.val < k ∧ ¬ Good F (block F r i.val) := by
  induction k with
  | zero => simp [marks]
  | succ t ih =>
    simp only [marks,push,mem_union,mem_filter,mem_univ,true_and,ih,Nat.lt_succ_iff_lt_or_eq]
    by_cases h : i.val = t
    · simp [h,block]
    simp [h]

theorem inCut {e : Fin m} : e ∈ cut F r k ↔ crosses r k (F e) := by simp [cut]

theorem dropped {e : Fin m} {D : Finset (Fin n)} :
    e ∈ dropEdges F D ↔ (F e).tail.1 ∈ D ∨ (F e).head.1 ∈ D := by simp [dropEdges]

def zone (F : Fin m → Dart (Fin n)) (r : Fin n → ℕ) (i : Fin n) :=
  (univ.filter fun x ↦ r x = i.val) ∪ vertices F (cut F r (i.val+1))

def removed (F : Fin m → Dart (Fin n)) (r : Fin n → ℕ) :=
  (marks F r n).biUnion (zone F r)

theorem endsOf {V I : Type} {f : I → Dart V} {S : Finset I} {x : V}
    (h : x ∈ vertices f S) : ∃ e ∈ S, x = (f e).tail.1 ∨ x = (f e).head.1 := by
  simpa [vertices] using h

theorem endsBound {V I : Type} (f : I → Dart V) (S : Finset I) :
    (vertices f S).card ≤ 2*S.card := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ S, 2 := sum_le_sum fun _ _ ↦ card_le_two
    _ = _ := by simp [mul_comm]

theorem inside {x : Fin n} (h : x ∈ vertices F (block F r k)) :
    band r (marks F r k) k x := by
  obtain ⟨e,h,t⟩ := endsOf h
  obtain ⟨a,b⟩ := (mem_filter.mp h).2
  rcases t with rfl | rfl <;> assumption

theorem disj (hi : i ∈ marks F r n) (hj : j ∈ marks F r n) (hne : i ≠ j) :
    Disjoint (vertices F (block F r i.val)) (vertices F (block F r j.val)) := by
  refine disjoint_left.mpr fun x u v ↦ ?_
  have a := inside u
  have b := inside v
  rcases lt_or_gt_of_ne hne with h | h
  · exact (b.2 i (mem_marks.mpr ⟨h,(mem_marks.mp hi).2⟩)).not_ge a.1
  exact (a.2 j (mem_marks.mpr ⟨h,(mem_marks.mp hj).2⟩)).not_ge b.1

theorem marks_le (words : FewWords F a) (cycles : FewCycles F q) :
    (marks F r n).card ≤ a+q := by
  let B := marks F r n
  let C := B.filter fun i ↦ Negative F (block F r i.val)
  have c : C.card ≤ q := by
    rw [← Fintype.card_coe]
    exact cycles (fun i : C ↦ block F r i.val.val) (fun i ↦ (mem_filter.mp i.property).2)
      (fun i j h ↦ disj (mem_filter.mp i.property).1 (mem_filter.mp j.property).1
        (mt Subtype.ext h))
  have u (i : ↥(B \ C)) : ∃ W ⊆ block F r i.val.val, Word F W := by
    obtain ⟨m,e⟩ := mem_sdiff.mp i.property
    exact (obstruction (mem_marks.mp m).2).resolve_left fun h ↦ e (mem_filter.mpr ⟨m,h⟩)
  choose W sub good using u
  have d : (B \ C).card ≤ a := by
    rw [← Fintype.card_coe]
    exact words W good fun i j h ↦ Disjoint.mono (sub i) (sub j)
      (edge_disjoint (disj (mem_sdiff.mp i.property).1 (mem_sdiff.mp j.property).1
        (mt Subtype.ext h)))
  change B.card ≤ _
  rw [card_sdiff_of_subset (show C ⊆ B from filter_subset _ _)] at d
  omega

theorem removed_le (wid : Width F univ r w) (words : FewWords F a) (cycles : FewCycles F q) :
    (removed F r).card ≤ vertexLimit w a q := by
  have h (i : Fin n) : (zone F r i).card ≤ 1+2*w := by
    refine card_union_le _ _ |>.trans (Nat.add_le_add ?_ ?_)
    · exact card_le_one.mpr fun _ u _ v ↦ wid.1 ((mem_filter.mp u).2.trans (mem_filter.mp v).2.symm)
    exact (endsBound _ _).trans (Nat.mul_le_mul_left _ (wid.2 _))
  refine card_biUnion_le.trans ((sum_le_sum fun i _ ↦ h i).trans ?_)
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (marks_le words cycles)

theorem drop_le (wid : Width F univ r w) (D : Finset (Fin n)) :
    (dropEdges F D).card ≤ 2*w*D.card := by
  let U v := cut F r (r v) ∪ cut F r (r v+1)
  have sub : dropEdges F D ⊆ D.biUnion U := by
    intro e m
    have l : r (F e).tail.1 ≠ r (F e).head.1 := fun h ↦ (F e).diff (wid.1 h)
    rcases dropped.mp m with h | h
    · refine mem_biUnion.mpr ⟨_,h,?_⟩
      simp only [U,mem_union,inCut,crosses]
      omega
    refine mem_biUnion.mpr ⟨_,h,?_⟩
    simp only [U,mem_union,inCut,crosses]
    omega
  have lim (v) : (U v).card ≤ 2*w := (card_union_le _ _).trans (by
    rw [two_mul]
    exact Nat.add_le_add (wid.2 _) (wid.2 _))
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum fun i _ ↦ lim i).trans ?_))
  simp [mul_comm]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails.Search
