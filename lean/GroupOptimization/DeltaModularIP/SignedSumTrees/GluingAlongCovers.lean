import GroupOptimization.DeltaModularIP.Shared.PathMarks.PathJoin
import GroupOptimization.DeltaModularIP.SignedSumTrees.AssemblyHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open SignedSumTrees

section Gluing

open Set Relation

variable {E ι M : Type} [Fintype E]

private theorem gluingAlongCovers_aux_pos (T : LabelTree E) (u v : Fin T.vertices)
    (hne : v ≠ u) : 0 < (T.path u v).ncard := by
  obtain ⟨P,hP⟩ := gluingAlongCovers_aux_diff T u
  apply (ncard_pos (toFinite _)).mpr
  by_contra h
  have hp (i : T.edges) : P i u = P i v := by
    have hc : EqvGen (fun x y ↦ ∃ j ∈ T.edges, j ≠ i.val ∧ T.tail j = x ∧ T.head j = y) u v :=
      Classical.byContradiction fun hh ↦ h ⟨i, i.property, hh⟩
    clear h hne
    induction hc with
    | rel x y h =>
      obtain ⟨j,hj,hij,rfl,rfl⟩ := h
      have hne' : i ≠ (⟨j,hj⟩ : T.edges) := fun he ↦ hij (congrArg Subtype.val he.symm)
      exact (sub_eq_zero.mp ((hP i ⟨j,hj⟩).trans (ite_eq_right hne'))).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let g (x : Fin T.vertices) : ZMod 2 := if x = u then 1 else 0
  let d (i : T.edges) := g (T.head i) - g (T.tail i)
  let f (x : Fin T.vertices) := ∑ i : T.edges, d i * P i x
  have hf : f u = f v := Finset.sum_congr rfl fun i _ ↦ by rw [hp i]
  have hz (j : T.edges) : f (T.head j) - f (T.tail j) = d j := by
    simp only [f, ← Finset.sum_sub_distrib, ← mul_sub, hP, mul_ite, mul_one, mul_zero]
    simp
  have heq := gluingAlongCovers_aux_const T (g-f) (fun j ↦ by
    simp only [Pi.sub_apply]
    have hj := hz j
    unfold d at hj
    linear_combination -hj) u v
  simp only [Pi.sub_apply,hf,sub_left_inj] at heq
  simp [g,hne] at heq

omit [Fintype E] in
private theorem gluingAlongCovers_aux_map {V W : Type} {a b : E → V}
    {S : Set E} (f : V → W) {R : W → W → Prop}
    (h : ∀ e ∈ S, EqvGen R (f (a e)) (f (b e))) {x y : V}
    (hxy : EqvGen (fun x y ↦ ∃ e ∈ S, a e = x ∧ b e = y) x y) :
    EqvGen R (f x) (f y) := by
  induction hxy with
  | rel u v he => obtain ⟨i,hi,rfl,rfl⟩ := he; exact h i hi
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

omit [Fintype E] in
private theorem gluingAlongCovers_aux_del {V W : Type} {a b : E → V}
    {S : Set E} {i : E} (f : V → W) {R : W → W → Prop}
    (h : ∀ e ∈ S, e ≠ i → EqvGen R (f (a e)) (f (b e))) {x y : V}
    (hxy : EqvGen (fun x y ↦ ∃ e ∈ S, e ≠ i ∧ a e = x ∧ b e = y) x y) :
    EqvGen R (f x) (f y) := by
  induction hxy with
  | rel u v he => obtain ⟨e,he,hn,rfl,rfl⟩ := he; exact h e he hn
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Label-preserving inclusion of the edges of one summand. -/
private def gluingAlongCovers_aux_incl (A T : LabelTree E)
    (f : Fin A.vertices → Fin T.vertices) :=
  ∀ i ∈ A.edges, T.tail i = f (A.tail i) ∧ T.head i = f (A.head i)

omit [Fintype E] in
private theorem gluingAlongCovers_aux_path (A B T : LabelTree E)
    (hd : Disjoint A.edges B.edges) (he : T.edges = A.edges ∪ B.edges)
    (f : Fin A.vertices → Fin T.vertices) (g : Fin B.vertices → Fin T.vertices)
    (hf : gluingAlongCovers_aux_incl A T f) (hg : gluingAlongCovers_aux_incl B T g)
    (a : Fin A.vertices) (b : Fin B.vertices) (hab : f a = g b)
    (cov : ∀ x, (∃ u, f u = x) ∨ ∃ v, g v = x)
    (p : Fin T.vertices → Fin A.vertices) (pf : ∀ u, p (f u) = u) (pg : ∀ v, p (g v) = a)
    (x y : Fin T.vertices) :
    T.path x y ∩ A.edges = A.path (p x) (p y) := by
  ext i
  by_cases hi : i ∈ A.edges
  · have ht : i ∈ T.edges := he.symm ▸ Or.inl hi
    have hn := disjoint_left.mp hd hi
    simp only [LabelTree.path, mem_inter_iff, mem_sep_iff, hi, ht, true_and, and_true,
      not_iff_not]
    constructor
    · intro h
      refine gluingAlongCovers_aux_del p ?_ h
      intro e hem hne
      rw [he] at hem
      rcases hem with ha | hb
      · rw [(hf e ha).1, (hf e ha).2, pf, pf]
        exact .rel _ _ ⟨e,ha,hne,rfl,rfl⟩
      · rw [(hg e hb).1, (hg e hb).2, pg, pg]
        exact .refl _
    · intro h
      let R := fun u v ↦ ∃ j ∈ T.edges, j ≠ i ∧ T.tail j = u ∧ T.head j = v
      have retract (w) : EqvGen R w (f (p w)) := by
        rcases cov w with ⟨u,rfl⟩ | ⟨v,rfl⟩
        · rw [pf]; exact .refl _
        rw [pg,hab]
        refine gluingAlongCovers_aux_map g ?_ (B.connected v b)
        intro e hB
        exact .rel _ _ ⟨e,he.symm ▸ Or.inr hB,fun h ↦ hn (h ▸ hB),(hg e hB).1,(hg e hB).2⟩
      exact .trans _ _ _ (retract x) (.trans _ _ _
        (gluingAlongCovers_aux_del f (fun e hA ne ↦ .rel _ _
          ⟨e,he.symm ▸ Or.inl hA,ne,(hf e hA).1,(hf e hA).2⟩) h)
        (.symm _ _ (retract y)))
  · simp [hi,LabelTree.path]

set_option maxHeartbeats 1000000 in
/-- Identifying one vertex adds path lengths in the two retracts. -/
private theorem gluingAlongCovers_aux_join (A B : LabelTree E)
    (hd : Disjoint A.edges B.edges) (a : Fin A.vertices) (b : Fin B.vertices) :
    ∃ (T : LabelTree E) (f : Fin A.vertices ↪ Fin T.vertices)
      (g : Fin B.vertices ↪ Fin T.vertices)
      (p : Fin T.vertices → Fin A.vertices) (q : Fin T.vertices → Fin B.vertices),
      T.edges = A.edges ∪ B.edges ∧ gluingAlongCovers_aux_incl A T f ∧
      gluingAlongCovers_aux_incl B T g ∧
      (∀ u, p (f u) = u) ∧ (∀ v, p (g v) = a) ∧
      (∀ u, q (f u) = b) ∧ (∀ v, q (g v) = v) ∧
      ∀ x y, (T.path x y).ncard =
        (A.path (p x) (p y)).ncard + (B.path (q x) (q y)).ncard := by
  let V := Fin A.vertices ⊕ {v : Fin B.vertices // v ≠ b}
  let e := Fintype.equivFin V
  let f (u : Fin A.vertices) := e (.inl u)
  let g (v : Fin B.vertices) := if h : v = b then f a else e (.inr ⟨v,h⟩)
  let p := Sum.elim id (fun _ ↦ a) ∘ e.symm
  let q := Sum.elim (fun _ ↦ b) Subtype.val ∘ e.symm
  have hab : f a = g b := by simp [g]
  have pf (u) : p (f u) = u := by simp [p,f]
  have pg (v) : p (g v) = a := by by_cases h : v = b <;> simp [g,h,p,f]
  have qf (u) : q (f u) = b := by simp [q,f]
  have qg (v) : q (g v) = v := by by_cases h : v = b <;> simp [g,h,q,f]
  have cov (x) : (∃ u, f u = x) ∨ ∃ v, g v = x := by
    obtain ⟨u|⟨v,hv⟩,rfl⟩ := e.surjective x
    · exact Or.inl ⟨u,rfl⟩
    · exact Or.inr ⟨v,by simp [g,hv]⟩
  let tail (i : E) := if i ∈ A.edges then f (A.tail i) else g (B.tail i)
  let head (i : E) := if i ∈ A.edges then f (A.head i) else g (B.head i)
  have ha (i) (hi : i ∈ A.edges) : tail i = f (A.tail i) ∧ head i = f (A.head i) :=
    by simp [tail,head,hi]
  have hb (i) (hi : i ∈ B.edges) : tail i = g (B.tail i) ∧ head i = g (B.head i) :=
    by simp [tail,head,disjoint_right.mp hd hi]
  have size : Fintype.card V = (A.edges ∪ B.edges).ncard + 1 := by
    have hn := Fintype.card_subtype_compl (fun v : Fin B.vertices ↦ v = b)
    simp only [Fintype.card_fin, Fintype.card_subtype_eq] at hn
    rw [show Fintype.card V = _ from Fintype.card_sum, Fintype.card_fin, hn, ncard_union_eq hd]
    have := A.size
    have := B.size
    omega
  let R := fun x y ↦ ∃ i ∈ A.edges ∪ B.edges, tail i = x ∧ head i = y
  have conn (x) : EqvGen R x (f a) := by
    rcases cov x with ⟨u,rfl⟩ | ⟨v,rfl⟩
    · exact gluingAlongCovers_aux_map f (fun i hi ↦ .rel _ _ ⟨i,Or.inl hi,ha i hi⟩)
        (A.connected u a)
    · rw [hab]
      exact gluingAlongCovers_aux_map g (fun i hi ↦ .rel _ _ ⟨i,Or.inr hi,hb i hi⟩)
        (B.connected v b)
  let T : LabelTree E := ⟨A.edges ∪ B.edges,_,tail,head,size,
    fun x y ↦ .trans _ _ _ (conn x) (.symm _ _ (conn y))⟩
  refine ⟨T,⟨f, Function.LeftInverse.injective (g := p) pf⟩,
    ⟨g, Function.LeftInverse.injective (g := q) qg⟩,p,q,rfl,ha,hb,pf,pg,qf,qg,?_⟩
  intro x y
  have h₁ := gluingAlongCovers_aux_path A B T hd rfl f g ha hb a b hab cov p pf pg x y
  have h₂ := gluingAlongCovers_aux_path B A T hd.symm (union_comm ..) g f hb ha b a
    hab.symm (fun x ↦ (cov x).symm) q qg qf x y
  have hs : T.path x y ⊆ A.edges ∪ B.edges := fun _ h ↦ h.1
  rw [← h₁, ← h₂, ← ncard_union_eq (hd.mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left, inter_eq_self_of_subset_left hs]

omit [Fintype E] in
private theorem gluingAlongCovers_aux_leaf [Fintype M] (X : ι → LabelTree E)
    (ϖ : ∀ i, M → Fin (X i).vertices) (hc : Pairwise fun i j ↦ Cover (ϖ i) (ϖ j))
    (J : Finset ι) (hne : J.Nonempty) :
    ∃ i ∈ J, ∃ b, ∀ j ∈ J, j ≠ i → ∀ u v, ϖ i u ≠ b → ϖ i v ≠ b → ϖ j u = ϖ j v := by
  rcases isEmpty_or_nonempty M with h | ho
  · obtain ⟨i,hi⟩ := hne
    exact ⟨i,hi,⟨0, by rw [(X i).size]; omega⟩,fun _ _ _ u ↦ isEmptyElim u⟩
  let o := Classical.choice ho
  let x (i : ι) (m : M) := (ϖ i m).val
  have h : Shared.PathMarks.compatible J x := by
    intro i _ j _ hij
    obtain ⟨a,b,h⟩ := hc hij
    exact ⟨a.val,b.val,fun m ↦ (h m).imp (congrArg Fin.val) (congrArg Fin.val)⟩
  obtain ⟨i,hi,hl⟩ := Shared.PathMarks.exists_leaf J x hne h o
  refine ⟨i,hi,ϖ i o,?_⟩
  intro j hj hji u v hu hv
  have off (m) (hm : ϖ i m ≠ ϖ i o) : m ∈ Shared.PathMarks.off o (x i) :=
    by simpa [Shared.PathMarks.off,x] using (show (ϖ i m).val ≠ (ϖ i o).val from fun h ↦ hm (Fin.ext h))
  exact Fin.ext (hl j hj hji u (off u hu) v (off v hv))

set_option maxHeartbeats 1000000 in
private theorem gluingAlongCovers_aux_induction [Fintype M] (X : ι → LabelTree E)
    (ϖ : ∀ i, M → Fin (X i).vertices)
    (hdisj : Pairwise fun i j ↦ Disjoint (X i).edges (X j).edges)
    (hc : Pairwise fun i j ↦ Cover (ϖ i) (ϖ j)) (J : Finset ι) :
    ∃ (T : LabelTree E) (v : M → Fin T.vertices),
      T.edges = ⋃ i ∈ J, (X i).edges ∧
      (∀ i ∈ J, ProjectsTo T (X i) v (ϖ i)) ∧
      ∀ u w, (∀ i ∈ J, ϖ i u = ϖ i w) → v u = v w := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
  rcases J.eq_empty_or_nonempty with rfl | ne
  · let T : LabelTree E := ⟨∅,1,fun _ ↦ 0,fun _ ↦ 0,by simp,
      fun x y ↦ by rw [Subsingleton.elim x y]; exact .refl _⟩
    exact ⟨T,fun _ ↦ (0 : Fin 1),by simp [T],by simp,fun _ _ _ ↦ rfl⟩
  obtain ⟨i,hi,b,last⟩ := gluingAlongCovers_aux_leaf X ϖ hc J ne
  let K := J.erase i
  have sub : K ⊆ J := Finset.erase_subset i J
  obtain ⟨A,v,hA,hproj,hv⟩ := ih K (Finset.erase_ssubset hi)
  have hd : Disjoint A.edges (X i).edges := by
    rw [hA,disjoint_iUnion_left]
    exact fun j ↦ disjoint_iUnion_left.mpr fun hj ↦ hdisj (Finset.mem_erase.mp hj).1
  have site : ∃ a, ∀ m, ϖ i m ≠ b → v m = a := by
    by_cases moved : ∃ m, ϖ i m ≠ b
    · obtain ⟨m,hm⟩ := moved
      exact ⟨v m,fun t ht ↦ hv t m fun j hj ↦
        last j (sub hj) (Finset.mem_erase.mp hj).1 t m ht hm⟩
    exact ⟨⟨0,by rw [A.size]; omega⟩,fun m h ↦ (moved ⟨m,h⟩).elim⟩
  obtain ⟨a,ha⟩ := site
  obtain ⟨T,f,g,p,q,he,ef,eg,pf,pg,qf,qg,dist⟩ :=
    gluingAlongCovers_aux_join A (X i) hd a b
  let w (m) := if ϖ i m = b then f (v m) else g (ϖ i m)
  have pw (m) : p (w m) = v m := by
    unfold w
    split
    · exact pf _
    · rename_i hn; exact (pg _).trans (ha m hn).symm
  have qw (m) : q (w m) = ϖ i m := by
    unfold w
    split
    · rename_i h; exact (qf _).trans h.symm
    · exact qg _
  refine ⟨T,w,?_,?_,?_⟩
  · rw [he,hA,union_comm]
    conv_rhs => rw [← Finset.insert_erase hi]
    rw [Finset.set_biUnion_insert]
  · intro j hj
    by_cases h : j = i
    · subst j
      refine ⟨g,fun e h ↦ congrArg₂ Sym2.mk (eg e h).1 (eg e h).2,?_⟩
      intro m u hu
      rw [dist,dist,pw,qw,pg,pg,qg,qg]
      have same : (X i).path (ϖ i m) (ϖ i m) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.2 (.refl _)
      rw [same,ncard_empty]
      exact Nat.add_lt_add_left (gluingAlongCovers_aux_pos _ _ _ hu) _
    obtain ⟨k,ek,hk⟩ := hproj j (Finset.mem_erase.mpr ⟨h,hj⟩)
    refine ⟨k.trans f,?_,?_⟩
    · intro e he'
      have heA : e ∈ A.edges := hA.symm ▸ mem_iUnion₂.mpr
        ⟨j,Finset.mem_erase.mpr ⟨h,hj⟩,he'⟩
      rw [(ef e heA).1,(ef e heA).2]
      exact congrArg (Sym2.map f) (ek e he')
    · intro m u hu
      simp only [Function.Embedding.trans_apply,dist,pw,qw,pf,qf]
      exact Nat.add_lt_add_right (hk m u hu) _
  · intro u t h
    have h₁ := hv u t fun j hj ↦ h j (sub hj)
    simp only [w,h₁,h i hi]

end Gluing

/-- Claim B.R (Gluing along covers, proof of Theorem B.21). In Step 6 the blocks
have disjoint edge sets and each tree has a position system on the same finite flags.
Whenever each pair admits a cover, glue the trees at vertices and place the flags so
that projection to each subtree recovers its given positions. -/
theorem gluingAlongCovers {E ι M : Type} [Fintype E] [Fintype ι] [Fintype M]
    (X : ι → LabelTree E) (ϖ : ∀ i, M → Fin (X i).vertices)
    (hdisj : Pairwise fun i j ↦ Disjoint (X i).edges (X j).edges)
    (hc : Pairwise fun i j ↦ Cover (ϖ i) (ϖ j)) :
    ∃ (T : LabelTree E) (v : M → Fin T.vertices), T.edges = ⋃ i, (X i).edges ∧
      ∀ i, ProjectsTo T (X i) v (ϖ i) := by
  obtain ⟨T,v,he,hp,_⟩ := gluingAlongCovers_aux_induction X ϖ hdisj hc Finset.univ
  exact ⟨T,v,by simpa using he,fun i ↦ hp i (Finset.mem_univ _)⟩

end GroupOptimization.DeltaModularIP
end
