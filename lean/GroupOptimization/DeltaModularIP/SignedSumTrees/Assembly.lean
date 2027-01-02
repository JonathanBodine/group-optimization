import GroupOptimization.DeltaModularIP.SignedSumTrees.AssemblyHelpers
import GroupOptimization.DeltaModularIP.SignedSumTrees.GraphicApproximationHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open SignedSumTrees

section Assembly

open Set Relation Module
local notation "𝔽" => ZMod 2

variable {n m z' : ℕ}

private theorem assembly_aux_ne (x : 𝔽) (h : x ≠ 0) : x = 1 :=
  (by decide : ∀ x : 𝔽, x ≠ 0 → x = 1) x h

private theorem assembly_aux_sub (a b : 𝔽) : a - b = a + b :=
  (by decide : ∀ a b : 𝔽, a - b = a + b) a b

/-- A potential with a single unit difference distinguishes the components
of the tree after that edge is deleted. -/
private theorem assembly_aux_components (T : LabelTree (Fin n)) (i : T.edges)
    (f : Fin T.vertices → 𝔽)
    (hf : ∀ j : T.edges, f (T.head j) - f (T.tail j) = if i = j then 1 else 0)
    (u v : Fin T.vertices) : i.val ∈ T.path u v ↔ f v ≠ f u := by
  let C := EqvGen (fun x y ↦ ∃ j ∈ T.edges, j ≠ i.val ∧ T.tail j = x ∧ T.head j = y)
  have same (x y) (h : C x y) : f y = f x := by
    induction h with
    | rel x y he =>
      obtain ⟨j,hj,hn,rfl,rfl⟩ := he
      have hd : i ≠ (⟨j,hj⟩ : T.edges) := fun h ↦ hn (congrArg Subtype.val h.symm)
      exact sub_eq_zero.mp ((hf ⟨j,hj⟩).trans (ite_eq_right hd))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ik.trans ih
  refine ⟨fun h he ↦ h.2 ?_,fun h ↦ ⟨i.property,fun hc ↦ h (same u v hc)⟩⟩
  let g (x) : 𝔽 := if C u x then 1 else 0
  let d := g (T.head i) - g (T.tail i)
  have hc (j : T.edges) : (g - d • f) (T.head j) = (g - d • f) (T.tail j) := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_sub_iff_sub_eq_sub,← mul_sub,hf]
    by_cases hij : i = j
    · subst j; simp [d]
    have rel : C (T.tail j) (T.head j) :=
      .rel _ _ ⟨j,j.property,fun h ↦ hij (Subtype.ext h.symm),rfl,rfl⟩
    have iff' : C u (T.head j) ↔ C u (T.tail j) :=
      ⟨fun h ↦ .trans _ _ _ h (.symm _ _ rel),fun h ↦ .trans _ _ _ h rel⟩
    simp [g,iff',hij]
  have eq := gluingAlongCovers_aux_const T _ hc v u
  simp only [Pi.sub_apply,Pi.smul_apply,he,sub_left_inj] at eq
  simpa [g,show C u u from .refl _] using eq

/-- Integrating the differences on a tree path gives the difference of the endpoints. -/
private theorem assembly_aux_path (T : LabelTree (Fin n)) (u v : Fin T.vertices)
    (g : Fin T.vertices → 𝔽) (s : Fin n → 𝔽)
    (hs : ∀ i ∈ T.edges, s i = g (T.head i) - g (T.tail i)) :
    g v - g u = ∑ i : Fin n, if i ∈ T.path u v then s i else 0 := by
  obtain ⟨P,hP⟩ := gluingAlongCovers_aux_diff T u
  let f (x : Fin T.vertices) := ∑ i : T.edges, s i * P i x
  have hc (j : T.edges) : f (T.head j) - f (T.tail j) = s j := by
    simp only [f, ← Finset.sum_sub_distrib, ← mul_sub, hP, mul_ite, mul_one, mul_zero]
    simp
  have heq := gluingAlongCovers_aux_const T (g-f) (fun j ↦ by
    simp only [Pi.sub_apply]
    have h := (hc j).trans (hs _ j.property)
    linear_combination -h) v u
  rw [show g v - g u = f v - f u by
    simp only [Pi.sub_apply] at heq; linear_combination heq]
  simp only [f, ← Finset.sum_sub_distrib, ← mul_sub]
  have ht : (∑ i : Fin n, if i ∈ T.path u v then s i else 0) =
      ∑ i : T.edges, if i.val ∈ T.path u v then s i else 0 := by
    let v' (i : Fin n) := if i ∈ T.path u v then s i else 0
    have eq : ∑ i ∈ T.edges.toFinset, v' i = ∑ i, v' i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        ite_eq_right (fun h ↦ hi (mem_toFinset.mpr h.1))
    rw [← eq]
    exact Finset.sum_subtype _ (fun _ ↦ mem_toFinset) _
  rw [ht]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [assembly_aux_components T i (P i) (fun j ↦ by rw [hP]; by_cases h : i = j <;> simp [h])]
  split
  · rename_i h; rw [assembly_aux_ne _ (sub_ne_zero.mpr h),mul_one]
  · rename_i h; rw [not_not.mp h,sub_self,mul_zero]

/-- Allocate a block of n+1 vertex numbers to each part. -/
private def assembly_aux_id (D : Parcels n) (trees : Fin D.TB.vertices → LabelTree (Fin n))
    (O : Fin D.TB.vertices) (u : Fin (trees O).vertices) : Fin (D.TB.vertices * (n+1)) :=
  ⟨O.val * (n+1) + u.val, by
    have hsize : (trees O).edges.ncard ≤ n := by
      simpa using ncard_le_ncard (subset_univ (trees O).edges)
    have ht := Nat.mul_le_mul_right (n+1) O.isLt
    rw [Nat.succ_mul] at ht
    have := (trees O).size
    omega⟩

private theorem assembly_aux_inj (D : Parcels n) (trees : Fin D.TB.vertices → LabelTree (Fin n)) :
    Function.Injective (fun x : Σ O, Fin (trees O).vertices ↦ assembly_aux_id D trees x.1 x.2) := by
  rintro ⟨O,u⟩ ⟨P,v⟩ h
  have lt (i) (x : Fin (trees i).vertices) : x.val < n+1 := by
    have hsize : (trees i).edges.ncard ≤ n := by
      simpa using ncard_le_ncard (subset_univ (trees i).edges)
    have := (trees i).size
    omega
  have he : O.val * (n+1) + u.val = P.val * (n+1) + v.val := congrArg Fin.val h
  have ho : O = P := by
    have := lt O u
    have := lt P v
    rcases lt_trichotomy O.val P.val with hl|hl|hl
    · have hb := Nat.mul_le_mul_right (n+1) hl
      rw [Nat.succ_mul] at hb
      omega
    · exact Fin.ext hl
    · have hb := Nat.mul_le_mul_right (n+1) hl
      rw [Nat.succ_mul] at hb
      omega
  subst P
  exact congrArg (Sigma.mk O) (Fin.ext (Nat.add_left_cancel he))

/-- All the public assembly data together with the hypotheses used to verify them. -/
private structure assembly_aux_data (z' : ℕ) where
  n : ℕ
  D : Parcels n
  trees : Fin D.TB.vertices → LabelTree (Fin n)
  v : ∀ O, Fin n → Fin (trees O).vertices
  valid : D.Valid z'
  assigned : D.Assigned trees
  internal : D.InternalPaths trees
  flags : D.FlagPaths trees v

private abbrev assembly_aux_vertex (d : assembly_aux_data z') := Fin (d.D.TB.vertices * (d.n+1))

private def assembly_aux_edge (d : assembly_aux_data z') (φ : assembly_aux_vertex d → 𝔽) (e : Fin d.n) : 𝔽 :=
  ∑ O, if e ∈ (d.trees O).edges then
    φ (assembly_aux_id d.D d.trees O ((d.trees O).head e)) -
    φ (assembly_aux_id d.D d.trees O ((d.trees O).tail e)) else 0

private theorem assembly_aux_read (d : assembly_aux_data z') (φ : assembly_aux_vertex d → 𝔽)
    (O : Fin d.D.TB.vertices) (e : Fin d.n) (he : e ∈ (d.trees O).edges) :
    assembly_aux_edge d φ e =
      φ (assembly_aux_id d.D d.trees O ((d.trees O).head e)) -
      φ (assembly_aux_id d.D d.trees O ((d.trees O).tail e)) := by
  have hu := d.assigned.1 e (d.assigned.2 O e he).1
  unfold assembly_aux_edge
  rw [Finset.sum_eq_single O,ite_eq_left he]
  · exact fun j _ hn ↦ ite_eq_right fun hj ↦ hn (hu.unique hj he)
  · simp

/-- Prescribed differences can be integrated independently in the disjoint part trees. -/
private theorem assembly_aux_integrate (d : assembly_aux_data z') (s : Fin d.n → 𝔽) :
    ∃ φ, ∀ e ∈ d.D.T \ d.D.TB.edges, assembly_aux_edge d φ e = s e := by
  have ex (O : Fin d.D.TB.vertices) :
      ∃ g : Fin (d.trees O).vertices → 𝔽, ∀ j ∈ (d.trees O).edges,
        g ((d.trees O).head j) - g ((d.trees O).tail j) = s j := by
    let T := d.trees O
    obtain ⟨P,hP⟩ := gluingAlongCovers_aux_diff T ⟨0,by rw [T.size]; omega⟩
    refine ⟨fun x ↦ ∑ i : T.edges, s i * P i x, fun j hj ↦ ?_⟩
    have hz (e : T.edges) :
        (∑ i : T.edges, s i * P i (T.head e)) - (∑ i : T.edges, s i * P i (T.tail e)) = s e := by
      simp only [← Finset.sum_sub_distrib, ← mul_sub, hP, mul_ite, mul_one, mul_zero]
      simp
    exact hz ⟨j,hj⟩
  choose g hg using ex
  let f (x : Σ O, Fin (d.trees O).vertices) := assembly_aux_id d.D d.trees x.1 x.2
  let φ := Function.extend f (fun x ↦ g x.1 x.2) (fun _ ↦ 0)
  have hp (O) (v) : φ (assembly_aux_id d.D d.trees O v) = g O v :=
    Function.Injective.extend_apply (assembly_aux_inj d.D d.trees) _ _ ⟨O,v⟩
  refine ⟨φ,fun e he ↦ ?_⟩
  obtain ⟨O,ho,_⟩ := d.assigned.1 e he
  rw [assembly_aux_read d φ O e ho,hp,hp,hg O e ho]

private def assembly_aux_value (d : assembly_aux_data z') (i : Fin d.n) (φ : assembly_aux_vertex d → 𝔽) : 𝔽 :=
  if d.D.Internal i then
    ∑ e, if e ∈ d.D.knownPath i then assembly_aux_edge d φ e else 0
  else φ (assembly_aux_id d.D d.trees (d.D.c i) (d.v (d.D.c i) i)) -
    φ (assembly_aux_id d.D d.trees (d.D.a i) (d.v (d.D.a i) i))

private theorem assembly_aux_ends (d : assembly_aux_data z') (i : Fin d.n) :
    ∃ a c : assembly_aux_vertex d, ∀ φ, assembly_aux_value d i φ = φ c - φ a := by
  unfold assembly_aux_value
  by_cases hi : d.D.Internal i
  · simp only [hi,ite_true]
    rcases (d.D.knownPath i).eq_empty_or_nonempty with he | he
    · let O : Fin d.D.TB.vertices := ⟨0, by rw [d.D.TB.size]; omega⟩
      let x := assembly_aux_id d.D d.trees O ⟨0,by rw [(d.trees O).size]; omega⟩
      exact ⟨x,x,fun _ ↦ by simp [he]⟩
    obtain ⟨O,u,v,hu⟩ := d.internal i hi he
    exact ⟨assembly_aux_id d.D d.trees O u,assembly_aux_id d.D d.trees O v,
      fun φ ↦ by rw [hu]; exact (assembly_aux_path _ u v
        (φ ∘ assembly_aux_id d.D d.trees O) _ (assembly_aux_read d φ O)).symm⟩
  exact ⟨assembly_aux_id d.D d.trees (d.D.a i) (d.v (d.D.a i) i),
    assembly_aux_id d.D d.trees (d.D.c i) (d.v (d.D.c i) i),fun _ ↦ ite_eq_right hi⟩

private def assembly_aux_key (d : assembly_aux_data z') (i : Fin d.n) :=
  (d.D.F'.col i, if d.D.Internal i then none else some (d.D.a i,d.D.c i))

private def assembly_aux_chart (d : assembly_aux_data z') (e : Fin d.n) : Fin d.n → 𝔽 :=
  if h : e ∈ d.D.T then d.D.F.row ⟨e,h⟩ else 0

private theorem assembly_aux_bit (x y : 𝔽) : (x ≠ 0 ↔ y ≠ 0) → x = y :=
  (by decide : ∀ x y : 𝔽, (x ≠ 0 ↔ y ≠ 0) → x = y) x y

private theorem assembly_aux_chart_diff (d : assembly_aux_data z') (i j : Fin d.n)
    (h : assembly_aux_key d i = assembly_aux_key d j) (e : Fin d.n) :
    assembly_aux_chart d e i - assembly_aux_chart d e j ≠ 0 ↔
      e ∈ d.D.pathDifference i j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,test,hgood⟩ := d.valid
  unfold assembly_aux_key at h
  obtain ⟨hs,hk⟩ := Prod.mk.inj h
  by_cases he : e ∈ d.D.T
  · let x : d.D.T := ⟨e,he⟩
    have hsum : (∃ y : d.D.T, y.val = e ∧ d.D.F y i + d.D.F y j ≠ 0) ↔
        d.D.F x i + d.D.F x j ≠ 0 := by
      refine ⟨fun ⟨y,hy,ht⟩ ↦ ?_,fun h ↦ ⟨x,rfl,h⟩⟩
      rwa [show x = y from Subtype.ext hy.symm]
    have ht : e ∈ d.D.TB.edges → d.D.F x i = d.D.F x j := by
      intro hb
      obtain ⟨g,hg⟩ := test x hb
      have hp : d.D.TB.path (d.D.a i) (d.D.c i) = d.D.TB.path (d.D.a j) (d.D.c j) := by
        split_ifs at hk with hi hj
        · unfold Parcels.Internal at hi hj
          ext l
          simp [LabelTree.path,hi,hj,Relation.EqvGen.refl]
        · obtain ⟨ha,hc⟩ := Prod.mk.inj (Option.some.inj hk)
          rw [ha,hc]
      have hi := hg i
      rw [hp,hs] at hi
      exact add_right_cancel (assembly_aux_bit _ _ (hi.symm.trans (hg j)))
    simp only [assembly_aux_chart,dite_eq_left he,Matrix.row_apply,Parcels.pathDifference,
      mem_sdiff,mem_ofPred_eq,hsum]
    change d.D.F x i - d.D.F x j ≠ 0 ↔ _
    exact ⟨fun hn ↦ ⟨by rwa [← assembly_aux_sub],fun hb ↦ hn (sub_eq_zero.mpr (ht hb))⟩,
      fun h ↦ by rw [assembly_aux_sub]; exact h.1⟩
  · simp [assembly_aux_chart,he,Parcels.pathDifference]

private theorem assembly_aux_internal_diff (d : assembly_aux_data z') (i j : Fin d.n)
    (h : assembly_aux_key d i = assembly_aux_key d j) (e : Fin d.n) (s : 𝔽) :
    (if e ∈ d.D.knownPath i then s else 0) - (if e ∈ d.D.knownPath j then s else 0) =
      if e ∈ d.D.pathDifference i j then s else 0 := by
  rw [← assembly_aux_chart_diff d i j h]
  by_cases he : e ∈ d.D.T
  · let x : d.D.T := ⟨e,he⟩
    have hm (l) : e ∈ d.D.knownPath l ↔
        d.D.F x l + (d.D.correction l).getD 0 x ≠ 0 := by
      refine ⟨fun ⟨y,hy,ht⟩ ↦ ?_,fun h ↦ ⟨x,rfl,h⟩⟩
      rwa [show x = y from Subtype.ext hy.symm]
    have hc := d.valid.2.2.2.2.2.2.1 i j (Prod.mk.inj h).1
    rw [hm,hm,hc]
    simp only [assembly_aux_chart,dite_eq_left he,Matrix.row_apply]
    have hbit := (by decide : ∀ a b c s : 𝔽, (if a+c ≠ 0 then s else 0) -
      (if b+c ≠ 0 then s else 0) = if a-b ≠ 0 then s else 0)
      (d.D.F x i) (d.D.F x j) ((d.D.correction j).getD 0 x) s
    dsimp [x] at hbit ⊢
    split_ifs at hbit ⊢ <;> assumption
  · simp [assembly_aux_chart,he,Parcels.knownPath]

set_option maxHeartbeats 900000 in
/-- The two end parts partition every within-parcel difference. -/
private theorem assembly_aux_compare (d : assembly_aux_data z') (φ : assembly_aux_vertex d → 𝔽)
    (s : Fin d.n → 𝔽) (hs : ∀ e ∈ d.D.T \ d.D.TB.edges, assembly_aux_edge d φ e = s e)
    (i j : Fin d.n) (h : assembly_aux_key d i = assembly_aux_key d j) :
    assembly_aux_value d i φ - assembly_aux_value d j φ =
      ∑ e, if e ∈ d.D.pathDifference i j then s e else 0 := by
  have agree (e) (he : e ∈ d.D.pathDifference i j) : assembly_aux_edge d φ e = s e := by
    obtain ⟨⟨x,rfl,_⟩,hn⟩ := he
    exact hs _ ⟨x.property,hn⟩
  unfold assembly_aux_key at h
  obtain ⟨hsame,hk⟩ := Prod.mk.inj h
  unfold assembly_aux_value
  by_cases hi : d.D.Internal i <;> by_cases hj : d.D.Internal j <;>
    simp only [hi,hj,ite_true,ite_false] at hk ⊢
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [assembly_aux_internal_diff d i j h]
    split
    · exact agree _ (by assumption)
    · rfl
  · contradiction
  · contradiction
  obtain ⟨ha,hc⟩ := Prod.mk.inj (Option.some.inj hk)
  have same : d.D.SameCrossingParcel i j := ⟨hi,hj,hsame,by rw [ha,hc]⟩
  let f (O) (i) := φ (assembly_aux_id d.D d.trees O (d.v O i))
  let z (O) (e) := if e ∈ d.D.pathDifference i j ∩ (d.trees O).edges then s e else 0
  have path (O) (ho : d.D.Flag i O) : f O j - f O i = ∑ e, z O e := by
    have hp := assembly_aux_path (d.trees O) (d.v O i) (d.v O j)
      (φ ∘ assembly_aux_id d.D d.trees O) s (fun e he ↦
        (hs e (d.assigned.2 O e he).1).symm.trans (assembly_aux_read d φ O e he))
    rw [d.flags i j same O ho] at hp
    refine hp.trans (Finset.sum_congr rfl fun e _ ↦ ?_)
    unfold z
    split_ifs <;> rfl
  rw [← ha,← hc]
  change (f (d.D.c i) i - f (d.D.a i) i) - (f (d.D.c i) j - f (d.D.a i) j) = _
  have add (a b c d : 𝔽) : (a - b) - (c - d) = (c - a) + (d - b) := by
    exact (by decide : ∀ a b c d : 𝔽, (a-b)-(c-d) = (c-a)+(d-b)) a b c d
  rw [add,path _ ⟨hi,.inr rfl⟩,path _ ⟨hi,.inl rfl⟩,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ d.D.pathDifference i j
  · have hm : e ∈ d.D.T \ d.D.TB.edges := by
      obtain ⟨⟨x,rfl,_⟩,hn⟩ := he
      exact ⟨x.property,hn⟩
    obtain ⟨O,ho,uniq⟩ := d.assigned.1 e hm
    have hflag := (d.assigned.2 O e ho).2.2 i j same ⟨e,he,hm,.refl _⟩
    have iff' (P) : e ∈ (d.trees P).edges ↔ P = O := ⟨uniq P,fun h ↦ h.symm ▸ ho⟩
    have hne : d.D.a i ≠ d.D.c i := hi
    rcases hflag.2 with rfl|rfl <;> simp [z,he,iff',hne,Ne.symm hne]
  · simp [z,he]

private theorem assembly_aux_bound {U V W : BinarySpace (Fin n)} (hl : U ≤ V ⊔ W)
    (hr : V ≤ U ⊔ W) : dsym U V ≤ 2 * finrank 𝔽 W := by
  have := Submodule.finrank_mono (sup_le hl (le_sup_left : V ≤ V ⊔ W))
  have := Submodule.finrank_mono (sup_le (le_sup_left : U ≤ U ⊔ W) hr)
  have := Shared.Binary.codimSum_add_twice_finrank_inf U V
  have := Submodule.finrank_sup_add_finrank_inf_eq U V
  have := Submodule.finrank_sup_add_finrank_inf_eq V W
  have := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [dsym_eq]
  omega

private theorem assembly_aux_range {I J : Type} (f : I → J) (g : I → 𝔽)
    (h : ∀ i j, f i = f j → g i = g j) :
    g ∈ LinearMap.range (LinearMap.funLeft 𝔽 𝔽 f) := by
  let w (j) := if he : ∃ i, f i = j then g (Classical.choose he) else 0
  refine ⟨w,funext fun i ↦ ?_⟩
  change w (f i) = g i
  have he : ∃ j, f j = f i := ⟨i,rfl⟩
  exact (dite_eq_left he).trans (h _ _ (Classical.choose_spec he))

set_option maxHeartbeats 1000000 in
/-- Both the chart correction and the auxiliary rows are constant on parcels. -/
private theorem assembly_aux_distance (d : assembly_aux_data z')
    (a c : Fin d.n → assembly_aux_vertex d)
    (h : ∀ i φ, assembly_aux_value d i φ = φ (c i) - φ (a i)) :
    dsym d.D.Vhat (cutSpace a c) ≤ 2 * parcelBound z' := by
  let K := (d.D.Z → 𝔽) × Option (Fin d.D.TB.vertices × Fin d.D.TB.vertices)
  let L := LinearMap.funLeft 𝔽 𝔽 (assembly_aux_key d)
  let W := LinearMap.range L
  have dim : finrank 𝔽 W ≤ parcelBound z' := by
    refine (LinearMap.finrank_range_le L).trans ?_
    change finrank 𝔽 (K → 𝔽) ≤ _
    rw [Module.finrank_fintype_fun_eq_card]
    simp only [K,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_fun,
      ZMod.card,Set.fintypeCard_eq_ncard,parcelBound,sq]
    have hn := d.valid.2.2.2.2.2.1
    have hv := d.D.TB.size
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) d.valid.2.1)
    rw [add_comm _ 1]
    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
  let Y (φ : assembly_aux_vertex d → 𝔽) := fun i ↦ φ (c i) - φ (a i)
  let F (s : Fin d.n → 𝔽) := ∑ e, s e • assembly_aux_chart d e
  have correction (s : Fin d.n → 𝔽) (φ) (hs : ∀ e ∈ d.D.T \ d.D.TB.edges,
      assembly_aux_edge d φ e = s e) : Y φ - F s ∈ W := by
    apply assembly_aux_range
    intro i j he
    simp only [Pi.sub_apply,Y,← h,F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sub_eq_sub_iff_sub_eq_sub,assembly_aux_compare d φ s hs i j he,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← mul_sub,← assembly_aux_chart_diff d i j he]
    split
    · rename_i hn; rw [assembly_aux_ne _ hn,mul_one]
    · rename_i hn; rw [not_not.mp hn,mul_zero]
  refine le_trans (assembly_aux_bound (W := W) ?_ ?_) (Nat.mul_le_mul_left 2 dim)
  · apply Submodule.span_le.mpr
    rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · let s (e : Fin d.n) : 𝔽 := if x.val = e then 1 else 0
      obtain ⟨φ,hφ⟩ := assembly_aux_integrate d s
      have hF : F s = d.D.F.row x := by
        simp only [F,s,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
        simp [assembly_aux_chart,x.property]
      have hy : Y φ ∈ cutSpace a c := ⟨φ,rfl⟩
      rw [← hF,show F s = Y φ - (Y φ - F s) by abel]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hy)
        (Submodule.mem_sup_right (correction s φ hφ))
    · exact Submodule.mem_sup_right (assembly_aux_range (assembly_aux_key d) _ fun i j he ↦
        congrFun (Prod.mk.inj he).1 x)
  · rintro _ ⟨φ,rfl⟩
    let s := assembly_aux_edge d φ
    have hF : F s ∈ d.D.Vhat := by
      apply Submodule.sum_mem
      intro e _
      apply Submodule.smul_mem
      unfold assembly_aux_chart
      split
      · exact Submodule.subset_span (Or.inl ⟨_,rfl⟩)
      · exact Submodule.zero_mem _
    change Y φ ∈ _
    exact Submodule.mem_sup.mpr ⟨_,hF,_,correction s φ (fun _ _ ↦ rfl),by abel⟩

/-- Equality on the single-vertex potentials tests equality on the whole cut space. -/
private def assembly_aux_delta (w x : Fin m) : 𝔽 := if x = w then 1 else 0

private def assembly_aux_test (d : assembly_aux_data z') (i : Fin d.n)
    (a c : assembly_aux_vertex d) : Prop :=
  ∀ w, assembly_aux_value d i (assembly_aux_delta w) =
    assembly_aux_delta w c - assembly_aux_delta w a

private theorem assembly_aux_find (d : assembly_aux_data z') (i : Fin d.n) :
    ∃ a c, assembly_aux_test d i a c := by
  obtain ⟨a,c,h⟩ := assembly_aux_ends d i
  exact ⟨a,c,fun w ↦ h _⟩

private def assembly_aux_a (d : assembly_aux_data z') (i : Fin d.n) := pick (assembly_aux_find d i)

private def assembly_aux_c (d : assembly_aux_data z') (i : Fin d.n) :=
  pick (pick_spec (assembly_aux_find d i))

private theorem assembly_aux_correct (d : assembly_aux_data z') :
    dsym d.D.Vhat (cutSpace (assembly_aux_a d) (assembly_aux_c d)) ≤ 2 * parcelBound z' := by
  apply assembly_aux_distance
  intro i φ
  obtain ⟨x,y,h⟩ := assembly_aux_ends d i
  have ht : assembly_aux_test d i (assembly_aux_a d i) (assembly_aux_c d i) :=
    pick_spec (pick_spec (assembly_aux_find d i))
  have diff (a b : assembly_aux_vertex d) : φ b - φ a =
      ∑ w, φ w * (assembly_aux_delta w b - assembly_aux_delta w a) := by
    simp [assembly_aux_delta,mul_sub,Finset.sum_sub_distrib,mul_ite]
  rw [h,diff,diff (assembly_aux_a d i)]
  exact Finset.sum_congr rfl fun w _ ↦ congrArg (φ w * ·) ((h _).symm.trans (ht w))

open GroupSFM.Machine
open Shared.BinaryCode (vector)
local notation "binVal" => Shared.BinaryCode.scalar

variable {Ω : Type} {E : Env Ω}

private theorem assembly_aux_sum {n : Ω → ℕ} {s : ∀ u, Fin (n u) → 𝔽}
    (hn : SP E (fun u ↦ .idx (n u)))
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ binVal (s i.1 i.2))) : SP E (fun u ↦ binVal (∑ i, s u i)) := by
  have data : SP E (fun u ↦ vector (s u)) := hn.vec body
  have ones : SP E (fun u ↦ vector (fun _ : Fin (n u) ↦ (1 : 𝔽))) :=
    hn.vec fun D _ _ ↦ (Run.yes D).congr fun _ ↦ by simp
  exact (Shared.BinaryCode.dot data ones).congr fun u ↦ by simp [dotProduct]

private theorem assembly_aux_testEq {f g : Ω → 𝔽} (h : SP E (fun u ↦ binVal (f u)))
    (k : SP E (fun u ↦ binVal (g u))) : SP E (fun u ↦ .bit (decide (f u = g u))) := by
  unfold Shared.BinaryCode.scalar at h k
  exact ((h.imp k).conj (k.imp h)).iff fun i ↦
    ⟨fun h ↦ assembly_aux_bit _ _ ⟨h.1,h.2⟩,fun he ↦ by simp [he]⟩

private theorem assembly_aux_deltaCode {m : Ω → ℕ} {x y w : ∀ u, Fin (m u)}
    (hw : SP E (fun u ↦ .idx (w u).val)) (hx : SP E (fun u ↦ .idx (x u).val))
    (hy : SP E (fun u ↦ .idx (y u).val)) :
    SP E (fun u ↦ binVal (assembly_aux_delta (w u) (x u) - assembly_aux_delta (w u) (y u))) := by
  have h := hx.eqFin hw
  have k := hy.eqFin hw
  unfold Shared.BinaryCode.scalar
  refine ((h.conj k.neg).disj (h.neg.conj k)).iff fun u ↦ ?_
  by_cases a : x u = w u <;> by_cases b : y u = w u <;> simp [assembly_aux_delta,a,b]

private def assembly_aux_source (d : assembly_aux_data z') := d.D.input d.trees d.v

private def assembly_aux_entry (T : LabelTree (Fin n)) (i : Fin n) :=
  if i ∈ T.edges then Value.pair (.bit true) (.endpoints (T.tail i,T.head i))
  else Value.pair (.bit false) (.bit false)

private def assembly_aux_record (d : assembly_aux_data z') (i : Fin d.n) :=
  if d.D.Internal i then Value.pair (.bit true) (.mask (d.D.knownPath i).toFinset)
  else Value.pair (.bit false) (.endpoints (d.D.a i,d.D.c i))

private def assembly_aux_part (d : assembly_aux_data z') (O : Fin d.D.TB.vertices) :=
  Value.pair (.pair (.idx (d.trees O).vertices) (.vec d.n (assembly_aux_entry (d.trees O))))
    (.vec d.n fun i ↦ if d.D.Flag i O then .idx (d.v O i).val else .bit false)

private theorem assembly_aux_dataCode {d : Ω → assembly_aux_data z'}
    (h : SP E (fun u ↦ assembly_aux_source (d u))) :
    SP E (fun u ↦ .vec (d u).n (assembly_aux_record (d u))) ∧
    SP E (fun u ↦ .vec (d u).D.TB.vertices (assembly_aux_part (d u))) := by
  unfold assembly_aux_source Parcels.input at h
  exact ⟨h.snd.fst,h.snd.snd⟩

private theorem assembly_aux_edgeCode {d : Ω → assembly_aux_data z'}
    {w : ∀ u, assembly_aux_vertex (d u)} {e : ∀ u, Fin (d u).n}
    (h : SP E (fun u ↦ assembly_aux_source (d u)))
    (hw : SP E (fun u ↦ .idx (w u).val)) (he : SP E (fun u ↦ .idx (e u).val)) :
    SP E (fun u ↦ binVal (assembly_aux_edge (d u) (assembly_aux_delta (w u)) (e u))) := by
  obtain ⟨rec',parts⟩ := assembly_aux_dataCode h
  unfold assembly_aux_edge
  refine assembly_aux_sum parts.len ?_
  intro D l j
  have row := (parts.pull l).get (i := fun i ↦ i.2) j
  unfold assembly_aux_part at row
  have ent := row.fst.snd.get (i := fun i ↦ e i.1) (he.pull l)
  let P := fun i : Steps (fun u ↦ (d u).D.TB.vertices) ↦ e i.1 ∈ ((d i.1).trees i.2).edges
  have active : SP D (fun i ↦ .bit (decide (P i))) := by
    have tag : SP D (fun i ↦ .pair (.bit (decide (P i)))
        (if P i then .endpoints (((d i.1).trees i.2).tail (e i.1),
          ((d i.1).trees i.2).head (e i.1)) else .bit false)) :=
      ent.congr fun i ↦ by unfold assembly_aux_entry; by_cases h : P i <;> simp [P] at h ⊢ <;> simp [h]
    exact tag.fst
  refine active.branchOn ?_ ?_
  · intro F k
    have known : SP F (fun i ↦ .pair (.bit true)
        (.endpoints (((d i.1.1).trees i.1.2).tail (e i.1.1),
          ((d i.1.1).trees i.1.2).head (e i.1.1)))) :=
      (ent.pull k).congr fun i ↦ ite_eq_left i.property
    unfold Value.endpoints at known
    have base := (j.pull k).mul ((rec'.len.pull (k.trans l)).add (Run.one F))
    refine (assembly_aux_deltaCode (w := fun i ↦ w i.1.1)
        (x := fun i ↦ assembly_aux_id (d i.1.1).D (d i.1.1).trees i.1.2
          (((d i.1.1).trees i.1.2).head (e i.1.1)))
        (y := fun i ↦ assembly_aux_id (d i.1.1).D (d i.1.1).trees i.1.2
          (((d i.1.1).trees i.1.2).tail (e i.1.1)))
        (hw.pull (k.trans l)) (base.add known.snd.snd) (base.add known.snd.fst)).congr ?_
    intro i
    rw [ite_eq_left i.property]
  · intro F _
    exact (Run.no F).congr fun i ↦ by rw [ite_eq_right i.property]; simp [Shared.BinaryCode.scalar]

private theorem assembly_aux_flagCode {d : Ω → assembly_aux_data z'}
    {i : ∀ u, Fin (d u).n} {O : ∀ u, Fin (d u).D.TB.vertices}
    (h : SP E (fun u ↦ assembly_aux_source (d u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) (ho : SP E (fun u ↦ .idx (O u).val))
    (hf : ∀ u, (d u).D.Flag (i u) (O u)) :
    SP E (fun u ↦ .idx (assembly_aux_id (d u).D (d u).trees (O u) ((d u).v (O u) (i u))).val) := by
  obtain ⟨records,parts⟩ := assembly_aux_dataCode h
  have pt := parts.get (i := O) ho
  unfold assembly_aux_part at pt
  have hv : SP E (fun u ↦ .idx ((d u).v (O u) (i u)).val) :=
    (pt.snd.get hi).congr fun u ↦ ite_eq_left (hf u)
  exact (ho.mul (records.len.add (Run.one E))).add hv

set_option maxHeartbeats 900000 in
private theorem assembly_aux_valueCode {d : Ω → assembly_aux_data z'}
    {i : ∀ u, Fin (d u).n} {w : ∀ u, assembly_aux_vertex (d u)}
    (h : SP E (fun u ↦ assembly_aux_source (d u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hw : SP E (fun u ↦ .idx (w u).val)) :
    SP E (fun u ↦ binVal (assembly_aux_value (d u) (i u) (assembly_aux_delta (w u)))) := by
  have records := (assembly_aux_dataCode h).1
  have rec' := records.get (i := i) hi
  let P (u) := (d u).D.Internal (i u)
  have tag : SP E (fun u ↦ .pair (.bit (decide (P u))) (if P u then
      .mask ((d u).D.knownPath (i u)).toFinset else .endpoints ((d u).D.a (i u),(d u).D.c (i u)))) :=
    rec'.congr fun u ↦ by
      unfold assembly_aux_record P
      split <;> simp_all
  refine tag.fst.branchOn ?_ ?_
  · intro D l
    have path : SP D (fun u ↦ .mask ((d u.1).D.knownPath (i u.1)).toFinset) :=
      (tag.snd.pull l).congr fun u ↦ ite_eq_left u.property
    let s (u : Subtype P) (e : Fin (d u.1).n) := if e ∈ (d u.1).D.knownPath (i u.1)
      then assembly_aux_edge (d u.1) (assembly_aux_delta (w u.1)) e else 0
    refine (assembly_aux_sum (s := s) (records.len.pull l) ?_).congr
      (fun u ↦ by rw [assembly_aux_value,ite_eq_left u.property])
    intro F k e
    have test := (path.pull k).get (i := fun u ↦ u.2) e
    have value := assembly_aux_edgeCode (E := F) (d := fun u ↦ d u.1.1) (e := fun u ↦ u.2)
      (w := fun u ↦ w u.1.1) (h.pull (k.trans l)) (hw.pull (k.trans l)) e
    refine (test.ite value (Run.no F)).congr fun u ↦ ?_
    simp only [mem_toFinset,s]
    split_ifs <;> simp [Shared.BinaryCode.scalar]
  · intro D l
    have ends : SP D (fun u ↦ .endpoints ((d u.1).D.a (i u.1),(d u.1).D.c (i u.1))) :=
      (tag.snd.pull l).congr fun u ↦ ite_eq_right u.property
    unfold Value.endpoints at ends
    have x := assembly_aux_flagCode (E := D) (d := fun u ↦ d u.1) (h.pull l) (i := fun u ↦ i u.1)
      (O := fun u ↦ (d u.1).D.c (i u.1)) (hi.pull l) ends.snd (fun u ↦ ⟨u.property,.inr rfl⟩)
    have y := assembly_aux_flagCode (E := D) (d := fun u ↦ d u.1) (h.pull l) (i := fun u ↦ i u.1)
      (O := fun u ↦ (d u.1).D.a (i u.1)) (hi.pull l) ends.fst (fun u ↦ ⟨u.property,.inl rfl⟩)
    refine (assembly_aux_deltaCode (E := D) (w := fun u ↦ w u.1)
        (x := fun u ↦ assembly_aux_id (d u.1).D (d u.1).trees ((d u.1).D.c (i u.1)) ((d u.1).v _ (i u.1)))
        (y := fun u ↦ assembly_aux_id (d u.1).D (d u.1).trees ((d u.1).D.a (i u.1)) ((d u.1).v _ (i u.1)))
        (hw.pull l) x y).congr ?_
    intro u
    rw [assembly_aux_value,ite_eq_right u.property]

set_option maxHeartbeats 1200000 in
private theorem assembly_aux_testCode {d : Ω → assembly_aux_data z'}
    {i : ∀ u, Fin (d u).n} {a c : ∀ u, assembly_aux_vertex (d u)}
    (h : SP E (fun u ↦ assembly_aux_source (d u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) (ha : SP E (fun u ↦ .idx (a u).val))
    (hc : SP E (fun u ↦ .idx (c u).val)) :
    SP E (fun u ↦ .bit (decide (assembly_aux_test (d u) (i u) (a u) (c u)))) := by
  obtain ⟨records,parts⟩ := assembly_aux_dataCode h
  unfold assembly_aux_test
  refine ((parts.len.mul (records.len.add (Run.one E))).all (R := fun u w ↦
    assembly_aux_value (d u) (i u) (assembly_aux_delta w) =
      assembly_aux_delta w (c u) - assembly_aux_delta w (a u)) ?_).congr fun _ ↦ by simp
  intro D l j
  exact assembly_aux_testEq (assembly_aux_valueCode (E := D) (d := fun u ↦ d u.1) (h.pull l) (i := fun u ↦ i u.1)
      (w := fun u ↦ u.2) (hi.pull l) j)
    (assembly_aux_deltaCode (E := D) (w := fun u ↦ u.2) (x := fun u ↦ c u.1) (y := fun u ↦ a u.1)
      j (hc.pull l) (ha.pull l))

set_option maxHeartbeats 1800000 in
private theorem assembly_aux_rawCode {d : Ω → assembly_aux_data z'}
    (h : SP E (fun u ↦ assembly_aux_source (d u))) :
    SP E (fun u ↦ withResult (graphInput (assembly_aux_a (d u)) (assembly_aux_c (d u)))) := by
  obtain ⟨records,parts⟩ := assembly_aux_dataCode h
  have size := parts.len.mul (records.len.add (Run.one E))
  have left : SP E (fun u ↦ .vec (d u).n fun i ↦ .idx (assembly_aux_a (d u) i).val) := by
    refine records.len.vec (x := fun u i ↦ .idx (assembly_aux_a (d u) i).val) fun D l i ↦ ?_
    refine (size.pull l).selectIndex (R := fun u a ↦ ∃ c, assembly_aux_test (d u.1) u.2 a c)
      (fun u ↦ assembly_aux_find (d u.1) u.2) fun _ k a ↦ ?_
    refine ((size.pull (k.trans l)).any (R := fun u c ↦ assembly_aux_test (d u.1.1) u.1.2 u.2 c)
      ?_).iff fun _ ↦ Iff.rfl
    intro H t c
    exact assembly_aux_testCode (E := H) (d := fun u ↦ d u.1.1.1) (h.pull (t.trans (k.trans l)))
      (i := fun u ↦ u.1.1.2) (a := fun u ↦ u.1.2) (c := fun u ↦ u.2)
      (i.pull (t.trans k)) (a.pull t) c
  refine (Run.yes E).both (size.both (left.both (records.len.vec (x := fun u i ↦ .idx (assembly_aux_c (d u) i).val) ?_)))
  intro D l i
  have a := (left.pull l).get (i := fun u ↦ u.2) i
  refine (size.pull l).selectIndex (E := D) (R := fun u ↦
    assembly_aux_test (d u.1) u.2 (assembly_aux_a (d u.1) u.2))
    (fun u ↦ pick_spec (assembly_aux_find (d u.1) u.2)) fun G k c ↦ ?_
  exact assembly_aux_testCode (E := G) (d := fun u ↦ d u.1.1) (h.pull (k.trans l)) (i := fun u ↦ u.1.2)
    (a := fun u ↦ assembly_aux_a (d u.1.1) u.1.2) (c := fun u ↦ u.2) (i.pull k) (a.pull k) c

private theorem assembly_aux_code {d : Ω → assembly_aux_data z'}
    (h : SP E (fun u ↦ assembly_aux_source (d u))) :
    SP E (fun u ↦ withResult (indexedGraph (assembly_aux_a (d u)) (assembly_aux_c (d u)))) := by
  have raw := assembly_aux_rawCode h
  exact (Run.yes E).both (graphicApproximation_aux_graph (a := fun u ↦ assembly_aux_a (d u))
    (c := fun u ↦ assembly_aux_c (d u)) raw.snd)

private theorem assembly_aux_size (T : LabelTree (Fin n)) : T.vertices ≤ n+1 := by
  rw [T.size]
  exact Nat.succ_le_succ (by simpa using ncard_le_ncard (subset_univ T.edges))

private theorem assembly_aux_vecBound (v : Fin n → Value) (c : ℕ)
    (h : ∀ i, (v i).words ≤ c) : (Value.vec n v).words ≤ n*c+n+1 := by
  simp only [Value.words]
  have := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
  simp at this
  omega

private theorem assembly_aux_treeBound (T : LabelTree (Fin n)) :
    (Value.pair (.idx T.vertices) (.vec n (assembly_aux_entry T))).words ≤
      10 * (n+1)^2 := by
  have h := assembly_aux_vecBound (assembly_aux_entry T) (2*n+7) (by
    intro i
    have := (T.head i).isLt
    have := (T.tail i).isLt
    have := assembly_aux_size T
    unfold assembly_aux_entry
    split <;> simp only [Value.words,Value.endpoints] <;> omega)
  have := assembly_aux_size T
  change T.vertices + 1 + (Value.vec n (assembly_aux_entry T)).words + 1 ≤ _
  nlinarith

set_option maxHeartbeats 700000 in
private theorem assembly_aux_words :
    Time (@assembly_aux_data.n z') (fun d ↦ (start (assembly_aux_source d)).words) := by
  have hn : Time (@assembly_aux_data.n z') (fun d ↦ d.n+1) := Small.base.add (.const 1)
  refine ((Small.const 60).mul (hn.pow 3)).mono fun d ↦ ?_
  let n := d.n
  have tree := assembly_aux_treeBound d.D.TB
  have size := assembly_aux_size d.D.TB
  have records := assembly_aux_vecBound (assembly_aux_record d) (2*n+7) (by
    intro i
    have := (d.D.a i).isLt
    have := (d.D.c i).isLt
    unfold assembly_aux_record
    split <;> simp [Value.words,Value.mask,Value.endpoints] <;> dsimp [n] <;> omega)
  have parts := assembly_aux_vecBound (assembly_aux_part d) (20*(n+1)^2) (by
    intro O
    have bound := assembly_aux_treeBound (d.trees O)
    have sz := assembly_aux_size (d.trees O)
    let flags := fun i ↦ if d.D.Flag i O then Value.idx (d.v O i).val else Value.bit false
    have hf := assembly_aux_vecBound flags (n+2) (fun i ↦ by
      have := (d.v O i).isLt
      unfold flags
      split <;> simp only [Value.words] <;> dsimp [n] <;> omega)
    change (Value.pair (.idx (d.trees O).vertices) (.vec d.n (assembly_aux_entry (d.trees O)))).words
      + (Value.vec d.n flags).words + 1 ≤ _
    dsimp only [n] at *
    nlinarith)
  change 4 + ((Value.pair (.idx d.D.TB.vertices) (.vec d.n (assembly_aux_entry d.D.TB))).words +
    ((Value.vec d.n (assembly_aux_record d)).words +
      (Value.vec d.D.TB.vertices (assembly_aux_part d)).words + 1) + 1) + 1 ≤ _
  dsimp only [n] at *
  have := Nat.mul_le_mul_right (20 * (d.n+1)^2) size
  nlinarith

set_option maxHeartbeats 1500000 in
private theorem assembly_aux_program (k : ℕ) (hk : 2 * parcelBound z' ≤ k) :
    ∃ (q : Program) (a b : ℕ), ∀ d : assembly_aux_data z',
      StrongRun q a b d.n (assembly_aux_source d) (GraphAnswer d.D.Vhat k) := by
  let E := Certificates.make (@assembly_aux_data.n z') (fun d ↦ start (assembly_aux_source d))
    assembly_aux_words
  have arg : Certificates.Act E (fun d ↦ start (assembly_aux_source d)) :=
    Certificates.Act.arg (a := fun _ ↦ .pair (.idx 1) (.rat 1)) (b' := assembly_aux_source) E rfl
  have input : SP E (fun d ↦ .pair (.pair (.idx 1) (.rat 1)) (assembly_aux_source d)) := Run.arg E
  have source : SP E (fun d ↦ assembly_aux_source d) := input.snd
  have out := assembly_aux_code (d := id) source
  obtain ⟨_,hr⟩ := Seed.Integral.simulated (out.integer fun _ ↦ rfl)
  have seed : Certificates.Act E (fun _ ↦ .pair (.idx 1) (.rat 1)) :=
    Certificates.Act.fst (b' := assembly_aux_source) arg
  obtain ⟨_,hp⟩ := seed.pair arg
  have full : Certificates.Act E (fun d ↦ withResult (indexedGraph (assembly_aux_a d) (assembly_aux_c d))) :=
    ⟨_,hp.comp hr⟩
  obtain ⟨q,a,b,h⟩ := Certificates.Act.finish (N := @assembly_aux_data.n z')
    (src := fun d ↦ start (assembly_aux_source d)) (h := assembly_aux_words)
    full (accept := fun d ↦ GraphAnswer d.D.Vhat k)
    (fun d ↦ ⟨_,_,_,(assembly_aux_correct d).trans hk,rfl⟩)
  exact ⟨.code q,a,b,fun d ↦ strongRun_code.mpr (h d)⟩

end Assembly

/-- Claim B.Q (Assembly, proof of Theorem B.21). Assume the chart, classes, corrected
paths and tested contracted tree of Steps 3–4. Given Step 5's assignment to domain
parts and part trees with flag positions satisfying (i) and (ii), construct a graph
within symmetric distance z + 2c̄_z of V̂ in polynomial time. -/
theorem assembly (b : ℕ) :
    ∃ (q : Program) (d e : ℕ), ∀ {N : ℕ} (D : Parcels N)
      (trees : Fin D.TB.vertices → LabelTree (Fin N))
      (v : ∀ O, Fin N → Fin (trees O).vertices),
      D.Valid (z b) → D.Assigned trees → D.InternalPaths trees → D.FlagPaths trees v →
      StrongRun q d e N (D.input trees v) (GraphAnswer D.Vhat (z b + 2 * parcelBound (z b))) := by
  obtain ⟨q,d,e,h⟩ := assembly_aux_program (z' := z b) (z b + 2 * parcelBound (z b))
    (Nat.le_add_left ..)
  exact ⟨q,d,e,fun {N} D trees v hv ha hi hf ↦ h ⟨N,D,trees,v,hv,ha,hi,hf⟩⟩

end GroupOptimization.DeltaModularIP
end
