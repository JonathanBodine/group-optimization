import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.PlaneLocalStructure
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.PolygonalPathsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {P Q : PolygonalPath} {x y p : ℂ}

private theorem polygonalPaths_aux_closed (Ξ : PolygonalSet) : IsClosed (locus Ξ) := by
  apply Ξ.finite_toSet.isClosed_biUnion
  intro s _
  rw [linePart,segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

private theorem polygonalPaths_aux_first (x : ℂ) {T : Set ℂ} (closed : IsClosed T)
    (hy : y ∈ T) :
    ∃ p ∈ segment ℝ x y ∩ T, ∀ q ∈ segment ℝ x p, q ∈ T → q = p := by
  let f := fun t : ℝ ↦ x + t • (y - x)
  have ct : Continuous f := by unfold f; fun_prop
  have fin := (isCompact_Icc (a := (0:ℝ)) (b := 1)).inter_right (closed.preimage ct)
  obtain ⟨r,⟨hr,hit⟩,least⟩ := fin.exists_isLeast ⟨1,⟨zero_le_one,le_rfl⟩,
    show f 1 ∈ T by simpa [f] using hy⟩
  refine ⟨f r,⟨?_,hit⟩,?_⟩
  · rw [segment_eq_image']; exact ⟨r,hr,rfl⟩
  rw [segment_eq_image']
  rintro _ ⟨s,hs,rfl⟩ h
  have eq : x + s • (f r - x) = f (s*r) := by simp only [f,add_sub_cancel_left,smul_smul]
  have le := mul_le_of_le_one_left hr.1 hs.2
  have ge : r ≤ s*r := least ⟨⟨mul_nonneg hs.1 hr.1,le.trans hr.2⟩,
    show f (s*r) ∈ T from eq ▸ (show x + s • (f r - x) ∈ T from h)⟩
  exact eq.trans (congrArg f (le_antisymm le ge))

-- Cut off everything through the last segment containing p, retaining
-- only the suffix from p on that segment.
private theorem polygonalPaths_aux_trim (simple : P.Simple False) (hp : p ∈ locus P.parts) :
    ∃ Q : PolygonalPath, Q.Simple False ∧ Q.w 0 = p ∧ Q.w Q.n = P.w P.n ∧
      Q.bends ⊆ insert p P.bends ∧
      (∀ i < Q.n, ∃ j < P.n, linePart (Q.step i) ⊆ linePart (P.step j)) ∧
      ∀ i < Q.n, p ∈ linePart (Q.step i) → i = 0 := by
  by_cases last : p = P.w P.n
  · refine ⟨⟨0,fun _ ↦ p⟩,?_,rfl,last,?_,?_,?_⟩
    · simp [PolygonalPath.Simple]
    · rintro _ ⟨_,_,rfl⟩; exact .inl rfl
    · simp
    · simp
  let J := {j | j < P.n ∧ p ∈ linePart (P.step j)}
  have fin : J.Finite := (Set.finite_Iio P.n).subset (fun _ h ↦ h.1)
  obtain ⟨j,⟨hj,mem⟩,maximal⟩ := Set.exists_max_image J id fin
    (show J.Nonempty by obtain ⟨i,hi,h⟩ := polygonalPaths_aux_locus.mp hp; exact ⟨i,hi,h⟩)
  have limit {k} (hk : k < P.n) (h : p ∈ linePart (P.step k)) : k ≤ j := by
    exact maximal k ⟨hk,h⟩
  let Q : PolygonalPath := ⟨P.n-j,fun i ↦ if i = 0 then p else P.w (j+i)⟩
  have shift {i} (hi : i < Q.n) : j+i < P.n := by change i < P.n-j at hi; omega
  have sub (i : ℕ) : linePart (Q.step i) ⊆ linePart (P.step (j+i)) := by
    apply (convex_segment (𝕜 := ℝ) _ _).segment_subset
    · by_cases h : i = 0
      · subst i; exact mem
      simpa only [Q,PolygonalPath.step,h,ite_false] using left_mem_segment ℝ (P.w (j+i)) (P.w (j+i+1))
    · simpa [Q,PolygonalPath.step,Nat.add_assoc] using right_mem_segment ℝ (P.w (j+i)) (P.w (j+i+1))
  refine ⟨Q,⟨?_,?_⟩,by simp [Q],?_,?_,fun i hi ↦ ⟨j+i,shift hi,sub i⟩,?_⟩
  · intro i hi
    by_cases h : i = 0
    · subst i
      change p ≠ P.w (j+1)
      intro he
      by_cases eq : j+1 = P.n
      · exact last (eq ▸ he)
      have hit : p ∈ linePart (P.step (j+1)) := he.symm ▸ left_mem_segment ℝ _ _
      have := limit (by omega) hit
      omega
    simpa [Q,h,Nat.add_assoc] using simple.1 _ (shift hi)
  · intro i k lt hk z hz
    rcases simple.2 (j+i) (j+k) (by omega) (shift hk) ⟨sub i hz.1,sub k hz.2⟩ with ⟨a,b⟩|⟨no,_⟩
    · exact .inl ⟨by omega,by simpa [Q,show k ≠ 0 by omega] using b⟩
    exact no.elim
  · simp [Q,show P.n-j ≠ 0 by omega,Nat.add_sub_of_le hj.le]
  · rintro _ ⟨i,hi,rfl⟩
    change i ≤ P.n-j at hi
    by_cases eq : i = 0
    · exact .inl (by simp [Q,eq])
    exact .inr ⟨j+i,show j+i ≤ P.n by omega,by simp [Q,eq]⟩
  intro i hi hit
  have := limit (shift hi) (sub i hit)
  omega

private theorem polygonalPaths_aux_prefix (simpQ : Q.Simple False)
    (ne : x ≠ Q.w 0)
    (meet : ∀ z ∈ segment ℝ x (Q.w 0), z ∈ locus Q.parts → z = Q.w 0)
    (first : ∀ i < Q.n, Q.w 0 ∈ linePart (Q.step i) → i = 0) :
    ∃ R : PolygonalPath, R.Simple False ∧ R.w 0 = x ∧ R.w R.n = Q.w Q.n ∧
      R.bends ⊆ insert x Q.bends ∧
      ∀ i < R.n, linePart (R.step i) = segment ℝ x (Q.w 0) ∨
        ∃ j < Q.n, linePart (R.step i) = linePart (Q.step j) := by
  let R : PolygonalPath := ⟨Q.n+1,fun i ↦ Nat.casesOn (motive := fun _ ↦ ℂ) i x Q.w⟩
  refine ⟨R,⟨?_,?_⟩,rfl,rfl,?_,?_⟩
  · rintro (_|i) hi
    · exact ne
    exact simpQ.1 i (Nat.lt_of_succ_lt_succ hi)
  · rintro i (_|j) hij hj z hz
    · omega
    have lt := Nat.lt_of_succ_lt_succ (show j+1 < Q.n+1 from hj)
    cases i with
    | zero =>
      have onQ : z ∈ linePart (Q.step j) := hz.2
      obtain rfl := meet z hz.1 (Disk.DrawingFacts.piece lt onQ)
      obtain rfl := first j lt onQ
      exact .inl ⟨rfl,rfl⟩
    | succ i =>
      rcases simpQ.2 i j (Nat.lt_of_succ_lt_succ hij) lt hz with ⟨eq,h⟩|⟨no,_⟩
      · exact .inl ⟨congrArg Nat.succ eq,h⟩
      exact no.elim
  · rintro _ ⟨(_|i),hi,rfl⟩
    · exact .inl rfl
    exact .inr ⟨i,Nat.le_of_succ_le_succ hi,rfl⟩
  · rintro (_|i) hi
    · exact .inl rfl
    exact .inr ⟨i,Nat.lt_of_succ_lt_succ hi,rfl⟩

private theorem polygonalPaths_aux_prepend (P : PolygonalPath) (simple : P.Simple False) (x : ℂ) :
    ∃ Q : PolygonalPath, Q.Simple False ∧ Q.w 0 = x ∧ Q.w Q.n = P.w P.n ∧
      Q.bends ⊆ insert x (P.bends ∪ (segment ℝ x (P.w 0) ∩ locus P.parts)) ∧
      ∀ i < Q.n, linePart (Q.step i) ⊆ segment ℝ x (P.w 0) ∨
        ∃ j < P.n, linePart (Q.step i) ⊆ linePart (P.step j) := by
  by_cases h : x = P.w 0
  · subst x
    exact ⟨P,simple,rfl,rfl,fun _ h ↦ .inr (.inl h),fun i hi ↦ .inr ⟨i,hi,Set.Subset.rfl⟩⟩
  by_cases zero : P.n = 0
  · obtain ⟨Q,a,b,c,d,e⟩ := polygonalPaths_aux_prefix simple h
      (by intro z _ hz; obtain ⟨i,hi,_⟩ := polygonalPaths_aux_locus.mp hz; omega) (by simp [zero])
    refine ⟨Q,a,b,c,d.trans (Set.insert_subset_insert Set.subset_union_left),?_⟩
    intro i hi
    left
    exact ((e i hi).resolve_right (by simp [zero])).subset
  have beg : P.w 0 ∈ locus P.parts := Disk.DrawingFacts.piece
    (C := P) (i := 0) (by omega) (left_mem_segment ℝ _ _)
  obtain ⟨p,hit,meet⟩ := polygonalPaths_aux_first x (polygonalPaths_aux_closed _) beg
  obtain ⟨Q,hs,hq,he,hb,sub,first⟩ := polygonalPaths_aux_trim simple hit.2
  have inc : Q.bends ⊆ P.bends ∪ (segment ℝ x (P.w 0) ∩ locus P.parts) := by
    intro z hz
    exact (hb hz).elim (fun eq ↦ .inr (eq.symm ▸ hit)) Or.inl
  by_cases eq : x = Q.w 0
  · exact ⟨Q,hs,eq.symm,he,inc.trans (Set.subset_insert _ _),fun i hi ↦ .inr (sub i hi)⟩
  have endMeet : ∀ z ∈ segment ℝ x (Q.w 0), z ∈ locus Q.parts → z = Q.w 0 := by
    rw [hq]
    intro z hz hz'
    obtain ⟨i,hi,h⟩ := polygonalPaths_aux_locus.mp hz'
    obtain ⟨j,hj,hh⟩ := sub i hi
    exact meet z hz (Disk.DrawingFacts.piece hj (hh h))
  obtain ⟨R,a,b,c,d,e⟩ := polygonalPaths_aux_prefix hs eq endMeet (by rw [hq]; exact first)
  refine ⟨R,a,b,c.trans he,d.trans (Set.insert_subset_insert inc),?_⟩
  intro i hi
  rcases e i hi with same|⟨j,hj,same⟩
  · rw [same,hq]
    exact .inl ((convex_segment (𝕜 := ℝ) _ _).segment_subset (left_mem_segment ℝ _ _) hit.1)
  rw [same]
  exact .inr (sub j hj)

private theorem polygonalPaths_aux_extract (P : PolygonalPath) (ne : P.w 0 ≠ P.w P.n) :
    ∃ Q : PolygonalPath, Q.Arc (P.w 0) (P.w P.n) ∧ locus Q.parts ⊆ locus P.parts ∧
      Q.bends ⊆ allowedBends P := by
  have route (k i : ℕ) (hi : i+k = P.n) :
      ∃ Q : PolygonalPath, Q.Simple False ∧ Q.w 0 = P.w i ∧ Q.w Q.n = P.w P.n ∧
        Q.bends ⊆ allowedBends P ∧
        ∀ z ∈ locus Q.parts, ∃ j, i ≤ j ∧ j < P.n ∧ z ∈ linePart (P.step j) := by
    induction k generalizing i with
    | zero =>
      simp only [Nat.add_zero] at hi
      subst i
      refine ⟨⟨0,fun _ ↦ P.w P.n⟩,by simp [PolygonalPath.Simple],rfl,rfl,?_,?_⟩
      · rintro _ ⟨_,_,rfl⟩; exact .inl ⟨P.n,Set.mem_Iic.mpr le_rfl,rfl⟩
      intro z hz
      obtain ⟨j,hj,_⟩ := polygonalPaths_aux_locus.mp hz
      exact (Nat.not_lt_zero j hj).elim
    | succ k ih =>
      obtain ⟨Q,hq,start,finish,bends,used⟩ := ih (i+1) (by omega)
      obtain ⟨R,hr,hx,hy,hb,seg⟩ := polygonalPaths_aux_prepend Q hq (P.w i)
      rw [start] at hb seg
      refine ⟨R,hr,hx,hy.trans finish,?_,?_⟩
      · intro z hz
        rcases hb hz with rfl|hz'|⟨hz',hz''⟩
        · exact .inl ⟨i,show i ≤ P.n by omega,rfl⟩
        · exact bends hz'
        obtain ⟨j,hij,hj,h⟩ := used _ hz''
        exact .inr ⟨i,j,hij,hj,hz',h⟩
      intro z hz
      obtain ⟨l,hl,h⟩ := polygonalPaths_aux_locus.mp hz
      rcases seg l hl with sub|⟨j,hj,sub⟩
      · exact ⟨i,le_rfl,by omega,sub h⟩
      obtain ⟨r,le,lt,hr⟩ := used z (Disk.DrawingFacts.piece hj (sub h))
      exact ⟨r,by omega,lt,hr⟩
  obtain ⟨Q,hq,hx,hy,hb,sub⟩ := route P.n 0 (by omega)
  refine ⟨Q,polygonalPaths_aux_arc hq hx hy ne,?_,hb⟩
  intro z hz
  obtain ⟨i,_,hi,h⟩ := sub z hz
  exact Disk.DrawingFacts.piece hi h

variable {Ξ : PolygonalSet} {s t : Segment}

private def polygonalPaths_aux_safe (Ξ : PolygonalSet) (s : Segment) :=
  ∀ t ∈ Ξ, ∀ z ∈ linePart s ∩ linePart t, z ≠ t.1 ∧ z ≠ t.2 ∧
    ¬ ∃ a : ℝ, s.2 - s.1 = a • (t.2 - t.1)

private theorem polygonalPaths_aux_diff {u v : ℂ} (hu : u ∈ linePart s) (hv : v ∈ linePart s) :
    ∃ a : ℝ, u - v = a • (s.2 - s.1) := by
  rw [linePart,segment_eq_image'] at hu hv
  obtain ⟨a,_,rfl⟩ := hu
  obtain ⟨b,_,rfl⟩ := hv
  exact ⟨a-b,by simp only [add_sub_add_left_eq_sub,sub_smul]⟩

private theorem polygonalPaths_aux_divide {u v : ℂ} {a : ℝ} (h : u = a • v) (hu : u ≠ 0) :
    v = a⁻¹ • u := by
  have ne : a ≠ 0 := fun e ↦ hu (by rw [h,e,zero_smul])
  rw [h,inv_smul_smul₀ ne]

private theorem polygonalPaths_aux_sub {r : Segment} (hr : polygonalPaths_aux_safe Ξ r)
    (sub : linePart s ⊆ linePart r) (ne : s.1 ≠ s.2) : polygonalPaths_aux_safe Ξ s := by
  intro t ht z hz
  obtain ⟨h₁,h₂,no⟩ := hr t ht z ⟨sub hz.1,hz.2⟩
  obtain ⟨a,ha⟩ := polygonalPaths_aux_diff (sub (right_mem_segment ℝ _ _)) (sub (left_mem_segment ℝ _ _))
  refine ⟨h₁,h₂,?_⟩
  rintro ⟨b,hb⟩
  exact no ⟨a⁻¹ * b,by rw [polygonalPaths_aux_divide ha (sub_ne_zero.mpr ne.symm),hb,smul_smul]⟩

private theorem polygonalPaths_aux_finite (hs : polygonalPaths_aux_safe Ξ s) :
    (linePart s ∩ locus Ξ).Finite := by
  simp only [locus,Set.inter_iUnion]
  apply Ξ.finite_toSet.biUnion
  intro t ht
  apply Set.Subsingleton.finite
  intro u hu v hv
  by_contra ne
  obtain ⟨a,ha⟩ := polygonalPaths_aux_diff hu.1 hv.1
  obtain ⟨b,hb⟩ := polygonalPaths_aux_diff hu.2 hv.2
  exact (hs t ht _ hu).2.2 ⟨a⁻¹ * b,by
    rw [polygonalPaths_aux_divide ha (sub_ne_zero.mpr ne),hb,smul_smul]⟩

private theorem polygonalPaths_aux_gp (hs : ∀ i < P.n, polygonalPaths_aux_safe Ξ (P.step i))
    (off : ∀ i ≤ P.n, P.w i ∉ locus Ξ) : GeneralPosition P Ξ := by
  have good {s} (h : s ∈ P.parts) :
      polygonalPaths_aux_safe Ξ s ∧ s.1 ∉ locus Ξ ∧ s.2 ∉ locus Ξ := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have lt := Finset.mem_range.mp hi
    exact ⟨hs i lt,off i lt.le,off _ lt⟩
  constructor
  · simp only [locus,Set.iUnion_inter]
    exact P.parts.finite_toSet.biUnion (fun _ h ↦ polygonalPaths_aux_finite (good h).1)
  intro s h t ht z hz
  obtain ⟨a,b,c⟩ := good h
  have mem : z ∈ locus Ξ := Set.subset_biUnion_of_mem ht hz.2
  exact ⟨mem_openSegment_of_ne_left_right (fun e ↦ b (e.symm ▸ mem))
    (fun e ↦ c (e.symm ▸ mem)) hz.1,a _ ht _ hz⟩

private theorem polygonalPaths_aux_generic {B L : Set ℂ} (op : IsOpen B) (live : B.Nonempty)
    (fin : L.Finite) :
    ∃ z ∈ B, ∀ x ∈ L, ∀ u ∈ L, ∀ v ∈ L, ¬ ∃ a : ℝ, z-x = a • (u-v) := by
  let ι := ↥L × ↥L × ↥L
  let _ : Fintype ↥L := fin.fintype
  let d (i : ι) : ℂ := if i.2.1.val = i.2.2.val then 1 else i.2.1.val - i.2.2.val
  have ne (i) : d i ≠ 0 := by
    unfold d
    split
    · exact one_ne_zero
    exact sub_ne_zero.mpr (by assumption)
  let f (i : ι) (z : ℂ) := ((z - i.1.val) * (d i)⁻¹).im
  have openMap (i) : IsOpenMap (f i) :=
    Complex.isOpenMap_im.comp ((Homeomorph.mulRight₀ _ (inv_ne_zero (ne i))).isOpenMap.comp
      (isOpenMap_sub_right i.1.val))
  have dense : Dense (⋂ i, f i ⁻¹' ({0}ᶜ : Set ℝ)) := by
    apply dense_iInter_of_isOpen
    · exact fun i ↦ isClosed_singleton.isOpen_compl.preimage (show Continuous (f i) by unfold f; fun_prop)
    exact fun i ↦ (dense_compl_singleton _).preimage (openMap i)
  obtain ⟨w,hw⟩ := live
  obtain ⟨z,hz,hz'⟩ := dense.inter_nhds_nonempty (op.mem_nhds hw)
  refine ⟨z,hz',?_⟩
  rintro x hx u hu v hv ⟨a,ha⟩
  let i : ι := (⟨x,hx⟩,⟨u,hu⟩,⟨v,hv⟩)
  have nz : f i z ≠ 0 := Set.mem_iInter.mp hz i
  apply nz
  change ((z-x) * (d i)⁻¹).im = 0
  rw [ha]
  by_cases eq : u = v
  · simp [eq]
  have de : d i = u-v := ite_eq_right eq
  rw [de,Complex.real_smul,mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr eq),mul_one,Complex.ofReal_im]

variable {O B : Set ℂ}

private def polygonalPaths_aux_ready (P : PolygonalPath) (O : Set ℂ) (Ξ : PolygonalSet) :=
  P.Simple False ∧ locus P.parts ⊆ O ∧ (∀ i ≤ P.n, P.w i ∉ locus Ξ) ∧
    ∀ i < P.n, polygonalPaths_aux_safe Ξ (P.step i)

private theorem polygonalPaths_aux_extend (h : polygonalPaths_aux_ready P O Ξ)
    (off : x ∉ locus Ξ) (inside : segment ℝ x (P.w 0) ⊆ O)
    (safe : polygonalPaths_aux_safe Ξ (x,P.w 0))
    (avoid : ∀ z ∈ segment ℝ x (P.w 0), z ∈ locus P.parts → z ∉ locus Ξ) :
    ∃ Q : PolygonalPath, Q.w 0 = x ∧ Q.w Q.n = P.w P.n ∧ polygonalPaths_aux_ready Q O Ξ ∧
      locus Q.parts ⊆ segment ℝ x (P.w 0) ∪ locus P.parts := by
  obtain ⟨Q,simpQ,start,finish,bends,used⟩ := polygonalPaths_aux_prepend P h.1 x
  have inc : locus Q.parts ⊆ segment ℝ x (P.w 0) ∪ locus P.parts := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := polygonalPaths_aux_locus.mp hz
    rcases used i hi with sub|⟨j,hj,sub⟩
    · exact .inl (sub hz)
    exact .inr (Disk.DrawingFacts.piece hj (sub hz))
  refine ⟨Q,start,finish,⟨simpQ,inc.trans (Set.union_subset inside h.2.1),?_,?_⟩,inc⟩
  · intro i hi
    rcases bends ⟨i,hi,rfl⟩ with eq|⟨j,hj,eq⟩|⟨a,b⟩
    · rwa [show Q.w i = x from eq]
    · rw [← eq]; exact h.2.2.1 j hj
    exact avoid _ a b
  intro i hi
  rcases used i hi with sub|⟨j,hj,sub⟩
  · exact polygonalPaths_aux_sub safe sub (simpQ.1 i hi)
  exact polygonalPaths_aux_sub (h.2.2.2 j hj) sub (simpQ.1 i hi)

private def polygonalPaths_aux_ends (Ξ : PolygonalSet) : Set ℂ :=
  Prod.fst '' (Ξ : Set Segment) ∪ Prod.snd '' (Ξ : Set Segment)

private theorem polygonalPaths_aux_endpoints (ht : t ∈ Ξ) :
    t.1 ∈ polygonalPaths_aux_ends Ξ ∧ t.2 ∈ polygonalPaths_aux_ends Ξ :=
  ⟨.inl ⟨_,ht,rfl⟩,.inr ⟨_,ht,rfl⟩⟩

private theorem polygonalPaths_aux_free {z : ℂ} {L : Set ℂ}
    (gen : ∀ a ∈ L, ∀ u ∈ L, ∀ v ∈ L, ¬ ∃ b : ℝ, z-a = b • (u-v))
    (sub : polygonalPaths_aux_ends Ξ ⊆ L) : z ∉ locus Ξ := by
  intro hz
  obtain ⟨t,ht,hit⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨a,b⟩ := polygonalPaths_aux_endpoints ht
  exact gen _ (sub a) _ (sub b) _ (sub a)
    (polygonalPaths_aux_diff (s := t) hit (left_mem_segment ℝ _ _))

private theorem polygonalPaths_aux_away {z : ℂ} {L : Set ℂ}
    (gen : ∀ a ∈ L, ∀ u ∈ L, ∀ v ∈ L, ¬ ∃ b : ℝ, z-a = b • (u-v))
    (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) : y ∉ segment ℝ x z := by
  intro hit
  obtain ⟨b,hb⟩ := polygonalPaths_aux_diff (s := (x,z)) hit (left_mem_segment ℝ _ _)
  exact gen _ hx _ hy _ hx ⟨b⁻¹,polygonalPaths_aux_divide hb (sub_ne_zero.mpr ne.symm)⟩

private theorem polygonalPaths_aux_two {z q : ℂ} {L : Set ℂ}
    (gen : ∀ a ∈ L, ∀ u ∈ L, ∀ v ∈ L, ¬ ∃ b : ℝ, z-a = b • (u-v))
    (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y)
    (hq : q ∈ segment ℝ x z) (hq' : q ∈ segment ℝ y z) : q = z := by
  by_contra neq
  obtain ⟨a,ha⟩ := polygonalPaths_aux_diff (s := (x,z)) hq (right_mem_segment ℝ _ _)
  obtain ⟨b,hb⟩ := polygonalPaths_aux_diff (s := (y,z)) hq' (right_mem_segment ℝ _ _)
  have a' : z-x = a⁻¹ • (q-z) := polygonalPaths_aux_divide ha (sub_ne_zero.mpr neq)
  have b' : z-y = b⁻¹ • (q-z) := polygonalPaths_aux_divide hb (sub_ne_zero.mpr neq)
  have eq : y-x = (a⁻¹-b⁻¹) • (q-z) := by rw [sub_smul,← a',← b']; abel
  exact gen _ hx _ hy _ hx ⟨a⁻¹*(a⁻¹-b⁻¹)⁻¹,by
    rw [a',polygonalPaths_aux_divide eq (sub_ne_zero.mpr ne.symm),smul_smul]⟩

private theorem polygonalPaths_aux_tilt {z : ℂ} {L : Set ℂ}
    (gen : ∀ a ∈ L, ∀ u ∈ L, ∀ v ∈ L, ¬ ∃ b : ℝ, z-a = b • (u-v))
    (sub : polygonalPaths_aux_ends Ξ ⊆ L) (hx : x ∈ L) (off : x ∉ locus Ξ) :
    polygonalPaths_aux_safe Ξ (x,z) ∧ polygonalPaths_aux_safe Ξ (z,x) := by
  have away (t) (ht : t ∈ Ξ) (q) (hq : q ∈ segment ℝ x z ∩ linePart t) :
      q ≠ t.1 ∧ q ≠ t.2 := by
    obtain ⟨a,b⟩ := polygonalPaths_aux_endpoints ht
    have ne : x ≠ q := fun e ↦ off (e.symm ▸ Set.subset_biUnion_of_mem ht hq.2)
    exact ⟨fun e ↦ polygonalPaths_aux_away gen hx (sub (e.symm ▸ a)) ne hq.1,
      fun e ↦ polygonalPaths_aux_away gen hx (sub (e.symm ▸ b)) ne hq.1⟩
  have np (t) (ht : t ∈ Ξ) := gen _ hx _ (sub (polygonalPaths_aux_endpoints ht).2)
    _ (sub (polygonalPaths_aux_endpoints ht).1)
  refine ⟨fun t ht q hq ↦ ⟨(away t ht q hq).1,(away t ht q hq).2,np t ht⟩,?_⟩
  intro t ht q hq
  have hs := away t ht q ⟨(segment_symm ℝ z x).subset hq.1,hq.2⟩
  refine ⟨hs.1,hs.2,?_⟩
  rintro ⟨r,hr⟩
  exact np t ht ⟨-r,by rw [neg_smul,← hr]; exact (neg_sub _ _).symm⟩

private def polygonalPaths_aux_reach (O : Set ℂ) (Ξ : PolygonalSet) (y : ℂ) : Set ℂ :=
  {x | ∃ P : PolygonalPath, P.w 0 = x ∧ P.w P.n = y ∧ polygonalPaths_aux_ready P O Ξ}

private theorem polygonalPaths_aux_fends (Ξ : PolygonalSet) :
    (polygonalPaths_aux_ends Ξ).Finite :=
  (Ξ.finite_toSet.image Prod.fst).union (Ξ.finite_toSet.image Prod.snd)

private theorem polygonalPaths_aux_ball (Ξ : PolygonalSet)
    (cv : Convex ℝ B) (op : IsOpen B) (sub : B ⊆ O)
    (hit : (B ∩ polygonalPaths_aux_reach O Ξ y).Nonempty) :
    B \ locus Ξ ⊆ polygonalPaths_aux_reach O Ξ y := by
  obtain ⟨_,hP,P,rfl,fin,h⟩ := hit
  rintro x ⟨hx,hx'⟩
  by_cases eq : x = P.w 0
  · exact ⟨P,eq.symm,fin,h⟩
  let L := insert x (insert (P.w 0) (polygonalPaths_aux_ends Ξ ∪ (locus P.parts ∩ locus Ξ)))
  have finite : L.Finite := (((polygonalPaths_aux_fends Ξ).union
    (polygonalPaths_aux_gp h.2.2.2 h.2.2.1).1).insert _).insert _
  obtain ⟨z,hz,g⟩ := polygonalPaths_aux_generic op ⟨x,hx⟩ finite
  have a : x ∈ L := .inl rfl
  have b : P.w 0 ∈ L := .inr (.inl rfl)
  have ends : polygonalPaths_aux_ends Ξ ⊆ L := fun _ h ↦ .inr (.inr (.inl h))
  have avoid {w : ℂ} (hw : w ∈ L) (off : w ∉ locus Ξ) (q) (onSeg : q ∈ segment ℝ w z)
      (onP : q ∈ locus P.parts) : q ∉ locus Ξ := fun bad ↦
    polygonalPaths_aux_away g hw (.inr (.inr (.inr ⟨onP,bad⟩))) (fun e ↦ off (e.symm ▸ bad)) onSeg
  have ho := h.2.2.1 0 (Nat.zero_le _)
  obtain ⟨Q,start,finish,hQ,inc⟩ := polygonalPaths_aux_extend h (polygonalPaths_aux_free g ends)
    ((cv.segment_subset hz hP).trans sub) (polygonalPaths_aux_tilt g ends b ho).2
    (by rw [segment_symm]; exact avoid b ho)
  obtain ⟨R,hr,hr',ready,_⟩ := polygonalPaths_aux_extend hQ hx'
    (by rw [start]; exact (cv.segment_subset hx hz).trans sub)
    (by rw [start]; exact (polygonalPaths_aux_tilt g ends a hx').1) (by
      rw [start]
      intro q onSeg onQ
      rcases inc onQ with h'|h'
      · rw [polygonalPaths_aux_two g a b eq onSeg ((segment_symm ℝ _ _).subset h')]
        exact polygonalPaths_aux_free g ends
      exact avoid a hx' q onSeg h')
  exact ⟨R,hr,hr'.trans (finish.trans fin),ready⟩

private theorem polygonalPaths_aux_dense (Ξ : PolygonalSet) : Dense (locus Ξ)ᶜ := by
  intro x
  apply mem_closure_iff.mpr
  intro B op hx
  obtain ⟨z,hz,gen⟩ := polygonalPaths_aux_generic op ⟨x,hx⟩ (polygonalPaths_aux_fends Ξ)
  exact ⟨z,hz,polygonalPaths_aux_free gen Set.Subset.rfl⟩

private theorem polygonalPaths_aux_plane (Ξ : PolygonalSet) (op : IsOpen O)
    (conn : IsPreconnected O) (hx : x ∈ O) (hy : y ∈ O)
    (xo : x ∉ locus Ξ) (yo : y ∉ locus Ξ) (ne : x ≠ y) :
    ∃ Q : PolygonalPath, Q.Arc x y ∧ locus Q.parts ⊆ O ∧ GeneralPosition Q Ξ := by
  let R := polygonalPaths_aux_reach O Ξ y
  have base : y ∈ R := by
    refine ⟨⟨0,fun _ ↦ y⟩,rfl,rfl,by
      refine ⟨by simp [PolygonalPath.Simple],?_,fun _ _ ↦ yo,by simp⟩
      simp [PolygonalPath.parts,locus]⟩
  have grow {u : ℂ} {r : ℝ} (ho : Metric.ball u r ⊆ O)
      {z} (hz : z ∈ Metric.ball u r) (hit : z ∈ closure R) :
      Metric.ball u r \ locus Ξ ⊆ R ∧ Metric.ball u r ⊆ closure R := by
    have sub := polygonalPaths_aux_ball (y := y) Ξ (convex_ball u r) Metric.isOpen_ball ho
      (mem_closure_iff.mp hit _ Metric.isOpen_ball hz)
    exact ⟨sub,((polygonalPaths_aux_dense Ξ).open_subset_closure_inter Metric.isOpen_ball).trans
      (closure_mono sub)⟩
  have same : y ∈ closure R ↔ x ∈ closure R := by
    apply conn.induction₂' (fun a b ↦ a ∈ closure R ↔ b ∈ closure R) _ _ hy hx
    · intro u hu
      obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op u hu
      have h := Metric.mem_ball_self (x := u) hr
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds h)] with z hz
      have iff : u ∈ closure R ↔ z ∈ closure R :=
        ⟨fun c ↦ (grow sub h c).2 hz,fun c ↦ (grow sub hz c).2 h⟩
      exact ⟨iff,iff.symm⟩
    exact fun _ _ _ _ _ _ ↦ Iff.trans
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op x hx
  have h := Metric.mem_ball_self (x := x) hr
  obtain ⟨Q,start,finish,simpQ,subQ,off,safe⟩ := (grow sub h (same.mp (subset_closure base))).1 ⟨h,xo⟩
  exact ⟨Q,polygonalPaths_aux_arc simpQ start finish ne,subQ,polygonalPaths_aux_gp safe off⟩

private theorem polygonalPaths_aux_exterior {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.closedBall (0 : ℂ) r)ᶜ :=
  Disk.jordanCurves_aux_exterior hr

private theorem polygonalPaths_aux_finitePart {U : Set Sphere}
    (op : IsOpen U) (conn : IsPreconnected U) :
    IsPreconnected ((fun z : ℂ ↦ (z : Sphere)) ⁻¹' U) := by
  let A := (fun z : ℂ ↦ (z : Sphere)) ⁻¹' U
  rw [isPreconnected_iff_subset_of_disjoint]
  intro V W vo wo cov dis
  have apart {z} (hz : z ∈ A) (hv : z ∈ V) (hw : z ∈ W) : False :=
    (show z ∈ (∅ : Set ℂ) from dis.subset ⟨hz,hv,hw⟩)
  have lift (T B : Set ℂ) (ot : IsOpen T) (ob : IsOpen B) (cover : A ⊆ T ∪ B)
      (none : ∀ z ∈ A, z ∈ T → z ∈ B → False)
      (E : Set Sphere) (oe : IsOpen E) (inf : OnePoint.infty ∈ U → OnePoint.infty ∈ E)
      (extra : ∀ z : ℂ, (z : Sphere) ∈ E → z ∈ T) :
      A ⊆ T ∨ A ⊆ B := by
    have toT {z : ℂ} (h : (z : Sphere) ∈ liftPlane T ∪ E) : z ∈ T := by
      rcases h with ⟨w,hw,he⟩|h
      · exact OnePoint.coe_injective he ▸ hw
      exact extra z h
    have sub : U ⊆ (liftPlane T ∪ E) ∪ liftPlane B := by
      intro z hz
      by_cases h : z = OnePoint.infty
      · subst z; exact .inl (.inr (inf hz))
      obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp h
      rcases cover (show w ∈ A from hz) with h|h
      · exact .inl (.inl ⟨w,h,rfl⟩)
      exact .inr ⟨w,h,rfl⟩
    have empty : U ∩ ((liftPlane T ∪ E) ∩ liftPlane B) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨hz,ht,w,hw,rfl⟩
      exact none w hz (toT ht) hw
    rcases isPreconnected_iff_subset_of_disjoint.mp conn _ _
        ((OnePoint.isOpen_image_coe.mpr ot).union oe) (OnePoint.isOpen_image_coe.mpr ob)
        sub empty with h|h
    · exact .inl (fun _ hz ↦ toT (h hz))
    right
    intro z hz
    obtain ⟨w,hw,he⟩ := h hz
    exact OnePoint.coe_injective he ▸ hw
  by_cases inf : OnePoint.infty ∈ U
  swap
  · exact lift V W vo wo cov (fun _ ↦ apart) ∅ isOpen_empty (fun h ↦ (inf h).elim)
      (by simp)
  obtain ⟨r,hr,bd⟩ := ((OnePoint.isOpen_def.mp op).1 inf).isBounded.subset_closedBall_lt 0 0
  have sub : (Metric.closedBall (0 : ℂ) r)ᶜ ⊆ A := Set.compl_subset_comm.mp bd
  let E := (liftPlane (Metric.closedBall (0 : ℂ) r))ᶜ
  have eo : IsOpen E := OnePoint.isOpen_compl_image_coe.mpr
    ⟨Metric.isClosed_closedBall,isCompact_closedBall _ _⟩
  have ei : OnePoint.infty ∈ E := OnePoint.infty_notMem_image_coe
  have he (z : ℂ) (hz : (z : Sphere) ∈ E) : z ∉ Metric.closedBall (0 : ℂ) r :=
    fun h ↦ hz ⟨z,h,rfl⟩
  have d : (Metric.closedBall (0 : ℂ) r)ᶜ ∩ (V ∩ W) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨h,hv,hw⟩
    exact apart (sub h) hv hw
  rcases isPreconnected_iff_subset_of_disjoint.mp (polygonalPaths_aux_exterior hr)
      V W vo wo (sub.trans cov) d with h|h
  · exact lift V W vo wo cov (fun _ ↦ apart) E eo (fun _ ↦ ei) (fun _ hz ↦ h (he _ hz))
  exact (lift W V wo vo (by rw [Set.union_comm]; exact cov)
    (fun _ hz hw hv ↦ apart hz hv hw) E eo (fun _ ↦ ei) (fun _ hz ↦ h (he _ hz))).symm

private theorem polygonalPaths_aux_open (U : Set Sphere) (Ξ : PolygonalSet) (x y : ℂ)
    (op : IsOpen U) (conn : IsConnected U) (ne : x ≠ y) (hx : (x : Sphere) ∈ U)
    (hy : (y : Sphere) ∈ U) (xo : x ∉ locus Ξ) (yo : y ∉ locus Ξ) :
    ∃ Q : PolygonalPath, Q.Arc x y ∧ liftPlane (locus Q.parts) ⊆ U ∧ GeneralPosition Q Ξ := by
  obtain ⟨Q,hq,sub,gp⟩ := polygonalPaths_aux_plane Ξ (op.preimage OnePoint.continuous_coe)
    (polygonalPaths_aux_finitePart op conn.2) hx hy xo yo ne
  exact ⟨Q,hq,by rintro _ ⟨_,hz,rfl⟩; exact sub hz,gp⟩

private theorem polygonalPaths_aux_side {T : Set Sphere} (side : Side (locus Ξ) T) :
    IsOpen T ∧ IsConnected T := by
  obtain ⟨x,hx,rfl⟩ := side
  have compact : IsCompact (locus Ξ) := by
    apply Ξ.isCompact_biUnion
    intro s _
    rw [linePart,segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have op : IsOpen (liftPlane (locus Ξ))ᶜ :=
    OnePoint.isOpen_compl_image_coe.mpr ⟨compact.isClosed,compact⟩
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,isConnected_connectedComponentIn_iff.mpr hx⟩
  intro y hy
  have mem := connectedComponentIn_subset _ _ hy
  rw [connectedComponentIn_eq hy]
  by_cases inf : y = OnePoint.infty
  · subst y
    obtain ⟨r,hr,bd⟩ := compact.isBounded.subset_closedBall_lt 0 0
    let E := (liftPlane (Metric.closedBall (0 : ℂ) r))ᶜ
    have eo : IsOpen E := OnePoint.isOpen_compl_image_coe.mpr
      ⟨Metric.isClosed_closedBall,isCompact_closedBall _ _⟩
    have ei : OnePoint.infty ∈ E := OnePoint.infty_notMem_image_coe
    have pre : IsPreconnected E := by
      have dense : Dense (Set.range (fun z : ℂ ↦ (z : Sphere))) := OnePoint.denseRange_coe
      have eq : E ∩ Set.range (fun z : ℂ ↦ (z : Sphere)) =
          liftPlane (Metric.closedBall (0 : ℂ) r)ᶜ := by
        ext z
        constructor
        · rintro ⟨h,w,rfl⟩; exact ⟨w,fun h' ↦ h ⟨w,h',rfl⟩,rfl⟩
        rintro ⟨w,hw,rfl⟩
        refine ⟨?_,w,rfl⟩
        rintro ⟨u,hu,e⟩
        exact hw (OnePoint.coe_injective e ▸ hu)
      apply IsPreconnected.subset_closure _ Set.inter_subset_left (dense.open_subset_closure_inter eo)
      rw [eq]
      exact (polygonalPaths_aux_exterior hr).image _ OnePoint.continuous_coe.continuousOn
    exact Filter.mem_of_superset (eo.mem_nhds ei)
      (pre.subset_connectedComponentIn ei (Set.compl_subset_compl.mpr (Set.image_mono bd)))
  obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp inf
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (op.preimage OnePoint.continuous_coe) w mem
  have h : (w : Sphere) ∈ liftPlane (Metric.ball w r) := ⟨w,Metric.mem_ball_self hr,rfl⟩
  have pre : IsPreconnected (liftPlane (Metric.ball w r)) :=
    (convex_ball w r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  apply Filter.mem_of_superset ((OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).mem_nhds h)
  apply pre.subset_connectedComponentIn h
  rintro _ ⟨a,ha,rfl⟩
  exact sub ha

private theorem polygonalPaths_aux_radial {r : ℝ} {R : Set ℂ} {S : Set ℂ}
    (hs : S ∈ sectors x r R) (hy : y ∈ S) {z : ℂ} (hz : z ∈ segment ℝ x y) (ne : z ≠ x) : z ∈ S := by
  unfold sectors at hs
  split at hs
  · obtain rfl : S = Metric.ball x r := hs
    have pos := (dist_nonneg (x := y) (y := x)).trans_lt (Metric.mem_ball.mp hy)
    exact (convex_ball x r).segment_subset (Metric.mem_ball_self pos) hy hz
  obtain ⟨a,b,_,rfl⟩ := hs
  obtain ⟨t,ht,s,hs,rfl⟩ := hy
  rw [segment_eq_image'] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  have pos : 0 < u := hu.1.lt_of_ne (fun e ↦ ne (by simp [← e]))
  exact ⟨t,ht,u*s,⟨mul_pos pos hs.1,(mul_le_of_le_one_left hs.1.le hu.2).trans_lt hs.2⟩,
    by simp only [add_sub_cancel_left,smul_smul]⟩

private theorem polygonalPaths_aux_access {T : Set Sphere}
    (curve : P.Curve) (side : Side (locus P.parts) T) (hx : (x : Sphere) ∈ closure T) :
    ∃ y : ℂ, (y : Sphere) ∈ T ∧ ∀ z ∈ segment ℝ x y, z ≠ x → (z : Sphere) ∈ T := by
  obtain ⟨r,hr,small⟩ := planeLocalStructure.1 P.parts x
    (Disk.DrawingFacts.common curve.2.2 (fun _ ↦ curve.1) (fun _ ↦ curve.2.1))
    (Disk.DrawingFacts.nonzero curve.2.2)
  have rad := (small r ⟨hr,le_rfl⟩).1
  obtain ⟨_,⟨y,hy,rfl⟩,ht⟩ := mem_closure_iff.mp hx (liftPlane (Metric.ball x r))
    (OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball) ⟨x,Metric.mem_ball_self hr,rfl⟩
  obtain ⟨w,_,rfl⟩ := side
  have off : y ∉ locus P.parts := fun h ↦ connectedComponentIn_subset _ _ ht ⟨y,h,rfl⟩
  obtain ⟨S,hs,hys⟩ := Set.mem_sUnion.mp (rad.2.2.2.1.subset ⟨hy,off⟩)
  have pre : IsPreconnected (liftPlane S) :=
    (rad.2.2.2.2 S hs).2.image _ OnePoint.continuous_coe.continuousOn
  have sub : liftPlane S ⊆ (liftPlane (locus P.parts))ᶜ := by
    rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,eq⟩
    exact (rad.2.2.2.1.symm.subset (Set.mem_sUnion_of_mem hz hs)).2
      (OnePoint.coe_injective eq ▸ hu)
  refine ⟨y,ht,fun z hz ne ↦ ?_⟩
  rw [connectedComponentIn_eq ht]
  exact pre.subset_connectedComponentIn ⟨y,hys,rfl⟩ sub
    ⟨z,polygonalPaths_aux_radial hs hys hz ne,rfl⟩

private theorem polygonalPaths_aux_join {T : Set Sphere} (op : IsOpen T) (conn : IsConnected T)
    (ne : x ≠ y) {u v : ℂ} (hu : (u : Sphere) ∈ T) (hv : (v : Sphere) ∈ T)
    (hx : ∀ z ∈ segment ℝ x u, z ≠ x → (z : Sphere) ∈ T)
    (hy : ∀ z ∈ segment ℝ y v, z ≠ y → (z : Sphere) ∈ T) :
    ∃ Q : PolygonalPath, Q.Arc x y ∧ liftPlane (locus Q.parts \ {x,y}) ⊆ T := by
  let O := {z : ℂ | (z : Sphere) ∈ T} ∪ {x,y}
  have mid : polygonalPaths_aux_walk O u v := by
    by_cases eq : u = v
    · exact ⟨⟨0,fun _ ↦ u⟩,rfl,eq,by simp [PolygonalPath.parts,locus]⟩
    obtain ⟨P,hP,sub,_⟩ := polygonalPaths_aux_open T ∅ u v op conn eq hu hv
      (by simp [locus]) (by simp [locus])
    exact ⟨P,hP.2.1,hP.2.2.1,fun z hz ↦ .inl (sub ⟨z,hz,rfl⟩)⟩
  have start : segment ℝ x u ⊆ O := by
    intro z hz
    by_cases e : z = x
    · exact .inr (.inl e)
    exact .inl (hx z hz e)
  have finish : segment ℝ y v ⊆ O := by
    intro z hz
    by_cases e : z = y
    · exact .inr (.inr e)
    exact .inl (hy z hz e)
  obtain ⟨P,h₁,h₂,hP⟩ := polygonalPaths_aux_rev (polygonalPaths_aux_front
    (polygonalPaths_aux_rev (polygonalPaths_aux_front mid start)) finish)
  obtain ⟨Q,hq,inc,_⟩ := polygonalPaths_aux_extract P (by rwa [h₁,h₂])
  rw [h₁,h₂] at hq
  refine ⟨Q,hq,?_⟩
  rintro _ ⟨w,⟨hw,notEnd⟩,rfl⟩
  exact (hP (inc hw)).resolve_right notEnd

end

/-- Lemma D.11 (Polygonal paths). Extract an arc with bends at bends or multiple points,
join points in general position in an open connected set, and join points through a disk's
interior. In (2), Ξ may include singleton segments. Avoiding the line through each such
point and the fixed end of the moving segment keeps the arc disjoint from them. -/
theorem polygonalPaths :
    (∀ P : PolygonalPath, P.w 0 ≠ P.w P.n →
      ∃ Q : PolygonalPath, Q.Arc (P.w 0) (P.w P.n) ∧ locus Q.parts ⊆ locus P.parts ∧
        Q.bends ⊆ allowedBends P) ∧
    (∀ (O : Set Sphere) (Ξ : PolygonalSet) (x y : ℂ), IsOpen O → IsConnected O → x ≠ y →
      (x : Sphere) ∈ O → (y : Sphere) ∈ O → x ∉ locus Ξ → y ∉ locus Ξ →
      ∃ Q : PolygonalPath, Q.Arc x y ∧ liftPlane (locus Q.parts) ⊆ O ∧ GeneralPosition Q Ξ) ∧
    (∀ (D : Set Sphere) (x y : ℂ), PolygonalDisk D → (x : Sphere) ∈ frontier D →
      ((y : Sphere) ∈ frontier D ∨ (y : Sphere) ∈ interior D) → x ≠ y →
      ∃ Q : PolygonalPath, Q.Arc x y ∧ liftPlane (locus Q.parts \ {x,y}) ⊆ interior D) := by
  refine ⟨polygonalPaths_aux_extract,polygonalPaths_aux_open,?_⟩
  rintro D x y ⟨P,T,hP,hT,rfl⟩ hx hy ne
  have sub : T ⊆ interior (closure T) :=
    interior_maximal subset_closure (polygonalPaths_aux_side hT).1
  have conn := (polygonalPaths_aux_side hT).2.subset_closure sub interior_subset
  have hy' : (y : Sphere) ∈ closure T := hy.elim
    (fun h ↦ isClosed_closure.frontier_subset h) (fun h ↦ interior_subset h)
  obtain ⟨u,hu,hx'⟩ := polygonalPaths_aux_access hP hT (isClosed_closure.frontier_subset hx)
  obtain ⟨v,hv,hy''⟩ := polygonalPaths_aux_access hP hT hy'
  exact polygonalPaths_aux_join isOpen_interior conn ne (sub hu) (sub hv)
    (fun _ hz hn ↦ sub (hx' _ hz hn)) (fun _ hz hn ↦ sub (hy'' _ hz hn))

end GroupOptimization.DeltaModularIP
end
