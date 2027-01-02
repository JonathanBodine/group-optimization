import Challenges.DeltaModularIP.Shared.Disks
import GroupOptimization.DeltaModularIP.Defs

/-!
# Connected sets at marked clusters (Lemma 8.3)

We give each vertex and edge a site, using spare sites for the unassigned ones.
In the polygonal drawing, cut each edge at an interior point of a straight
segment. A composition of shears moves these points to their sites and
prescribes the direction of the drawing through each edge site. The two
closed halves go to the respective endpoints, giving compact connected
sets whose only overlaps are at the cuts.

We combine approximation and lifting. Rescale the two grid coordinates by
monotone functions with small steps, constant on the marked groups. The
vertices approximating a drawing point form a rectangle in the original
grid. Near an edge site, clip that rectangle on the side belonging to the
given endpoint. Compactness ensures that clipping separates the sets.
The two sides still have adjacent grid vertices over the cut itself.

The scale is uniform because there are finitely many choices of site data
and graph up to relabeling.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Function

variable {U E : Type} {n : ℕ} {G : Graph U E}

/-- Lemma 8.3. Both coordinates stay at least d away from either end. -/
def deep (d : ℕ) (p : GridPoint n) :=
  d ≤ p.1.val ∧ p.1.val + d ≤ n ∧ d ≤ p.2.val ∧ p.2.val + d ≤ n

/-- Lemma 8.3. Values in a group are linked by a chain of small gaps. -/
def grouped (gap : ℕ) (S : Set (Fin (n+1))) :=
  Relation.ReflTransGen (fun (i j : Fin (n+1)) ↦ i ∈ S ∧ j ∈ S ∧ Nat.dist i.val j.val ≤ gap)

/-- Lemma 8.3. A cluster is a nonempty product cell on the marked points. -/
def clusters (gap : ℕ) («Π» : Set (GridPoint n)) : Set (Set (GridPoint n)) :=
  {D | ∃ p ∈ «Π», D = {q ∈ «Π» | grouped gap (Prod.fst '' «Π») p.1 q.1 ∧
    grouped gap (Prod.snd '' «Π») p.2 q.2}}

/-- Lemma 8.3. Forget which of the two endpoints receives which mark when
identifying the cluster assigned to a vertex or an edge. -/
def assignedCluster (vertex : U → Option (Set (GridPoint n)))
    (edge : E → Option (GridPoint n × GridPoint n)) : U ⊕ E → Option (Set (GridPoint n)) :=
  Sum.elim vertex fun e ↦ (edge e).map fun xy ↦ {xy.1,xy.2}

/-- Lemma 8.3. Partial injective assignments to vertices and edges. An edge cluster
has two points, ordered by the ends of the edge. Unassigned clusters are forbidden. -/
structure Assignment («Σ» : Graph U E) (gap : ℕ) («Π» : Set (GridPoint n)) where
  vertex : U → Option (Set (GridPoint n))
  edge : E → Option (GridPoint n × GridPoint n)
  valid : ∀ i D, assignedCluster vertex edge i = some D → D ∈ clusters gap «Π»
  distinct : ∀ i j D, assignedCluster vertex edge i = some D →
    assignedCluster vertex edge j = some D → i = j
  two : ∀ e p, edge e = some p → p.1 ≠ p.2

/-- Lemma 8.3. The points prescribed to a vertex include its ends of assigned edges. -/
def Assignment.points {gap : ℕ} {«Π» : Set (GridPoint n)} (A : Assignment G gap «Π») (v : U) :=
  {p | (∃ D, A.vertex v = some D ∧ p ∈ D) ∨ ∃ e x y, A.edge e = some (x,y) ∧
    ((G.tail e = v ∧ x = p) ∨ (G.head e = v ∧ y = p))}

/-- Lemma 8.3. Branch sets of a simple graph minor, with an edge for each adjacency. -/
def Model {X Y : Type} (G : Graph U E) (H : Graph X Y) (B : X → Set U) :=
  Pairwise (Disjoint on B) ∧ (∀ i, G.connected (B i) Set.univ) ∧
    ∀ e, ∃ f x y, x ∈ B (H.tail e) ∧ y ∈ B (H.head e) ∧ G.joins f x y

open Set Filter Topology
open scoped Classical
open PlaneWall (Sphere)

-- Interpolate the local affine functions defining a shear.
private lemma connectedSetsAtMarkedClusters_aux_interpolate {ι : Type} [Finite ι] (x : ι → ℝ) (hx : Injective x)
    (g : ι → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ i, ∀ᶠ z in 𝓝 (x i), f z = g i z := by
  let := Fintype.ofFinite ι
  have sep (i : ι) : ∃ b : C(ℝ, ℝ), ∀ j, ∀ᶠ z in 𝓝 (x j), b z = if j = i then 1 else 0 := by
    have hd : Disjoint {x i} (x '' {i}ᶜ) := by
      simp [hx.eq_iff]
    obtain ⟨r, hr, hs⟩ := hd.exists_cthickenings isCompact_singleton
      (finite_range x |>.subset (image_subset_range _ _)).isClosed
    obtain ⟨b, hb, hb', -⟩ := exists_continuous_one_zero_of_isCompact
      (show IsCompact (Metric.cthickening r {x i}) by
        rw [Metric.cthickening_singleton _ hr.le]; exact isCompact_closedBall _ _) Metric.isClosed_cthickening hs
    refine ⟨b, fun j ↦ ?_⟩
    split
    · subst j
      filter_upwards [mem_nhdsSet_iff_forall.mp (Metric.cthickening_mem_nhdsSet _ hr) _ (mem_singleton (x i))] with z hz
      exact hb hz
    · rename_i h
      filter_upwards [mem_nhdsSet_iff_forall.mp (Metric.cthickening_mem_nhdsSet _ hr) _ (mem_image_of_mem x
        (show j ∈ ({i} : Set ι)ᶜ from h))] with z hz
      exact hb' hz
  choose b hb using sep
  refine ⟨fun z ↦ ∑ i, b i z * g i z, by fun_prop, fun j ↦ ?_⟩
  filter_upwards [eventually_all.mpr (fun i ↦ hb i j)] with z hz
  simp [hz]

private lemma connectedSetsAtMarkedClusters_aux_project {ι : Type} [Finite ι] (p d : ι → ℝ × ℝ)
    (hp : Injective p) (hd : ∀ i, d i ≠ 0) :
    ∃ c : ℝ, Injective (fun i ↦ (p i).1 + c * (p i).2) ∧
      ∀ i, (d i).1 + c * (d i).2 ≠ 0 := by
  let S := range d ∪ range (fun a : ι × ι ↦ p a.1 - p a.2)
  obtain ⟨c, hc⟩ := (((finite_range d).union (finite_range
    (fun a : ι × ι ↦ p a.1 - p a.2))).image (fun z ↦ -z.1 / z.2)).exists_notMem
  have good (z : ℝ × ℝ) (hz : z ∈ S) (hne : z ≠ 0) : z.1 + c*z.2 ≠ 0 := by
    intro he
    by_cases h : z.2 = 0
    · exact hne (Prod.ext (by simpa [h] using he) h)
    exact hc ⟨z, hz, (div_eq_iff h).mpr (by linarith)⟩
  refine ⟨c, ?_, fun i ↦ good _ (.inl (mem_range_self i)) (hd i)⟩
  intro i j hij
  by_contra h
  apply good (p i - p j) (.inr ⟨(i,j),rfl⟩) (sub_ne_zero.mpr (hp.ne h))
  simp only [Prod.fst_sub, Prod.snd_sub]
  dsimp at hij
  linarith

private def connectedSetsAtMarkedClusters_aux_line (p d : ℝ × ℝ) (t : ℝ) := p + t • d

local notation "siteLine" => connectedSetsAtMarkedClusters_aux_line

private lemma connectedSetsAtMarkedClusters_aux_bend {ι : Type} [Finite ι] (p d : ι → ℝ × ℝ)
    (hx : Injective (fun i ↦ (p i).1)) (hd : ∀ i, (d i).1 ≠ 0)
    (y b : ι → ℝ) :
    ∃ f : ℝ × ℝ → ℝ × ℝ, Continuous f ∧ Injective f ∧
      ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), f (siteLine (p i) (d i) t) =
        siteLine (y i, (p i).1) (b i, (d i).1) t := by
  obtain ⟨g, hg, hg'⟩ := connectedSetsAtMarkedClusters_aux_interpolate _ hx (fun i z ↦
    y i - (p i).2 + (z - (p i).1) / (d i).1 * (b i - (d i).2)) (by intro; fun_prop)
  refine ⟨fun z ↦ (z.2 + g z.1, z.1), by fun_prop, ?_, fun i ↦ ?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h,rfl⟩ := he
    simp [add_right_cancel h]
  have ht : Tendsto (fun t : ℝ ↦ (p i).1 + t*(d i).1) (𝓝 0) (𝓝 (p i).1) :=
    by simpa using (show Continuous (fun t : ℝ ↦ (p i).1 + t*(d i).1) by
      fun_prop).tendsto 0
  filter_upwards [ht.eventually (hg' i)] with t h
  refine Prod.ext ?_ rfl
  change (p i).2 + t*(d i).2 + g ((p i).1 + t*(d i).1) = y i + t*b i
  rw [h]
  field_simp [hd i]
  ring

-- Move all sites simultaneously, carrying a short oriented segment at each
-- site to a segment in its specified direction.
private lemma connectedSetsAtMarkedClusters_aux_move {ι : Type} [Finite ι] (p d q w : ι → ℝ × ℝ)
    (hp : Injective p) (hd : ∀ i, d i ≠ 0) (hq : Injective q) (hw : ∀ i, w i ≠ 0) :
    ∃ f : ℝ × ℝ → ℝ × ℝ, Continuous f ∧ Injective f ∧
      ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), f (siteLine (p i) (d i) t) =
        siteLine (q i) (w i) t := by
  obtain ⟨a,ha,ha'⟩ := connectedSetsAtMarkedClusters_aux_project p d hp hd
  obtain ⟨b,hb,hb'⟩ := connectedSetsAtMarkedClusters_aux_project q w hq hw
  let A (z : ℝ × ℝ) := (z.1+a*z.2,z.2)
  let B (z : ℝ × ℝ) := (z.1+b*z.2,z.2)
  let C (z : ℝ × ℝ) := (z.2-b*z.1,z.1)
  obtain ⟨f,hf,fi,h1⟩ := connectedSetsAtMarkedClusters_aux_bend (A ∘ p) (A ∘ d) ha ha'
    (fun i ↦ (A (p i)).1) (fun _ ↦ 1)
  obtain ⟨g,hg,gi,h2⟩ := connectedSetsAtMarkedClusters_aux_bend (fun i ↦ ((A (p i)).1,(A (p i)).1))
    (fun i ↦ (1,(A (d i)).1)) ha (fun _ ↦ one_ne_zero)
    (fun i ↦ (B (q i)).1) (fun i ↦ (B (w i)).1)
  obtain ⟨h,hh,hi,h3⟩ := connectedSetsAtMarkedClusters_aux_bend (fun i ↦ ((B (q i)).1,(A (p i)).1))
    (fun i ↦ ((B (w i)).1,1)) hb hb' (fun i ↦ (q i).2) (fun i ↦ (w i).2)
  have ai : Injective A := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    simp only [A, Prod.mk.injEq] at he
    obtain ⟨he,rfl⟩ := he
    simp [add_right_cancel he]
  have ci : Injective C := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    simp only [C, Prod.mk.injEq] at he
    obtain ⟨he,rfl⟩ := he
    simp [sub_left_inj.mp he]
  refine ⟨C ∘ h ∘ g ∘ f ∘ A, by unfold C A; fun_prop,
    ci.comp (hi.comp (gi.comp (fi.comp ai))), fun i ↦ ?_⟩
  filter_upwards [h1 i,h2 i,h3 i] with t e1 e2 e3
  have he : A (siteLine (p i) (d i) t) = siteLine ((A ∘ p) i) ((A ∘ d) i) t := by
    ext <;> simp [connectedSetsAtMarkedClusters_aux_line,A]
    ring
  change C (h (g (f (A _)))) = _
  erw [he,e1,e2,e3]
  ext <;> simp [connectedSetsAtMarkedClusters_aux_line,C,B]
  ring

local notation "𝓟₂" => ℝ × ℝ
local notation "𝕀" => unitInterval

private def connectedSetsAtMarkedClusters_aux_sph (z : 𝓟₂) : Sphere := ↑(Complex.equivRealProdCLM.symm z)

private lemma connectedSetsAtMarkedClusters_aux_emb : Topology.IsEmbedding connectedSetsAtMarkedClusters_aux_sph :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.comp
    Complex.equivRealProdCLM.symm.toHomeomorph.isEmbedding

-- Parametrize a nondegenerate segment of a polygonal arc in the order of the arc.
private lemma connectedSetsAtMarkedClusters_aux_segment {S : Set Sphere} (φ : 𝕀 ≃ₜ S) (hS : Polygonal S) :
    ∃ a b : ℂ, a ≠ b ∧ ∃ k : 𝕀 → 𝕀, Continuous k ∧ StrictMono k ∧
      ∀ t, (φ (k t)).val = ↑(AffineMap.lineMap a b (t : ℝ)) := by
  obtain ⟨T,hT⟩ := hS
  have h : ∃ p ∈ T, p.1 ≠ p.2 := by
    by_contra! h
    have hs : S.Finite := by
      rw [hT]
      apply T.finite_toSet.biUnion
      intro p hp
      simp [h p hp]
    let := hs.to_subtype
    let := Set.Icc.infinite (show (0 : ℝ) < 1 by norm_num)
    exact (Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num))
      (Set.finite_coe_iff.mp (Finite.of_injective φ φ.injective))
  obtain ⟨⟨a,b⟩,hab,hne⟩ := h
  let g (t : 𝕀) : S := ⟨↑(AffineMap.lineMap a b (t : ℝ)), by
    rw [hT]
    exact mem_iUnion₂_of_mem hab ⟨_,lineMap_mem_segment ℝ a b t.property,rfl⟩⟩
  let k := φ.symm ∘ g
  have hk : Continuous k := φ.symm.continuous.comp
    (Continuous.subtype_mk (OnePoint.continuous_coe.comp (by fun_prop)) _)
  have hi : Injective k := φ.symm.injective.comp fun i j he ↦
    Subtype.ext (AffineMap.lineMap_injective (k := ℝ) (show a ≠ b from hne)
      (OnePoint.coe_injective (congrArg Subtype.val he)))
  have he (t) : (φ (k t)).val = ↑(AffineMap.lineMap a b (t : ℝ)) := by simp [k,g]
  rcases hk.strictMono_of_inj_boundedOrder' hi with hm|hm
  · exact ⟨a,b,hne,k,hk,hm,he⟩
  refine ⟨b,a,Ne.symm hne,k ∘ unitInterval.symm,hk.comp (by fun_prop),
    fun _ _ h ↦ hm (unitInterval.symm_lt_symm.mpr h),fun t ↦ ?_⟩
  rw [comp_apply,he,unitInterval.coe_symm_eq,AffineMap.lineMap_apply_one_sub]

private lemma connectedSetsAtMarkedClusters_aux_arc {S : Set Sphere} (φ : 𝕀 ≃ₜ S) (hS : Polygonal S) :
    ∃ (f : 𝕀 → 𝓟₂) (m : 𝕀) (d : 𝓟₂), Continuous f ∧ Injective f ∧
      (∀ t, connectedSetsAtMarkedClusters_aux_sph (f t) = (φ t).val) ∧ 0 < m ∧ m < 1 ∧ d ≠ 0 ∧
      ∀ P : ℝ → Prop, (∀ᶠ r in 𝓝 0, P r) →
        ∀ᶠ t in 𝓝 m, ∃ r, P r ∧ f t = siteLine (f m) d r ∧
          (t ≤ m → r ≤ 0) ∧ (m ≤ t → 0 ≤ r) := by
  have lift (t : 𝕀) : ∃ z, connectedSetsAtMarkedClusters_aux_sph z = (φ t).val := by
    obtain ⟨T,hT⟩ := hS
    have ht := (φ t).property
    simp only [hT] at ht
    obtain ⟨_,ht⟩ := mem_iUnion.mp ht
    obtain ⟨_,z,_,he⟩ := mem_iUnion.mp ht
    exact ⟨Complex.equivRealProdCLM z,by
      unfold connectedSetsAtMarkedClusters_aux_sph
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact he⟩
  choose f hf using lift
  have fc : Continuous f := connectedSetsAtMarkedClusters_aux_emb.continuous_iff.mpr (by
    simpa only [Function.comp_def,hf] using continuous_subtype_val.comp φ.continuous)
  have fi : Injective f := by
    intro i j h
    exact φ.injective (Subtype.ext (by rw [← hf, ← hf,h]))
  obtain ⟨a,b,hab,k,hk,hmono,he⟩ := connectedSetsAtMarkedClusters_aux_segment φ hS
  let u : 𝕀 := ⟨1/2, by constructor <;> norm_num⟩
  have hu : 0 < u := by change (0 : ℝ) < 1/2; norm_num
  have hu' : u < 1 := by change (1 : ℝ)/2 < 1; norm_num
  let L := Complex.equivRealProdCLM
  refine ⟨f,k u,L (b-a),fc,fi,hf,lt_of_le_of_lt (show 0 ≤ k 0 from bot_le) (hmono hu),
    lt_of_lt_of_le (hmono hu') (show k 1 ≤ 1 from le_top),
    (map_ne_zero_iff L L.injective).mpr (sub_ne_zero.mpr hab.symm),fun P hP ↦ ?_⟩
  have tend : Tendsto (fun v : 𝕀 ↦ (v : ℝ) - u) (𝓝 u) (𝓝 0) :=
    by simpa using (show Continuous (fun v : 𝕀 ↦ (v : ℝ) - u) by fun_prop).tendsto u
  have event := (hk.isClosedEmbedding hmono.injective).isEmbedding.map_nhds_eq u
  have hnear : range k ∈ 𝓝 (k u) := by
    refine mem_of_superset (Ioo_mem_nhds (hmono hu) (hmono hu')) ?_
    exact Ioo_subset_Icc_self.trans ((intermediate_value_Icc (hu.le.trans hu'.le)
      hk.continuousOn).trans (image_subset_range _ _))
  rw [nhdsWithin_eq_nhds.mpr hnear] at event
  rw [← event]
  apply eventually_map.mpr
  filter_upwards [tend.eventually hP] with v hv
  refine ⟨v.val-u.val,hv,?_, fun h ↦ sub_nonpos.mpr (hmono.le_iff_le.mp h),
    fun h ↦ sub_nonneg.mpr (hmono.le_iff_le.mp h)⟩
  have eq (s : 𝕀) : f (k s) = L (AffineMap.lineMap a b (s : ℝ)) := by
    apply connectedSetsAtMarkedClusters_aux_emb.injective
    rw [hf,he]
    unfold connectedSetsAtMarkedClusters_aux_sph L
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [eq,eq,connectedSetsAtMarkedClusters_aux_line,← map_smul,← map_add]
  congr 1
  simp only [AffineMap.lineMap_apply_module]
  module

private def connectedSetsAtMarkedClusters_aux_coord {α : Type} (a : Bool) (z : α × α) := if a then z.2 else z.1

local notation "coord₂" => connectedSetsAtMarkedClusters_aux_coord

private def connectedSetsAtMarkedClusters_aux_dir (a : Bool) (r : ℝ) : 𝓟₂ := if a then (0,r) else (r,0)

private lemma connectedSetsAtMarkedClusters_aux_withObstacles {ι : Type} [Finite ι] (p d q w : ι → 𝓟₂)
    (hp : Injective p) (hd : ∀ i, d i ≠ 0) (hq : Injective q) (hw : ∀ i, w i ≠ 0)
    (S T : Set (𝓟₂)) (hs : IsCompact S) (hps : range p ⊆ S) (ht : T.Finite) :
    ∃ f : 𝓟₂ → 𝓟₂, Continuous f ∧ Injective f ∧ (∀ i, f (p i) = q i) ∧
      (∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), f (siteLine (p i) (d i) t) =
        siteLine (q i) (w i) t) ∧ ∀ z ∈ S, f z ∈ T → f z ∈ range q := by
  let J := ↥(T \ range q)
  let : Finite J := (ht.sdiff).to_subtype
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall 0
  let := Fintype.ofFinite J
  let j : J ↪ ℕ := (Fintype.equivFin J).toEmbedding.trans Fin.valEmbedding
  let extra (u : J) : 𝓟₂ := (R + 1 + j u,0)
  have out (u : J) : extra u ∉ S := by
    intro hu
    have h := hR hu
    simp only [Metric.mem_closedBall,Prod.dist_eq,max_le_iff,extra,Prod.fst_zero,
      Real.dist_eq,sub_zero] at h
    linarith [le_abs_self (R + 1 + j u),h.1]
  let P : ι ⊕ J → 𝓟₂ := Sum.elim p extra
  let Q : ι ⊕ J → 𝓟₂ := Sum.elim q Subtype.val
  let D (d : ι → 𝓟₂) : ι ⊕ J → 𝓟₂ := Sum.elim d (fun _ ↦ (1,0))
  have pi : Injective P := by
    rintro (u|u) (v|v) h
    · exact congrArg _ (hp h)
    · exact (out v (h ▸ hps (mem_range_self u) : P (.inr v) ∈ S)).elim
    · exact (out u (h.symm ▸ hps (mem_range_self v) : P (.inr u) ∈ S)).elim
    · have he : (j u : ℝ) = j v := add_left_cancel (congrArg Prod.fst h)
      exact congrArg _ (j.injective (by exact_mod_cast he))
  have qi : Injective Q := by
    rintro (u|u) (v|v) h
    · exact congrArg _ (hq h)
    · exact (v.property.2 ⟨u,h⟩).elim
    · exact (u.property.2 ⟨v,h.symm⟩).elim
    · exact congrArg _ (Subtype.ext h)
  obtain ⟨f,hf,fi,hf'⟩ := connectedSetsAtMarkedClusters_aux_move P (D d) Q (D w) pi
    (by rintro (i|i); exact hd i; simp [D]) qi
    (by rintro (i|i); exact hw i; simp [D])
  have he i : f (P i) = Q i := by simpa [connectedSetsAtMarkedClusters_aux_line] using (hf' i).self_of_nhds
  refine ⟨f,hf,fi,fun i ↦ he (.inl i),fun i ↦ hf' (.inl i),fun z hz hz' ↦ ?_⟩
  by_contra h
  let u : J := ⟨f z,hz',h⟩
  have e : extra u = z := fi (he (.inr u))
  exact out u (e.symm ▸ hz)

private def connectedSetsAtMarkedClusters_aux_part (G : Graph U E) (m : E → 𝕀) (e : E) (v : U) (t : 𝕀) :=
  (v = G.tail e ∧ t ≤ m e) ∨ (v = G.head e ∧ m e ≤ t)

local notation "edgePart" => connectedSetsAtMarkedClusters_aux_part

private lemma connectedSetsAtMarkedClusters_aux_draw [Finite U] [Finite E] (hg : SimplePlane G)
    (q : U ⊕ E → 𝓟₂) (hq : Injective q) (w : E → 𝓟₂) (hw : ∀ e, w e ≠ 0)
    (T : Set (𝓟₂)) (ht : T.Finite) :
    ∃ (F : E → 𝕀 → 𝓟₂) (m : E → 𝕀),
      (∀ e, Continuous (F e)) ∧
      (∀ e, F e 0 = q (.inl (G.tail e)) ∧ F e 1 = q (.inl (G.head e)) ∧
        F e (m e) = q (.inr e)) ∧
      (∀ e v t, edgePart G m e v t → ∀ u, F e t = q (.inl u) → v = u) ∧
      (∀ e t f, F e t = q (.inr f) → e = f ∧ t = m e) ∧
      (∀ e v t f u s, edgePart G m e v t → edgePart G m f u s → F e t = F f s →
        v ≠ u → ∃ i, F e t = q (.inr i)) ∧
      (∀ e t, F e t ∈ T → F e t ∈ range q) ∧
      ∀ e, ∀ᶠ t in 𝓝 (m e), ∃ r : ℝ, F e t = siteLine (q (.inr e)) (w e) r ∧
        (t ≤ m e → r ≤ 0) ∧ (m e ≤ t → 0 ≤ r) := by
  obtain ⟨hne,_,D,hv,he⟩ := hg
  have hv' (v) : ∃ z, connectedSetsAtMarkedClusters_aux_sph z = D.atV v := by
    obtain ⟨z,hz⟩ := hv v
    exact ⟨Complex.equivRealProdCLM z,by
      unfold connectedSetsAtMarkedClusters_aux_sph
      rw [ContinuousLinearEquiv.symm_apply_apply,hz]⟩
  choose p hp using hv'
  choose φ h0 h1 using (show ∀ e, Arc (D.edge e) (D.atV (G.tail e)) (D.atV (G.head e))
    from fun e ↦ by simpa only [ite_eq_right (hne e)] using D.shape e)
  choose f m d fc fi hf hm hm' hd hlin using fun e ↦ connectedSetsAtMarkedClusters_aux_arc (φ e) (he e)
  have pv : Injective p := fun i j h ↦ D.atV.injective (by rw [← hp,← hp,h])
  have ends (e) : f e 0 = p (G.tail e) ∧ f e 1 = p (G.head e) :=
    ⟨connectedSetsAtMarkedClusters_aux_emb.injective (by rw [hf,hp,h0]),
      connectedSetsAtMarkedClusters_aux_emb.injective (by rw [hf,hp,h1])⟩
  have vert (e t v) (h : f e t = p v) :
      (v = G.tail e ∧ t = 0) ∨ (v = G.head e ∧ t = 1) := by
    rcases D.vertices e v (by rw [← hp,← h,hf]; exact (φ e t).property) with hv|hv
    · exact .inl ⟨hv,fi e (by rw [h,hv,(ends e).1])⟩
    · exact .inr ⟨hv,fi e (by rw [h,hv,(ends e).2])⟩
  have mid (e v) : f e (m e) ≠ p v := by
    intro h
    rcases vert _ _ _ h with h|h
    · exact (hm e).ne' h.2
    · exact (hm' e).ne h.2
  have cross (e t i s) (h : f e t = f i s) (hn : e ≠ i) : ∃ v, f e t = p v := by
    obtain ⟨v,hv⟩ := D.intersections e i hn (a := connectedSetsAtMarkedClusters_aux_sph (f e t))
      ⟨by rw [hf]; exact (φ e t).property,by rw [h,hf]; exact (φ i s).property⟩
    exact ⟨v,connectedSetsAtMarkedClusters_aux_emb.injective (by rw [hp,hv])⟩
  have edge (e t i) (h : f e t = f i (m i)) : e = i ∧ t = m e := by
    by_cases h' : e = i
    · subst i; exact ⟨rfl,fi e h⟩
    obtain ⟨v,hv⟩ := cross _ _ _ _ h h'
    exact (mid i v (h.symm.trans hv)).elim
  let P : U ⊕ E → 𝓟₂ := Sum.elim p (fun e ↦ f e (m e))
  have pi : Injective P := by
    rintro (u|u) (v|v) h
    · exact congrArg _ (pv h)
    · exact (mid v u h.symm).elim
    · exact (mid u v h).elim
    · exact congrArg _ (edge u _ v h).1
  let S := range p ∪ ⋃ e, range (f e)
  have hs : IsCompact S := (finite_range p).isCompact.union (isCompact_iUnion
    fun e ↦ isCompact_range (fc e))
  obtain ⟨g,gc,gi,ge,gl,gt⟩ := connectedSetsAtMarkedClusters_aux_withObstacles P (Sum.elim (fun _ ↦ (1,0)) d)
    q (Sum.elim (fun _ ↦ (1,0)) w) pi (by rintro (i|i); simp; exact hd i) hq
    (by rintro (i|i); simp; exact hw i) S T hs (by
      rintro _ ⟨v|e,rfl⟩
      · exact .inl (mem_range_self _)
      · exact .inr (mem_iUnion.mpr ⟨e,mem_range_self _⟩)) ht
  have atV (e v t) (h : edgePart G m e v t) (u) (hu : g (f e t) = q (.inl u)) : v = u := by
    rcases vert e t u (gi (hu.trans (ge _).symm)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.resolve_right (fun h ↦ (hm e).not_ge h.2) |>.1
    · exact h.resolve_left (fun h ↦ (hm' e).not_ge h.2) |>.1
  refine ⟨fun e ↦ g ∘ f e,m,fun e ↦ gc.comp (fc e),fun e ↦
    ⟨(congrArg g (ends e).1).trans (ge (.inl (G.tail e))),
      (congrArg g (ends e).2).trans (ge (.inl (G.head e))),ge (.inr e)⟩,
    atV,fun e t i h ↦ edge e t i (gi (h.trans (ge _).symm)),?_,
    fun e t ↦ gt _ (.inr (mem_iUnion.mpr ⟨e,mem_range_self _⟩)),fun e ↦ ?_⟩
  · intro e v t i u s hv hu h hn
    have eq := gi (show g (f e t) = g (f i s) from h)
    by_cases hei : e = i
    · subst i
      have := fi e eq
      subst s
      have ht : t = m e := by
        rcases hv with ⟨rfl,hv⟩|⟨rfl,hv⟩ <;> rcases hu with ⟨rfl,hu⟩|⟨rfl,hu⟩
        · contradiction
        · exact le_antisymm hv hu
        · exact le_antisymm hu hv
        · contradiction
      subst t
      exact ⟨e,ge (.inr e)⟩
    obtain ⟨x,hx⟩ := cross _ _ _ _ eq hei
    have hq' : g (f e t) = q (.inl x) := (congrArg g hx).trans (ge (.inl x))
    exact (hn ((atV _ _ _ hv x hq').trans (atV _ _ _ hu x (h.symm.trans hq')).symm)).elim
  · filter_upwards [hlin e _ (gl (.inr e))] with t ht
    obtain ⟨r,hr,he,hl,hu⟩ := ht
    exact ⟨r,(congrArg g he).trans hr,hl,hu⟩

private def connectedSetsAtMarkedClusters_aux_inc (H : Graph U E) (v : U) : U ⊕ E → Prop :=
  Sum.elim (fun u ↦ v = u) fun e ↦ v = H.tail e ∨ v = H.head e

-- The two halves of an edge share its site. Near the site they are on
-- opposite sides of the prescribed cut.
private lemma connectedSetsAtMarkedClusters_aux_stars [Finite U] [Finite E] (hg : SimplePlane G)
    (q : U ⊕ E → 𝓟₂) (hq : Injective q) (a rev : E → Bool)
    (T : Set (𝓟₂)) (ht : T.Finite) :
    let H := G.orient rev
    ∃ K : U → Set (𝓟₂), (∀ v, IsCompact (K v) ∧ IsPreconnected (K v)) ∧
      (∀ v i, q i ∈ K v ↔ connectedSetsAtMarkedClusters_aux_inc H v i) ∧
      (∀ v z, z ∈ K v → z ∈ T → z ∈ range q) ∧
      (∀ v u, v ≠ u → ∀ z ∈ K v, z ∈ K u → ∃ e, z = q (.inr e)) ∧
      ∀ e, ∀ᶠ z in 𝓝 (q (.inr e)),
        (z ∈ K (H.tail e) → coord₂ (a e) z ≤ coord₂ (a e) (q (.inr e))) ∧
        (z ∈ K (H.head e) → coord₂ (a e) (q (.inr e)) ≤ coord₂ (a e) z) := by
  intro H
  let w (e) := connectedSetsAtMarkedClusters_aux_dir (a e) (if rev e then -1 else 1)
  obtain ⟨F,m,hc,ends,hv,he,hx,ht',hl⟩ :=
    connectedSetsAtMarkedClusters_aux_draw hg q hq w (by intro e; cases ha : a e <;> cases hr : rev e <;>
      simp [w,connectedSetsAtMarkedClusters_aux_dir,ha,hr]) T ht
  let R (v : U) (e : E) := F e '' {t | edgePart G m e v t}
  let K (v : U) := {q (.inl v)} ∪ ⋃ e, R v e
  have mem (v z) : z ∈ K v ↔ z = q (.inl v) ∨
      ∃ e t, edgePart G m e v t ∧ F e t = z := by simp [K,R]
  have same (v u) (h : q (.inl u) ∈ K v) : v = u := by
    rcases (mem _ _).mp h with h|⟨e,t,ht,h⟩
    · exact (Sum.inl.inj (hq h)).symm
    · exact hv _ _ _ ht _ h
  have good (v e) : IsCompact (R v e) ∧ IsPreconnected (R v e) ∧
      ((R v e).Nonempty → q (.inl v) ∈ R v e) := by
    by_cases h : v = G.tail e
    · subst v
      have eq : R (G.tail e) e = F e '' Iic (m e) := by
        simp [R,connectedSetsAtMarkedClusters_aux_part,hg.1 e, Set.Iic]
      rw [eq]
      exact ⟨isClosed_Iic.isCompact.image (hc e),isPreconnected_Iic.image _ (hc e).continuousOn,
        fun _ ↦ ⟨0,show (0 : 𝕀) ≤ m e from bot_le,(ends e).1⟩⟩
    by_cases h' : v = G.head e
    · subst v
      have eq : R (G.head e) e = F e '' Ici (m e) := by simp [R,connectedSetsAtMarkedClusters_aux_part,h,Set.Ici]
      rw [eq]
      exact ⟨isClosed_Ici.isCompact.image (hc e),isPreconnected_Ici.image _ (hc e).continuousOn,
        fun _ ↦ ⟨1,show m e ≤ (1 : 𝕀) from le_top,(ends e).2.1⟩⟩
    have eq : R v e = ∅ := by simp [R,connectedSetsAtMarkedClusters_aux_part,h,h']
    simp [eq,isPreconnected_empty]
  refine ⟨K, fun v ↦ ⟨isCompact_singleton.union (isCompact_iUnion fun e ↦ (good v e).1),
    ?_⟩,?_,?_,?_,?_⟩
  · have hp (e : E) : IsPreconnected ({q (.inl v)} ∪ R v e) := by
      rcases eq_empty_or_nonempty (R v e) with h|h
      · rw [h,union_empty]; exact isPreconnected_singleton
      exact isPreconnected_singleton.union _ (mem_singleton _) ((good v e).2.2 h) (good v e).2.1
    let B : Option E → Set (𝓟₂) := fun i ↦ Option.elim i {q (.inl v)} (fun e ↦ {q (.inl v)} ∪ R v e)
    have eq : K v = ⋃ i, B i := by
      ext z
      simp [K,B,Option.exists]
      exact ⟨Or.imp_right (fun ⟨i,h⟩ ↦ ⟨i,.inr h⟩),fun h ↦ h.elim Or.inl
        fun ⟨i,h⟩ ↦ h.imp_right fun h ↦ ⟨i,h⟩⟩
    rw [eq]
    exact isPreconnected_iUnion ⟨q (.inl v),mem_iInter.mpr (by rintro (_|e) <;> simp [B])⟩
      (by rintro (_|e); exact isPreconnected_singleton; exact hp e)
  · rintro v (u|e)
    · exact ⟨same v u,fun h ↦ (mem _ _).mpr (.inl (congrArg (fun i ↦ q (.inl i)) h.symm))⟩
    have eq : connectedSetsAtMarkedClusters_aux_inc H v (.inr e) ↔ v = G.tail e ∨ v = G.head e := by
      cases hr : rev e <;> simp [connectedSetsAtMarkedClusters_aux_inc,H,Graph.orient,hr,or_comm]
    rw [eq]
    constructor
    · intro h
      rcases (mem _ _).mp h with h|⟨i,t,ht,h⟩
      · cases hq h
      · obtain ⟨rfl,rfl⟩ := he _ _ _ h
        exact ht.imp And.left And.left
    · intro h
      exact (mem _ _).mpr (.inr ⟨e,m e,h.imp (fun h ↦ ⟨h,le_rfl⟩) (fun h ↦ ⟨h,le_rfl⟩),
        (ends e).2.2⟩)
  · intro v z hz h
    rcases (mem _ _).mp hz with rfl|⟨e,t,_,rfl⟩
    · exact mem_range_self _
    exact ht' _ _ h
  · intro v u hn z hz hu
    rcases (mem _ _).mp hz with rfl|⟨e,t,ht,rfl⟩
    · exact (hn (same _ _ hu).symm).elim
    rcases (mem _ _).mp hu with h|⟨i,s,hs,h⟩
    · exact (hn (hv _ _ _ ht _ h)).elim
    exact hx _ _ _ _ _ _ ht hs h.symm hn
  · intro e
    have one (i) : ∀ᶠ z in 𝓝 (q (.inr e)), ∀ t, F i t = z →
        i = e ∧ ∃ r : ℝ, F i t = siteLine (q (.inr i)) (w i) r ∧
          (t ≤ m i → r ≤ 0) ∧ (m i ≤ t → 0 ≤ r) := by
      apply (hc i).isClosedMap.eventually_nhds_fiber
      intro t h
      obtain ⟨rfl,rfl⟩ := he i t e h
      exact (hl i).mono fun _ hr ↦ ⟨rfl,hr⟩
    have nv (v) : ∀ᶠ z in 𝓝 (q (.inr e)), z ≠ q (.inl v) :=
      eventually_ne_nhds (hq.ne (by simp))
    filter_upwards [eventually_all.mpr one,eventually_all.mpr nv] with z hz hn
    have aux (v) (hv : z ∈ K v) : ∃ r : ℝ, z = siteLine (q (.inr e)) (w e) r ∧
        ((v = G.tail e ∧ r ≤ 0) ∨ (v = G.head e ∧ 0 ≤ r)) := by
      obtain ⟨i,t,ht,hi⟩ := ((mem _ _).mp hv).resolve_left (hn v)
      obtain ⟨rfl,r,hr,hrl,hru⟩ := hz i t hi
      exact ⟨r,hi.symm.trans hr,ht.imp (And.imp_right hrl) (And.imp_right hru)⟩
    constructor <;> intro hv <;> obtain ⟨r,rfl,hr⟩ := aux _ hv <;>
      cases ha : a e <;> cases hrev : rev e <;>
      simp [H,Graph.orient,hrev,hg.1 e,(hg.1 e).symm] at hr <;>
      simp [connectedSetsAtMarkedClusters_aux_coord,ha,connectedSetsAtMarkedClusters_aux_line,w,
        connectedSetsAtMarkedClusters_aux_dir,hrev] <;> linarith

private def connectedSetsAtMarkedClusters_aux_eps (k : ℕ) := (1 : ℝ) / k

local notation "meshSize" => connectedSetsAtMarkedClusters_aux_eps

private structure connectedSetsAtMarkedClusters_aux_Safe (H : Graph U E) (q : U ⊕ E → 𝓟₂) (a : E → Bool)
    (T : Set (𝓟₂)) (k : ℕ) (K : U → Set (𝓟₂)) (δ : ℝ) : Prop where
  pos : 0 < δ
  fine : meshSize k < δ
  conn : ∀ v, IsPreconnected (K v)
  sites : ∀ v i, q i ∈ K v ↔ connectedSetsAtMarkedClusters_aux_inc H v i
  bounded : ∀ v x, x ∈ K v → Dist.dist x 0 ≤ k
  marks : ∀ v x, x ∈ K v → ∀ z ∈ T, Dist.dist x z ≤ δ →
    ∃ i, z = q i ∧ connectedSetsAtMarkedClusters_aux_inc H v i
  unique : ∀ x i j, Dist.dist x (q i) ≤ δ → Dist.dist x (q j) ≤ δ → i = j
  side : ∀ e x, Dist.dist x (q (.inr e)) ≤ δ →
    (x ∈ K (H.tail e) → coord₂ (a e) x ≤ coord₂ (a e) (q (.inr e))) ∧
    (x ∈ K (H.head e) → coord₂ (a e) (q (.inr e)) ≤ coord₂ (a e) x)
  close : ∀ v u, v ≠ u → ∀ x ∈ K v, ∀ y ∈ K u, Dist.dist x y < 2 * meshSize k →
    ∃ e, Dist.dist x (q (.inr e)) ≤ δ ∧ Dist.dist y (q (.inr e)) ≤ δ

private lemma connectedSetsAtMarkedClusters_aux_safe [Finite U] [Finite E] (hg : SimplePlane G)
    (q : U ⊕ E → 𝓟₂) (hq : Injective q) (a rev : E → Bool)
    (T : Set (𝓟₂)) (ht : T.Finite) :
    ∀ᶠ k in atTop, ∃ K δ, connectedSetsAtMarkedClusters_aux_Safe (G.orient rev) q a T k K δ := by
  obtain ⟨K,hc,hs,hm,hx,hl⟩ := connectedSetsAtMarkedClusters_aux_stars hg q hq a rev T ht
  have side (e) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, Dist.dist x (q (.inr e)) ≤ r →
      (x ∈ K ((G.orient rev).tail e) → coord₂ (a e) x ≤ coord₂ (a e) (q (.inr e))) ∧
      (x ∈ K ((G.orient rev).head e) → coord₂ (a e) (q (.inr e)) ≤ coord₂ (a e) x) := by
    obtain ⟨b,hb,h⟩ := Metric.eventually_nhds_iff.mp (hl e)
    filter_upwards [eventually_lt_nhds hb |>.filter_mono nhdsWithin_le_nhds] with r hr x hxr
    exact h (hxr.trans_lt hr)
  have mark (v) (z : T) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ K v, Dist.dist x z.val ≤ r → z.val ∈ K v := by
    by_cases h : z.val ∈ K v
    · exact Eventually.of_forall fun _ _ _ _ ↦ h
    obtain ⟨b,hb,hb'⟩ := Metric.isOpen_iff.mp (hc v).1.isClosed.isOpen_compl _ h
    filter_upwards [eventually_lt_nhds hb |>.filter_mono nhdsWithin_le_nhds] with r hr x hx hxr
    exact (hb' (Metric.mem_ball.mpr (hxr.trans_lt hr)) hx).elim
  have sep (i j) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, Dist.dist x (q i) ≤ r → Dist.dist x (q j) ≤ r → i = j := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ _ _ ↦ hij
    have h := half_pos (dist_pos.mpr (hq.ne hij))
    filter_upwards [eventually_lt_nhds h |>.filter_mono nhdsWithin_le_nhds] with r hr x hi hj
    linarith [dist_triangle_left (q i) (q j) x]
  let := ht.to_subtype
  obtain ⟨δ,hd,hside,hmark,hsep⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
    ((eventually_all.mpr side).and ((eventually_all.mpr (fun v ↦ eventually_all.mpr (mark v))).and
    (eventually_all.mpr fun i ↦ eventually_all.mpr (sep i))))).exists
  have small : Tendsto meshSize atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have near (v u) : ∀ᶠ k in atTop, v ≠ u → ∀ x ∈ K v, ∀ y ∈ K u, Dist.dist x y < 2 * meshSize k →
      ∃ e, Dist.dist x (q (.inr e)) ≤ δ ∧ Dist.dist y (q (.inr e)) ≤ δ := by
    by_cases h : v = u
    · exact Eventually.of_forall fun _ h' ↦ (h' h).elim
    let := isCompact_iff_compactSpace.mp (hc v).1
    let := isCompact_iff_compactSpace.mp (hc u).1
    let f (p : ↥(K v) × ↥(K u)) := Dist.dist p.1.val p.2.val
    have hf : Continuous f := by unfold f; fun_prop
    have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p, f p = r →
        ∃ e, Dist.dist p.1.val (q (.inr e)) ≤ δ ∧ Dist.dist p.2.val (q (.inr e)) ≤ δ := by
      apply hf.isClosedMap.eventually_nhds_fiber
      intro p hp
      have heq : p.1.val = p.2.val := dist_eq_zero.mp hp
      obtain ⟨e,he⟩ := hx v u h p.1.val p.1.property (heq.symm ▸ p.2.property)
      have h1 : Continuous (fun t : ↥(K v) × ↥(K u) ↦ Dist.dist t.1.val (q (.inr e))) := by fun_prop
      have h2 : Continuous (fun t : ↥(K v) × ↥(K u) ↦ Dist.dist t.2.val (q (.inr e))) := by fun_prop
      filter_upwards [h1.continuousAt.eventually (gt_mem_nhds (a := δ)
          (show Dist.dist p.1.val (q (.inr e)) < δ by simpa [he] using hd)),
        h2.continuousAt.eventually (gt_mem_nhds (a := δ)
          (show Dist.dist p.2.val (q (.inr e)) < δ by simpa [← heq,he] using hd))] with t h1 h2
      exact ⟨e,le_of_lt h1,le_of_lt h2⟩
    obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp hnear
    filter_upwards [small.eventually (gt_mem_nhds (half_pos hb))] with k hk _ x hx y hy hxy
    change meshSize k < b/2 at hk
    exact hb' (show Dist.dist (Dist.dist x y) 0 < b by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
      linarith) (⟨x,hx⟩,⟨y,hy⟩) rfl
  obtain ⟨R,hR⟩ := (isCompact_iUnion (fun v ↦ (hc v).1)).isBounded.subset_closedBall 0
  filter_upwards [small.eventually (gt_mem_nhds hd),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop R),eventually_all.mpr fun v ↦ eventually_all.mpr (near v)] with k hk hb hnear
  refine ⟨K,δ,hd,hk,fun v ↦ (hc v).2,hs,fun v x hx ↦
    (Metric.mem_closedBall.mp (hR (mem_iUnion.mpr ⟨v,hx⟩))).trans hb,?_,
    fun x i j ↦ hsep i j x,hside,hnear⟩
  intro v x hx z hz hxz
  have h := hmark v ⟨z,hz⟩ x hx hxz
  obtain ⟨i,rfl⟩ := hm v z h hz
  exact ⟨i,rfl,(hs v i).mp h⟩

private def connectedSetsAtMarkedClusters_aux_mix {α : Type} (a : Bool) (i j : α) := if a then (j,i) else (i,j)

local notation "mix₂" => connectedSetsAtMarkedClusters_aux_mix

private lemma connectedSetsAtMarkedClusters_aux_step (a : Bool) (i : Fin n) (j : Fin (n+1)) :
    ∃ e, (grid n).joins e (mix₂ a i.castSucc j) (mix₂ a i.succ j) := by
  cases a
  · exact ⟨.inl (i,j),.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.inr (j,i),.inl ⟨rfl,rfl⟩⟩

private abbrev connectedSetsAtMarkedClusters_aux_walk (S : Set (GridPoint n)) := Relation.ReflTransGen
  (fun u v ↦ u ∈ S ∧ v ∈ S ∧ ∃ e ∈ (Set.univ : Set (GridEdge n)), (grid n).joins e u v)

local notation "gridWalk" => connectedSetsAtMarkedClusters_aux_walk

private lemma connectedSetsAtMarkedClusters_aux_straight (S : Set (GridPoint n)) (a : Bool) (j : Fin (n+1))
    (i k : Fin (n+1)) (h : ∀ t ∈ uIcc i k, mix₂ a t j ∈ S) :
    gridWalk S (mix₂ a i j) (mix₂ a k j) := by
  have aux (x y : Fin (n+1)) (hxy : x ≤ y) (h : ∀ t ∈ Icc x y, mix₂ a t j ∈ S) :
      gridWalk S (mix₂ a x j) (mix₂ a y j) ∧ gridWalk S (mix₂ a y j) (mix₂ a x j) := by
    induction y using Fin.induction with
    | zero =>
      have : x = 0 := le_antisymm hxy (Fin.zero_le _)
      subst x
      exact ⟨.refl,.refl⟩
    | succ y ih =>
      rcases hxy.eq_or_lt with rfl|hlt
      · exact ⟨.refl,.refl⟩
      have hl : x ≤ y.castSucc := Nat.le_of_lt_succ hlt
      have hs : y.castSucc ≤ y.succ := Nat.le_succ _
      obtain ⟨l,r⟩ := ih hl fun t ht ↦ h t ⟨ht.1,ht.2.trans hs⟩
      obtain ⟨e,he⟩ := connectedSetsAtMarkedClusters_aux_step a y j
      have hp := h _ ⟨hl,hs⟩
      have hq := h _ ⟨hxy,le_rfl⟩
      exact ⟨l.tail ⟨hp,hq,e,trivial,he⟩,Relation.ReflTransGen.head
        ⟨hq,hp,e,trivial,he.elim Or.inr Or.inl⟩ r⟩
  rcases le_total i k with hik|hki
  · rw [uIcc_of_le hik] at h
    exact (aux i k hik h).1
  rw [uIcc_of_ge hki] at h
  exact (aux k i hki h).2

-- Rectangular fibers over a connected set give a connected union of grid
-- vertices when each member persists on a neighborhood.
private lemma connectedSetsAtMarkedClusters_aux_union (K : Set (𝓟₂)) (R : 𝓟₂ → GridPoint n → Prop)
    (hc : IsConnected K) (hne : ∀ x ∈ K, ∃ p, R x p)
    (ho : ∀ x p, R x p → ∀ᶠ y in 𝓝 x, R y p)
    (hr : ∀ x p q, R x p → R x q → ∀ z, (∀ b, coord₂ b z ∈
      uIcc (coord₂ b p) (coord₂ b q)) → R x z) :
    (grid n).connected {p | ∃ x ∈ K, R x p} Set.univ := by
  let S := {p | ∃ x ∈ K, R x p}
  have atx (x) (hx : x ∈ K) (p q) (hp : R x p) (hq : R x q) : gridWalk S p q := by
    have h1 := connectedSetsAtMarkedClusters_aux_straight S false p.2 p.1 q.1 (by
      intro t ht
      exact ⟨x,hx,hr x p q hp hq _ (by intro b; cases b <;> [exact ht; exact left_mem_uIcc])⟩)
    have h2 := connectedSetsAtMarkedClusters_aux_straight S true q.1 p.2 q.2 (by
      intro t ht
      exact ⟨x,hx,hr x p q hp hq _ (by intro b; cases b <;> [exact right_mem_uIcc; exact ht])⟩)
    exact h1.trans h2
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨p,hp⟩ := hne x hx
  refine ⟨⟨p,x,hx,hp⟩,fun p hp q hq ↦ ⟨hp,hq,?_⟩⟩
  obtain ⟨x,hx,hp⟩ := hp
  obtain ⟨y,hy,hq⟩ := hq
  let P (x y : 𝓟₂) := ∀ p q, R x p → R y q → gridWalk S p q
  apply hc.isPreconnected.induction₂' P _ _ hx hy p q hp hq
  · intro z hz
    obtain ⟨u,hu⟩ := hne z hz
    filter_upwards [self_mem_nhdsWithin,(ho z u hu).filter_mono nhdsWithin_le_nhds] with w hw hw'
    exact ⟨fun p q hp hq ↦ (atx z hz p u hp hu).trans (atx w hw u q hw' hq),
      fun p q hp hq ↦ (atx w hw p u hp hw').trans (atx z hz u q hu hq)⟩
  · intro x y z _ hy _ h g p q hp hq
    obtain ⟨u,hu⟩ := hne y hy
    exact (h _ _ hp hu).trans (g _ _ hu hq)

private def connectedSetsAtMarkedClusters_aux_pos (X : Bool → Fin (n+1) → ℝ) (p : GridPoint n) : 𝓟₂ :=
  (X false p.1, X true p.2)

local notation "gridPos" => connectedSetsAtMarkedClusters_aux_pos

private def connectedSetsAtMarkedClusters_aux_axis (k : ℕ) (f : Fin (n+1) → ℝ) :=
  Monotone f ∧ ∀ x : ℝ, |x| ≤ k → ∃ i : Fin n,
    f i.castSucc ≤ x ∧ x ≤ f i.succ ∧ f i.succ - f i.castSucc < meshSize k

private lemma connectedSetsAtMarkedClusters_aux_box (X : Bool → Fin (n+1) → ℝ) (p : GridPoint n) (x : 𝓟₂) (r : ℝ) :
    Dist.dist (gridPos X p) x < r ↔
      ∀ b, |X b (coord₂ b p) - coord₂ b x| < r := by
  simp [connectedSetsAtMarkedClusters_aux_pos,Prod.dist_eq,Real.dist_eq,max_lt_iff,Bool.forall_bool,
    connectedSetsAtMarkedClusters_aux_coord]

private lemma connectedSetsAtMarkedClusters_aux_dense {k : ℕ} {X : Bool → Fin (n+1) → ℝ}
    (hX : ∀ b, connectedSetsAtMarkedClusters_aux_axis k (X b))
    {x : 𝓟₂} (hx : Dist.dist x 0 ≤ k) (a : Bool) :
    ∃ p, Dist.dist (gridPos X p) x < meshSize k ∧
      ∀ i : Fin n, X a i.succ - X a i.castSucc < meshSize k →
      coord₂ a x ≤ X a i.succ → X a i.castSucc ≤ coord₂ a x →
      ∃ j, Dist.dist (gridPos X (mix₂ a i.castSucc j)) x < meshSize k ∧
        Dist.dist (gridPos X (mix₂ a i.succ j)) x < meshSize k := by
  simp only [Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,max_le_iff] at hx
  obtain ⟨u,h1,h2,h3⟩ := (hX false).2 x.1 hx.1
  obtain ⟨v,h4,h5,h6⟩ := (hX true).2 x.2 hx.2
  refine ⟨(u.castSucc,v.castSucc),?_,?_⟩
  · simp only [connectedSetsAtMarkedClusters_aux_pos,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]
    constructor <;> constructor <;> linarith
  intro i hi hi' hi''
  cases a
  · refine ⟨v.castSucc,?_⟩
    simp [connectedSetsAtMarkedClusters_aux_pos,connectedSetsAtMarkedClusters_aux_coord,
      connectedSetsAtMarkedClusters_aux_mix,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt] at *
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,
      ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩
  · refine ⟨u.castSucc,?_⟩
    simp [connectedSetsAtMarkedClusters_aux_pos,connectedSetsAtMarkedClusters_aux_coord,
      connectedSetsAtMarkedClusters_aux_mix,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt] at *
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,
      ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩

private def connectedSetsAtMarkedClusters_aux_split (H : Graph U E) (a : E → Bool) (c : E → Fin n)
    (v : U) (e : E) (p : GridPoint n) :=
  (v = H.tail e ∧ coord₂ (a e) p ≤ (c e).castSucc) ∨
  (v = H.head e ∧ (c e).succ ≤ coord₂ (a e) p)

private def connectedSetsAtMarkedClusters_aux_bracket (k : ℕ) (X : Bool → Fin (n+1) → ℝ) (a : Bool) (i : Fin n)
    (z : 𝓟₂) :=
  X a i.castSucc ≤ coord₂ a z ∧ coord₂ a z ≤ X a i.succ ∧
    X a i.succ - X a i.castSucc < meshSize k

private lemma connectedSetsAtMarkedClusters_aux_clamp {k : ℕ} {X : Bool → Fin (n+1) → ℝ}
    (hX : ∀ b, connectedSetsAtMarkedClusters_aux_axis k (X b))
    {a : Bool} {i : Fin n} {x z : 𝓟₂} (hx : Dist.dist x 0 ≤ k)
    (hi : connectedSetsAtMarkedClusters_aux_bracket k X a i z) :
    (coord₂ a x ≤ coord₂ a z → ∃ p, Dist.dist (gridPos X p) x < meshSize k ∧
      coord₂ a p ≤ i.castSucc) ∧
    (coord₂ a z ≤ coord₂ a x → ∃ p, Dist.dist (gridPos X p) x < meshSize k ∧
      i.succ ≤ coord₂ a p) := by
  obtain ⟨p,hp,h⟩ := connectedSetsAtMarkedClusters_aux_dense hX hx a
  constructor
  · intro hxz
    by_cases h' : coord₂ a p ≤ i.castSucc
    · exact ⟨p,hp,h'⟩
    have hle : i.castSucc ≤ coord₂ a p := le_of_not_ge h'
    by_cases he : X a i.castSucc ≤ coord₂ a x
    · obtain ⟨j,hj,_⟩ := h i hi.2.2 (hxz.trans hi.2.1) he
      exact ⟨_,hj,by cases a <;> simp [connectedSetsAtMarkedClusters_aux_mix,connectedSetsAtMarkedClusters_aux_coord]⟩
    have hm := (hX a).1 hle
    have hpp := (connectedSetsAtMarkedClusters_aux_box _ _ _ _).mp hp
    obtain ⟨u,v⟩ := p
    cases a
    · refine ⟨(i.castSucc,v),(connectedSetsAtMarkedClusters_aux_box _ _ _ _).mpr ?_,le_rfl⟩
      intro b; cases b
      · have hl := abs_lt.mp (hpp false)
        simp [connectedSetsAtMarkedClusters_aux_coord] at hm he hl ⊢
        exact abs_lt.mpr ⟨by linarith,by linarith⟩
      exact hpp true
    · refine ⟨(u,i.castSucc),(connectedSetsAtMarkedClusters_aux_box _ _ _ _).mpr ?_,le_rfl⟩
      intro b; cases b
      · exact hpp false
      have hl := abs_lt.mp (hpp true)
      simp [connectedSetsAtMarkedClusters_aux_coord] at hm he hl ⊢
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · intro hxz
    by_cases h' : i.succ ≤ coord₂ a p
    · exact ⟨p,hp,h'⟩
    have hle : coord₂ a p ≤ i.succ := le_of_not_ge h'
    by_cases he : coord₂ a x ≤ X a i.succ
    · obtain ⟨j,_,hj⟩ := h i hi.2.2 he (hi.1.trans hxz)
      exact ⟨_,hj,by cases a <;> simp [connectedSetsAtMarkedClusters_aux_mix,connectedSetsAtMarkedClusters_aux_coord]⟩
    have hm := (hX a).1 hle
    have hpp := (connectedSetsAtMarkedClusters_aux_box _ _ _ _).mp hp
    obtain ⟨u,v⟩ := p
    cases a
    · refine ⟨(i.succ,v),(connectedSetsAtMarkedClusters_aux_box _ _ _ _).mpr ?_,le_rfl⟩
      intro b; cases b
      · have hl := abs_lt.mp (hpp false)
        simp [connectedSetsAtMarkedClusters_aux_coord] at hm he hl ⊢
        exact abs_lt.mpr ⟨by linarith,by linarith⟩
      exact hpp true
    · refine ⟨(u,i.succ),(connectedSetsAtMarkedClusters_aux_box _ _ _ _).mpr ?_,le_rfl⟩
      intro b; cases b
      · exact hpp false
      have hl := abs_lt.mp (hpp true)
      simp [connectedSetsAtMarkedClusters_aux_coord] at hm he hl ⊢
      exact abs_lt.mpr ⟨by linarith,by linarith⟩

private def connectedSetsAtMarkedClusters_aux_owns (H : Graph U E) (a : E → Bool) (c : E → Fin n)
    (v : U) (p : GridPoint n) : U ⊕ E → Prop :=
  Sum.elim (fun u ↦ v = u) (fun e ↦ connectedSetsAtMarkedClusters_aux_split H a c v e p)

-- A fiber is an open box in the rescaled coordinates, clipped to one side
-- of the cut when its center is near an edge site.
private lemma connectedSetsAtMarkedClusters_aux_lift [Finite E] {q : U ⊕ E → 𝓟₂} {a : E → Bool}
    {T : Set (𝓟₂)} {k : ℕ} {K : U → Set (𝓟₂)} {δ : ℝ}
    (s : connectedSetsAtMarkedClusters_aux_Safe G q a T k K δ) (hn : ∀ e, G.tail e ≠ G.head e)
    (ht : range q ⊆ T) (hk : 0 < k)
    (X : Bool → Fin (n+1) → ℝ) (hX : ∀ b, connectedSetsAtMarkedClusters_aux_axis k (X b))
    (c : E → Fin n) (hc : ∀ e, connectedSetsAtMarkedClusters_aux_bracket k X (a e) (c e) (q (.inr e))) :
    ∃ B, Model (grid n) G B ∧ ∀ v p, gridPos X p ∈ T →
      (p ∈ B v ↔ ∃ i, gridPos X p = q i ∧ connectedSetsAtMarkedClusters_aux_owns G a c v p i) := by
  let R (v : U) (x : 𝓟₂) (p : GridPoint n) := Dist.dist (gridPos X p) x < meshSize k ∧
    ∀ e, Dist.dist x (q (.inr e)) ≤ δ → connectedSetsAtMarkedClusters_aux_split G a c v e p
  let B (v) := {p | ∃ x ∈ K v, R v x p}
  have ep : 0 < meshSize k := by unfold connectedSetsAtMarkedClusters_aux_eps; positivity
  have mv (v) : q (.inl v) ∈ K v := (s.sites _ _).mpr rfl
  have ml (e) : q (.inr e) ∈ K (G.tail e) := (s.sites _ _).mpr (.inl rfl)
  have inc (v x) (hx : x ∈ K v) (e) (he : Dist.dist x (q (.inr e)) ≤ δ) :
      v = G.tail e ∨ v = G.head e := by
    obtain ⟨i,hi,h⟩ := s.marks v x hx _ (ht (mem_range_self _)) he
    have eq := s.unique _ _ _ he (hi ▸ he : Dist.dist x (q i) ≤ δ)
    subst i
    exact h
  have atEdge (v e p) (h : connectedSetsAtMarkedClusters_aux_split G a c v e p)
      (hd : Dist.dist (gridPos X p) (q (.inr e)) < meshSize k) : p ∈ B v := by
    have h0 : Dist.dist (q (.inr e)) (q (.inr e)) ≤ δ := by simpa using s.pos.le
    refine ⟨q (.inr e),(s.sites _ _).mpr (h.imp And.left And.left),hd,fun i hi ↦ ?_⟩
    have eq := Sum.inr.inj (s.unique _ _ _ hi h0)
    exact eq.symm ▸ h
  have neR (v x) (hx : x ∈ K v) : ∃ p, R v x p := by
    by_cases h : ∃ e, Dist.dist x (q (.inr e)) ≤ δ
    · obtain ⟨e,he⟩ := h
      suffices ∃ p, Dist.dist (gridPos X p) x < meshSize k ∧ connectedSetsAtMarkedClusters_aux_split G a c v e p by
        obtain ⟨p,hp,hp'⟩ := this
        refine ⟨p,hp,fun i hi ↦ ?_⟩
        exact (Sum.inr.inj (s.unique _ _ _ hi he)).symm ▸ hp'
      have aux := connectedSetsAtMarkedClusters_aux_clamp hX (s.bounded v x hx) (hc e)
      rcases inc v x hx e he with rfl|rfl
      · obtain ⟨p,hp,hp'⟩ := aux.1 ((s.side e x he).1 hx)
        exact ⟨p,hp,.inl ⟨rfl,hp'⟩⟩
      obtain ⟨p,hp,hp'⟩ := aux.2 ((s.side e x he).2 hx)
      exact ⟨p,hp,.inr ⟨rfl,hp'⟩⟩
    obtain ⟨p,hp,_⟩ := connectedSetsAtMarkedClusters_aux_dense hX (s.bounded v x hx) false
    exact ⟨p,hp,fun i hi ↦ (h ⟨i,hi⟩).elim⟩
  have dis (v u p) (hv : p ∈ B v) (hu : p ∈ B u) : v = u := by
    by_contra h
    obtain ⟨x,hx,hpx,hx'⟩ := hv
    obtain ⟨y,hy,hpy,hy'⟩ := hu
    obtain ⟨e,hee,hff⟩ := s.close v u h x hx y hy (by
      linarith [dist_triangle_left x y (gridPos X p)])
    have hlt : (c e).castSucc < (c e).succ := Nat.lt_succ_self _
    rcases hx' e hee with ⟨rfl,h1⟩|⟨rfl,h1⟩ <;>
      rcases hy' e hff with ⟨rfl,h2⟩|⟨rfl,h2⟩
    · exact h rfl
    · exact hlt.not_ge (h2.trans h1)
    · exact hlt.not_ge (h1.trans h2)
    · exact h rfl
  refine ⟨B,⟨fun v u h ↦ disjoint_left.mpr fun _ hp hq ↦ h (dis v u _ hp hq),
    fun v ↦ ?_,fun e ↦ ?_⟩,fun v p hp ↦ ?_⟩
  · apply connectedSetsAtMarkedClusters_aux_union (K v) (R v) ⟨⟨_,mv v⟩,s.conn v⟩ (neR v)
    · rintro x p ⟨h,h'⟩
      have aux (e) : ∀ᶠ y in 𝓝 x, Dist.dist y (q (.inr e)) ≤ δ →
          connectedSetsAtMarkedClusters_aux_split G a c v e p := by
        by_cases he : Dist.dist x (q (.inr e)) ≤ δ
        · exact Eventually.of_forall fun _ _ ↦ h' _ he
        filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
          (lt_mem_nhds (lt_of_not_ge he))] with y hy hy'
        exact (hy'.not_gt hy).elim
      filter_upwards [eventually_all.mpr aux, (continuous_const.dist continuous_id).continuousAt.eventually
        (gt_mem_nhds h)] with y hy hy'
      exact ⟨hy',hy⟩
    · rintro x p r ⟨hp,hp'⟩ ⟨hr,hr'⟩ z hz
      constructor
      · apply (connectedSetsAtMarkedClusters_aux_box _ _ _ _).mpr
        intro b
        have hp := abs_lt.mp ((connectedSetsAtMarkedClusters_aux_box _ _ _ _).mp hp b)
        have hr := abs_lt.mp ((connectedSetsAtMarkedClusters_aux_box _ _ _ _).mp hr b)
        have hm := (hX b).1
        rw [abs_lt]
        rcases mem_uIcc.mp (hz b) with h|h <;> constructor <;> linarith [hm h.1,hm h.2]
      · intro e he
        have h := hz (a e)
        rcases hp' e he with ⟨rfl,hp⟩|⟨rfl,hp⟩ <;>
          rcases hr' e he with ⟨h',hr⟩|⟨h',hr⟩
        · exact .inl ⟨rfl,h.2.trans (sup_le hp hr)⟩
        · exact (hn e h').elim
        · exact (hn e h'.symm).elim
        · exact .inr ⟨rfl,(le_inf hp hr).trans h.1⟩
  · obtain ⟨_,_,hd⟩ := connectedSetsAtMarkedClusters_aux_dense hX (s.bounded _ _ (ml e)) (a e)
    obtain ⟨j,hl,hr⟩ := hd (c e) (hc e).2.2 (hc e).2.1 (hc e).1
    obtain ⟨f,hf⟩ := connectedSetsAtMarkedClusters_aux_step (a e) (c e) j
    have mix (b : Bool) (i j : Fin (n+1)) : coord₂ b (mix₂ b i j) = i := by
      cases b <;> rfl
    exact ⟨f,_,_,atEdge _ e _ (.inl ⟨rfl,(mix _ _ _).le⟩) hl,
      atEdge _ e _ (.inr ⟨rfl,(mix _ _ _).ge⟩) hr,hf⟩
  · constructor
    · rintro ⟨x,hx,h,h'⟩
      rw [dist_comm] at h
      obtain ⟨i,he,hi⟩ := s.marks _ _ hx _ hp (h.trans s.fine).le
      refine ⟨i,he,?_⟩
      cases i with
      | inl u => exact hi
      | inr e => exact h' e (by rw [← he]; exact (h.trans s.fine).le)
    · rintro ⟨u|e,he,hi⟩
      · change v = u at hi
        subst u
        refine ⟨_,mv v,by simpa [he] using ep,fun i h ↦ ?_⟩
        cases s.unique _ (.inl v) (.inr i) (by simpa using s.pos.le) h
      exact atEdge v e p hi (by simpa [he] using ep)

private def connectedSetsAtMarkedClusters_aux_ready (G : Graph U E) (T : Set (𝓟₂)) (k : ℕ) :=
  SimplePlane G → ∀ (q : U ⊕ E → 𝓟₂), Injective q → range q ⊆ T → ∀ a rev : E → Bool,
    ∀ {n : ℕ} (X : Bool → Fin (n+1) → ℝ), (∀ b, connectedSetsAtMarkedClusters_aux_axis k (X b)) →
      ∀ c : E → Fin n, (∀ e, connectedSetsAtMarkedClusters_aux_bracket k X (a e) (c e) (q (.inr e))) →
        ∃ B, Model (grid n) G B ∧ ∀ v p, gridPos X p ∈ T →
          (p ∈ B v ↔ ∃ i, gridPos X p = q i ∧ connectedSetsAtMarkedClusters_aux_owns (G.orient rev) a c v p i)

private lemma connectedSetsAtMarkedClusters_aux_eventual [Finite U] [Finite E]
    (G : Graph U E) (T : Set (𝓟₂)) (ht : T.Finite) :
    ∀ᶠ k in atTop, connectedSetsAtMarkedClusters_aux_ready G T k := by
  by_cases hg : SimplePlane G
  · let := ht.to_subtype
    have aux (q : U ⊕ E → T) (a rev : E → Bool) : ∀ᶠ k in atTop,
        Injective (Subtype.val ∘ q) →
          ∃ K δ, connectedSetsAtMarkedClusters_aux_Safe (G.orient rev) (Subtype.val ∘ q) a T k K δ := by
      by_cases h : Injective (Subtype.val ∘ q)
      · exact (connectedSetsAtMarkedClusters_aux_safe hg _ h a rev T ht).mono fun _ h' _ ↦ h'
      exact Eventually.of_forall fun _ hi ↦ (h hi).elim
    filter_upwards [eventually_gt_atTop 0,eventually_all.mpr fun q ↦
      eventually_all.mpr fun a ↦ eventually_all.mpr (aux q a)] with k hk hs
    intro _ q hq hT a rev n X hX c hc
    have hn (e) : (G.orient rev).tail e ≠ (G.orient rev).head e := by
      cases h : rev e <;> simp [Graph.orient,h,hg.1 e,(hg.1 e).symm]
    obtain ⟨K,δ,s⟩ := hs (fun i ↦ ⟨q i,hT (mem_range_self _)⟩) a rev hq
    obtain ⟨B,⟨hd,hb,he⟩,hm⟩ := connectedSetsAtMarkedClusters_aux_lift s hn hT hk X hX c hc
    refine ⟨B,⟨hd,hb,fun e ↦ ?_⟩,hm⟩
    obtain ⟨f,x,y,hx,hy,hf⟩ := he e
    cases h : rev e <;> simp [Graph.orient,h] at hx hy
    · exact ⟨f,x,y,hx,hy,hf⟩
    · exact ⟨f,y,x,hy,hx,hf.elim Or.inr Or.inl⟩
  exact Eventually.of_forall fun _ h ↦ (hg h).elim

private lemma connectedSetsAtMarkedClusters_aux_transfer {V F : Type} (u : V ≃ U) (e : F ≃ E)
    {T : Set (𝓟₂)} {k : ℕ}
    (h : connectedSetsAtMarkedClusters_aux_ready (⟨u.symm ∘ G.tail ∘ e,u.symm ∘ G.head ∘ e⟩ : Graph V F) T k) :
    connectedSetsAtMarkedClusters_aux_ready G T k := by
  let H : Graph V F := ⟨u.symm ∘ G.tail ∘ e,u.symm ∘ G.head ∘ e⟩
  intro hg q hq hT a rev n X hX c hc
  have hh : SimplePlane H := by
    obtain ⟨hn,hj,D,hp,he⟩ := hg
    have hn' (i) : H.tail i ≠ H.head i := u.symm.injective.ne (hn _)
    have hj' (i j) (h : H.joins j (H.tail i) (H.head i)) : i = j := by
      exact e.injective (hj _ _ (by simpa [H,Graph.joins] using h))
    let D' : Drawing H := {
      atV := u.toEmbedding.trans D.atV
      edge := D.edge ∘ e
      shape := fun i ↦ by
        rw [ite_eq_right (hn' i)]
        simpa [H,hn] using D.shape (e i)
      vertices := fun i v h ↦ by
        simpa [H,Equiv.eq_symm_apply] using D.vertices (e i) (u v) h
      intersections := by
        intro i j hij x hx
        obtain ⟨v,rfl⟩ := D.intersections _ _ (e.injective.ne hij) hx
        exact ⟨u.symm v,by simp⟩ }
    exact ⟨hn',hj',D',fun v ↦ hp (u v),fun i ↦ he (e i)⟩
  let f := Equiv.sumCongr u e
  obtain ⟨B,⟨hd,hb,he⟩,hm⟩ := h hh (q ∘ f) (hq.comp f.injective)
    ((range_comp_subset_range _ _).trans hT) (a ∘ e) (rev ∘ e) X hX (c ∘ e) (fun i ↦ hc (e i))
  refine ⟨B ∘ u.symm,⟨fun _ _ h ↦ hd (u.symm.injective.ne h),fun v ↦ hb _,fun i ↦ ?_⟩,
    fun v p hp ↦ ?_⟩
  · simpa only [comp_apply,Equiv.apply_symm_apply] using he (e.symm i)
  · simp only [comp_apply,hm _ _ hp]
    change (∃ i, gridPos X p = q (f i) ∧ connectedSetsAtMarkedClusters_aux_owns (H.orient (rev ∘ e)) (a ∘ e) (c ∘ e)
      (u.symm v) p i) ↔ _
    rw [← f.exists_congr_right]
    apply exists_congr
    rintro (i|i)
    · simp [f,connectedSetsAtMarkedClusters_aux_owns,Equiv.symm_apply_eq]
    · cases hr : rev (e i) <;>
        simp [f,connectedSetsAtMarkedClusters_aux_owns,connectedSetsAtMarkedClusters_aux_split,Graph.orient,H,hr]

-- There are finitely many graph, site and direction data up to relabeling.
private lemma connectedSetsAtMarkedClusters_aux_uniform (num : ℕ) (T : Set (𝓟₂)) (ht : T.Finite) :
    ∃ k : ℕ, 3*num < k ∧
      ∀ {U E : Type} [Fintype U] [Fintype E] (G : Graph U E), Fintype.card U ≤ num →
        Fintype.card E ≤ num → connectedSetsAtMarkedClusters_aux_ready G T k := by
  have h (u e : Fin (num+1)) (l r : Fin e → Fin u) :=
    connectedSetsAtMarkedClusters_aux_eventual (⟨l,r⟩ : Graph (Fin u) (Fin e)) T ht
  obtain ⟨k,hk',h⟩ := ((eventually_gt_atTop (3*num)).and
    (eventually_all.mpr fun u ↦ eventually_all.mpr fun e ↦
      eventually_all.mpr fun l ↦ eventually_all.mpr (h u e l))).exists
  refine ⟨k,hk',?_⟩
  intro U E _ _ G hu he
  apply connectedSetsAtMarkedClusters_aux_transfer (Fintype.equivFin U).symm (Fintype.equivFin E).symm
  exact h ⟨_,Nat.lt_succ_of_le hu⟩ ⟨_,Nat.lt_succ_of_le he⟩ _ _

-- Count starts of coordinate groups up to the given coordinate.
private def connectedSetsAtMarkedClusters_aux_starts (g : ℕ) (S : Set (Fin (n+1))) (x : Fin (n+1)) :=
  {b ∈ S | b ≤ x ∧ ∀ j ∈ S, j < b → j.val + g < b.val}

private def connectedSetsAtMarkedClusters_aux_rank (g : ℕ) (S : Set (Fin (n+1))) (x : Fin (n+1)) :=
  (connectedSetsAtMarkedClusters_aux_starts g S x).ncard

private lemma connectedSetsAtMarkedClusters_aux_mono (g : ℕ) (S : Set (Fin (n+1))) :
    Monotone (connectedSetsAtMarkedClusters_aux_starts g S) := fun _ _ h _ hb ↦ ⟨hb.1,hb.2.1.trans h,hb.2.2⟩

private lemma connectedSetsAtMarkedClusters_aux_group (g : ℕ) (S : Set (Fin (n+1))) {x y} (hx : x ∈ S) (hy : y ∈ S) :
    grouped g S x y ↔ connectedSetsAtMarkedClusters_aux_rank g S x = connectedSetsAtMarkedClusters_aux_rank g S y := by
  have step (x y : Fin (n+1)) (hx : x ∈ S) (h : Nat.dist x.val y.val ≤ g) :
      connectedSetsAtMarkedClusters_aux_starts g S y ⊆ connectedSetsAtMarkedClusters_aux_starts g S x := by
    intro b hb
    refine ⟨hb.1,?_,hb.2.2⟩
    by_contra! h'
    have h1 := hb.2.2 x hx h'
    have h2 : b.val ≤ y.val := hb.2.1
    unfold Nat.dist at h
    omega
  have back (x y : Fin (n+1)) (hx : x ∈ S) (hy : y ∈ S) (h : x ≤ y)
      (he : connectedSetsAtMarkedClusters_aux_rank g S x = connectedSetsAtMarkedClusters_aux_rank g S y) : grouped g S x y := by
    by_contra hn
    let D := {z ∈ S | x ≤ z ∧ ¬ grouped g S x z}
    obtain ⟨b,⟨hb,hxb,hb'⟩,hmin⟩ := Set.exists_min_image D Fin.val (toFinite _)
      ⟨y,hy,h,hn⟩
    have hlt : x < b := hxb.lt_of_ne fun he ↦ hb' (he ▸ Relation.ReflTransGen.refl)
    have hh : b ∈ connectedSetsAtMarkedClusters_aux_starts g S y := by
      refine ⟨hb,hmin y ⟨hy,h,hn⟩,fun j hj hjb ↦ ?_⟩
      by_contra! hj'
      apply hb'
      rcases le_total x j with hxj|hjx
      · have hg : grouped g S x j := by
          by_contra h
          exact hjb.not_ge (hmin j ⟨hj,hxj,h⟩)
        exact Relation.ReflTransGen.tail hg ⟨hj,hb,by
          change j.val < b.val at hjb
          unfold Nat.dist; omega⟩
      · exact Relation.ReflTransGen.single ⟨hx,hb,by
          change j.val ≤ x.val at hjx
          change x.val < b.val at hlt
          unfold Nat.dist; omega⟩
    exact he.not_lt (Set.ncard_lt_ncard ⟨connectedSetsAtMarkedClusters_aux_mono g S h,fun h ↦ hlt.not_ge (h hh).2.1⟩)
  constructor
  · intro hg
    clear hy
    induction hg with
    | refl => rfl
    | @tail y z _ h ih =>
      have e := Subset.antisymm (step z y h.2.1 (by rw [Nat.dist_comm]; exact h.2.2))
        (step y z h.1 h.2.2)
      exact ih.trans (congrArg Set.ncard e)
  intro he
  rcases le_total x y with h|h
  · exact back x y hx hy h he
  have hg := back y x hy hx h he.symm
  clear he h hx
  induction hg with
  | refl => exact .refl
  | tail _ h ih =>
    exact Relation.ReflTransGen.head ⟨h.2.1,h.1,by rw [Nat.dist_comm]; exact h.2.2⟩ ih

private def connectedSetsAtMarkedClusters_aux_gap (k : ℕ) := 4*k*k+4

local notation "groupGap" => connectedSetsAtMarkedClusters_aux_gap

-- Monotone extension by the upper envelope of ramps. Each prescribed
-- coordinate is attained exactly, with steps smaller than the mesh bound.
private lemma connectedSetsAtMarkedClusters_aux_scale {k num : ℕ} (hk : 4 ≤ k) (hnum : num < k)
    (S : Set (Fin (n+1))) (hs : S.ncard ≤ num)
    (hn : 2*groupGap k ≤ n) (hd : ∀ i ∈ S, groupGap k ≤ i.val ∧ i.val + groupGap k ≤ n) :
    ∃ f : Fin (n+1) → ℝ, connectedSetsAtMarkedClusters_aux_axis k f ∧
      (∀ i : Fin n, f i.succ - f i.castSucc < meshSize k) ∧
      ∀ i ∈ S, f i = connectedSetsAtMarkedClusters_aux_rank (groupGap k) S i := by
  let g := groupGap k
  have hg : 0 < g := by simp [g,connectedSetsAtMarkedClusters_aux_gap]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let r (i : Fin (n+1)) : ℝ := connectedSetsAtMarkedClusters_aux_rank g S i
  have hr (i) : 0 ≤ r i ∧ r i ≤ k := by
    have h : connectedSetsAtMarkedClusters_aux_rank g S i ≤ k :=
      (ncard_le_ncard (show connectedSetsAtMarkedClusters_aux_starts g S i ⊆ S
      from fun _ h ↦ h.1)).trans (hs.trans hnum.le)
    exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr h⟩
  let D : Set (Fin (n+1)) := insert 0 (insert (Fin.last n) S)
  let y (i : Fin (n+1)) : ℝ := if i = 0 then -k else if i = Fin.last n then k else r i
  have h0 : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro h
    have e := congrArg Fin.val h
    simp at e
    omega
  have y0 : y 0 = -k := by simp [y]
  have yn : y (Fin.last n) = k := by simp [y,h0.symm]
  have ys (i) (hi : i ∈ S) : y i = r i := by
    have h := hd i hi
    have hz : i ≠ 0 := by rintro rfl; simp at h; omega
    have hl : i ≠ Fin.last n := by rintro rfl; simp at h; omega
    simp [y,hz,hl]
  have yb (i) : -(k : ℝ) ≤ y i ∧ y i ≤ k := by
    unfold y
    split_ifs <;> constructor <;> linarith [hr i]
  have order (i j) (hi : i ∈ D) (hj : j ∈ D) (h : i ≤ j) :
      y i ≤ y j ∧ (y i = y j ∨ i.val + g ≤ j.val) := by
    rcases h.eq_or_lt with e|hlt
    · subst j; exact ⟨le_rfl,.inl rfl⟩
    rcases hi with rfl|rfl|hi
    · rw [y0]
      refine ⟨(yb j).1,.inr ?_⟩
      rcases hj with rfl|rfl|hj
      · exact (lt_irrefl _ hlt).elim
      · simp; omega
      simpa using (hd j hj).1
    · exact ((Fin.le_last j).not_gt hlt).elim
    rcases hj with rfl|rfl|hj
    · exact ((Fin.zero_le i).not_gt hlt).elim
    · rw [yn]
      exact ⟨(yb i).2,.inr (hd i hi).2⟩
    rw [ys _ hi,ys _ hj]
    refine ⟨Nat.cast_le.mpr (ncard_le_ncard (connectedSetsAtMarkedClusters_aux_mono g S h)),?_⟩
    by_cases h' : i.val + g ≤ j.val
    · exact .inr h'
    have he : grouped g S i j := Relation.ReflTransGen.single ⟨hi,hj,by
      change i.val < j.val at hlt
      unfold Nat.dist; omega⟩
    exact .inl (congrArg Nat.cast ((connectedSetsAtMarkedClusters_aux_group g S hi hj).mp he))
  let L (i j : Fin (n+1)) : ℝ :=
    y j - max ((j.val : ℝ) - i.val) 0 / (2*k)
  have best (i) := Set.exists_max_image D (L i) (toFinite _) ⟨0,mem_insert _ _⟩
  choose b hb hmax using best
  let f i := L i (b i)
  have F (i) (hi : i ∈ D) : f i = y i := by
    apply le_antisymm
    · change L i (b i) ≤ _
      generalize hbj : b i = j
      have hj : j ∈ D := hbj ▸ hb i
      have aux : L i j ≤ y j := sub_le_self _ (by positivity)
      rcases le_total i j with h|h
      · rcases (order i j hi hj h).2 with he|he
        · exact aux.trans he.ge
        have hgap : (i.val : ℝ) + (4*k*k+4) ≤ j.val := by
          unfold g connectedSetsAtMarkedClusters_aux_gap at he
          exact_mod_cast he
        have hh : 2*(k : ℝ) ≤ max ((j.val : ℝ) - i.val) 0 / (2*k) := by
          apply (le_div_iff₀ (by positivity)).mpr
          exact le_trans (by nlinarith : 2*(k : ℝ)*(2*k) ≤ j.val - (i.val : ℝ)) (le_max_left _ _)
        unfold L
        linarith [(yb i).1,(yb j).2]
      exact aux.trans (order _ _ hj hi h).1
    · simpa [f,L] using hmax i i hi
  have mono : Monotone f := by
    intro i j h
    refine le_trans ?_ (hmax j _ (hb i))
    have le : (i.val : ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from h)
    exact sub_le_sub_left (div_le_div_of_nonneg_right (max_le_max (sub_le_sub_left le _) le_rfl) (by positivity)) _
  have steps (i : Fin n) : f i.succ - f i.castSucc < meshSize k := by
    let j := b i.succ
    have h : L i.succ j - L i.castSucc j < meshSize k := by
      simp only [L,connectedSetsAtMarkedClusters_aux_eps,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
      have hmax : max ((j.val : ℝ) - i.val) 0 ≤ max ((j.val : ℝ) - (i.val+1)) 0 + 1 := by
        rw [max_le_iff]
        constructor <;> linarith [le_max_left ((j.val : ℝ) - (i.val+1)) 0,
          le_max_right ((j.val : ℝ) - (i.val+1)) 0]
      field_simp
      linarith
    exact lt_of_le_of_lt (sub_le_sub_left (hmax _ j (hb _)) _) h
  refine ⟨f,⟨mono,?_⟩,steps,fun i hi ↦ (F i (.inr (.inr hi))).trans (ys _ hi)⟩
  intro x hx
  have f0 : f 0 = -k := (F 0 (.inl rfl)).trans y0
  have fn : f (Fin.last n) = k := (F _ (.inr (.inl rfl))).trans yn
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  by_cases h : x = (k : ℝ)
  · subst x
    obtain _|n := n
    · omega
    exact ⟨Fin.last n,(mono (show (Fin.last n).castSucc ≤ Fin.last (n+1) from Fin.le_last _)).trans
      fn.le,fn.ge,steps _⟩
  let A := {i | f i ≤ x}
  obtain ⟨i,hi,hm⟩ := Set.exists_max_image A Fin.val (toFinite _)
    ⟨0,show f 0 ≤ x from f0.trans_le hx1⟩
  have hil : i.val < n := by
    by_contra! h'
    have he : i = Fin.last n := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.isLt) h')
    have : f i ≤ x := hi
    rw [he,fn] at this
    exact h (le_antisymm hx2 this)
  let j : Fin n := ⟨i.val,hil⟩
  refine ⟨j,hi,le_of_not_gt fun h' ↦ ?_,steps _⟩
  exact (Nat.not_succ_le_self _) (hm j.succ h'.le)

private def connectedSetsAtMarkedClusters_aux_lattice (num : ℕ) : Set (𝓟₂) :=
  range (fun p : GridPoint (3*num) ↦ ((p.1.val : ℝ),(p.2.val : ℝ)))

private lemma connectedSetsAtMarkedClusters_aux_tags [Fintype U] [Fintype E] {num g : ℕ} {M : Set (GridPoint n)}
    (hu : Fintype.card U ≤ num) (he : Fintype.card E ≤ num)
    (A : Assignment G g M) (P : GridPoint n → 𝓟₂)
    (hm : ∀ p ∈ M, P p ∈ connectedSetsAtMarkedClusters_aux_lattice num ∧ (P p).1 ≤ num)
    (hcl : ∀ D ∈ clusters g M, ∃ p ∈ M, D = {x ∈ M | P x = P p}) :
    ∃ q : U ⊕ E → 𝓟₂, Injective q ∧ range q ⊆ connectedSetsAtMarkedClusters_aux_lattice num ∧
      ∀ i p, p ∈ M → (P p = q i ↔ ∃ D, assignedCluster A.vertex A.edge i = some D ∧ p ∈ D) := by
  let j := Fintype.equivFin (U ⊕ E)
  let dummy (i) : 𝓟₂ := ((↑(num+1+(j i).val) : ℝ),0)
  have inj : Injective dummy := by
    intro i l h
    apply j.injective
    apply Fin.ext
    have hh := congrArg Prod.fst h
    simpa [dummy] using hh
  have high (i) : (num : ℝ) < (dummy i).1 := by
    change (num : ℝ) < ↑(num+1+(j i).val)
    exact_mod_cast (show num < num+1+(j i).val by omega)
  have tag (i) : ∃ z : 𝓟₂, z ∈ connectedSetsAtMarkedClusters_aux_lattice num ∧
      (assignedCluster A.vertex A.edge i = none → z = dummy i) ∧
      ∀ D, assignedCluster A.vertex A.edge i = some D →
        D = {p ∈ M | P p = z} ∧ z.1 ≤ num := by
    cases h : assignedCluster A.vertex A.edge i with
    | none =>
      have hj := (j i).isLt
      simp only [Fintype.card_sum] at hj
      have hb : num + 1 + (j i).val < 3*num+1 := by omega
      exact ⟨dummy i,⟨(⟨_,hb⟩,0),by simp [dummy]⟩,fun _ ↦ rfl,by simp⟩
    | some D =>
      obtain ⟨p,hp,hD⟩ := hcl D (A.valid _ _ h)
      exact ⟨P p,(hm p hp).1,by simp,by simpa using And.intro hD (hm p hp).2⟩
  choose q hq hnone hsome using tag
  refine ⟨q,?_,range_subset_iff.mpr hq,?_⟩
  · intro i l hil
    cases hi : assignedCluster A.vertex A.edge i <;>
      cases hl : assignedCluster A.vertex A.edge l
    · exact inj ((hnone i hi).symm.trans (hil.trans (hnone l hl)))
    · exfalso; exact (high i).not_ge (by rw [← hnone i hi,hil]; exact (hsome l _ hl).2)
    · exfalso; exact (high l).not_ge (by rw [← hnone l hl,← hil]; exact (hsome i _ hi).2)
    · apply A.distinct _ _ _ hi
      rw [hl,(hsome i _ hi).1,(hsome l _ hl).1,hil]
  · intro i p hp
    constructor
    · intro heq
      cases h : assignedCluster A.vertex A.edge i with
      | none => exact ((high i).not_ge (by rw [← hnone i h,← heq]; exact (hm _ hp).2)).elim
      | some D => exact ⟨D,rfl,by rw [(hsome i D h).1]; exact ⟨hp,heq⟩⟩
    rintro ⟨D,h,hD⟩
    rw [(hsome i D h).1] at hD
    exact hD.2

private lemma connectedSetsAtMarkedClusters_aux_cells {k num : ℕ} (hk : 4 ≤ k) (hnum : 3*num < k)
    (M : Set (GridPoint n)) (hn : 2*groupGap k ≤ n) (hm : M.ncard ≤ num)
    (hd : ∀ p ∈ M, deep (groupGap k) p) :
    ∃ X : Bool → Fin (n+1) → ℝ, (∀ b, connectedSetsAtMarkedClusters_aux_axis k (X b)) ∧
      (∀ b (i : Fin n), X b i.succ - X b i.castSucc < meshSize k) ∧
      (∀ p ∈ M, gridPos X p ∈ connectedSetsAtMarkedClusters_aux_lattice num ∧ (gridPos X p).1 ≤ num) ∧
      ∀ D ∈ clusters (groupGap k) M, ∃ p ∈ M, D = {x ∈ M | gridPos X x = gridPos X p} := by
  have h1 : (Prod.fst '' M).ncard ≤ num := (ncard_image_le (toFinite M)).trans hm
  have h2 : (Prod.snd '' M).ncard ≤ num := (ncard_image_le (toFinite M)).trans hm
  obtain ⟨f,hf,sf,rf⟩ := connectedSetsAtMarkedClusters_aux_scale hk (show num < k by omega) _ h1 hn (by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(hd p hp).1,(hd p hp).2.1⟩)
  obtain ⟨g,hg,sg,rg⟩ := connectedSetsAtMarkedClusters_aux_scale hk (show num < k by omega) _ h2 hn (by
    rintro _ ⟨p,hp,rfl⟩
    exact (hd p hp).2.2)
  let X (b : Bool) := if b then g else f
  refine ⟨X,by intro b; cases b; exact hf; exact hg,by intro b; cases b; exact sf; exact sg,?_,?_⟩
  · intro p hp
    have h₁ : connectedSetsAtMarkedClusters_aux_rank (groupGap k) (Prod.fst '' M) p.1 ≤ num :=
      (ncard_le_ncard (show connectedSetsAtMarkedClusters_aux_starts (groupGap k) (Prod.fst '' M) p.1 ⊆ Prod.fst '' M
        from fun _ h ↦ h.1)).trans h1
    have h₂ : connectedSetsAtMarkedClusters_aux_rank (groupGap k) (Prod.snd '' M) p.2 ≤ num :=
      (ncard_le_ncard (show connectedSetsAtMarkedClusters_aux_starts (groupGap k) (Prod.snd '' M) p.2 ⊆ Prod.snd '' M
        from fun _ h ↦ h.1)).trans h2
    change (f p.1,g p.2) ∈ connectedSetsAtMarkedClusters_aux_lattice num ∧ f p.1 ≤ num
    rw [rf _ (mem_image_of_mem _ hp),rg _ (mem_image_of_mem _ hp)]
    exact ⟨⟨(⟨_,Nat.lt_succ_of_le (h₁.trans (by omega))⟩,
      ⟨_,Nat.lt_succ_of_le (h₂.trans (by omega))⟩),rfl⟩,Nat.cast_le.mpr h₁⟩
  · rintro D ⟨p,hp,rfl⟩
    refine ⟨p,hp,?_⟩
    ext x
    simp only [mem_ofPred_eq]
    apply and_congr_right
    intro hx
    change _ ↔ (f x.1,g x.2) = (f p.1,g p.2)
    rw [Prod.mk.injEq,rf _ (mem_image_of_mem _ hp),rg _ (mem_image_of_mem _ hp),
      rf _ (mem_image_of_mem _ hx),rg _ (mem_image_of_mem _ hx),
      connectedSetsAtMarkedClusters_aux_group _ _ (mem_image_of_mem Prod.fst hp) (mem_image_of_mem Prod.fst hx),
      connectedSetsAtMarkedClusters_aux_group _ _ (mem_image_of_mem Prod.snd hp) (mem_image_of_mem Prod.snd hx)]
    simp [eq_comm]

private lemma connectedSetsAtMarkedClusters_aux_edge {g : ℕ} {M : Set (GridPoint n)} (A : Assignment G g M)
    {e : E} {x y} (h : A.edge e = some (x,y)) :
    assignedCluster A.vertex A.edge (.inr e) = some {x,y} ∧ x ∈ M ∧ y ∈ M := by
  have he : assignedCluster A.vertex A.edge (.inr e) = some {x,y} := by
    simp [assignedCluster,h]
  obtain ⟨p,hp,heq⟩ := A.valid _ _ he
  have hs : ({x,y} : Set _) ⊆ M := by rw [heq]; exact fun _ h ↦ h.1
  exact ⟨he,hs (by simp),hs (by simp)⟩

private lemma connectedSetsAtMarkedClusters_aux_cut {k : ℕ} {X : Bool → Fin (n+1) → ℝ}
    (hX : ∀ b, connectedSetsAtMarkedClusters_aux_axis k (X b)) (hs : ∀ b (i : Fin n),
      X b i.succ - X b i.castSucc < meshSize k)
    {a : Bool} {x y : GridPoint n} {z : 𝓟₂}
    (hx : gridPos X x = z) (h : coord₂ a x < coord₂ a y) :
    ∃ i : Fin n, connectedSetsAtMarkedClusters_aux_bracket k X a i z ∧
      coord₂ a x ≤ i.castSucc ∧ i.succ ≤ coord₂ a y := by
  have h1 : X a (coord₂ a x) = coord₂ a z := by rw [← hx]; cases a <;> rfl
  have lt : (coord₂ a x).val < n := lt_of_lt_of_le h (Fin.le_last _)
  let i : Fin n := ⟨_,lt⟩
  have hi : i.succ ≤ coord₂ a y := h
  exact ⟨i,⟨h1.le,h1.ge.trans ((hX a).1 (show coord₂ a x ≤ i.succ from Nat.le_succ _)),hs a i⟩,le_rfl,hi⟩

-- Choose which coordinate separates the two points and which endpoint is
-- on the lower side. Unassigned edges use a free site and an arbitrary axis.
private lemma connectedSetsAtMarkedClusters_aux_choose {g k num : ℕ} {M : Set (GridPoint n)} (A : Assignment G g M)
    {X : Bool → Fin (n+1) → ℝ}
    (hX : ∀ b, connectedSetsAtMarkedClusters_aux_axis k (X b))
    (hs : ∀ b (i : Fin n), X b i.succ - X b i.castSucc < meshSize k) (hk : 3*num < k)
    {q : U ⊕ E → 𝓟₂} (ht : range q ⊆ connectedSetsAtMarkedClusters_aux_lattice num)
    (hq : ∀ i p, p ∈ M → (gridPos X p = q i ↔
      ∃ D, assignedCluster A.vertex A.edge i = some D ∧ p ∈ D)) (e : E) :
    ∃ (a r : Bool) (i : Fin n), connectedSetsAtMarkedClusters_aux_bracket k X a i (q (.inr e)) ∧
      ∀ x y, A.edge e = some (x,y) →
        if r then coord₂ a y ≤ i.castSucc ∧ i.succ ≤ coord₂ a x
        else coord₂ a x ≤ i.castSucc ∧ i.succ ≤ coord₂ a y := by
  cases he : A.edge e with
  | none =>
    have hb : |coord₂ false (q (.inr e))| ≤ k := by
      obtain ⟨p,hp⟩ := ht (mem_range_self (.inr e))
      rw [← hp]
      change |(p.1.val : ℝ)| ≤ k
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr ((Nat.le_of_lt_succ p.1.isLt).trans hk.le)
    obtain ⟨i,h⟩ := (hX false).2 _ hb
    exact ⟨false,false,i,h,by simp⟩
  | some p =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hd,hx,hy⟩ := connectedSetsAtMarkedClusters_aux_edge A he
    have hx' := (hq _ x hx).mpr ⟨_,hd,by simp⟩
    have hy' := (hq _ y hy).mpr ⟨_,hd,by simp⟩
    have ha : ∃ a, coord₂ a x ≠ coord₂ a y := by
      by_contra! h
      exact A.two e _ he (Prod.ext (h false) (h true))
    obtain ⟨a,h⟩ := ha
    rcases lt_or_gt_of_ne h with hl|hl
    · obtain ⟨i,hb,hc⟩ := connectedSetsAtMarkedClusters_aux_cut hX hs hx' hl
      exact ⟨a,false,i,hb,by simpa using hc⟩
    obtain ⟨i,hb,hc⟩ := connectedSetsAtMarkedClusters_aux_cut hX hs hy' hl
    exact ⟨a,true,i,hb,by simpa using hc⟩

private lemma connectedSetsAtMarkedClusters_aux_finish {g : ℕ} {M : Set (GridPoint n)} (A : Assignment G g M)
    {X : Bool → Fin (n+1) → ℝ} {q : U ⊕ E → 𝓟₂} {a rev : E → Bool} {c : E → Fin n}
    (hq : ∀ i p, p ∈ M → (gridPos X p = q i ↔
      ∃ D, assignedCluster A.vertex A.edge i = some D ∧ p ∈ D))
    (hc : ∀ e x y, A.edge e = some (x,y) →
        if rev e then coord₂ (a e) y ≤ (c e).castSucc ∧ (c e).succ ≤ coord₂ (a e) x
        else coord₂ (a e) x ≤ (c e).castSucc ∧ (c e).succ ≤ coord₂ (a e) y)
    (B : U → Set (GridPoint n)) (hb : Model (grid n) G B)
    (hB : ∀ v p, p ∈ M → (p ∈ B v ↔ ∃ i, gridPos X p = q i ∧
      connectedSetsAtMarkedClusters_aux_owns (G.orient rev) a c v p i)) : ∀ v, B v ∩ M = A.points v := by
  have ends (e x y) (he : A.edge e = some (x,y)) :
      x ∈ B (G.tail e) ∩ M ∧ y ∈ B (G.head e) ∩ M := by
    obtain ⟨hd,hx,hy⟩ := connectedSetsAtMarkedClusters_aux_edge A he
    refine ⟨⟨(hB _ _ hx).mpr ⟨.inr e,(hq _ _ hx).mpr ⟨_,hd,by simp⟩,?_⟩,hx⟩,
      ⟨(hB _ _ hy).mpr ⟨.inr e,(hq _ _ hy).mpr ⟨_,hd,by simp⟩,?_⟩,hy⟩⟩ <;>
      have h := hc e x y he <;> cases h' : rev e <;>
      simp [h',connectedSetsAtMarkedClusters_aux_owns,connectedSetsAtMarkedClusters_aux_split,Graph.orient] at h ⊢ <;> tauto
  have uniq (v u p) (h : p ∈ B v) (h' : p ∈ B u) : u = v := by
    by_contra hn
    exact disjoint_left.mp (hb.1 hn) h' h
  intro v
  ext p
  constructor
  · rintro ⟨hp,hm⟩
    obtain ⟨i,hi,ho⟩ := (hB v p hm).mp hp
    obtain ⟨D,hd,hp'⟩ := (hq i p hm).mp hi
    cases i with
    | inl u =>
      change v = u at ho
      subst u
      exact .inl ⟨D,hd,hp'⟩
    | inr e =>
      cases he : A.edge e with
      | none => simp [assignedCluster,he] at hd
      | some xy =>
        obtain ⟨x,y⟩ := xy
        obtain ⟨hd',_,_⟩ := connectedSetsAtMarkedClusters_aux_edge A he
        have eq := Option.some.inj (hd.symm.trans hd')
        subst D
        refine .inr ⟨e,x,y,he,?_⟩
        rcases (show p = x ∨ p = y from hp') with rfl|rfl
        · exact .inl ⟨uniq _ _ _ hp (ends _ _ _ he).1.1,rfl⟩
        exact .inr ⟨uniq _ _ _ hp (ends _ _ _ he).2.1,rfl⟩
  · rintro (⟨D,hd,hp⟩|⟨e,x,y,he,h⟩)
    · obtain ⟨u,_,hu⟩ := A.valid (.inl v) D hd
      have hm : p ∈ M := by rw [hu] at hp; exact hp.1
      exact ⟨(hB _ _ hm).mpr ⟨.inl v,(hq _ _ hm).mpr ⟨D,hd,hp⟩,rfl⟩,hm⟩
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (ends e _ _ he).1
      exact (ends e _ _ he).2

/-- Lemma 8.3 (Connected sets at marked clusters). The grid contains disjoint
connected sets realizing the plane graph with exactly the prescribed marked points.
The grid side is n+1. -/
theorem connectedSetsAtMarkedClusters (num : ℕ) (hnum : 1 ≤ num) :
    ∃ gap dep : ℕ, 4 ≤ gap ∧ 4 ≤ dep ∧
      ∀ {n : ℕ} (marked : Set (GridPoint n)), 2*dep+1 ≤ n+1 → marked.ncard ≤ num →
      (∀ p ∈ marked, deep dep p) →
      ∀ {U E : Type} [Fintype U] [Fintype E] (Γ : Graph U E), SimplePlane Γ →
      Fintype.card U ≤ num → Fintype.card E ≤ num → ∀ A : Assignment Γ gap marked,
      ∃ B, Model (grid n) Γ B ∧ ∀ v, B v ∩ marked = A.points v := by
  let T := connectedSetsAtMarkedClusters_aux_lattice num
  have ht : T.Finite := finite_range _
  obtain ⟨k,hnum',h⟩ := connectedSetsAtMarkedClusters_aux_uniform num T ht
  have hk : 4 ≤ k := by omega
  have hg : 4 ≤ groupGap k := by unfold connectedSetsAtMarkedClusters_aux_gap; omega
  refine ⟨groupGap k,groupGap k,hg,hg,?_⟩
  intro n M hn hm hd U E _ _ Γ hΓ hu he A
  obtain ⟨X,hX,hs,hM,hcl⟩ := connectedSetsAtMarkedClusters_aux_cells hk hnum' M (by omega) hm hd
  obtain ⟨q,hi,hq,hp⟩ := connectedSetsAtMarkedClusters_aux_tags hu he A _ hM hcl
  choose a rev c hc hcut using connectedSetsAtMarkedClusters_aux_choose A hX hs hnum' hq hp
  obtain ⟨B,hb,hB⟩ := h Γ hu he hΓ q hi hq a rev X hX c hc
  exact ⟨B,hb,connectedSetsAtMarkedClusters_aux_finish A hp hcut B hb fun v p h ↦ hB v p (hM p h).1⟩

end GroupOptimization.DeltaModularIP.Disk
