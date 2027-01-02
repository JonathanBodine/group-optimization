import GroupOptimization.DeltaModularIP.Shared.ThreeRead.ThreeAuto
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ThreeTerminalsAndTheMinorSet.Result

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace threeTerminalsAndTheMinorSet_aux_signed

open Shared Shared.Gain Module
open threeTerminalsAndTheMinorSet_aux_parts

variable {n r : ℕ} {S : TUBlocks n} {C : Finset (Fin S.v)}

private def Ground (S : TUBlocks n) (u : Fin S.v) :=
  ∃ i, (S.Λ i).grounded ∧ ((S.Λ i).sign u).isSome

private abbrev Edge (S : TUBlocks n) := {e : S.Link // S.IsLink e}

private def Pair (u v : Fin S.v) (e : Edge S) (x : Fin S.v → ℤ) :=
  ∃ a b, S.linkGraph.σ e = -(a*b) ∧ x = signedUnit u a + signedUnit v b

private def Column (S : TUBlocks n) (C : Finset (Fin S.v)) (x : Fin S.v → ℤ) :=
  (∃ u ∈ C, Ground S u ∧ ∃ a, x = signedUnit u a) ∨
  ∃ u ∈ C, ∃ v ∈ C, ∃ e : Edge S, S.linkGraph.Joins e u v ∧ Pair u v e x

variable {Z : Type} {M : Matrix (Fin S.v) Z ℤ}

private structure Inc (S : TUBlocks n) (C : Finset (Fin S.v)) (M : Matrix (Fin S.v) Z ℤ) :
    Prop where
  columns : ∀ z, Column S C (M.col z)
  half : ∀ u ∈ C, Ground S u → ∃ z a, M.col z = signedUnit u a
  edge : ∀ u ∈ C, ∀ v ∈ C, ∀ e : Edge S, S.linkGraph.Joins e u v → ∃ z, Pair u v e (M.col z)

private lemma distinct {u v} {e : Edge S} (h : S.linkGraph.Joins e u v) : u ≠ v := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e.property.1.ne
  exact e.property.1.ne.symm

private lemma Inc.shapeAll (a : Inc S C M) (z : Z) : shape S id (M.col z) := by
  rcases a.columns z with ⟨u,_,_,a,h⟩|⟨u,_,v,_,e,he,b,c,h,g⟩
  · exact .inr (.inl ⟨u,a,h⟩)
  exact .inr (.inr ⟨u,v,b,c,distinct he,g,e,he,h⟩)

private lemma Inc.off (a : Inc S C M) {w} (hw : w ∉ C) (z : Z) : M w z = 0 := by
  change M.col z w = 0
  rcases a.columns z with ⟨u,hu,_,a,h⟩|⟨u,hu,v,hv,e,he,b,c,h,g⟩
  · rw [h]
    simp [signedUnit,show w ≠ u by rintro rfl; contradiction]
  rw [g]
  simp [signedUnit,show w ≠ u by rintro rfl; contradiction,
    show w ≠ v by rintro rfl; contradiction]

private lemma Inc.rowSpace (a : Inc S C M) {f : Fin r → Fin S.v} (onto : Set.range f = ↑C) :
    row (M.submatrix f id) = row M := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨f i,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  by_cases hu : u ∈ C
  · obtain ⟨i,rfl⟩ := (show u ∈ Set.range f by rw [onto]; exact hu)
    exact Submodule.subset_span ⟨i,rfl⟩
  have h : (overQ M).row u = 0 := by ext z; simp [overQ,Matrix.row,a.off hu]
  rw [h]
  exact Submodule.zero_mem _

/-- The signed determinant formula counts the unicyclic factors by binary
nullity. Each tree rooted at a half-edge contributes a unit. -/
private lemma Inc.mag (a : Inc S C M) {f : Fin r → Fin S.v} (inj : Function.Injective f)
    (k : Fin r → Z) (nz : Cap.magnitude (M.submatrix f id) k ≠ 0) :
    Cap.magnitude (M.submatrix f id) k = 2 ^ (r - (bin (M.submatrix f k)ᵀ).rank) := by
  have h : ((M.submatrix f k)ᵀ).det ≠ 0 := by
    rw [det_transpose]
    exact Int.natAbs_ne_zero.mp nz
  change (M.submatrix f k).det.natAbs = _
  rw [← det_transpose]
  exact ThreeRead.signedDet _ (fun i ↦ simple (subshape inj (a.shapeAll (k i)))) h

private lemma Inc.bound (a : Inc S C M) {f : Fin r → Fin S.v} (inj : Function.Injective f)
    (inside : ∀ i, f i ∈ C) (k : Fin r → Z) (nz : Cap.magnitude (M.submatrix f id) k ≠ 0) :
    r - (bin (M.submatrix f k)ᵀ).rank ≤ packing S C := by
  exact upper inj inside _ (fun i ↦ subshape inj (a.shapeAll (k i)))
    (by rw [det_transpose]; exact Int.natAbs_ne_zero.mp nz)

private def Sol {R : Type} [CommRing R] (M : Matrix (Fin S.v) Z ℤ) (z : Z)
    (x : Fin S.v → R) := (fun u ↦ (M u z : R)) ⬝ᵥ x = 0

private lemma unitDot {R : Type} [CommRing R] {v : ℕ} (u : Fin v) (a : ℤˣ) (x : Fin v → R) :
    (fun j ↦ (signedUnit u a j : R)) ⬝ᵥ x = ((a : ℤ) : R) * x u := by
  simp [signedUnit,dotProduct,ite_mul]

private lemma transport {R : Type} [CommRing R] {u v} {e : Edge S} {z : Z}
    (h : Pair u v e (M.col z)) (x : Fin S.v → R) :
    Sol M z x ↔ x v = ((S.linkGraph.σ e : ℤ) : R) * x u := by
  obtain ⟨a,b,sg,eq⟩ := h
  change (fun j ↦ (M.col z j : R)) ⬝ᵥ x = 0 ↔ _
  rw [eq,sg]
  simp only [Pi.add_apply, Int.cast_add]
  change ((fun j ↦ (signedUnit u a j : R)) + (fun j ↦ (signedUnit v b j : R))) ⬝ᵥ x = 0 ↔ _
  rw [add_dotProduct,unitDot,unitDot]
  rcases Int.units_eq_one_or a with rfl|rfl <;> rcases Int.units_eq_one_or b with rfl|rfl <;>
    simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,
      one_mul,neg_mul,mul_neg,neg_neg] <;> constructor <;> intro h <;>
    solve | linear_combination h | linear_combination -h

private lemma binary {u v} {e : Edge S} {z : Z} (h : Pair u v e (M.col z))
    (x : Fin S.v → ZMod 2) : Sol M z x ↔ x v = x u := by
  rw [transport h]
  rcases Int.units_eq_one_or (S.linkGraph.σ e) with h|h <;>
    simp [h,ZMod.neg_eq_self_mod_two]

private lemma single {R : Type} [CommRing R] {u} {z : Z} {a : ℤˣ}
    (h : M.col z = signedUnit u a) (x : Fin S.v → R) : Sol M z x ↔ x u = 0 := by
  change (fun j ↦ (M.col z j : R)) ⬝ᵥ x = 0 ↔ _
  rw [h,unitDot]
  rcases Int.units_eq_one_or a with rfl|rfl <;> simp

/-- One chosen column at every reached vertex. Over the integers the equations
force zero. Over the binary field solutions are parametrized by their values
at one anchor per initial cycle. -/
private def Forest (M : Matrix (Fin S.v) Z ℤ) (c : ℕ) (X : Finset (Fin S.v)) : Prop :=
  ∃ (k : ∀ u, u ∈ X → Z) (a : Fin c → Fin S.v)
      (paint : (Fin c → ZMod 2) → Fin S.v → ZMod 2),
    (∀ i, a i ∈ X) ∧ (∀ b i, paint b (a i) = b i) ∧
    (∀ x : Fin S.v → ℤ, (∀ u h, Sol M (k u h) x) → ∀ u ∈ X, x u = 0) ∧
    ∀ x : Fin S.v → ZMod 2, (∀ u h, Sol M (k u h) x) ↔
      ∀ u ∈ X, x u = paint (x ∘ a) u

variable {c : ℕ} {X : Finset (Fin S.v)}

private lemma root (a : Inc S C M) {u} (hu : u ∈ C) (hg : Ground S u) :
    Forest M 0 {u} := by
  obtain ⟨z,d,h⟩ := a.half u hu hg
  refine ⟨fun _ _ ↦ z,Fin.elim0,fun _ _ ↦ 0,fun i ↦ i.elim0,fun b i ↦ i.elim0,?_,?_⟩
  · intro x e
    simpa using (single h x).mp (e u (by simp))
  intro x
  simp [single h]

private lemma grow (a : Inc S C M) (sub : X ⊆ C) (forest : Forest M c X)
    {u w} (hu : u ∈ X) (hw : w ∈ C) (out : w ∉ X) (edge : adj S u w) :
    Forest M c (insert w X) := by
  obtain ⟨e,he⟩ := edge
  obtain ⟨z,hz⟩ := a.edge u (sub hu) w hw e he
  obtain ⟨k,b,p,hb,hp,hk,sol⟩ := forest
  let g := fun v (_ : v ∈ insert w X) ↦ if h : v ∈ X then k v h else z
  have old (v) (h : v ∈ X) : g v (Finset.mem_insert_of_mem h) = k v h :=
    dite_eq_left h
  have new : g w (Finset.mem_insert_self _ _) = z := dite_eq_right out
  let q := fun y v ↦ if v = w then p y u else p y v
  have same (y v) (h : v ∈ X) : q y v = p y v := ite_eq_right (by rintro rfl; contradiction)
  refine ⟨g,b,q,fun i ↦ Finset.mem_insert_of_mem (hb i),
    fun y i ↦ (same y _ (hb i)).trans (hp y i),?_,?_⟩
  · intro x h
    have keep := hk x fun v hv ↦ (old v hv) ▸ h v (Finset.mem_insert_of_mem hv)
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · have step := h _ (Finset.mem_insert_self _ _)
      rw [new,transport hz,keep u hu,mul_zero] at step
      exact step
    exact keep v hv
  intro x
  constructor
  · intro h
    have keep := (sol x).mp fun v hv ↦ (old v hv) ▸ h v (Finset.mem_insert_of_mem hv)
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · have step := h _ (Finset.mem_insert_self _ _)
      rw [new,binary hz] at step
      simpa [q] using step.trans (keep u hu)
    rw [same _ _ hv]
    exact keep v hv
  intro h v hv
  have keep (j) (hj : j ∈ X) := (h j (Finset.mem_insert_of_mem hj)).trans (same _ _ hj)
  rcases Finset.mem_insert.mp hv with rfl|hv
  · rw [new,binary hz,keep u hu]
    simpa [q] using h _ (Finset.mem_insert_self _ _)
  rw [old v hv]
  exact (sol x).mpr keep v hv

private lemma extend (a : Inc S C M) (hc : C ∈ components S)
    (sub : X ⊆ C) (ne : X.Nonempty) (forest : Forest M c X) : Forest M c C := by
  by_contra h
  let T := C.powerset.filter (fun Y ↦ X ⊆ Y ∧ Forest M c Y)
  have mem : X ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,Finset.Subset.refl _,forest⟩
  obtain ⟨Y,hy,largest⟩ := Finset.exists_max_image T Finset.card ⟨X,mem⟩
  obtain ⟨yc,xy,good⟩ := Finset.mem_filter.mp hy
  have subY := Finset.mem_powerset.mp yc
  obtain ⟨u,hu⟩ := ne
  have back : C ⊆ Y := by
    intro w hw
    have path := (part hc (sub hu) w).mp hw
    clear hw
    induction path with
    | refl => exact xy hu
    | @tail v w _ edge ih =>
      by_contra out
      have cw := (part hc (subY ih) w).mpr (.single edge)
      have m : insert w Y ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset cw subY),
          fun _ j ↦ Finset.mem_insert_of_mem (xy j),grow a subY good ih cw out edge⟩
      have l := largest _ m
      rw [Finset.card_insert_of_notMem out] at l
      omega
  exact h (Finset.Subset.antisymm subY back ▸ good)

open SignedGraph

private lemma next_val {l : ℕ} (i : Fin l) :
    (next i).val = if i.val + 1 = l then 0 else i.val + 1 := by
  unfold next
  dsimp
  split
  · rename_i h
    rw [h,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma next_inj {l : ℕ} : Function.Injective (@next l) := by
  intro i j h
  have he := congrArg Fin.val h
  rw [next_val,next_val] at he
  apply Fin.ext
  split_ifs at he <;> omega

private lemma around {l : ℕ} {R : Type} (x : Fin l → R) (hl : 0 < l)
    (same : ∀ i, x (next i) = x i) (i) : x i = x ⟨0,hl⟩ := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < l := by omega
    have e : next (⟨i,h⟩ : Fin l) = ⟨i+1,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    exact ((congrArg x e.symm).trans (same _)).trans (ih h)

private lemma cycleZero (W : S.linkGraph.Cycle) (neg : W.Unbalanced)
    (x : Fin S.v → ℤ)
    (step : ∀ i, x (W.vertex (next i)) = (S.linkGraph.σ (W.edge i) : ℤ) * x (W.vertex i)) :
    ∀ i, x (W.vertex i) = 0 := by
  let y := x ∘ W.vertex
  let π := Equiv.ofBijective (@next W.length) next_inj.bijective_of_finite
  have prod : (∏ i, y i) = -(∏ i, y i) := by
    calc
      _ = ∏ i, y (next i) := (Equiv.prod_comp π y).symm
      _ = (∏ i, (S.linkGraph.σ (W.edge i) : ℤ)) * (∏ i, y i) := by
        simp only [y,Function.comp_apply,step,Finset.prod_mul_distrib]
      _ = _ := by
        rw [← Units.coe_prod (fun i ↦ S.linkGraph.σ (W.edge i)),
          show ∏ i, S.linkGraph.σ (W.edge i) = -1 from neg]
        simp
  have zero : (∏ i, y i) = 0 := by omega
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp zero
  have eq := around (fun i ↦ (y i).natAbs) W.positive (by
    intro i
    dsimp [y]
    rw [step,Int.natAbs_mul]
    simp)
  intro i
  have a := (eq i).trans (eq j).symm
  rw [hj] at a
  exact Int.natAbs_eq_zero.mp a

private lemma cycles (a : Inc S C M) (hc : C ∈ components S)
    (pos : 0 < c) (le : c ≤ packing S C) : Forest M c C := by
  obtain ⟨W,neg,dis⟩ := pick le
  let F := Σ i, Fin (W i).length
  let v : F → Fin S.v := fun j ↦ (W j.1).vertex j.2
  have inj : Function.Injective v := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have same : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (dis ne) (Set.mem_range_self x) ⟨y,eq.symm⟩
    subst j
    exact congrArg (Sigma.mk i) ((W i).vertex.injective eq)
  let : Nonempty F := ⟨⟨⟨0,pos⟩,⟨0,(W _).positive⟩⟩⟩
  let g := Function.invFun v
  have inv : ∀ j, g (v j) = j := Function.leftInverse_invFun inj
  let X := Finset.univ.image v
  have mem (j) : v j ∈ X := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have all (j) : v j ∈ C := (neg j.1).2 (Set.mem_range_self _)
  have sub : X ⊆ C := by
    intro u hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    exact all j
  let b := fun i ↦ v ⟨i,⟨0,(W i).positive⟩⟩
  have start (i) : b i ∈ X := mem _
  choose k pair using fun i j ↦ a.edge _ (all ⟨i,j⟩) _ (all ⟨i,next j⟩)
    _ ((W i).follows j)
  let t : F → Z := fun j ↦ k j.1 j.2
  let p := fun (y : Fin c → ZMod 2) u ↦ y (g u).1
  refine extend a hc sub ⟨_,start ⟨0,pos⟩⟩
    ⟨fun u _ ↦ t (g u),b,p,start,fun y i ↦ by simp [p,b,inv],?_,?_⟩
  · intro x h u hu
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hu
    refine cycleZero (W i) (neg i).1 x ?_ j
    intro l
    have hh := h _ (mem ⟨i,l⟩)
    simp only [inv] at hh
    simpa using (transport (pair i l) x).mp hh
  intro x
  constructor
  · intro h u hu
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hu
    unfold p
    rw [inv]
    apply around (x ∘ (W i).vertex) (W i).positive _ j
    intro l
    have hh := h _ (mem ⟨i,l⟩)
    simp only [inv] at hh
    exact (binary (pair i l) x).mp hh
  intro h u hu
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hu
  simp only [inv]
  apply (binary (pair i j) x).mpr
  have eq (l : Fin (W i).length) : x (v ⟨i,l⟩) = x (b i) := by
    simpa only [p,inv,Function.comp_apply] using h _ (mem ⟨i,l⟩)
  exact (eq _).trans (eq j).symm

private abbrev idx (C : Finset (Fin S.v)) : Fin C.card ↪ Fin S.v :=
  (C.orderEmbOfFin rfl).toEmbedding

private lemma idx_mem (i : Fin C.card) : idx C i ∈ C := C.orderEmbOfFin_mem _ _

private lemma idx_range (C : Finset (Fin S.v)) : Set.range (idx C) = (↑C : Set (Fin S.v)) := by
  ext u
  exact ⟨by rintro ⟨i,rfl⟩; exact idx_mem _, fun h ↦
    ⟨(C.orderIsoOfFin rfl).symm ⟨u,h⟩, congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply _)⟩⟩

private def pad {R : Type} [Zero R] (C : Finset (Fin S.v)) (x : Fin C.card → R) :=
  fun u ↦ if h : u ∈ C then x ((C.orderIsoOfFin rfl).symm ⟨u,h⟩) else 0

private lemma pad_idx {R : Type} [Zero R] (x : Fin C.card → R) (i) :
    pad C x (idx C i) = x i := by
  rw [pad,dite_eq_left (idx_mem _)]
  exact congrArg x ((C.orderIsoOfFin rfl).symm_apply_apply i)

private lemma pad_back {R : Type} [Zero R] (x : Fin S.v → R) {u} (hu : u ∈ C) :
    pad C (x ∘ idx C) u = x u := by
  rw [pad,dite_eq_left hu]
  exact congrArg (x ∘ Subtype.val) ((C.orderIsoOfFin rfl).apply_symm_apply ⟨u,hu⟩)

private lemma pad_sol {R : Type} [CommRing R] (x : Fin C.card → R) (z : Z) :
    Sol M z (pad C x) ↔ (fun i ↦ (M (idx C i) z : R)) ⬝ᵥ x = 0 := by
  unfold Sol dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ C) (by
    intro u _ hu
    simp [pad,hu])]
  rw [← Finset.sum_attach,← Finset.univ_eq_attach]
  rw [← Equiv.sum_comp (C.orderIsoOfFin rfl).toEquiv]
  have eq (i : Fin C.card) := pad_idx (C := C) x i
  change (∑ i, (M (idx C i) z : R) * pad C x (idx C i)) = 0 ↔ _
  simp only [eq]

/-- Read the determinant from the anchor parametrization. Each initial cycle
gives one independent binary value, and attaching a leaf preserves nullity. -/
private lemma attain (a : Inc S C M) (forest : Forest M c C) :
    ∃ k, Cap.magnitude (M.submatrix (idx C) id) k = 2^c := by
  obtain ⟨t,b,p,hb,hp,zero,sol⟩ := forest
  let k := fun i ↦ t (idx C i) (idx_mem i)
  let A := (M.submatrix (idx C) k)ᵀ
  have test {R : Type} [CommRing R] (x : Fin C.card → R) :
      (A.map (Int.castRingHom R)) *ᵥ x = 0 ↔ ∀ u h, Sol M (t u h) (pad C x) := by
    constructor
    · intro h u hu
      obtain ⟨i,rfl⟩ := (show u ∈ Set.range (idx C) by rw [idx_range]; exact hu)
      exact (pad_sol x _).mpr (congrFun h i)
    intro h
    funext i
    exact (pad_sol x _).mp (h _ (idx_mem i))
  have nz : A.det ≠ 0 := by
    intro bad
    obtain ⟨x,hx,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
    have eq : A.map (Int.castRingHom ℤ) = A := by ext; simp
    have van := zero _ ((test x).mp (by rw [eq]; exact h))
    exact hx (funext fun i ↦ (pad_idx x i).symm.trans (van _ (idx_mem i)))
  have iff (x : Fin C.card → ZMod 2) : x ∈ nullSpace A ↔
      ∀ u ∈ C, pad C x u = p (pad C x ∘ b) u :=
    LinearMap.mem_ker.trans ((test x).trans (sol _))
  let g := fun i ↦ (C.orderIsoOfFin rfl).symm ⟨b i,hb i⟩
  let L : nullSpace A →ₗ[ZMod 2] (Fin c → ZMod 2) := (read (ZMod 2) g).comp (nullSpace A).subtype
  have val (x : nullSpace A) : L x = pad C x.val ∘ b := by
    ext i
    exact (dite_eq_left (hb i) : pad C x.val (b i) = _).symm
  have bij : Function.Bijective L := by
    constructor
    · intro x y h
      rw [val,val] at h
      apply Subtype.ext
      funext i
      have e := (iff _).mp x.property _ (idx_mem i)
      rw [h,← (iff _).mp y.property _ (idx_mem i),pad_idx,pad_idx] at e
      exact e
    intro y
    let x := p y ∘ idx C
    have back : pad C x ∘ b = y := funext fun i ↦
      (pad_back (p y) (hb i)).trans (hp y i)
    have mem : x ∈ nullSpace A := (iff x).mpr (by rw [back]; exact fun u hu ↦ pad_back _ hu)
    exact ⟨⟨x,mem⟩,(val _).trans back⟩
  have dim := (LinearEquiv.ofBijective L bij).finrank_eq
  rw [finrank_pi,Fintype.card_fin] at dim
  have rk := (bin A).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at rk
  change (bin A).rank + finrank (ZMod 2) (nullSpace A) = C.card at rk
  have mag : Cap.magnitude (M.submatrix (idx C) id) k ≠ 0 := by
    unfold A at nz
    rw [det_transpose] at nz
    exact Int.natAbs_ne_zero.mpr nz
  refine ⟨k,(a.mag (idx C).injective k mag).trans ?_⟩
  change 2 ^ (C.card - (bin A).rank) = _
  rw [dim] at rk
  rw [show C.card - (bin A).rank = c by omega]

private lemma no_zero (a : Inc S C M) (ne : C.Nonempty)
    (free : ¬ ∃ u ∈ C, Ground S u) (k : Fin C.card → Z) :
    0 < C.card - (bin (M.submatrix (idx C) k)ᵀ).rank := by
  let A := (M.submatrix (idx C) k)ᵀ
  let x : Fin C.card → ZMod 2 := fun _ ↦ 1
  have mem : x ∈ nullSpace A := by
    apply LinearMap.mem_ker.mpr
    funext i
    apply (pad_sol x (k i)).mp
    rcases a.columns (k i) with ⟨u,h,g,_⟩|⟨u,h,v,h',e,_,pair⟩
    · exact (free ⟨u,h,g⟩).elim
    rw [binary pair]
    simp [pad,x,h,h']
  have non : (⟨x,mem⟩ : nullSpace A) ≠ 0 := by
    intro h
    have e := congrFun (congrArg Subtype.val h) ⟨0,Finset.card_pos.mpr ne⟩
    exact one_ne_zero (α := ZMod 2) e
  have pos : 0 < finrank (ZMod 2) (nullSpace A) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,non⟩
  have rk := (bin A).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at rk
  change (bin A).rank + finrank (ZMod 2) (nullSpace A) = C.card at rk
  change 0 < C.card - (bin A).rank
  omega

open threeTerminalsAndTheMinorSet_aux_product (Powers)

/-- Divide the raw interval of powers by its smallest element, the content. -/
private lemma normalize [Fintype Z] {A : Matrix (Fin r) Z ℤ} {U : RationalSpace Z}
    (pres : Cap.Presents A U) {l q : ℕ} (le : l ≤ q)
    (upper : ∀ k, Cap.magnitude A k ≠ 0 → ∃ d, l ≤ d ∧ d ≤ q ∧ Cap.magnitude A k = 2^d)
    (lower : ∀ d, l ≤ d → d ≤ q → ∃ k, Cap.magnitude A k = 2^d) :
    Powers U (q-l) := by
  obtain ⟨k,hk⟩ := lower l le_rfl le
  have gcd : Cap.content A = 2^l := by
    apply Nat.dvd_antisymm
    · rw [← hk]; exact Cap.content_dvd _ _
    apply Finset.dvd_gcd
    intro i _
    by_cases h : Cap.magnitude A i = 0
    · rw [h]; exact dvd_zero _
    obtain ⟨j,hj,_,eq⟩ := upper i h
    rw [eq]
    exact pow_dvd_pow 2 hj
  have val (i) : 2^l * Cap.normalized A i = Cap.magnitude A i :=
    gcd ▸ Cap.content_mul_normalized A i
  unfold Powers
  rw [spectrum_eq,pres.spectrum_eq]
  ext d
  constructor
  · rintro ⟨ne,i,rfl⟩
    obtain ⟨j,hj,hq,eq⟩ := upper i ((Cap.normalized_ne_zero_iff A i).mp ne)
    refine ⟨j-l,Nat.sub_le_sub_right hq l,mul_left_cancel₀ (show 2^l ≠ (0 : ℕ) by positivity) ?_⟩
    rw [val,eq,← pow_add,Nat.add_sub_of_le hj]
  rintro ⟨j,hj,rfl⟩
  obtain ⟨i,hi⟩ := lower (l+j) (by omega) (by omega)
  refine ⟨by positivity,i,mul_left_cancel₀ (show 2^l ≠ (0 : ℕ) by positivity) ?_⟩
  rw [val,hi,pow_add]

private lemma trivial_pack [Fintype Z] (a : Inc S C M) (h : packing S C = 0) :
    Powers (row M) (exponent S C) := by
  obtain ⟨r,f,pres⟩ := Cap.exists_presentation_submatrix (M.submatrix (idx C) id)
  let g := idx C ∘ f
  have pg : Cap.Presents (M.submatrix g id) (row M) :=
    ⟨pres.1,pres.2.trans (a.rowSpace (idx_range C))⟩
  have one (k) (nz : Cap.magnitude (M.submatrix g id) k ≠ 0) :
      Cap.magnitude (M.submatrix g id) k = 2^0 := by
    have inj : Function.Injective g := (idx C).injective.comp f.injective
    have e := a.bound inj (fun i ↦ idx_mem _) k nz
    rw [h] at e
    rw [a.mag inj k nz,Nat.eq_zero_of_le_zero e]
  have eq : exponent S C = 0 := by simp [exponent,h]
  rw [eq]
  refine normalize pg (le_refl 0) (fun k nz ↦ ⟨_,le_rfl,le_rfl,one k nz⟩) ?_
  intro d _ hd
  obtain ⟨k,nz⟩ := pg.exists_ne_zero
  rw [Nat.eq_zero_of_le_zero hd]
  exact ⟨_,one k nz⟩

private lemma full [Fintype Z] (a : Inc S C M) {c} (forest : Forest M c C) :
    Cap.Presents (M.submatrix (idx C) id) (row M) := by
  refine ⟨?_,a.rowSpace (idx_range C)⟩
  let T := M.submatrix (idx C) id
  obtain ⟨k,hk⟩ := attain a forest
  have nz : (T.submatrix id k).det ≠ 0 :=
    Int.natAbs_ne_zero.mp (show Cap.magnitude T k ≠ 0 by rw [show Cap.magnitude T k = _ from hk]; positivity)
  apply (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ T)ᵀ).mpr
  refine ⟨k,?_⟩
  rw [← transpose_submatrix,det_transpose]
  change (overQ (T.submatrix id k)).det ≠ 0
  have e := (Int.castRingHom ℚ).map_det (T.submatrix id k)
  exact e.symm.trans_ne (show (Int.castRingHom ℚ) (T.submatrix id k).det ≠ 0 by simpa using nz)

private lemma interval [Fintype Z] (a : Inc S C M) (hc : C ∈ components S) :
    Powers (row M) (exponent S C) := by
  by_cases h : packing S C = 0
  · exact trivial_pack a h
  have pos : 0 < packing S C := Nat.pos_of_ne_zero h
  have pres := full a (cycles a hc pos le_rfl)
  have ne : C.Nonempty := by
    obtain ⟨u,_,eq⟩ := Finset.mem_image.mp hc
    subst C
    exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩⟩
  let l := if 0 < packing S C ∧ ¬ ∃ u ∈ C, Ground S u then 1 else 0
  have le : l ≤ packing S C := by unfold l; split <;> omega
  have eq : exponent S C = packing S C - l := by
    by_cases g : ∃ u ∈ C, Ground S u <;> unfold Ground at g <;>
      simp only [exponent,l,Ground,g,not_true_eq_false,not_false_eq_true,
        and_false,and_true,ite_false,ite_eq_left pos]
  rw [eq]
  apply normalize pres le
  · intro k nz
    refine ⟨_,?_,a.bound (idx C).injective idx_mem k nz,a.mag (idx C).injective k nz⟩
    unfold l
    split
    · rename_i cond
      exact no_zero a ne cond.2 k
    exact Nat.zero_le _
  intro d ld dq
  by_cases hd : d = 0
  · subst d
    have grounded : ∃ u ∈ C, Ground S u := by
      by_contra no
      simp [l,pos,no] at ld
    obtain ⟨u,hu,g⟩ := grounded
    exact attain a (extend a hc (Finset.singleton_subset_iff.mpr hu)
      (Finset.singleton_nonempty u) (root a hu g))
  exact attain a (cycles a hc (Nat.pos_of_ne_zero hd) dq)

end threeTerminalsAndTheMinorSet_aux_signed

namespace threeTerminalsAndTheMinorSet_aux_incidence

open Approx
open threeTerminalsAndTheMinorSet_aux_signed threeTerminalsAndTheMinorSet_aux_parts
open threeTerminalsAndTheMinorSet_aux_substitution
open threeTerminalsAndTheMinorSet_aux_local (block)
open threeTerminalsAndTheMinorSet_aux_product (Powers)

variable {n v r : ℕ} {S : TUBlocks n} {C : Finset (Fin S.v)}
    {D : ∀ i, Description S i}

private lemma pairOfColumn (a : Fin (r+1) → Fin v → ℤ) (hr : r ≤ 2) (k : Fin (portCount r)) :
    ∃ i j, i < j ∧ (differences a * J r).col k = a i - a j := by
  let i : Fin (r+1) := ⟨if k.val = 2 then 0 else k.val,by
    have h := k.isLt; unfold portCount at h; split_ifs at * <;> omega⟩
  let j : Fin (r+1) := ⟨if k.val = 2 then 2 else k.val+1,by
    have h := k.isLt; unfold portCount at h; split_ifs at * <;> omega⟩
  refine ⟨i,j,by rw [Fin.lt_def]; dsimp [i,j]; split <;> omega,?_⟩
  funext u
  change (differences a * Approx.J r) u k = a i u - a j u
  rw [Matrix.mul_apply]
  dsimp only [i,j]
  clear i j
  obtain ⟨t,ht⟩ := k
  have bound : t ≤ 2 := by unfold portCount at ht; split at ht <;> omega
  interval_cases r <;> interval_cases t <;> norm_num [portCount] at ht
  all_goals simp [Approx.J,differences,Fin.sum_univ_two]
  ring

private lemma columnOfPair (a : Fin (r+1) → Fin v → ℤ) (hr : r ≤ 2)
    {i j} (lt : i < j) : ∃ k, (differences a * J r).col k = a i - a j := by
  obtain ⟨k,h⟩ := threeTerminalsAndTheMinorSet_aux_charts.columns a hr lt
  refine ⟨k,?_⟩
  funext u
  have e := congrFun h u
  apply Int.cast_injective (α := ℚ)
  change (((differences a * Approx.J r) u k : ℤ) : ℚ) = ((a i u - a j u : ℤ) : ℚ)
  rw [Matrix.mul_apply]
  simpa [Matrix.col,overQ,mulVec,dotProduct] using e

private lemma entries (good : ∀ i, (D i).Valid) (i : I C) :
    Function.Injective (D i).B.a ∧ Set.range (D i).B.a = (S.Λ i).entries := by
  have e := (good i).1.2.1
  split at e
  · obtain ⟨u,_,h⟩ := i.property
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp h
    have mem : signedUnit u a ∈ (S.Λ i).entries := .inr ⟨u,a,ha,rfl⟩
    exact False.elim (Set.notMem_empty _ (e.1 ▸ mem))
  exact e

private lemma diff (good : ∀ i, (D i).Valid) (i : I C)
    {x y} (hx : x ∈ (S.Λ i).entries) (hy : y ∈ (S.Λ i).entries) (ne : x ≠ y) :
    ∃ z, (N D C).col z = x-y ∨ (N D C).col z = y-x := by
  rw [← (entries good i).2] at hx hy
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rcases lt_or_gt_of_ne (show u ≠ v by rintro rfl; contradiction) with h|h
  · obtain ⟨k,hk⟩ := columnOfPair (D i).B.a (good i).1.1 h
    exact ⟨.inl ⟨i,k⟩,.inl ((blockN D C i k).trans hk)⟩
  obtain ⟨k,hk⟩ := columnOfPair (D i).B.a (good i).1.1 h
  exact ⟨.inl ⟨i,k⟩,.inr ((blockN D C i k).trans hk)⟩

private lemma negUnit (u : Fin v) (a : ℤˣ) : -signedUnit u a = signedUnit u (-a) := by
  ext w
  simp [signedUnit]
  split <;> simp

private lemma columns (good : ∀ i, (D i).Valid) (hc : C ∈ components S)
    (z : Z D C) : Column S C ((N D C).col z) := by
  obtain ⟨i,t⟩|e := z
  · obtain ⟨u,v,lt,col⟩ := pairOfColumn (D i).B.a (good i).1.1 t
    rw [(blockN D C i t).trans col]
    have en := entries good i
    have mem (u) : (D i).B.a u ∈ (S.Λ i).entries := en.2 ▸ Set.mem_range_self u
    have ne := en.1.ne lt.ne
    have inC {w a} (h : (S.Λ i).sign w = some a) : w ∈ C :=
      within hc i.property (Option.isSome_iff_exists.mpr ⟨a,h⟩)
    rcases mem u with ⟨g,h⟩|⟨w,a,ha,h⟩ <;> rcases mem v with ⟨g',h'⟩|⟨w',b,hb,h'⟩
    · exact (ne (h.trans h'.symm)).elim
    · refine .inl ⟨w',inC hb,⟨i,g,Option.isSome_iff_exists.mpr ⟨b,hb⟩⟩,-b,?_⟩
      rw [h,h',zero_sub,negUnit]
    · refine .inl ⟨w,inC ha,⟨i,g',Option.isSome_iff_exists.mpr ⟨a,ha⟩⟩,a,?_⟩
      rw [h,h',sub_zero]
    have neq : w ≠ w' := by
      rintro rfl
      obtain rfl := Option.some.inj (ha.symm.trans hb)
      exact ne (h.trans h'.symm)
    obtain ⟨e,he,sign⟩ := link ha hb neq
    refine .inr ⟨w,inC ha,w',inC hb,e,he,a,-b,by simp [sign],?_⟩
    rw [h,h',sub_eq_add_neg,negUnit]
  exact e.elim

private lemma realize (good : ∀ i, (D i).Valid) (sys : System S)
    (e : Edge S) (hu : e.val.u ∈ C) :
    ∃ z, Pair e.val.u e.val.w e ((N D C).col z) := by
  obtain ⟨i,h₁,h₂⟩ : ∃ i, (S.Λ i).sign e.val.u = some e.val.a ∧
      (S.Λ i).sign e.val.w = some (-e.val.b) := by
    have h := e.property.2
    cases eq : e.val.source with
    | inl i =>
      rw [eq] at h
      exact ⟨i,h⟩
    | inr j =>
      rw [eq] at h
      obtain ⟨i,hi⟩ := sys.2.1 j
      exact (h.1 i hi).elim
  let j : I C := ⟨i,e.val.u,hu,Option.isSome_iff_exists.mpr ⟨_,h₁⟩⟩
  have nz : signedUnit e.val.u e.val.a ≠ signedUnit e.val.w (-e.val.b) := by
    intro h
    have bad := congrFun h e.val.u
    simp [signedUnit,e.property.1.ne] at bad
  obtain ⟨z,h|h⟩ := diff good j (.inr ⟨_,_,h₁,rfl⟩) (.inr ⟨_,_,h₂,rfl⟩) nz
  · refine ⟨z,e.val.a,e.val.b,rfl,?_⟩
    rw [h,sub_eq_add_neg,negUnit,neg_neg]
  refine ⟨z,-e.val.a,-e.val.b,?_,?_⟩
  · rw [neg_mul_neg]
    rfl
  rw [h,sub_eq_add_neg,negUnit,add_comm]

private lemma incidence (good : ∀ i, (D i).Valid) (sys : System S) (hc : C ∈ components S) :
    Inc S C (N D C) := by
  refine ⟨columns good hc,?_,?_⟩
  · rintro u hu ⟨i,g,h⟩
    let j : I C := ⟨i,u,hu,h⟩
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp h
    have nz : signedUnit u a ≠ 0 := by
      intro e
      have bad := congrFun e u
      simp [signedUnit] at bad
    obtain ⟨z,e|e⟩ := diff good j (.inr ⟨_,_,ha,rfl⟩) (.inl ⟨g,rfl⟩) nz
    · exact ⟨z,a,by rw [e,sub_zero]⟩
    exact ⟨z,-a,by rw [e,zero_sub,negUnit]⟩
  intro u hu v hv e he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact realize good sys e hu
  obtain ⟨z,a,b,sg,h⟩ := realize good sys e hv
  exact ⟨z,b,a,by rw [mul_comm]; exact sg,h.trans (add_comm _ _)⟩

private lemma component (D : ∀ i, Description S i) (C : Finset (Fin S.v)) (sys : System S)
    (charts : Charts S D) (g : ∀ i, (block (D i).B).Good) (hc : C ∈ components S) :
    Powers (proj (S.space false) (componentColumns S C)) (exponent S C) := by
  unfold Powers
  rw [substitute D C sys charts g]
  exact interval (incidence charts.2.1 sys hc) hc

end threeTerminalsAndTheMinorSet_aux_incidence

namespace threeTerminalsAndTheMinorSet_aux_switch

open Finset hiding restrict
open threeTerminalsAndTheMinorSet_aux_erase
open threeTerminalsAndTheMinorSet_aux_normal
open threeTerminalsAndTheMinorSet_aux_local
open graphicHostReduction_aux_construction

variable {n m v d : ℕ} {S : TUBlocks n}

/-- Theorem 11.3. Vary the signs of the coupling rows independently in each block.
These choices index a family of executions in the proof. The program never receives them. -/
private abbrev BlockSigns (S : TUBlocks n) := Fin S.t → Fin S.v → ℤˣ

/-- Theorem 11.3. For a column of block i just one factor is active, namely σ i u.
The terminal condition persists by changing the same signs in that block's list. -/
private def signedCoupling (S : TUBlocks n) (σ : BlockSigns S) : Matrix (Fin S.v) (Fin n) ℤ :=
  Matrix.of fun u j ↦ (∏ i, if j ∈ S.part i then (σ i u : ℤ) else 1) * S.P u j

/-- Theorem 11.3. Compare executions across all choices of block signs. The `work`
rule checks only sign dependence. On data containing several blocks' signs the rules
allow copying, projection and assembly with common indices and control flow. -/
private inductive Blockwise (S : TUBlocks n) :
    Program → (BlockSigns S → Value) → (BlockSigns S → Value) → Prop
  | work {p : Program} {x y : BlockSigns S → Value} (I : Finset (Fin S.t)) (small : I.card ≤ 1)
      (reads : ∀ σ τ, (∀ i ∈ I, σ i = τ i) → x σ = x τ)
      (run : ∀ σ, ∃ t, p.Exec (x σ) t (y σ)) : Blockwise S p x y
  | fst {x y : BlockSigns S → Value} :
      Blockwise S (.code (.rational (.prim .fst))) (fun σ ↦ .pair (x σ) (y σ)) x
  | snd {x y : BlockSigns S → Value} :
      Blockwise S (.code (.rational (.prim .snd))) (fun σ ↦ .pair (x σ) (y σ)) y
  | len {k} {f : BlockSigns S → Fin k → Value} :
      Blockwise S (.code (.rational (.prim .len))) (fun σ ↦ .vec k (f σ)) (fun _ ↦ .idx k)
  | get {k} {f : BlockSigns S → Fin k → Value} (i : Fin k) :
      Blockwise S (.code (.rational (.prim .get)))
        (fun σ ↦ .pair (.vec k (f σ)) (.idx i.val)) (fun σ ↦ f σ i)
  | control {p q x y} (expand : StableBox.pricingControl p = some q)
      (run : Blockwise S q x y) : Blockwise S (.code p) x y
  | pair {p q x y z} (left : Blockwise S p x y) (right : Blockwise S q x z) :
      Blockwise S (.pair p q) x (fun σ ↦ .pair (y σ) (z σ))
  | comp {p q x y z} (first : Blockwise S p x y) (second : Blockwise S q y z) :
      Blockwise S (.comp p q) x z
  | branch {p q r x b y} (test : Blockwise S p x (fun _ ↦ .bit b))
      (body : Blockwise S (if b then q else r) x y) : Blockwise S (.branch p q r) x y
  | tab {p q x k} {y : BlockSigns S → Fin k → Value}
      (count : Blockwise S p x (fun _ ↦ .idx k))
      (body : ∀ i : Fin k, Blockwise S q (fun σ ↦ .pair (x σ) (.idx i.val)) (fun σ ↦ y σ i)) :
      Blockwise S (.tab p q) x (fun σ ↦ .vec k (y σ))
  | loop {p q r x k} {y : ℕ → BlockSigns S → Value}
      (count : Blockwise S p x (fun _ ↦ .idx k)) (init : Blockwise S q x (y 0))
      (body : ∀ i : Fin k, Blockwise S r
        (fun σ ↦ .pair (x σ) (.pair (.idx i.val) (y i.val σ))) (y (i.val + 1))) :
      Blockwise S (.loop p q r) x (y k)
  | stop {p q x} (test : Blockwise S p x (fun _ ↦ .bit false)) :
      Blockwise S (.whileLoop p q) x x
  | step {p q x y z} (test : Blockwise S p x (fun _ ↦ .bit true))
      (body : Blockwise S q x y) (rest : Blockwise S (.whileLoop p q) y z) :
      Blockwise S (.whileLoop p q) x z

/-- The all-positive multipliers give the actual reply. For each choice of at most
one block to leave fixed, some choice of the other signs gives a balanced output.
This comparison alone does not constrain computations within a single block. -/
private def SignComparison (program : Program) (S : TUBlocks n) (out : Value) : Prop :=
  ∃ reply : BlockSigns S → Value, reply 1 = out ∧
    Blockwise S program (fun σ ↦ start (chartInput S (signedCoupling S σ))) reply ∧
    ∀ I : Finset (Fin S.t), I.card ≤ 1 → ∃ σ : BlockSigns S, (∀ i ∈ I, σ i = 1) ∧
      ∃ (U : TUBlocks n) (D : ∀ i, Description U i),
        reply σ = .pair U.input (.vec U.t fun i ↦ (D i).output) ∧
        System U ∧ Charts U D ∧ U.linkGraph.Balanced

private def orient (s : Fin v → ℤˣ) (L : TerminalList v) : TerminalList v :=
  ⟨L.grounded, fun u ↦ (L.sign u).map ((s u) * ·)⟩

private def act (s : Fin v → ℤˣ) (x : Fin v → ℤ) := fun u ↦ (s u : ℤ) * x u

private def changeSigns (S : TUBlocks n) (σ : BlockSigns S) : TUBlocks n :=
  { S with P := signedCoupling S σ, Λ := fun i ↦ orient (σ i) (S.Λ i) }

private lemma entry (h : System S) (σ : BlockSigns S) {i : Fin S.t} {j : Fin n}
    (hj : j ∈ S.part i) (u) : signedCoupling S σ u j = (σ i u : ℤ) * S.P u j := by
  unfold signedCoupling
  rw [of_apply, prod_eq_single_of_mem i (mem_univ _), ite_eq_left hj]
  intro l _ ne
  exact ite_eq_right (disjoint_left.mp (h.1.2.1 ne.symm) hj)

private lemma entries (s : Fin v → ℤˣ) (L : TerminalList v) :
    (orient s L).entries = act s '' L.entries := by
  ext x
  have eq (u a) : act s (signedUnit u a) = signedUnit u (s u * a) := by
    ext w
    by_cases h : w = u <;> simp [act,signedUnit,h]
  have zero : act s 0 = 0 := by ext; simp [act]
  constructor
  · rintro (⟨hg,rfl⟩|⟨u,a,ha,rfl⟩)
    · exact ⟨0,.inl ⟨hg,rfl⟩,zero⟩
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_,.inr ⟨u,b,hb,rfl⟩,eq u b⟩
  rintro ⟨y,hy,rfl⟩
  rcases hy with ⟨hg,rfl⟩|⟨u,a,ha,rfl⟩
  · exact .inl ⟨hg,zero⟩
  exact .inr ⟨u,s u * a,by simp [orient,ha],eq u a⟩

private lemma system (h : System S) (σ : BlockSigns S) : System (changeSigns S σ) := by
  refine ⟨h.1,h.2.1,?_⟩
  change ∀ i : Fin S.t, ∀ z, Circuit (kernel (S.block i)) z →
    ((signedCoupling S σ).submatrix id (Subtype.val : ↥(S.part i) → Fin n)) *ᵥ z = 0 ∨
      ∃ x ∈ (orient (σ i) (S.Λ i)).entries, ∃ y ∈ (orient (σ i) (S.Λ i)).entries,
      ((signedCoupling S σ).submatrix id (Subtype.val : ↥(S.part i) → Fin n)) *ᵥ z = x-y
  intro i z hz
  have eq : ((signedCoupling S σ).submatrix id (Subtype.val : ↥(S.part i) → Fin n)) *ᵥ z = act (σ i) (S.coupling i *ᵥ z) := by
    funext u
    change ∑ j : ↥(S.part i), signedCoupling S σ u j * z j = (σ i u : ℤ) *
      ∑ j : ↥(S.part i), S.P u j * z j
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [entry h _ j.property,mul_assoc]
  rw [eq]
  rcases h.2.2 i z hz with e|⟨x,hx,y,hy,e⟩
  · left; rw [e]; ext; simp [act]
  right
  refine ⟨act (σ i) x,?_,act (σ i) y,?_,?_⟩
  · exact (entries _ _).symm ▸ Set.mem_image_of_mem _ hx
  · exact (entries _ _).symm ▸ Set.mem_image_of_mem _ hy
  rw [e]; ext; simp [act,mul_sub]

private def turn (σ : BlockSigns S) {i : Fin S.t} (D : Description S i) :
    Description (changeSigns S σ) i :=
  ⟨{D.B with a := act (σ i) ∘ D.B.a},D.index,D.K,D.R⟩

private lemma charts (h : System S) (σ : BlockSigns S) {D : ∀ i, Description S i}
    (ch : Charts S D) : Charts (changeSigns S σ) (fun i ↦ turn σ (D i)) := by
  refine threeTerminalsAndTheMinorSet_aux_charts.assemble (system h σ) ch.1 ?_
  change ∀ i : Fin S.t, (turn σ (D i)).Valid
  intro i
  obtain ⟨⟨le,ls,idn,zero,mul,li⟩,rest⟩ := ch.2.1 i
  refine ⟨⟨le,?_,idn,zero,?_,li⟩,rest⟩
  · change if (D i).B.r = 0 then (orient (σ i) (S.Λ i)).entries = ∅ ∧
        act (σ i) ∘ (D i).B.a = 0 else Function.Injective (act (σ i) ∘ (D i).B.a) ∧
        Set.range (act (σ i) ∘ (D i).B.a) = (orient (σ i) (S.Λ i)).entries
    rw [entries]
    split_ifs at ls ⊢
    · rw [ls.1,Set.image_empty,ls.2]
      refine ⟨rfl,?_⟩
      funext j u; simp [act]
    have inj : Function.Injective (act (σ i)) := by
      intro x y he
      exact funext fun u ↦ mul_left_cancel₀ (σ i u).ne_zero (congrFun he u)
    exact ⟨inj.comp ls.1,by rw [Set.range_comp,ls.2]⟩
  change (signedCoupling S σ).submatrix id (Subtype.val : ↥(S.part i) → Fin n) =
    differences (act (σ i) ∘ (D i).B.a) * (D i).B.A
  ext u j
  change signedCoupling S σ u j = (differences (act (σ i) ∘ (D i).B.a) * (D i).B.A) u j
  rw [entry h _ j.property]
  change (σ i u : ℤ) * S.coupling i u j = _
  simp only [mul,Matrix.mul_apply,differences,of_apply,Function.comp_apply,act,
    mul_sum,mul_sub,mul_assoc,sub_mul]

private lemma balanced (h : System S) (g : Fin S.v → ℤˣ) (a : Fin S.t → ℤˣ)
    (ok : ∀ i u s, (S.Λ i).sign u = some s → s = a i * g u) : S.linkGraph.Balanced := by
  have edge (e : {e : S.Link // S.IsLink e}) :
      S.linkGraph.σ e = g e.val.u * g e.val.w := by
    have he := e.property.2
    cases hi : e.val.source with
    | inl i =>
      rw [hi] at he
      change -(e.val.a * e.val.b) = _
      rw [← mul_neg,ok _ _ _ he.1,ok _ _ _ he.2,mul_mul_mul_comm,Int.units_mul_self,one_mul]
    | inr j =>
      rw [hi] at he
      obtain ⟨i,hj⟩ := h.2.1 j
      exact (he.1 i hj).elim
  intro C neg
  have eq (i) : S.linkGraph.σ (C.edge i) = g (C.vertex i) * g (C.vertex (SignedGraph.next i)) := by
    rw [edge]
    rcases C.follows i with ⟨hu,hw⟩ | ⟨hu,hw⟩
    · exact congrArg₂ (· * ·) (congrArg g hu) (congrArg g hw)
    exact (mul_comm _ _).trans (congrArg₂ (· * ·) (congrArg g hw) (congrArg g hu))
  let π : Equiv.Perm (Fin C.length) :=
    Equiv.ofBijective _ (threeTerminalsAndTheMinorSet_aux_signed.next_inj (l := C.length)).bijective_of_finite
  have shift := Equiv.prod_comp π (fun i ↦ g (C.vertex i))
  change ∏ i, g (C.vertex (SignedGraph.next i)) = ∏ i, g (C.vertex i) at shift
  unfold SignedGraph.Cycle.Unbalanced at neg
  simp only [eq,prod_mul_distrib,shift,Int.units_mul_self] at neg
  exact (by decide : (1 : ℤˣ) ≠ -1) neg

/-- The two facts about the actual family in Lemma 11.2 needed when undoing
the signs. The private equations include cancellation at the fresh vertices.
Each fresh row is supported on the columns of at most one parent. -/
private structure Tracked (S : TUBlocks n) (V : TUBlocks (n+m)) : Prop where
  projects : ∀ x : Fin n → ℚ, (x ∈ kernel S.M ↔
    x ∈ kernel (V.M.submatrix id (Fin.castAdd m)) ∧
      ∀ w : Fin V.v, S.v ≤ w.val →
        (overQ (V.P.submatrix id (Fin.castAdd m)) *ᵥ x) w = 0)
  value : ∀ x ∈ kernel S.M, ∀ (w : Fin V.v) (u : Fin S.v), w.val = u.val →
    (overQ (V.P.submatrix id (Fin.castAdd m)) *ᵥ x) w = (overQ S.P *ᵥ x) u
  separate : ∀ (w : Fin V.v), S.v ≤ w.val → ∀ i j, ∀ e ∈ S.part i, ∀ f ∈ S.part j,
    V.P w (Fin.castAdd m e) ≠ 0 → V.P w (Fin.castAdd m f) ≠ 0 → i = j

section

variable (D : Family S m d) (o : Fin S.m → Fin S.t) (sys : System S) (hp : PrivateRows S o)
    (fresh : Pairwise fun i j ↦ Disjoint (D.fresh i) (D.fresh j))
    (ok : ∀ i, D.Local o i)

private lemma padded {b : ℕ} (M : Matrix (Fin b) (Fin (n+m)) ℤ) (x : Fin n → ℚ) :
    overQ (M.submatrix id (Fin.castAdd m)) *ᵥ x = overQ M *ᵥ Fin.append x (0 : Fin m → ℚ) := by
  ext u
  simp [mulVec,dotProduct,overQ,Fin.sum_univ_add]

private lemma private_eq (x : Fin n → ℚ) :
    x ∈ kernel (D.output.M.submatrix id (Fin.castAdd m)) ↔ ∀ i, D.ok i x := by
  change overQ _ *ᵥ x = 0 ↔ _
  rw [padded]
  change Fin.append x (0 : Fin m → ℚ) ∈ kernel (Piece.system D.all).M ↔ _
  rw [Piece.private_kernel]
  constructor
  · intro h i j
    have hx := h (D.index ⟨i,j⟩)
    rw [D.element] at hx
    exact hx
  intro h k
  obtain ⟨⟨i,j⟩,rfl⟩ := D.index.surjective k
  rw [D.element]
  exact h i j

private lemma flow_eq (x : Fin n → ℚ) (w : Fin (S.v+d)) :
    (overQ (D.output.P.submatrix id (Fin.castAdd m)) *ᵥ x) w = ∑ i, D.flow i x w := by
  rw [padded]
  change (overQ (Piece.system D.all).P *ᵥ Fin.append x (0 : Fin m → ℚ)) w = _
  rw [Piece.coupling_sum,← Equiv.sum_comp D.index,Fintype.sum_sigma]
  simp only [Finset.sum_apply,D.element,Family.flow]

include sys ok in
private lemma flow_at {i : Fin S.t} {e} (he : e ∈ S.part i) (w : Fin (S.v+d)) :
    (D.output.P w (Fin.castAdd m e) : ℚ) = D.flow i (Pi.single e 1) w := by
  have eq := flow_eq D (Pi.single e 1) w
  rw [Matrix.mulVec_single_one] at eq
  refine eq.trans (sum_eq_single_of_mem i (mem_univ _) ?_)
  intro j _ ne
  unfold Family.flow
  rw [Finset.sum_apply]
  refine sum_eq_zero fun k _ ↦ ?_
  have off : Fin.castAdd m e ∉ (D.pieces j k).F :=
    fun h ↦ disjoint_left.mp (sys.1.2.1 ne.symm) he (((ok j).2.1 k).2.1 _ h)
  have z := congrFun ((((ok j).2.1 k).1.2.2.1 _ off).2) w
  rw [← padded,Matrix.mulVec_single_one]
  change (D.pieces j k).P w (Fin.castAdd m e) = 0 at z
  simp [Matrix.col,overQ,z]

include sys hp fresh ok in
private lemma track : Tracked S D.output := by
  have resp (i) := (ok i).1
  have away (w : Fin (S.v+d)) (big : S.v ≤ w.val) :
      w ∉ Set.range (Fin.castAdd d : Fin S.v → Fin (S.v+d)) := by
    rintro ⟨u,rfl⟩; exact u.isLt.not_ge big
  have only (w : Fin (S.v+d)) (big : S.v ≤ w.val) (i) (e) (he : e ∈ S.part i)
      (ne : D.output.P w (Fin.castAdd m e) ≠ 0) : w ∈ D.fresh i := by
    by_contra h
    exact (Int.cast_ne_zero.mpr ne : (D.output.P w (Fin.castAdd m e) : ℚ) ≠ 0)
      ((flow_at D o sys ok he w).trans (((resp i).2 _).2.2 w (away w big) h))
  refine ⟨fun x ↦ ?_,fun x hx w u e ↦ ?_,fun w big i j e he f hf ne nf ↦
    by_contra fun h ↦ Set.disjoint_left.mp (fresh h) (only w big i e he ne) (only w big j f hf nf)⟩
  · rw [private_split S o sys hp,private_eq]
    constructor
    · intro h
      refine ⟨fun i ↦ (((resp i).2 x).1.mp (h i)).1,fun w big ↦ ?_⟩
      refine (flow_eq D x w).trans ?_
      refine sum_eq_zero fun i _ ↦ ?_
      by_cases hi : w ∈ D.fresh i
      · exact (((resp i).2 x).1.mp (h i)).2 w hi
      exact ((resp i).2 x).2.2 w (away w big) hi
    rintro ⟨h,z⟩ i
    refine ((resp i).2 x).1.mpr ⟨h i,fun w hw ↦ ?_⟩
    have big : S.v ≤ w.val := le_of_not_gt fun lt ↦ (resp i).1 w hw ⟨⟨w.val,lt⟩,Fin.ext rfl⟩
    have hz := z w big
    rw [flow_eq,sum_eq_single_of_mem i (mem_univ _)] at hz
    · exact hz
    intro j _ ne
    exact ((resp j).2 x).2.2 w (away w big) (Set.disjoint_left.mp (fresh ne.symm) hw)
  have eq : w = Fin.castAdd d u := Fin.ext e
  rw [eq,flow_eq,sum_split S sys,Finset.sum_apply]
  exact sum_congr rfl fun i _ ↦ ((resp i).2 x).2.1 ((private_split S o sys hp _).mp hx i) u

end

private lemma tracked {A : Data} (P : ∀ i, Work A i) : Tracked A.S (family P).output := by
  exact track (family P) A.o A.valid A.priv (hostSeparation P).1 (hostSeparation P).2

open threeTerminalsAndTheMinorSet_aux_ground (added exportCol up mem_old which which_eq which_mem)
open threeTerminalsAndTheMinorSet_aux_signs (first sign sign_correct recover)
open findingSeparation_aux_search (table)

section

variable {A : Input} (R : Result A) (trackR : Tracked A.hostData.S R.V)

private lemma private_result (x : Fin A.n → ℚ) :
    x ∈ kernel R.out.M ↔ x ∈ kernel (R.V.M.submatrix id (old A.n R.d)) := by
  change x ∈ kernel (Piece.system (fun i ↦ (R.parts i).piece)).M ↔ _
  rw [Piece.private_kernel]
  refine (R.D.private_rows x).trans ?_
  exact Iff.of_eq (congrArg (fun M ↦ x ∈ M)
    (equal_kernel _ ((private_tu R.ok.1).submatrix id (old A.n R.d))))

private lemma coupling_result : R.out.P = R.D.P := by
  ext u j
  obtain ⟨i,hj⟩ := R.D.cover j
  refine (Piece.coupling_entry (fun k ↦ (R.parts k).piece)
    (fun k ↦ (R.parts k).piece_ok) R.D.disjoint i j hj u).trans ?_
  change (if j ∈ R.D.F i then R.D.P u j else 0) = _
  rw [ite_eq_left hj]

private lemma read_result (x : Fin A.n → ℚ) (h : x ∈ kernel R.out.M) (w : Fin R.out.v) :
    (overQ R.out.P *ᵥ x) w = if remove A.S.v w then 0 else
      (overQ (R.V.P.submatrix id (Fin.castAdd R.d)) *ᵥ Fin.append x (0 : Fin 2 → ℚ)) w := by
  have ht : x ∈ kernel (table (R.V.M.submatrix id (old A.n R.d)) ∅) := by
    rw [equal_kernel _ ((private_tu R.ok.1).submatrix _ _)]
    exact (private_result R x).mp h
  rw [coupling_result]
  have eq : overQ R.D.P *ᵥ x = overQ (restrictP A.S.v R.V.P (old A.n R.d)) *ᵥ x :=
    reads _ _ x ht
  exact (congrFun eq w).trans (by
    split
    · rename_i rem
      have hz : overQ (restrictP A.S.v R.V.P (old A.n R.d)) w = 0 := by
        funext j
        change ((if remove A.S.v w then 0 else R.V.P w (old A.n R.d j) : ℤ) : ℚ) = 0
        rw [ite_eq_left rem, Int.cast_zero]
      change overQ (restrictP A.S.v R.V.P (old A.n R.d)) w ⬝ᵥ x = 0
      rw [hz, zero_dotProduct]
    rename_i off
    rw [← padded]
    apply congrArg (fun row ↦ row ⬝ᵥ x)
    funext j
    change ((if remove A.S.v w then 0 else R.V.P w (old A.n R.d j) : ℤ) : ℚ) =
      (R.V.P w (old A.n R.d j) : ℚ)
    rw [ite_eq_right off])

private lemma read_initial (x : Fin A.n → ℚ) (hx : x ∈ kernel A.S.M) (u : Fin A.S.v) :
    (overQ A.hostData.S.P *ᵥ Fin.append x (0 : Fin 2 → ℚ)) (Fin.castAdd 2 u) =
      (overQ A.S.P *ᵥ x) u := by
  have h : x ∈ kernel (table A.S.M ∅) := by rw [equal_kernel _ (private_tu A.good)]; exact hx
  rw [← padded,← reads A.S.M A.S.P x h]
  change (overQ ((added A.firstSplit).P.submatrix id (Fin.castAdd 2)) *ᵥ x) _ =
    (overQ A.firstSplit.P *ᵥ x) u
  simp [overQ,added,exportCol,mulVec,Matrix.col]

include trackR in
private lemma projecting (x : Fin A.n → ℚ) :
    x ∈ kernel A.S.M ↔ x ∈ kernel R.out.M ∧
      ∀ w : Fin R.out.v, A.S.v ≤ w.val → (overQ R.out.P *ᵥ x) w = 0 := by
  have h := trackR.projects (Fin.append x (0 : Fin 2 → ℚ))
  have startEq : Fin.append x (0 : Fin 2 → ℚ) ∈ kernel A.hostData.S.M ↔
      x ∈ kernel A.S.M := by
    change overQ (added A.firstSplit).M *ᵥ Fin.append x (0 : Fin 2 → ℚ) = 0 ↔ _
    have m : (added A.firstSplit).M.submatrix id (Fin.castAdd 2) = A.firstSplit.T := by
      ext; simp [added]
    rw [← padded,m]
    exact Iff.of_eq (congrArg (fun M ↦ x ∈ M) (equal_kernel _ (private_tu A.good)))
  have lastEq : Fin.append x (0 : Fin 2 → ℚ) ∈ kernel (R.V.M.submatrix id (Fin.castAdd R.d)) ↔
      x ∈ kernel R.out.M := by
    change overQ _ *ᵥ Fin.append x (0 : Fin 2 → ℚ) = 0 ↔ _
    rw [← padded]
    exact (private_result R x).symm
  rw [startEq,lastEq] at h
  refine h.trans (and_congr_right fun hx ↦ ?_)
  constructor
  · intro z w hw
    rw [read_result R x hx]
    split
    · rfl
    rename_i off
    unfold remove at off
    exact z w (show A.S.v+2 ≤ w.val by omega)
  intro z w hw
  change A.S.v+2 ≤ w.val at hw
  have e := z w (by omega)
  have eq := read_result R x hx w
  rw [ite_eq_right (by unfold remove; omega)] at eq
  exact eq.symm.trans e

include trackR in
private lemma evaluated (x : Fin A.n → ℚ) (hx : x ∈ kernel A.S.M)
    (w : Fin R.out.v) (u : Fin A.S.v) (e : w.val = u.val) :
    (overQ R.out.P *ᵥ x) w = (overQ A.S.P *ᵥ x) u := by
  have h : Fin.append x (0 : Fin 2 → ℚ) ∈ kernel A.hostData.S.M := by
    change overQ (added A.firstSplit).M *ᵥ Fin.append x (0 : Fin 2 → ℚ) = 0
    have m : (added A.firstSplit).M.submatrix id (Fin.castAdd 2) = A.firstSplit.T := by
      ext; simp [added]
    rw [← padded,m]
    change x ∈ kernel (table A.S.M ∅)
    rwa [equal_kernel _ (private_tu A.good)]
  rw [read_result R x ((projecting R trackR x).mp hx).1,ite_eq_right (by unfold remove; omega)]
  exact (trackR.value _ h w (Fin.castAdd 2 u) e).trans (read_initial x hx u)

end
open terminalDifferencesInConnectedBlocks_aux_basis (fund fund_circuit rat off on_basis)

/-- Private rows have a single owner even after restricting the columns. -/
private lemma weighted {b : ℕ} {h : System S} (f : Fin b → Fin n) (a : Fin S.t → ℚ)
    {x : Fin b → ℚ} (hx : x ∈ kernel (S.M.submatrix id f)) :
    (fun j ↦ a (ownerOf S h (f j)) * x j) ∈ kernel (S.M.submatrix id f) := by
  change overQ (S.M.submatrix id f) *ᵥ (fun j ↦ a (ownerOf S h (f j)) * x j) = 0
  ext r
  obtain ⟨i,hi⟩ := h.1.2.2 r
  have eq := congrFun (show overQ (S.M.submatrix id f) *ᵥ x = 0 from hx) r
  refine Eq.trans (b := a i * (overQ (S.M.submatrix id f) *ᵥ x) r) ?_
    (by rw [eq,Pi.zero_apply,mul_zero])
  simp only [mulVec,dotProduct,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : ownerOf S h (f j) = i
  · rw [e,mul_left_comm]
  have z := hi (f j) (disjoint_left.mp (h.1.2.1 e) (onPart S h _))
  simp [overQ,z]

private lemma owners (h : System S) (f : Fin m → Fin n) (D : Split m v)
    (ker : kernel D.T = kernel (S.M.submatrix id f)) {j k : Fin m}
    (link : D.G.Reachable j k) : ownerOf S h (f j) = ownerOf S h (f k) := by
  have eq (e) (he : e ∉ Set.range D.b) (i) (hi : D.T i e ≠ 0) :
      ownerOf S h (f (D.b i)) = ownerOf S h (f e) := by
    let z := fund D.T D.b e
    have circ : Circuit (kernel D.T) z := fund_circuit D.unit he
    let a : Fin S.t → ℚ := fun l ↦ if l = ownerOf S h (f e) then 1 else 0
    let y := fun j ↦ a (ownerOf S h (f j)) * rat z j
    have hy : y ∈ kernel D.T := by
      rw [ker]
      exact weighted (h := h) f a (x := rat z) (ker ▸ circ.2.1)
    have ne : y e ≠ 0 := by simp [y,a,rat,z,off he]
    have sub : Function.support y ⊆ Function.support z := by
      intro u hu zero
      exact hu (by simp [y,rat,show z u = 0 from zero])
    have supp := circ.2.2.2 y (fun E ↦ ne (congrFun E e)) hy sub
    have nz : D.b i ∈ Function.support y := by
      rw [supp]; simp [z,on_basis he,hi]
    by_contra bad
    exact nz (by simp [y,a,bad])
  rw [SimpleGraph.reachable_iff_reflTransGen] at link
  induction link with
  | refl => rfl
  | @tail u w _ edge ih =>
    apply ih.trans
    rcases edge.2 with ⟨hw,i,rfl,ne⟩|⟨hu,i,rfl,ne⟩
    · exact eq w hw i ne
    exact (eq u hu i ne).symm

private lemma source (M : Matrix (Fin m) (Fin n) ℤ) (P : Matrix (Fin v) (Fin n) ℤ)
    (tu : TU M) {L : Fin n → TerminalList v} (h : Coherent M P L)
    (i : Fin (split M P L tu h).roots.card) (u : Fin v)
    (nz : ∃ j, (split M P L tu h).localP i u j ≠ 0) :
    ∃ j ∈ (split M P L tu h).F i, P u j ≠ 0 := by
  let D := split M P L tu h
  obtain ⟨j,hj⟩ := nz
  by_contra! z
  apply hj
  change P u j - (P.submatrix id (pivot M).I * table M ∅) u j = 0
  rw [z _ j.property,Matrix.mul_apply]
  suffices he : ∑ r, (P.submatrix id (pivot M).I) u r * table M ∅ r j = 0 by
    rw [he,sub_zero]
  refine sum_eq_zero fun r _ ↦ ?_
  by_cases e : D.T r j = 0
  · exact mul_eq_zero_of_right _ e
  exact mul_eq_zero_of_left (z (D.b r) (D.across i j.property (reach_nz D.unit e).symm)) _

section

variable (A : Input)

private abbrev color := ownerOf A.S A.good

private lemma first_color (p : Fin A.firstSplit.roots.card) {j} (hj : j ∈ A.firstSplit.F p) :
    color A j = color A (A.firstSplit.root p) :=
  (owners A.good id A.firstSplit (equal_kernel _ (private_tu A.good)) (mem_filter.mp hj).2).symm

variable {A} (R : Result A)

private abbrev ancestor (k : Fin R.out.t) := which A.firstSplit (R.D.root k)

private lemma ancestry (k : Fin R.out.t) {j} (hj : j ∈ R.out.part k) :
    j ∈ A.firstSplit.F (ancestor R k) := by
  have ker : kernel R.D.T = kernel (R.V.M.submatrix id (old A.n R.d)) :=
    equal_kernel _ ((private_tu R.ok.1).submatrix _ _)
  have h := owners R.ok.1 (old A.n R.d) R.D ker
    (show R.D.G.Reachable (R.D.root k) j from (mem_filter.mp (show j ∈ R.D.F k from hj)).2)
  obtain ⟨ι,par,idx,oldpart,_⟩ := R.ok.2.2.2.2
  have mem (l : Fin A.n) : Fin.castAdd 2 l ∈
      A.hostData.S.part (par (ownerOf R.V R.ok.1 (old A.n R.d l))) :=
    oldpart _ _ (onPart _ _ (old A.n R.d l))
  have e : par (ownerOf R.V R.ok.1 (old A.n R.d (R.D.root k))) =
      Fin.castAdd 2 (ancestor R k) := by
    by_contra ne
    exact disjoint_left.mp (A.hostData.valid.1.2.1 ne) (mem _)
      ((mem_old _ _ _).mpr (which_mem _ _))
  have hh := mem j
  rw [← h,e] at hh
  exact (mem_old _ _ _).mp hh

private lemma same_color (k : Fin R.out.t) {j l} (hj : j ∈ R.out.part k) (hl : l ∈ R.out.part k) :
    color A j = color A l :=
  (first_color A _ (ancestry R k hj)).trans (first_color A _ (ancestry R k hl)).symm

end

private lemma hit_row {E : Type} {P : Matrix (Fin v) E ℤ} {L : TerminalList v} {u s}
    (e : (trim P L).sign u = some s) : (∃ j, P u j ≠ 0) ∧ ε L u = s ∧ active P L (some u) := by
  unfold trim at e
  dsimp only at e
  split at e
  · rename_i a
    refine ⟨?_,Option.some.inj e,a⟩
    obtain ⟨j,hj⟩ := a
    exact ⟨j,fun hz ↦ hj (by simp [coeff,overQ,Matrix.col,hz])⟩
  contradiction

private lemma listed_sign {L : TerminalList v} {u : Fin v} (h : node L (some u) ∈ L.entries) :
    L.sign u = some (ε L u) := by
  have nz : node L (some u) u ≠ 0 := by simp [node,signedUnit]
  rcases h with ⟨_,z⟩|⟨a,s,ha,e⟩
  · exact (nz (congrFun z u)).elim
  by_cases ne : u = a
  · subst a; simp [ε,ha]
  exact (nz (by rw [e]; simp [signedUnit,ne])).elim

private lemma relative_sign (D : Split n v) (p : Fin D.roots.card) :
    ∃ b : ℤˣ, ∀ u s, (threeTerminalsAndTheMinorSet_aux_ground.family D p).sign u = some s →
      (∃ j, D.localP p u j ≠ 0) ∧
      (D.L (D.root p)).sign u = some (ε (D.L (D.root p)) u) ∧
      s = b * ε (D.L (D.root p)) u := by
  let P := D.localP p
  let T := D.localT p
  let B := D.basis p
  let L := D.L (D.root p)
  let F := univ.filter fun w ↦ ∃ e, P w e ≠ 0
  by_cases hn : F.Nonempty
  · let w := F.min' hn
    have fw : first P w := by
      refine ⟨(mem_filter.mp (F.min'_mem hn)).2,fun a lt j ↦ ?_⟩
      by_contra ne
      exact (F.min'_le a (mem_filter.mpr ⟨mem_univ _,j,ne⟩)).not_gt lt
    refine ⟨ε L w,fun u s hs ↦ ?_⟩
    unfold threeTerminalsAndTheMinorSet_aux_ground.family threeTerminalsAndTheMinorSet_aux_signs.recover at hs
    obtain ⟨hu,e,_⟩ := hit_row hs
    have activeU : active P L (some u) := by
      obtain ⟨j,hj⟩ := hu
      exact ⟨j,by simp [coeff,overQ,Matrix.col,show P u j ≠ 0 from hj]⟩
    refine ⟨hu,listed_sign (active_listed (D.iden p) (D.clear p) (D.condition p) _ activeU),?_⟩
    have correct (ne : w ≠ u) : sign T B P w u = ε L w * ε L u :=
      sign_correct (D.iden p) (D.clear p) (D.tu.submatrix _ _) (D.connected p) (D.condition p)
        fw.1 hu ne
    rw [← e]
    change (if ∃ a, first P a ∧ a ≠ u ∧ sign T B P a u = -1 then -1 else 1) =
      ε L w * ε L u
    split
    · rename_i yes
      obtain ⟨a,ha,ne,eq⟩ := yes
      have un : a = w := by
        obtain ⟨j,hj⟩ := ha.1
        obtain ⟨k,hk⟩ := fw.1
        exact le_antisymm (le_of_not_gt fun lt ↦ hk (ha.2 _ lt k))
          (le_of_not_gt fun lt ↦ hj (fw.2 _ lt j))
      rw [un] at ne eq
      exact eq.symm.trans (correct ne)
    rename_i no
    by_cases diff : w = u
    · rw [diff,Int.units_mul_self]
    rcases Int.units_eq_one_or (ε L w * ε L u) with e|e
    · exact e.symm
    exact (no ⟨w,fw,diff,(correct diff).trans e⟩).elim
  refine ⟨1,fun u s hs ↦ ?_⟩
  unfold threeTerminalsAndTheMinorSet_aux_ground.family threeTerminalsAndTheMinorSet_aux_signs.recover at hs
  exact (hn ⟨u,mem_filter.mpr ⟨mem_univ _,(hit_row hs).1⟩⟩).elim

section

variable {A : Input} (R : Result A)

private lemma inherited (k : Fin R.out.t) (w : Fin R.out.v) (s)
    (hs : (R.out.Λ k).sign w = some s) :
    (∃ u : Fin A.S.v, w.val = u.val ∧
      (threeTerminalsAndTheMinorSet_aux_ground.family A.firstSplit (ancestor R k)).sign u = some s) ∨
    (A.S.v+2 ≤ w.val ∧ s = 1 ∧ ∃ j ∈ A.firstSplit.F (ancestor R k),
      R.V.P w (old A.n R.d j) ≠ 0) := by
  change (trim ((R.parts k).localP) (R.D.L (R.D.root k))).sign w = some s at hs
  have pe : (R.parts k).localP = R.D.localP k := R.D.piece_eq k _
  rw [pe] at hs
  obtain ⟨nz,e,act⟩ := hit_row hs
  have hb := listed_sign (active_listed (R.D.iden k) (R.D.clear k) (R.D.condition k) _ act)
  rw [e] at hb
  let l := ownerOf R.V R.ok.1 (old A.n R.d (R.D.root k))
  change (lower A.S.v (R.V.Λ l)).sign w = some s at hb
  simp only [lower] at hb
  split at hb
  · contradiction
  rename_i off
  obtain ⟨ι,par,idx,oldpart,listed,_⟩ := R.ok.2.2.2.2
  have ep : par l = Fin.castAdd 2 (ancestor R k) := by
    by_contra ne
    exact disjoint_left.mp (A.hostData.valid.1.2.1 ne)
      (oldpart l (Fin.castAdd 2 (R.D.root k)) (onPart _ _ _))
      ((mem_old _ _ _).mpr (which_mem _ _))
  rcases listed l w s hb with ⟨u,eu,hu⟩|⟨away,es⟩
  · have val : w.val = u.val := (congrArg Fin.val eu.symm).trans (idx u)
    have lt : u.val < A.S.v := by
      have uu : u.val < A.S.v+2 := u.isLt
      unfold remove at off
      omega
    let a : Fin A.S.v := ⟨u.val,lt⟩
    left
    refine ⟨a,val,?_⟩
    rw [ep] at hu
    have ea : u = Fin.castAdd 2 a := Fin.ext rfl
    rw [ea] at hu
    simpa only [Input.hostData,added,Fin.append_left,up] using hu
  right
  have big : A.S.v+2 ≤ w.val := le_of_not_gt fun lt ↦ away ⟨⟨w.val,lt⟩,
    Fin.ext (idx ⟨w.val,lt⟩)⟩
  obtain ⟨j,hj,ne⟩ := source _ _ _ (keep A.S.v (coherent R.ok.1 _ (onPart R.V R.ok.1))
    (old A.n R.d)) k w nz
  change (if remove A.S.v w then 0 else R.V.P w (old A.n R.d j)) ≠ 0 at ne
  exact ⟨big,es,j,ancestry R k hj,fun e ↦ ne ((ite_eq_right off).trans e)⟩

end

/-- The first nonzero entry of each row in a block fixes its orientation.
A zero row is left alone. -/
private def polarity (x : Fin n → ℤ) : ℤˣ :=
  if ∃ j, x j < 0 ∧ ∀ l, l < j → x l = 0 then -1 else 1

private lemma polarity_mul (x : Fin n → ℤ) (a : ℤˣ) (ne : ∃ j, x j ≠ 0) :
    polarity (fun j ↦ (a : ℤ) * x j) = a * polarity x := by
  let F := univ.filter fun j ↦ x j ≠ 0
  have hn : F.Nonempty := by simpa [F,Finset.Nonempty] using ne
  let j := F.min' hn
  have nz : x j ≠ 0 := (mem_filter.mp (F.min'_mem hn)).2
  have small (l) (lt : l < j) : x l = 0 := by
    by_contra ne
    exact (F.min'_le l (mem_filter.mpr ⟨mem_univ _,ne⟩)).not_gt lt
  have iff (b : ℤˣ) :
      (∃ k, (b : ℤ) * x k < 0 ∧ ∀ l, l < k → (b : ℤ) * x l = 0) ↔ (b : ℤ) * x j < 0 := by
    refine ⟨?_,fun h ↦ ⟨j,h,fun l hl ↦ by rw [small l hl,mul_zero]⟩⟩
    rintro ⟨k,hk,hl⟩
    have eq : k = j := le_antisymm
      (le_of_not_gt fun lt ↦ mul_ne_zero b.ne_zero nz (hl j lt))
      (le_of_not_gt fun lt ↦ hk.ne (by rw [small k lt,mul_zero]))
    rwa [← eq]
  have one := iff 1
  simp only [Units.val_one,one_mul] at one
  unfold polarity
  rw [if_congr (iff a) rfl rfl,if_congr one rfl rfl]
  rcases Int.units_eq_one_or a with rfl|rfl <;> simp
  split_ifs <;> first | rfl | omega

private def rowAt (S : TUBlocks n) (σ : BlockSigns S) (i : Fin S.t) (u : Fin S.v) :=
  fun j : Fin (S.part i).card ↦ signedCoupling S σ u ((S.part i).orderEmbOfFin rfl j)

private def label (S : TUBlocks n) (σ : BlockSigns S) : BlockSigns S :=
  fun i u ↦ polarity (rowAt S σ i u)

private lemma at_one (S : TUBlocks n) : signedCoupling S 1 = S.P := by
  ext; simp [signedCoupling]

private lemma label_mul (h : System S) (σ : BlockSigns S) (i : Fin S.t) (u : Fin S.v)
    (nz : ∃ j ∈ S.part i, S.P u j ≠ 0) :
    label S σ i u = σ i u * label S 1 i u := by
  have eq : rowAt S σ i u = fun j ↦ (σ i u : ℤ) * rowAt S 1 i u j := by
    funext j
    unfold rowAt
    rw [at_one,entry h σ ((S.part i).orderEmbOfFin_mem rfl j)]
  unfold label
  rw [eq]
  apply polarity_mul
  obtain ⟨j,hj,ne⟩ := nz
  obtain ⟨a,ha⟩ := ((S.part i).orderIsoOfFin rfl).surjective ⟨j,hj⟩
  refine ⟨a,?_⟩
  have e : (S.part i).orderEmbOfFin rfl a = j := congrArg Subtype.val ha
  rwa [rowAt,at_one,e]

private def canonical (A : Input) : Input :=
  ⟨A.n,changeSigns A.S (label A.S 1),system A.good _⟩

private def extend (s : Fin v → ℤˣ) (w : Fin m) : ℤˣ :=
  if h : w.val < v then s ⟨w.val,h⟩ else 1

private def sample (h : System S) (i : Fin S.t) : Fin n :=
  GroupSFM.Machine.pick (h.1.1 i).1

private lemma sample_mem (h : System S) (i) : sample h i ∈ S.part i :=
  pick_spec (h.1.1 i).1

section

variable {A : Input} (R : Result A)

private def parent (k : Fin R.out.t) := color A (sample R.charts.1 k)

private lemma parent_eq (k : Fin R.out.t) {j} (hj : j ∈ R.out.part k) :
    parent R k = color A j := same_color R k (sample_mem _ k) hj

private def restore (τ : BlockSigns A.S) : BlockSigns R.out :=
  fun k ↦ extend (τ (parent R k))

private def output (τ : BlockSigns A.S) :=
  Value.pair (changeSigns R.out (restore R τ)).input
    (.vec R.out.t fun i ↦ (turn (restore R τ) (R.desc i)).output)

private lemma restored_entry (τ : BlockSigns A.S) (w : Fin R.out.v) (j : Fin A.n) :
    signedCoupling R.out (restore R τ) w j =
      (extend (τ (color A j)) w : ℤ) * R.out.P w j := by
  obtain ⟨k,hj⟩ := R.charts.1.2.1 j
  rw [entry R.charts.1 _ hj,restore,parent_eq R k hj]

private lemma restored_old (tr : Tracked A.hostData.S R.V)
    (τ : BlockSigns A.S) {x : Fin A.n → ℚ} (hx : x ∈ kernel A.S.M)
    (w : Fin R.out.v) (u : Fin A.S.v) (e : w.val = u.val) :
    (overQ (signedCoupling R.out (restore R τ)) *ᵥ x) w =
      (overQ (signedCoupling A.S τ) *ᵥ x) u := by
  let a := fun i ↦ ((τ i u : ℤ) : ℚ)
  have y := weighted (h := A.good) id a (x := x) hx
  refine Eq.trans ?_ ((evaluated R tr _ y w u e).trans ?_)
  · simp only [mulVec,dotProduct]
    apply sum_congr rfl
    intro j _
    have val : extend (τ (color A j)) w = τ (color A j) u := by
      rw [extend,dite_eq_left (show w.val < A.S.v by omega),show (⟨w.val,_⟩ : Fin A.S.v) = u from Fin.ext e]
    simp only [overQ,Matrix.map_apply,Int.coe_castRingHom,restored_entry,val,a,id_eq,color,
      Int.cast_mul]
    ring
  simp only [mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  have val := entry A.good τ (onPart A.S A.good j) u
  simp only [overQ,Matrix.map_apply,Int.coe_castRingHom,val,a,id_eq,Int.cast_mul]
  ring

private lemma restored_ker (tr : Tracked A.hostData.S R.V) (τ : BlockSigns A.S) :
    (changeSigns R.out (restore R τ)).space true = (changeSigns A.S τ).space true := by
  ext x
  rw [kernel_iff,kernel_iff]
  change (x ∈ kernel R.out.M ∧ overQ (signedCoupling R.out (restore R τ)) *ᵥ x = 0) ↔
    (x ∈ kernel A.S.M ∧ overQ (signedCoupling A.S τ) *ᵥ x = 0)
  have big (w : Fin R.out.v) (le : A.S.v ≤ w.val) :
      (overQ (signedCoupling R.out (restore R τ)) *ᵥ x) w = (overQ R.out.P *ᵥ x) w := by
    simp [mulVec,dotProduct,overQ,restored_entry,extend,not_lt.mpr le]
  constructor
  · rintro ⟨hm,hp⟩
    have h := (projecting R tr x).mpr ⟨hm,fun w hw ↦ (big w hw).symm.trans (congrFun hp w)⟩
    refine ⟨h,funext fun u ↦ ?_⟩
    let w := Fin.castLE R.vertices u
    exact (restored_old R tr τ h w u rfl).symm.trans (congrFun hp w)
  rintro ⟨hm,hp⟩
  obtain ⟨h,z⟩ := (projecting R tr x).mp hm
  refine ⟨h,funext fun w ↦ ?_⟩
  by_cases lt : w.val < A.S.v
  · exact (restored_old R tr τ hm w ⟨_,lt⟩ rfl).trans (congrFun hp _)
  exact (big w (le_of_not_gt lt)).trans (z w (le_of_not_gt lt))

end

section

variable {A : Input} (R : Result A)

/-- Aligning the original terminal signs suffices. The common factor left by
list recovery is absorbed at the private vertices of that component. -/
private lemma aligned (tr : Tracked A.hostData.S R.V) (τ : BlockSigns A.S)
    (g : Fin A.S.v → ℤˣ) (agree : ∀ i u, (∃ j ∈ A.S.part i, A.S.P u j ≠ 0) →
      τ i u * ε (A.S.Λ i) u = g u) :
    (changeSigns R.out (restore R τ)).linkGraph.Balanced := by
  choose b hb using relative_sign A.firstSplit
  let Uses := fun (w : Fin R.out.v) (p : Fin A.firstSplit.roots.card) ↦
    ∃ j ∈ A.firstSplit.F p, R.V.P w (old A.n R.d j) ≠ 0
  let localSign := fun w ↦ if h : ∃ p, Uses w p then b h.choose else 1
  have fixed (w : Fin R.out.v) (big : A.S.v+2 ≤ w.val) (p) (hp : Uses w p) :
      localSign w = b p := by
    have ex : ∃ p, Uses w p := ⟨p,hp⟩
    rw [show localSign w = b ex.choose from dite_eq_left ex]
    obtain ⟨j,hj,nj⟩ := ex.choose_spec
    obtain ⟨l,hl,nl⟩ := hp
    have eq := tr.separate w big (Fin.castAdd 2 ex.choose) (Fin.castAdd 2 p)
      (Fin.castAdd 2 j) ((mem_old _ _ _).mpr hj) (Fin.castAdd 2 l) ((mem_old _ _ _).mpr hl) nj nl
    exact congrArg b ((Fin.castAddEmb 2).injective eq)
  let vertex (w : Fin R.out.v) := if h : w.val < A.S.v then g ⟨w.val,h⟩ else localSign w
  apply balanced (system R.charts.1 _) vertex (fun k ↦ b (ancestor R k))
  change ∀ k : Fin R.out.t, ∀ w : Fin R.out.v, ∀ s,
    (orient (restore R τ k) (R.out.Λ k)).sign w = some s → s = b (ancestor R k) * vertex w
  intro k w s hs
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hs
  rcases inherited R k w a ha with ⟨u,eu,h⟩ | ⟨big,rfl,hw⟩
  · let p := ancestor R k
    obtain ⟨nz,_,eq⟩ := hb p u a h
    have par : parent R k = color A (A.firstSplit.root p) :=
      first_color A p (ancestry R k (sample_mem R.charts.1 k))
    have ok : ∃ j ∈ A.S.part (parent R k), A.S.P u j ≠ 0 := by
      obtain ⟨j,hj,ne⟩ := source A.S.M A.S.P (private_tu A.good)
        (coherent A.good _ (onPart A.S A.good)) p u nz
      refine ⟨j,?_,ne⟩
      rw [par,← first_color A p hj]
      exact onPart _ _ _
    have e : a = b p * ε (A.S.Λ (parent R k)) u := by
      rw [par]; exact eq
    have lt : w.val < A.S.v := by omega
    change extend (τ (parent R k)) w * a = b p * vertex w
    rw [e,extend,dite_eq_left lt,show vertex w = g ⟨w.val,lt⟩ from dite_eq_left lt,
      show (⟨w.val,lt⟩ : Fin A.S.v) = u from Fin.ext eu,mul_left_comm,agree _ _ ok]
  have le : ¬ w.val < A.S.v := by omega
  change extend (τ (parent R k)) w * 1 = _ * vertex w
  rw [extend,dite_eq_right le,show vertex w = localSign w from dite_eq_right le,fixed w big _ hw,
    one_mul,Int.units_mul_self]

end

private lemma align (A : Input) (R : Result (canonical A))
    (tr : Tracked (canonical A).hostData.S R.V) (I : Finset (Fin A.S.t)) (small : I.card ≤ 1) :
    ∃ σ : BlockSigns A.S, (∀ i ∈ I, σ i = 1) ∧
      (changeSigns R.out (restore R (label A.S σ))).linkGraph.Balanced := by
  let b := fun i u ↦ label A.S 1 i u * ε ((canonical A).S.Λ i) u
  let g := fun u ↦ if h : I.Nonempty then b h.choose u else 1
  let σ : BlockSigns A.S := fun i u ↦ g u * b i u
  refine ⟨σ,?_,aligned R tr _ g ?_⟩
  · intro i hi
    have hn : I.Nonempty := ⟨i,hi⟩
    have eq : hn.choose = i := card_le_one.mp small _ hn.choose_spec _ hi
    funext u
    change g u * b i u = 1
    rw [show g u = b hn.choose u from dite_eq_left hn,eq,Int.units_mul_self]
  change ∀ i : Fin A.S.t, ∀ u : Fin A.S.v, (∃ j ∈ A.S.part i, signedCoupling A.S (label A.S 1) u j ≠ 0) →
    label A.S σ i u * ε ((canonical A).S.Λ i) u = g u
  rintro i u ⟨j,hj,ne⟩
  have nz : A.S.P u j ≠ 0 := fun e ↦ ne (by rw [entry A.good _ hj,e,mul_zero])
  rw [label_mul A.good _ i u ⟨j,hj,nz⟩,mul_assoc]
  change g u * b i u * b i u = _
  rw [mul_assoc,Int.units_mul_self,mul_one]

end threeTerminalsAndTheMinorSet_aux_switch

namespace threeTerminalsAndTheMinorSet_aux_locality

open GroupSFM
open threeTerminalsAndTheMinorSet_aux_switch threeTerminalsAndTheMinorSet_aux_erase
open threeTerminalsAndTheMinorSet_aux_switch renaming label → rowSigns

variable {Ω : Type}

/-- A tabulation index is fixed across the sign choices. -/
private structure Context (Ω : Type) where
  data : Ω → Input
  src : ∀ u, BlockSigns (data u).S → Value

namespace Context

variable (C : Context Ω)

private abbrev Signs (u) := BlockSigns (C.data u).S

private abbrev Instance := Σ u, C.Signs u

private abbrev Field := ∀ u, C.Signs u → Value

private def size (i : C.Instance) :=
  (C.data i.1).size + (start (chartInput (C.data i.1).S (signedCoupling (C.data i.1).S i.2))).width

private abbrev flat (y : C.Field) := fun i : C.Instance ↦ y i.1 i.2

private abbrev Fits (y : C.Field) := Seed.Integral.Fits C.size (fun _ _ ↦ True) (C.flat y)

private def next (n : Ω → ℕ) : Context (Steps n) :=
  ⟨fun i ↦ C.data i.1,fun i σ ↦ .pair (C.src i.1 σ) (.idx i.2.val)⟩

private def One (y : C.Field) := ∀ u, ∃ I : Finset (Fin (C.data u).S.t), I.card ≤ 1 ∧
  ∀ σ τ, (∀ i ∈ I, σ i = τ i) → y u σ = y u τ

end Context

private def Calc (C : Context Ω) (y : C.Field) :=
  ∃ (p : Program) (t : C.Instance → Cost),
    (∀ u, Blockwise (C.data u).S p (C.src u) (y u)) ∧
    (∀ i, p.Exec (C.flat C.src i) (t i) (C.flat y i)) ∧
    (∀ i, (t i).calls = 0) ∧ Time C.size (fun i ↦ (t i).time) ∧ Time C.size (fun i ↦ (t i).bits)

namespace Calc

variable {C : Context Ω} {x y z : C.Field}

private lemma out (h : Calc C y) : C.Fits y := by
  obtain ⟨_,_,_,he,_,ht,hb⟩ := h
  exact ⟨ht.mono fun i ↦ (finalHost_aux_bound (he i)).2.2.1,
    hb.mono fun i ↦ (finalHost_aux_bound (he i)).2.2.2⟩

private lemma src (h : Calc C y) : C.Fits C.src := by
  obtain ⟨_,_,_,he,_,ht,hb⟩ := h
  exact ⟨ht.mono fun i ↦ (finalHost_aux_bound (he i)).1,
    hb.mono fun i ↦ (finalHost_aux_bound (he i)).2.1⟩

private lemma both (h : Calc C y) (k : Calc C z) : Calc C (fun u σ ↦ .pair (y u σ) (z u σ)) := by
  obtain ⟨yt,yw⟩ := h.out
  obtain ⟨zt,zw⟩ := k.out
  obtain ⟨p,a,hp,ha,ac,atime,aw⟩ := h
  obtain ⟨q,b,hq,hb,bc,bt,bw⟩ := k
  have op := ((((Small.const 1).add yt).add zt).add ((yt.add zt).add (.const 1))).pow 2
  exact ⟨.pair p q,fun i ↦ Cost.pair (a i) (b i) (C.flat y i) (C.flat z i),
    fun u ↦ .pair (hp u) (hq u),fun i ↦ .pair (ha i) (hb i),
    fun i ↦ by simp [Cost.join,Cost.pair,ac,bc],
    ((atime.add bt).add (.const 1)).add op,(aw.max bw).max (yw.max zw)⟩

private lemma step (h : Calc C y) {p : ICode}
    (loc : ∀ u, Blockwise (C.data u).S (.code p) (y u) (z u))
    (run : Seed.Integral.Runs C.size (fun _ _ ↦ True) (C.flat y) p (C.flat z)) : Calc C z := by
  obtain ⟨q,a,hq,ha,ac,atime,aw⟩ := h
  obtain ⟨b,hb,bt,bw⟩ := run
  exact ⟨.comp q (.code p),fun i ↦ (a i).join (b i),fun u ↦ .comp (hq u) (loc u),
    fun i ↦ .comp (ha i) (.code (hb i)),fun i ↦ by
      simp [Cost.join,ac,(Seed.Integral.noCalls (hb i)).1],(atime.add bt).add (.const 1),aw.max bw⟩

private lemma fst (h : Calc C (fun u σ ↦ .pair (y u σ) (z u σ))) : Calc C y :=
  h.step (p := .rational (.prim .fst)) (fun _ ↦ .fst) (Seed.Integral.Fits.first h.out)

private lemma snd (h : Calc C (fun u σ ↦ .pair (y u σ) (z u σ))) : Calc C z :=
  h.step (p := .rational (.prim .snd)) (fun _ ↦ .snd) (Seed.Integral.Fits.second h.out)

variable {n : Ω → ℕ} {f : ∀ u, C.Signs u → Fin (n u) → Value}

private lemma len (h : Calc C (fun u σ ↦ .vec (n u) (f u σ))) :
    Calc C (fun u _ ↦ .idx (n u)) :=
  h.step (p := .rational (.prim .len)) (fun _ ↦ .len)
    (h.out.prim .len .len (fun _ ↦ rfl) fun _ ↦ rfl)

private lemma get (h : Calc C (fun u σ ↦ .vec (n u) (f u σ))) {i : ∀ u, Fin (n u)}
    (hi : Calc C (fun u _ ↦ .idx (i u).val)) : Calc C (fun u σ ↦ f u σ (i u)) := by
  refine (h.both hi).step (p := .rational (.prim .get)) (fun u ↦ .get (i u)) ?_
  refine (h.both hi).out.prim .get .get ?_ ?_
  · intro j; simp only [Context.flat,WithLiterals.Prim.eval,dite_eq_left (i j.1).isLt]
  intro j; simp only [Context.flat,Prim.eval,dite_eq_left (i j.1).isLt]

private lemma index (h : Calc C (fun u _ ↦ .idx (n u))) :
    Time C.size (fun i ↦ n i.1) :=
  h.out.1.mono fun _ ↦ Nat.le_succ _

private lemma vec (h : Calc C (fun u _ ↦ .idx (n u)))
    (body : Calc (C.next n) (fun i σ ↦ f i.1 σ i.2)) :
    Calc C (fun u σ ↦ .vec (n u) (f u σ)) := by
  have idx := h.index
  obtain ⟨p,a,hp,ha,ac,atime,aw⟩ := h
  obtain ⟨q,b,hq,hb,bc,bt,bw⟩ := body
  let re : Steps (fun i : C.Instance ↦ n i.1) → (C.next n).Instance :=
    fun j ↦ ⟨⟨j.1.1,j.2⟩,j.1.2⟩
  obtain ⟨time,bits⟩ := Seed.Euclidean.iterations (t := fun j ↦ b (re j)) (P := fun _ _ ↦ True)
    idx (bt.pull re) (bw.pull re)
  refine ⟨.tab p q,fun i ↦ (a i).join (.many fun j ↦ b (re ⟨i,j⟩)),
    fun u ↦ .tab (hp u) (fun j ↦ hq ⟨u,j⟩),fun i ↦ .tab (ha i) (fun j ↦ hb (re ⟨i,j⟩)),
    ?_,(atime.add time).add (.const 1),aw.max bits⟩
  intro i
  simp [Cost.join,Cost.many,ac,bc]

private def token : Value := .pair (.idx 1) (.rat 1)

private lemma init {p : ICode} (loc : ∀ u, Blockwise (C.data u).S (.code p) (C.src u) (y u))
    (run : Seed.Integral.Runs C.size (fun _ _ ↦ True) (C.flat C.src) p (C.flat y)) : Calc C y := by
  obtain ⟨t,h,ht,hb⟩ := run
  exact ⟨_,t,loc,fun i ↦ .code (h i),fun i ↦ (Seed.Integral.noCalls (h i)).1,ht,hb⟩

private lemma fitsNext (h : Calc C (fun u _ ↦ .idx (n u))) : (C.next n).Fits (C.next n).src := by
  let re : (C.next n).Instance → C.Instance := fun i ↦ ⟨i.1.1,i.2⟩
  have hi : Time (C.next n).size (fun i ↦ (Value.idx i.1.2.val).words) :=
    (h.index.pull re).mono fun i ↦ i.1.2.isLt
  exact ⟨(((h.src.1.pull re).add hi).add (.const 1)),(h.src.2.pull re).max (.const 0)⟩

private lemma down (hy : Calc C y) (h : Calc C (fun u _ ↦ .idx (n u))) :
    Calc (C.next n) (fun i σ ↦ y i.1 σ) := by
  let re : (C.next n).Instance → C.Instance := fun i ↦ ⟨i.1.1,i.2⟩
  have pre : Calc (C.next n) (fun i σ ↦ C.src i.1 σ) :=
    init (p := .rational (.prim .fst)) (fun _ ↦ .fst) (Seed.Integral.Fits.first h.fitsNext)
  obtain ⟨p,a,hp,ha,ac,atime,aw⟩ := pre
  obtain ⟨q,b,hq,hb,bc,bt,bw⟩ := hy
  exact ⟨.comp p q,fun i ↦ (a i).join (b (re i)),fun u ↦ .comp (hp u) (hq u.1),
    fun i ↦ .comp (ha i) (hb (re i)),fun i ↦ by simp [Cost.join,ac,bc],
    (atime.add (bt.pull re)).add (.const 1),aw.max (bw.pull re)⟩

private lemma idx (h : Calc C (fun u _ ↦ .idx (n u))) :
    Calc (C.next n) (fun i _ ↦ .idx i.2.val) :=
  init (p := .rational (.prim .snd)) (fun _ ↦ .snd) (Seed.Integral.Fits.second h.fitsNext)

/-- Work on a whole array is allowed once its dependence has been localized. -/
private lemma work (seed : Calc C (fun _ _ ↦ token)) (h : Calc C y) (one : C.One y)
    (code : ∀ E : Env C.Instance, SP E (C.flat y) → SP E (C.flat z)) : Calc C z := by
  let E : Env C.Instance := ⟨fun _ ↦ silent,C.size,C.flat y,fun _ _ ↦ True,h.out.1,h.out.2⟩
  obtain ⟨q,b,hb,bc,bt,bw⟩ := finalHost_aux_seed (E := E) (fun _ ↦ rfl) (code E (Run.arg E))
  obtain ⟨p,a,hp,ha,ac,atime,aw⟩ := seed.both h
  refine ⟨.comp p q,fun i ↦ (a i).join (b i),?_,fun i ↦ .comp (ha i) (hb i),
    fun i ↦ by simp [Cost.join,ac,bc],(atime.add bt).add (.const 1),aw.max bw⟩
  intro u
  obtain ⟨I,small,reads⟩ := one u
  refine .comp (hp u) (.work I small ?_ (fun σ ↦ ⟨_,hb ⟨u,σ⟩⟩))
  intro σ τ same
  exact congrArg (Value.pair token) (reads σ τ same)

private lemma fixed (seed : Calc C (fun _ _ ↦ token)) {Y : Ω → Value}
    (h : Calc C (fun u _ ↦ Y u))
    (code : ∀ E : Env C.Instance, SP E (fun i ↦ Y i.1) → SP E (C.flat z)) : Calc C z :=
  work seed h (fun _ ↦ ⟨∅,by simp,fun _ _ _ ↦ rfl⟩) code

private lemma single (seed : Calc C (fun _ _ ↦ token)) (h : Calc C y)
    (i : ∀ u, Fin (C.data u).S.t)
    (one : ∀ u σ τ, σ (i u) = τ (i u) → y u σ = y u τ)
    (code : ∀ E : Env C.Instance, SP E (C.flat y) → SP E (C.flat z)) : Calc C z :=
  work seed h (fun u ↦ ⟨{i u},by simp,fun σ τ eq ↦ one u σ τ (eq _ (by simp))⟩) code

end Calc
open Calc (token)
open Finset

variable {C : Context Ω}

private def raw (C : Context Ω) : C.Field :=
  fun u σ ↦ chartInput (C.data u).S (signedCoupling (C.data u).S σ)

private def signs {n : ℕ} (s : Fin n → ℤˣ) := Value.integerVector (fun i ↦ (s i : ℤ))

private def labels (C : Context Ω) : C.Field :=
  fun u σ ↦ .vec (C.data u).S.t fun i ↦ signs (rowSigns (C.data u).S σ i)

private lemma polarity_code {E : Env Ω} {n : Ω → ℕ} {x : ∀ u, Fin (n u) → ℤ}
    (h : SP E (fun u ↦ .integerVector (x u))) :
    SP E (fun u ↦ .rat ((polarity (x u) : ℤ) : ℚ)) := by
  let bad := fun u j ↦ x u j < 0 ∧ ∀ l, l < j → x u l = 0
  have test : SP E (fun u ↦ .bit (decide (∃ j, bad u j))) := by
    refine h.len.any (R := bad) fun F f j ↦ ?_
    have l := (h.pull f).get (i := Sigma.snd) j
    have neg := (l.ltQ (Run.zeroQ F)).iff (B := fun u ↦ x u.1 u.2 < 0) (fun _ ↦ by simp)
    refine neg.conj (Q := fun _ _ ↦ True) (B := fun u ↦ ∀ i, i < u.2 → x u.1 i = 0) ?_
    refine (h.len.pull f).all (R := fun u i ↦ i < u.2 → x u.1 i = 0) fun G g k ↦ ?_
    have val := (h.pull (g.trans f)).get (i := Sigma.snd) k
    exact ((k.lt (j.pull g)).conj (val.eqQ (Run.zeroQ G)).neg).neg.iff fun u ↦ by simp
  refine (test.ite (Run.oneQ E).negQ (Run.oneQ E)).congr fun u ↦ ?_
  unfold polarity
  unfold bad
  split <;> simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]

private lemma row_read {n : ℕ} {S : TUBlocks n} (h : System S) {i : Fin S.t}
    {σ τ : BlockSigns S} (same : σ i = τ i) (u : Fin S.v) :
    rowAt S σ i u = rowAt S τ i u := by
  funext j
  unfold rowAt
  have hj := (S.part i).orderEmbOfFin_mem rfl j
  rw [entry h σ hj,entry h τ hj,same]

private lemma label_read {n : ℕ} {S : TUBlocks n} (h : System S) {i : Fin S.t}
    {σ τ : BlockSigns S} (same : σ i = τ i) :
    rowSigns S σ i = rowSigns S τ i :=
  funext fun u ↦ congrArg polarity (row_read h same u)

private lemma sign_cell (seed : Calc C (fun _ _ ↦ token)) (h : Calc C (raw C))
    {i : ∀ u, Fin (C.data u).S.t} {w : ∀ u, Fin (C.data u).S.v}
    (hi : Calc C (fun u _ ↦ .idx (i u).val)) (hw : Calc C (fun u _ ↦ .idx (w u).val)) :
    Calc C (fun u σ ↦ .rat ((rowSigns (C.data u).S σ (i u) (w u) : ℤ) : ℚ)) := by
  let F := fun u ↦ (C.data u).S.part (i u)
  let col := fun u ↦ (F u).orderEmbOfFin rfl
  have masks : Calc C (fun u _ ↦ .mask (F u)) := h.snd.snd.snd.get (i := i) hi
  have cols : Calc C (fun u _ ↦ .vec (F u).card fun j ↦ .idx (col u j).val) :=
    Calc.fixed seed masks fun E h ↦ h.orderedIndices (fun _ ↦ rfl)
  have row := h.snd.snd.fst.get (i := w) hw
  have data : Calc C (fun u σ ↦ .integerVector (rowAt (C.data u).S σ (i u) (w u))) := by
    let k := cols.len
    exact k.vec (f := fun u σ j ↦ .rat (rowAt (C.data u).S σ (i u) (w u) j))
      ((row.down k).get (i := fun a ↦ col a.1 a.2) ((cols.down k).get (i := Sigma.snd) k.idx))
  apply Calc.single seed data i
  · exact fun u σ τ e ↦ congrArg Value.integerVector (row_read (C.data u).good e (w u))
  intro E ht
  exact polarity_code (x := fun a : C.Instance ↦ rowAt (C.data a.1).S a.2 (i a.1) (w a.1)) ht

private lemma label_code (seed : Calc C (fun _ _ ↦ token)) (h : Calc C (raw C)) :
    Calc C (labels C) := by
  let k := h.snd.snd.snd.len
  let v := (h.snd.snd.fst.len.down k)
  refine k.vec (f := fun u σ i ↦ signs (rowSigns (C.data u).S σ i)) ?_
  refine v.vec (f := fun a σ w ↦ .rat ((rowSigns (C.data a.1).S σ a.2 w : ℤ) : ℚ)) ?_
  exact sign_cell (C := (C.next _).next _) ((seed.down k).down v) ((h.down k).down v)
    (i := fun a ↦ a.1.2) (w := Sigma.snd) (k.idx.down v) v.idx

private lemma color_code (seed : Calc C (fun _ _ ↦ token)) (h : Calc C (raw C))
    {j : ∀ u, Fin (C.data u).n} (hj : Calc C (fun u _ ↦ .idx (j u).val)) :
    Calc C (fun u _ ↦ .idx (color (C.data u) (j u)).val) := by
  have data := h.snd.snd.snd.both hj
  refine Calc.fixed seed data ?_
  intro E hd
  let A := fun i : C.Instance ↦ C.data i.1
  have masks : SP E (fun i ↦ .vec (A i).S.t fun l ↦ .mask ((A i).S.part l)) := hd.fst
  have k : SP E (fun i ↦ .idx (j i.1).val) := hd.snd
  have sel := masks.len.selectIndex (R := fun i l ↦ j i.1 ∈ (A i).S.part l)
    (fun i ↦ (A i).good.2.1 (j i.1)) fun F f hi ↦
      ((masks.pull f).get (i := Sigma.snd) hi).mem
        (i := fun i : Steps (fun i : C.Instance ↦ (A i).S.t) ↦ j i.1.1) (k.pull f)
  refine sel.congr fun i ↦ ?_
  have eq : Machine.pick ((A i).good.2.1 (j i.1)) = color (A i) (j i.1) := by
    by_contra ne
    exact disjoint_left.mp ((A i).good.1.2.1 ne) (pick_spec ((A i).good.2.1 (j i.1)))
      (onPart (A i).S (A i).good (j i.1))
  exact congrArg (fun l ↦ Value.idx (Fin.val l)) eq

private lemma normalize_entry (A : Input) (σ : BlockSigns A.S) (u : Fin A.S.v) (j : Fin A.n) :
    (rowSigns A.S σ (color A j) u : ℤ) * signedCoupling A.S σ u j = (canonical A).S.P u j := by
  have hj := onPart A.S A.good j
  change _ = signedCoupling A.S (rowSigns A.S 1) u j
  rw [entry A.good _ hj,entry A.good _ hj]
  by_cases ne : A.S.P u j = 0
  · rw [ne,mul_zero,mul_zero,mul_zero]
  rw [label_mul A.good σ _ _ ⟨_,hj,ne⟩,Units.val_mul,mul_mul_mul_comm,Int.units_coe_mul_self,
    one_mul]

private lemma normal_cell (seed : Calc C (fun _ _ ↦ token)) (h : Calc C (raw C))
    (hs : Calc C (labels C)) {j : ∀ u, Fin (C.data u).n} {w : ∀ u, Fin (C.data u).S.v}
    (hw : Calc C (fun u _ ↦ .idx (w u).val)) (hj : Calc C (fun u _ ↦ .idx (j u).val)) :
    Calc C (fun u _ ↦ .rat ((canonical (C.data u)).S.P (w u) (j u))) := by
  let i := fun u ↦ color (C.data u) (j u)
  have hi := color_code seed h (j := j) hj
  have a := (hs.get (i := i) hi).get (i := w) hw
  have b := (h.snd.snd.fst.get (i := w) hw).get (i := j) hj
  refine Calc.single seed (a.both b) i ?_ ?_
  · intro u σ τ e
    have eq := label_read (C.data u).good (i := i u) e
    have eq' : signedCoupling (C.data u).S σ (w u) (j u) =
        signedCoupling (C.data u).S τ (w u) (j u) := by
      have mem : j u ∈ (C.data u).S.part (i u) := onPart _ _ _
      rw [entry (C.data u).good σ mem,entry (C.data u).good τ mem,e]
    exact congrArg₂ Value.pair (congrArg (fun s ↦ Value.rat ((s : ℤˣ) : ℤ))
      (congrFun eq (w u))) (congrArg (fun z : ℤ ↦ Value.rat z) eq')
  intro E data
  refine (data.fst.mulQ data.snd).congr fun x ↦ ?_
  exact congrArg Value.rat ((Int.cast_mul _ _).symm.trans
    (congrArg (fun z : ℤ ↦ (z : ℚ)) (normalize_entry (C.data x.1) x.2 (w x.1) (j x.1))))

private lemma normal (seed : Calc C (fun _ _ ↦ token)) (h : Calc C (raw C))
    (hs : Calc C (labels C)) : Calc C (fun u _ ↦ (canonical (C.data u)).src) := by
  refine h.fst.both (h.snd.fst.both (Calc.both ?_ h.snd.snd.snd))
  let v := h.snd.snd.fst.len
  let n := h.fst.down v
  refine v.vec (f := fun u _ w ↦ .integerVector ((canonical (C.data u)).S.P w)) ?_
  refine n.vec (f := fun a _ j ↦ .rat ((canonical (C.data a.1)).S.P a.2 j)) ?_
  exact normal_cell (C := (C.next _).next _) ((seed.down v).down n) ((h.down v).down n)
    ((hs.down v).down n) (w := fun a ↦ a.1.2) (j := Sigma.snd) (v.idx.down n) n.idx

private lemma reduce (seed : Calc C (fun _ _ ↦ token)) (h : Calc C (raw C))
    (hs : Calc C (labels C)) :
    ∃ R : ∀ u, Result (canonical (C.data u)),
      (∀ u, Tracked (canonical (C.data u)).hostData.S (R u).V) ∧
      Calc C (fun u _ ↦ (R u).answer) := by
  obtain ⟨q,d,e,run⟩ := threeTerminalsAndTheMinorSet_aux_code.program
  let A := fun u ↦ canonical (C.data u)
  choose t y exe free tm bt answer using fun u ↦ run (A u)
  choose P eq using answer
  let R := fun u ↦ threeTerminalsAndTheMinorSet_aux_code.actual (A := A u) (P u)
  have pre := seed.both (normal seed h hs)
  have size : Time C.size (fun i ↦ (A i.1).size) :=
    Small.base.mono fun i ↦ Nat.le_add_right _ _
  have bound := (size.add pre.out.2).add (.const 2)
  have exec (u) : q.Exec (start (A u).src) (t u) (R u).answer := eq u ▸ exe u
  obtain ⟨p,a,hp,ha,ac,atime,aw⟩ := pre
  refine ⟨R,fun u ↦ tracked (P u),.comp p q,fun i ↦ (a i).join (t i.1),
    fun u ↦ .comp (hp u) (.work ∅ (by simp) (fun _ _ _ ↦ rfl) (fun _ ↦ ⟨_,exec u⟩)),
    fun i ↦ .comp (ha i) (exec i.1),fun i ↦ by simp [Cost.join,ac,free],?_,?_⟩
  · exact (atime.add ((bound.pow d).mono (fun i ↦ tm i.1))).add (.const 1)
  exact aw.max ((bound.pow e).mono (fun i ↦ bt i.1))

section

variable {E : Env Ω} {v m n : Ω → ℕ} {s : ∀ u, Fin (v u) → ℤˣ}
    {w : ∀ u, Fin (m u)}

private lemma extended (hs : SP E (fun u ↦ signs (s u))) (hw : SP E (fun u ↦ .idx (w u).val)) :
    SP E (fun u ↦ .rat ((extend (s u) (w u) : ℤ) : ℚ)) := by
  refine (hw.lt hs.len).branchOn ?_ ?_
  · intro F f
    exact ((hs.pull f).get (i := fun u ↦ ⟨(w u.val).val,u.property⟩) (hw.pull f)).congr
      fun u ↦ by rw [extend,dite_eq_left u.property]
  intro F f
  exact (Run.oneQ F).congr fun u ↦ by rw [extend,dite_eq_right u.property]; simp

private lemma orient_code {L : ∀ u, TerminalList (m u)}
    (hs : SP E (fun u ↦ signs (s u))) (hl : SP E (fun u ↦ (L u).input)) :
    SP E (fun u ↦ (orient (extend (s u)) (L u)).input) := by
  refine hl.fst.both (hl.snd.len.vec ?_)
  intro F f hw
  have a := extended (E := F) (s := fun u ↦ s u.1) (w := Sigma.snd) (hs.pull f) hw
  have b := threeTerminalsAndTheMinorSet_aux_code.epsInt (E := F) (L := fun u ↦ L u.1)
    (a := Sigma.snd) (hl.pull f) hw
  have c := ((hl.snd.pull f).get (i := Sigma.snd) hw).fst
  have neg := (a.mulQ b).eqQ (Run.oneQ F).negQ
  refine (c.both (c.holds.conj neg)).congr fun u ↦ ?_
  let t := extend (s u.1) u.2
  change Value.pair (.bit ((L u.1).sign u.2).isSome)
    (.bit (decide (((L u.1).sign u.2).isSome = true ∧
      ((t : ℤ) : ℚ) * (threeTerminalsAndTheMinorSet_aux_local.ε (L u.1) u.2 : ℤ) = -1))) = _
  cases eq : (L u.1).sign u.2 with
  | none => simp [orient,eq]
  | some b =>
    rcases Int.units_eq_one_or t with e|e <;> rcases Int.units_eq_one_or b with rfl|rfl <;>
      simp [orient,threeTerminalsAndTheMinorSet_aux_local.ε,eq,← show t = extend (s u.1) u.2 from rfl,e] <;> decide

private lemma terms_code {r : Ω → ℕ} {a : ∀ u, Fin (r u) → Fin (m u) → ℤ}
    (hs : SP E (fun u ↦ signs (s u)))
    (ha : SP E (fun u ↦ .vec (r u) fun i ↦ .integerVector (a u i))) :
    SP E (fun u ↦ .vec (r u) fun i ↦ .integerVector (act (extend (s u)) (a u i))) := by
  refine ha.len.vec fun F f hi ↦ ?_
  have h := (ha.pull f).get (i := Sigma.snd) hi
  refine h.len.vector fun G g hw ↦ ?_
  have a' := extended (E := G) (s := fun u ↦ s u.1.1) (w := Sigma.snd) (hs.pull (g.trans f)) hw
  exact (a'.mulQ ((h.pull g).get (i := Sigma.snd) hw)).congr fun _ ↦ by simp [act]

private lemma desc_code {U : ∀ u, TUBlocks (n u)} {i : ∀ u, Fin (U u).t}
    {D : ∀ u, Description (U u) (i u)} {τ : ∀ u, BlockSigns (U u)}
    (eq : ∀ u, τ u (i u) = extend (s u))
    (hs : SP E (fun u ↦ signs (s u))) (hd : SP E (fun u ↦ (D u).output)) :
    SP E (fun u ↦ (turn (τ u) (D u)).output) := by
  have terms := terms_code (a := fun u ↦ (D u).B.a) hs hd.snd.fst
  refine (hd.fst.both (terms.both hd.snd.snd)).congr fun u ↦ ?_
  unfold Description.output turn
  simp only [eq]
  rfl

end

section

variable {R : ∀ u, Result (canonical (C.data u))}

private lemma coupling_cell (seed : Calc C (fun _ _ ↦ token)) (h : Calc C (raw C))
    (hs : Calc C (labels C)) (hr : Calc C (fun u _ ↦ (R u).answer))
    {w : ∀ u, Fin (R u).out.v} {j : ∀ u, Fin (C.data u).n}
    (hw : Calc C (fun u _ ↦ .idx (w u).val)) (hj : Calc C (fun u _ ↦ .idx (j u).val)) :
    Calc C (fun u σ ↦ .rat (signedCoupling (R u).out
      (restore (R u) (rowSigns (C.data u).S σ)) (w u) (j u))) := by
  let i := fun u ↦ color (C.data u) (j u)
  have hi := color_code seed h (j := j) hj
  have a := hs.get (i := i) hi
  have b := (hr.fst.snd.snd.fst.get (i := w) hw).get (i := j) hj
  refine Calc.single seed (a.both (hw.both b)) i ?_ ?_
  · intro u σ τ e
    exact congrArg (fun z ↦ Value.pair (signs z) _) (label_read (C.data u).good (i := i u) e)
  intro E data
  have ext := extended (E := E)
    (s := fun x : C.Instance ↦ rowSigns (C.data x.1).S x.2 (i x.1))
    (w := fun x : C.Instance ↦ w x.1) data.fst data.snd.fst
  refine (ext.mulQ data.snd.snd).congr fun x ↦ ?_
  exact congrArg Value.rat ((Int.cast_mul _ _).symm.trans
    (congrArg (fun z : ℤ ↦ (z : ℚ)) (restored_entry (R x.1) (rowSigns (C.data x.1).S x.2)
      (w x.1) (j x.1)).symm))

private lemma matrix_code {m n : Ω → ℕ}
    (M : ∀ u, C.Signs u → Matrix (Fin (m u)) (Fin (n u)) ℤ)
    (hm : Calc C (fun u _ ↦ .idx (m u))) (hn : Calc C (fun u _ ↦ .idx (n u)))
    (body : Calc ((C.next m).next (fun a ↦ n a.1))
      (fun a σ ↦ .rat (M a.1.1 σ a.1.2 a.2))) :
    Calc C (fun u σ ↦ .integerMatrix (M u σ)) := by
  refine hm.vec (f := fun u σ w ↦ .integerVector (M u σ w)) ?_
  exact (hn.down hm).vec (f := fun a σ j ↦ .rat (M a.1 σ a.2 j)) body

set_option maxHeartbeats 2400000 in
private lemma coupling_code (seed : Calc C (fun _ _ ↦ token)) (h : Calc C (raw C))
    (hs : Calc C (labels C)) (hr : Calc C (fun u _ ↦ (R u).answer)) :
    Calc C (fun u σ ↦ .integerMatrix (signedCoupling (R u).out
      (restore (R u) (rowSigns (C.data u).S σ)))) := by
  let m := fun u ↦ (R u).out.v
  let n := fun u ↦ (C.data u).n
  have v : Calc C (fun u _ ↦ .idx (m u)) := hr.fst.snd.snd.fst.len
  have l : Calc C (fun u _ ↦ .idx (n u)) := h.fst
  let k := l.down v
  refine matrix_code (m := m) (n := n)
    (fun u σ ↦ signedCoupling (R u).out (restore (R u) (rowSigns (C.data u).S σ))) v l ?_
  exact coupling_cell (C := (C.next m).next (fun a ↦ n a.1)) (R := fun a ↦ R a.1.1)
    ((seed.down v).down k) ((h.down v).down k) ((hs.down v).down k) ((hr.down v).down k)
    (w := fun a ↦ a.1.2) (j := Sigma.snd) (v.idx.down k) k.idx

private lemma sample_code {E : Env Ω} {n : Ω → ℕ} {F : ∀ u, Finset (Fin (n u))}
    (h : SP E (fun u ↦ .mask (F u))) (ne : ∀ u, (F u).Nonempty) :
    SP E (fun u ↦ .idx (Machine.pick (ne u)).val) :=
  h.len.selectIndex (R := fun u j ↦ j ∈ F u) ne
    (fun _ f a ↦ (h.pull f).mem (X := fun i : Steps n ↦ F i.1) (i := fun i ↦ i.2) a)

set_option maxHeartbeats 1000000 in
private lemma local_code (seed : Calc C (fun _ _ ↦ token)) (h : Calc C (raw C))
    (hs : Calc C (labels C)) (hr : Calc C (fun u _ ↦ (R u).answer))
    {k : ∀ u, Fin (R u).out.t} (hk : Calc C (fun u _ ↦ .idx (k u).val)) :
    Calc C (fun u σ ↦
      let τ := restore (R u) (rowSigns (C.data u).S σ)
      .pair (.pair (.mask ((R u).out.part (k u)))
        (orient (τ (k u)) ((R u).out.Λ (k u))).input) (turn τ ((R u).desc (k u))).output) := by
  have part := hr.fst.snd.snd.snd.get (i := k) hk
  have desc := hr.snd.get (i := k) hk
  let j := fun u ↦ sample (R u).charts.1 (k u)
  have hj : Calc C (fun u _ ↦ .idx (j u).val) := by
    refine Calc.fixed seed part.fst ?_
    intro E hm
    exact sample_code (E := E) (F := fun x : C.Instance ↦ (R x.1).out.part (k x.1)) hm
      (fun x ↦ ((R x.1).charts.1.1.1 (k x.1)).1)
  let i := fun u ↦ color (C.data u) (j u)
  have a := hs.get (i := i) (color_code seed h (j := j) hj)
  refine Calc.single seed (a.both (part.both desc)) i ?_ ?_
  · intro u σ τ e
    exact congrArg₂ Value.pair (congrArg signs (label_read (C.data u).good (i := i u) e)) rfl
  intro E data
  let s := fun x : C.Instance ↦ rowSigns (C.data x.1).S x.2 (i x.1)
  have l := orient_code (E := E) (s := s) (L := fun x ↦ (R x.1).out.Λ (k x.1))
    data.fst data.snd.fst.snd
  have d := desc_code (E := E) (s := s) (U := fun x ↦ (R x.1).out) (i := fun x ↦ k x.1)
    (D := fun x ↦ (R x.1).desc (k x.1))
    (τ := fun x ↦ restore (R x.1) (rowSigns (C.data x.1).S x.2))
    (fun _ ↦ rfl) data.fst data.snd.snd
  exact (data.snd.fst.fst.both l).both d

set_option maxHeartbeats 1000000 in
private lemma produce (seed : Calc C (fun _ _ ↦ token)) (h : Calc C (raw C))
    (hs : Calc C (labels C)) (hr : Calc C (fun u _ ↦ (R u).answer)) :
    Calc C (fun u σ ↦ output (R u) (rowSigns (C.data u).S σ)) := by
  have p := coupling_code (R := R) seed h hs hr
  let t := hr.snd.len
  have data := local_code (C := C.next (fun u ↦ (R u).out.t)) (R := fun a ↦ R a.1)
    (seed.down t) (h.down t) (hs.down t) (hr.down t) (k := Sigma.snd) t.idx
  let τ := fun u σ ↦ restore (R u) (rowSigns (C.data u).S σ)
  have lists := t.vec (f := fun u σ k ↦ .pair (.mask ((R u).out.part k))
    (orient (τ u σ k) ((R u).out.Λ k)).input) data.fst
  have desc := t.vec (f := fun u σ k ↦ (turn (τ u σ) ((R u).desc k)).output) data.snd
  exact (hr.fst.fst.both (hr.fst.snd.fst.both (p.both lists))).both desc

end

private def root : Context Input :=
  ⟨id,fun A σ ↦ start (chartInput A.S (signedCoupling A.S σ))⟩

private lemma initial : root.Fits root.src := by
  let signed (i : root.Instance) : Input := ⟨i.1.n,changeSigns i.1.S i.2,system i.1.good i.2⟩
  have words := threeTerminalsAndTheMinorSet_aux_code.words.pull signed
  exact ⟨((Small.const 4).add words).add (.const 1),
    Small.base.mono fun i ↦ Nat.le_add_left _ _⟩

private lemma implementation :
    ∃ (R : ∀ A, Result (canonical A)), (∀ A, Tracked (canonical A).hostData.S (R A).V) ∧
      Calc root (fun A σ ↦ output (R A) (rowSigns A.S σ)) := by
  have seed : Calc root (fun _ _ ↦ token) :=
    Calc.init (p := .rational (.prim .fst)) (fun _ ↦ .fst) (Seed.Integral.Fits.first initial)
  have h : Calc root (raw root) :=
    Calc.init (p := .rational (.prim .snd)) (fun _ ↦ .snd) (Seed.Integral.Fits.second initial)
  have hs := label_code seed h
  obtain ⟨R,tr,hr⟩ := reduce seed h hs
  exact ⟨R,tr,produce (R := R) seed h hs hr⟩

set_option maxHeartbeats 1000000 in
private lemma certified :
    ∃ (q : Program) (d e : ℕ), ∀ A : Input, ∃ R : Result (canonical A),
      Tracked (canonical A).hostData.S R.V ∧
      BitRun q d e A.size (chartInput A.S A.S.P) (· = output R (rowSigns A.S 1)) ∧
      SignComparison q A.S (output R (rowSigns A.S 1)) := by
  obtain ⟨R,tr,p,t,loc,exec,free,⟨d,tm⟩,e,bt⟩ := implementation
  refine ⟨p,d,e,fun A ↦ ⟨R A,tr A,?_,?_⟩⟩
  · let i : root.Instance := ⟨A,1⟩
    have eq : root.flat root.src i = start (chartInput A.S A.S.P) := by
      change start (chartInput A.S (signedCoupling A.S 1)) = _
      rw [at_one]
    have cost : root.size i = A.size + (start (chartInput A.S A.S.P)).width :=
      congrArg (fun x : Value ↦ A.size + x.width) eq
    refine ⟨t i,output (R A) (rowSigns A.S 1),?_,free i,?_,?_,rfl⟩
    · exact eq ▸ exec i
    · simpa only [Nat.add_zero,cost] using tm i 0 trivial
    simpa only [Nat.add_zero,cost] using bt i 0 trivial
  refine ⟨fun σ ↦ output (R A) (rowSigns A.S σ),rfl,loc A,fun I small ↦ ?_⟩
  obtain ⟨σ,pin,bal⟩ := align A (R A) (tr A) I small
  let θ := restore (R A) (rowSigns A.S σ)
  exact ⟨σ,pin,changeSigns (R A).out θ,fun i ↦ turn θ ((R A).desc i),rfl,
    system (R A).charts.1 θ,charts (R A).charts.1 θ (R A).charts.2,bal⟩

private lemma original (A : Input) :
    (changeSigns (canonical A).S (rowSigns A.S 1)).space true = A.S.space true := by
  have eq : signedCoupling (canonical A).S (rowSigns A.S 1) = A.S.P := by
    ext u j
    change Fin A.S.v at u
    change Fin A.n at j
    have mem : j ∈ A.S.part (color A j) := onPart A.S A.good j
    refine (entry (canonical A).good (rowSigns A.S 1) (i := color A j) mem u).trans ?_
    change (rowSigns A.S 1 (color A j) u : ℤ) * signedCoupling A.S (rowSigns A.S 1) u j = A.S.P u j
    rw [entry A.good _ mem,← mul_assoc,Int.units_coe_mul_self,one_mul]
  change kernel (A.S.M.fromRows (signedCoupling (canonical A).S (rowSigns A.S 1))) = _
  rw [eq]; rfl

open graphicHostReduction_aux_construction (ker_dual)

/-- The row space and the two minor formulas only use kernel preservation and the
local connected TU charts. They do not depend on the numbering of auxiliary vertices. -/
private theorem geometry {n} {S U : TUBlocks n} {D : ∀ i, Description U i}
    (sys : System U) (ker : U.space true = S.space true) (ch : Charts U D)
    (shape : ∀ i, (threeTerminalsAndTheMinorSet_aux_local.block (D i).B).Good) :
    U.space false = S.space false ∧ MinorSet S U := by
  have rows : U.space false = S.space false := by
    rw [← Shared.Binary.dual_dual (U.space false),← ker_dual,ker,ker_dual]
    exact Shared.Binary.dual_dual (S.space false)
  have each := fun C hc ↦ threeTerminalsAndTheMinorSet_aux_incidence.component D C
    sys ch shape hc
  refine ⟨rows,?_,each⟩
  rw [← rows]
  exact threeTerminalsAndTheMinorSet_aux_parts.combineAll sys ch.2.1 each

set_option maxHeartbeats 1000000 in
private lemma conclusion (A : Input) (R : Result (canonical A))
    (tr : Tracked (canonical A).hostData.S R.V) :
    let θ := restore R (rowSigns A.S 1)
    let U := changeSigns R.out θ
    System U ∧ A.S.v ≤ U.v ∧ U.space false = A.S.space false ∧ U.space true = A.S.space true ∧
      Charts U (fun i ↦ turn θ (R.desc i)) ∧ MinorSet A.S U := by
  let θ := restore R (rowSigns A.S 1)
  let U := changeSigns R.out θ
  let D : ∀ i, Description U i := fun i ↦ turn θ (R.desc i)
  have sys : System U := system R.charts.1 θ
  have ch : Charts U D := charts R.charts.1 θ R.charts.2
  have ker : U.space true = A.S.space true :=
    (restored_ker R tr (rowSigns A.S 1)).trans (original A)
  obtain ⟨rows,minors⟩ := geometry sys ker ch (fun i ↦ (R.parts i).shape)
  exact ⟨sys,R.vertices,rows,ker,ch,minors⟩

end threeTerminalsAndTheMinorSet_aux_locality

/-- Theorem 11.3 (Three terminals and the minor set). From the matrices and column partition
alone, construct in polynomial bit time a system on the same columns with the same kernel and
row space and explicit TU trace bases. Each block has an empty list or two or three terminals.
In basis order its private matrix is T = [I T′] and its coupling is QA, with Q the terminal
differences. A vanishes on the identity columns and stacking A below T gives independent rows.
The normalized nonzero absolute maximal minors are exactly
the powers 2^j for 0 ≤ j ≤ ∑_C (q_C − η_C), and for 0 ≤ j ≤ q_C − η_C on each component C.
Here q_C is the maximum number of vertex-disjoint unbalanced cycles in C, and η_C is one if
q_C > 0 and C has no grounded vertex, zero otherwise. The construction recovers lists, removes the
ground and applies Lemma 11.2 before assembling the charts. The packing numbers occur only
in the mathematical description of the output. The algorithm need not find a packing. -/
theorem threeTerminalsAndTheMinorSet :
    ∃ (program : Program) (d e : ℕ), ∀ {n : ℕ} (S : TUBlocks n), System S →
      ∃ (S' : TUBlocks n) (D : ∀ i, Description S' i),
        let out := Value.pair S'.input (.vec S'.t fun i ↦ (D i).output)
        BitRun program d e (n + S.m + S.v + S.t) (chartInput S S.P) (· = out) ∧
        System S' ∧ S.v ≤ S'.v ∧ S'.space false = S.space false ∧ S'.space true = S.space true ∧
        Charts S' D ∧ MinorSet S S' := by
  obtain ⟨q,d,e,h⟩ := threeTerminalsAndTheMinorSet_aux_locality.certified
  refine ⟨q,d,e,?_⟩
  intro n S hs
  let A : threeTerminalsAndTheMinorSet_aux_erase.Input := ⟨n,S,hs⟩
  obtain ⟨R,tr,run,_⟩ := h A
  let θ := threeTerminalsAndTheMinorSet_aux_switch.restore R
    (threeTerminalsAndTheMinorSet_aux_switch.label S 1)
  exact ⟨threeTerminalsAndTheMinorSet_aux_switch.changeSigns R.out θ,
    fun i ↦ threeTerminalsAndTheMinorSet_aux_switch.turn θ (R.desc i),run,
    threeTerminalsAndTheMinorSet_aux_locality.conclusion A R tr⟩

end GroupOptimization.DeltaModularIP
end
