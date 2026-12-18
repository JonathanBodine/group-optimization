import GroupOptimization.GroupConstrainedIP.Lemmas.Restore.Assemble

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Restore.Layout

open Polyhedra Matrix StarRefinement Assembly Signed Finset Bonds
open scoped Classical

variable {m n p v k l : ℕ} {A : Mat ℤ p n} {K : Graph v n}
  {f : Fin m → Fin n} {T : Fin k → Fin 3 ↪ Fin m} (L : Layout l A K f T)

private theorem weighted {r : ℕ} (c : Fin r → Fin n) (x : Vec Binary r) :
    red A *ᵥ total c x = ∑ i, x i • (red A).col (c i) := by
  ext a
  rw [← Fintype.sum_fiberwise c (fun i ↦ x i • (red A).col (c i)),Finset.sum_apply]
  rw [mulVec,dotProduct]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_apply]
  change red A a j * (∑ i : {i // c i = j}, x i.val) = _
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [i.2,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem dependent (z : Fin l) : ∑ j, (red A).col (L.edge z j) = 0 := by
  let E := L.edge z
  let y := fun i ↦ if i ∈ Set.range E then (1 : Binary) else 0
  have ker : red A *ᵥ y = 0 := by
    obtain ⟨φ,hφ⟩ := potential (L.tri z) L.core.2.2.2.2.2.2
    refine (L.core.2.2.2.2.2.2 _).mpr ⟨φ,fun i ↦ ?_⟩
    have ht : i ∈ Set.range E ↔ φ (K.head i) ≠ φ (K.tail i) := by
      simpa [Set.mem_range,E] using hφ i
    by_cases hi : i ∈ Set.range E
    · exact (ite_eq_left hi).trans (bit1 (sub_ne_zero.mpr (ht.mp hi))).symm
    exact (ite_eq_right hi).trans (sub_eq_zero.mpr (not_ne_iff.mp (mt ht.mpr hi))).symm
  have h : red A *ᵥ y = ∑ j, (red A).col (E j) := by
    ext a
    simp only [mulVec,dotProduct,y,Finset.sum_apply,Matrix.col_apply,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,show (univ.filter fun i ↦ i ∈ Set.range E) = univ.image E from by
      ext; simp [Set.mem_range],sum_image (E.injective.injOn)]
  exact h.symm.trans ker

def value (x : Vec Binary m) (t : Fin l → Vec Binary 3) :=
  (∑ i : L.Free, x i • (red A).col (f i)) +
    ∑ z, ∑ j, t z j • (red A).col (L.edge z j)

def batchSum (x : Vec Binary m) (z : Fin l) (j : Fin 3) : Binary :=
  ∑ i : L.Batch z, x (L.old (i.val,j))

theorem original (x : Vec Binary m) :
    (A.submatrix id f).map (Int.castRingHom Binary) *ᵥ x = L.value x (L.batchSum x) := by
  have h : (A.submatrix id f).map (Int.castRingHom Binary) *ᵥ x =
      ∑ i, x i • (red A).col (f i) := by
    ext a
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,Matrix.col,mul_comm,red]
  rw [h,← L.all.sum_comp,Fintype.sum_sum_type,Fintype.sum_prod_type,value]
  apply congrArg ((∑ i : L.Free, x i • (red A).col (f i)) + ·)
  change (∑ i, ∑ j, x (L.old (i,j)) • (red A).col (f (L.old (i,j)))) = _
  rw [← Fintype.sum_fiberwise L.node]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [batchSum,sum_smul]
  refine sum_congr rfl fun i _ ↦ ?_
  have he : f (L.old (i.val,j)) = L.edge (L.node i.val) j := L.atEdge _ _
  rw [he,i.2]

variable (B : L.Main)

theorem mainKernel (x : Vec Binary m) (t : Fin l → Vec Binary 3) :
    Kernel (L.base B).D ((L.base B).read x t) ↔ L.value x t = 0 := by
  rw [show (L.base B).D = Display.cographic B.w B.D from rfl]
  let y : Vec Binary L.r := (L.base B).read x t
  change Kernel (.cographic _ B.D) y ↔ _
  rw [B.projects,← L.core.2.2.2.2.2.2,weighted,← L.root.sum_comp,Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  suffices (∑ i : L.Free, y (L.root (.inl i)) • (red A).col (L.key (L.root (.inl i)))) +
      (∑ z,∑ j, y (L.fresh z j) • (red A).col (L.key (L.fresh z j))) = L.value x t from
    iff_of_eq (congrArg (· = (0 : Vec Binary p)) this)
  unfold value
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [key_free]
    change (L.base B).read x t (L.root (.inl i)) • _ = _
    unfold Bag.read; erw [L.baseAt B]
    rfl
  refine sum_congr rfl fun z _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [key_fresh]
  change (L.base B).read x t (L.root (.inr (z,j))) • _ = _
  unfold Bag.read; erw [L.baseAt B]; rfl

def compatible (x : Vec Binary m) (t : Fin l → Vec Binary 3) (z : Fin l) :=
  ∀ i j, t z i + L.batchSum x z i = t z j + L.batchSum x z j

theorem sideKernel (x : Vec Binary m) (t : Fin l → Vec Binary 3) (z : Fin l) :
    Kernel (L.side z).D ((L.side z).read x t) ↔ L.compatible x t z := by
  let y : Vec Binary (L.s z) := (L.side z).read x t
  change Kernel (.graphic 3 (Triples.graph (L.leaf z))) y ↔ _
  have eq (j) : ∑ a, y (L.leaf z (a,j)) = t z j + L.batchSum x z j := by
    rw [Fintype.sum_option]
    congr 1
    · change (L.side z).read x t _ = _
      unfold Bag.read; erw [L.sideAt]; rfl
    refine sum_congr rfl fun i _ ↦ ?_
    change (L.side z).read x t _ = _
    unfold Bag.read; erw [L.sideAt]; rfl
  rw [Triples.criterion]
  simp only [eq,compatible]

theorem unchanged (x : Vec Binary m) (t : Fin l → Vec Binary 3)
    (h : ∀ z, L.compatible x t z) : L.value x t = L.value x (L.batchSum x) := by
  unfold value
  congr 1
  refine sum_congr rfl fun z _ ↦ ?_
  let a := t z 0 + L.batchSum x z 0
  have ht (i) : t z i = a + L.batchSum x z i := by
    unfold a
    rw [h z 0 i, add_assoc,addSelf,add_zero]
  simp only [ht,add_smul,sum_add_distrib,← Finset.smul_sum,L.dependent,smul_zero,zero_add]

theorem projection (x : Vec Binary m) :
    BinaryProjection (join (L.bags B)) x ↔
      (A.submatrix id f).map (Int.castRingHom Binary) *ᵥ x = 0 := by
  rw [Valid.projection _ (L.valid B),L.original]
  constructor
  · rintro ⟨t,ht⟩
    have h : ∀ z, L.compatible x t z := fun z ↦ (L.sideKernel x t z).mp (ht z.succ)
    rw [← L.unchanged x t h]
    exact (L.mainKernel B x t).mp (ht 0)
  intro h
  refine ⟨L.batchSum x,fun u ↦ ?_⟩
  cases u using Fin.cases with
  | zero => exact (L.mainKernel B _ _).mpr h
  | succ z => exact (L.sideKernel _ _ _).mpr fun i j ↦ (addSelf _).trans (addSelf _).symm

end GroupOptimization.GroupConstrainedIP.Restore.Layout
