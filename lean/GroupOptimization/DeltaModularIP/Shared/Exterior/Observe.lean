import GroupOptimization.DeltaModularIP.Shared.Exterior.Commute
import GroupOptimization.DeltaModularIP.Shared.Interpolation.Product
import GroupOptimization.DeltaModularIP.Shared.Laminar.Collapse
import GroupOptimization.DeltaModularIP.Shared.Transport.Pairs

/-! # Reading the marked rows of a graph after complementary pins -/

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Relations Binary PairRepair Transport Matrix
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M]

private theorem graph_test (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M)
    (b : Bits E) (x : Bits M) :
    Sum.elim b x ∈ dual (display W H) ↔ ∀ u ∈ W, u ⬝ᵥ b = H u ⬝ᵥ x := by
  have test (u : Bits E) :
      Sum.elim u (H u) ⬝ᵥ Sum.elim b x = 0 ↔ u ⬝ᵥ b = H u ⬝ᵥ x := by
    rw [dotProduct,Fintype.sum_sum_type]
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b) _ _
  have spec := (displaySpec W H).2.2.2
  rw [mem_dual]
  constructor
  · intro ann u hu
    exact (test u).mp (ann _ ((spec _).mpr ⟨hu,rfl⟩))
  intro eq y hy
  obtain ⟨hw,marks_eq⟩ := (spec y).mp hy
  have zero := (test _).mpr (eq _ hw)
  rwa [← marks_eq,expand] at zero

/-- On words pinned off the basis, pairing with a unit row extracts its
basis entry. These rows span the whole dual domain. -/
theorem pinned :
    open Finset Module Function Cap Saturation in
    open Block Interpolation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (W : Space E)
      (H : Bits E →ₗ[ZMod 2] Bits M) (D : Set E) (v : E → Bits E),
      dual T = display W H → IdentityRows W D v →
      ∀ (b : Bits E) (x : Bits M), (∀ i ∉ D, b i = 0) →
        (Sum.elim b x ∈ T ↔ ∀ i ∈ D, b i = H (v i) ⬝ᵥ x) := by
  intro E M _ _ T W H D v dualT rowsV b x off
  have read (i) (hi : i ∈ D) : v i ⬝ᵥ b = b i := by
    rw [dotProduct,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [(rowsV.2 i hi).2 i hi,ite_eq_left rfl,one_mul]
    intro j _ ne
    by_cases hj : j ∈ D
    · rw [(rowsV.2 i hi).2 j hj,ite_eq_right ne,zero_mul]
    rw [off j hj,mul_zero]
  rw [← dual_dual T,dualT,graph_test]
  constructor
  · exact fun eq i hi ↦ (read i hi).symm.trans (eq _ (rowsV.2 i hi).1)
  intro test
  let L := dotProductBilin (ZMod 2) (ZMod 2) b -
    (dotProductBilin (ZMod 2) (ZMod 2) x).comp H
  have iff (u) : u ∈ LinearMap.ker L ↔ u ⬝ᵥ b = H u ⬝ᵥ x := by
    rw [LinearMap.mem_ker]
    change b ⬝ᵥ u - x ⬝ᵥ H u = 0 ↔ _
    rw [sub_eq_zero,dotProduct_comm b,dotProduct_comm x]
  have incl : rows v D ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (iff _).mpr ((read i hi).trans (test i hi))
  rw [(rowsSection W D v rowsV D Set.Subset.rfl).1,Set.sdiff_self,cut_empty] at incl
  exact fun u hu ↦ (iff _).mp (incl hu)

/-- The identity chart of the full domain recovers the original table. -/
theorem tableSpec :
    open Finset Module Function Cap Saturation in
    open Block Interpolation in
    ∀ {J M : Type} [Fintype J] [Fintype M] (f : J → Bits M) (b : Bits J) (x : Bits M),
      Sum.elim b x ∈ table f ↔ ∀ j, b j = f j ⬝ᵥ x := by
  intro J M _ _ f b x
  let v := fun i : J ↦ (Pi.single i 1 : Bits J)
  have rowsV : IdentityRows ⊤ Set.univ v := by
    refine ⟨⟨fun z _ hz ↦ funext fun j ↦ hz j trivial,fun y ↦ ⟨y,trivial,fun _ _ ↦ rfl⟩⟩,?_⟩
    intro i _
    exact ⟨trivial,fun j _ ↦ by simp [v,Pi.single_apply]⟩
  have unit (j) : rowMap f (v j) = f j := by
    funext i
    change (Pi.single j 1 : Bits J) ⬝ᵥ (fun k ↦ f k i) = f j i
    rw [single_dotProduct,one_mul]
  rw [pinned (table f) ⊤ (rowMap f) Set.univ v (dual_dual _) rowsV b x (by simp)]
  simp only [Set.mem_univ,forall_true_left,unit]

/-- Repeated observations simply repeat the corresponding table rows. -/
theorem observation :
    open Finset Module Function Cap Saturation in
    open Block Interpolation in
    ∀ {E M J : Type} [Fintype E] [Fintype M] [Fintype J] (T : Relations.Rel E M)
      (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M) (D : Set E) (v : E → Bits E) (q : J → E),
      dual T = display W H → IdentityRows W D v → Set.range q ⊆ D →
      observe T D q = table (H ∘ v ∘ q) := by
  intro E M J _ _ _ T W H D v q dualT rowsV sub
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨mem,zero⟩ := mem_cut.mp hy
    have eq := (pinned T W H D v dualT rowsV (phys E M y) (marks E M y)
      (fun i hi ↦ zero _ ⟨i,hi,rfl⟩)).mp (by rwa [expand])
    have read : Replication.read (ZMod 2) (Sum.map q (id : M → M)) y =
        Sum.elim (phys E M y ∘ q) (marks E M y) := by
      funext i
      cases i <;> rfl
    rw [read,tableSpec]
    exact fun j ↦ eq _ (sub (Set.mem_range_self j))
  intro y hy
  have eq := (tableSpec (H ∘ v ∘ q) (phys J M y) (marks J M y)).mp (by rwa [expand])
  let b := D.indicator (fun i ↦ H (v i) ⬝ᵥ marks J M y)
  have off (i) (hi : i ∉ D) : b i = 0 := Set.indicator_of_notMem hi _
  have mem := (pinned T W H D v dualT rowsV b (marks J M y) off).mpr
    (fun i hi ↦ Set.indicator_of_mem hi _)
  refine ⟨_,mem_cut.mpr ⟨mem,?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact off i hi
  funext i
  cases i with
  | inl j =>
    change b (q j) = phys J M y j
    rw [show b (q j) = H (v (q j)) ⬝ᵥ marks J M y from
      Set.indicator_of_mem (sub (Set.mem_range_self j)) _]
    exact (eq j).symm
  | inr j => rfl

end GroupOptimization.DeltaModularIP.Shared.Exterior

/-! # Repair bounds under identification of boundary vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Matrix Binary Relations PairRepair Interpolation Replication
open scoped Classical

theorem pushDot :
    open Finset Module Function Cap Saturation in
    open Block Transport in
    ∀ {M N : Type} [Fintype M] [Fintype N] (p : M → N) (x : Bits M) (y : Bits N),
      push p x ⬝ᵥ y = x ⬝ᵥ Replication.read (ZMod 2) p y := by
  intro M N _ _ p x y
  change x ᵥ* (LinearMap.toMatrix' (read (ZMod 2) p)) ⬝ᵥ y = _
  rw [← dotProduct_mulVec, LinearMap.toMatrix'_mulVec]

private theorem dual_image {I J : Type} [Fintype I] [Fintype J] (U : Space I)
    (f : Bits I →ₗ[ZMod 2] Bits J) (g : Bits J →ₗ[ZMod 2] Bits I)
    (adj : ∀ x y, f x ⬝ᵥ y = x ⬝ᵥ g y) : dual (U.map f) = (dual U).comap g := by
  ext y
  rw [Submodule.mem_comap, mem_dual, mem_dual]
  constructor
  · exact fun h x hx ↦ (adj x y).symm.trans (h _ ⟨x,hx,rfl⟩)
  rintro h _ ⟨x,hx,rfl⟩
  exact (adj x y).trans (h x hx)

theorem pushDual :
    open Finset Module Function Cap Saturation in
    open Block Transport in
    ∀ {E M N : Type} [Fintype E] [Fintype M] [Fintype N] (p : M → N)
      (T : Relations.Rel E M),
      dual (restrictTo p T) = gaps (dual T) (push p) := by
  intro E M N _ _ _ p T
  have adj (x : Bits (E ⊕ M)) (y : Bits (E ⊕ N)) :
      boundaryMap E (push p) x ⬝ᵥ y = x ⬝ᵥ boundaryMap E (read (ZMod 2) p) y := by
    rw [dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    exact congrArg (phys E M x ⬝ᵥ phys E N y + ·)
      (pushDot p (marks E M x) (marks E N y))
  have eq := dual_image (dual T) _ _ adj
  rw [dual_dual] at eq
  rw [restrictTo, ← eq, dual_dual]
  rfl

theorem pushPairs :
    open Finset Module Function Cap Saturation in
    open Block Transport in
    ∀ {M N : Type} [Fintype M] [Fintype N] (p : M → N) (U : Space M),
      Generated U → Generated (U.map (push p)) := by
  intro M N _ _ p U gen
  rw [generatedDual, dual_image U _ _ (pushDot p)]
  intro x hx y hy
  exact (generatedDual U).mp gen (read (ZMod 2) p x) hx (read (ZMod 2) p y) hy

theorem pushRepair :
    open Finset Module Function Cap Saturation in
    open Block Transport in
    ∀ {E M N : Type} [Fintype E] [Fintype M] [Fintype N] (p : M → N)
      (T : Relations.Rel E M) (k : ℕ),
      repair T k → repair (gaps T (push p)) k := by
  rintro E M N _ _ _ p T k ⟨R,even,gen,cost⟩
  refine ⟨gaps R (push p),?_,?_,(distance_map_le T R _).trans cost⟩
  · rintro _ ⟨x,hx,rfl⟩
    change ∑ i, push p (marks E M x) i = 0
    rw [← dotProduct_one, pushDot]
    change marks E M x ⬝ᵥ 1 = 0
    rw [dotProduct_one]
    exact even x hx
  intro S
  rw [attainable_gaps]
  exact pushPairs p _ (gen S)

theorem restrictVertex :
    open Finset Module Function Cap Saturation in
    open Block Transport in
    ∀ {E M N : Type} [Fintype E] [Fintype M] [Fintype N] (p : M → N)
      (T : Relations.Rel E M) (k : ℕ),
      repair (dual T) k → repair (dual (restrictTo p T)) k := by
  intro E M N _ _ _ p T k h
  rw [pushDual]
  exact pushRepair p _ k h

end GroupOptimization.DeltaModularIP.Shared.Exterior

/-! # Observing a table after identifying boundary vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Relations PairRepair Transport CyclicTest Binary Matrix

/-- Vertex identification sums the coefficients over each fiber. -/
theorem restrictTable :
    open Finset Module Function Cap Saturation in
    open scoped Classical in
    open Block Interpolation in
    ∀ {M N J : Type} [Fintype M] [Fintype N] [Fintype J] (f : J → Bits M) (p : M → N),
      restrictTo p (table f) = table (push p ∘ f) := by
  intro M N J _ _ _ f p
  ext z
  let r := Replication.read (ZMod 2) p
  have read : boundaryMap J r z = Sum.elim (phys J N z) (r (marks J N z)) := by
    funext i
    cases i <;> rfl
  change boundaryMap J r z ∈ table f ↔ _
  have right := tableSpec (push p ∘ f) (phys J N z) (marks J N z)
  rw [expand] at right
  rw [read,tableSpec,right]
  exact forall_congr' fun j ↦ by rw [Function.comp_apply,pushDot]

/-- In cyclic difference coordinates the pushed coefficients are exactly
the derivatives of the retained columns. -/
theorem restrictRim :
    open Finset Module Function Cap Saturation in
    open scoped Classical in
    open Block Interpolation in
    ∀ {J : Type} [Fintype J] {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1))
      (p : Fin (n+1) → Fin (m+1)) (f : J → Bits (Fin (n+1))),
      groups u p → restrictTo p (rim f) = rim (select f u) := by
  intro J _ m n u p f grp
  rw [rim,restrictTable,rim]
  apply congrArg table
  funext j
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero
  intro x
  change (push p (derivative n (f j)) - derivative m (readCols u (f j))) ⬝ᵥ x = 0
  rw [sub_dotProduct,pushDot,(cyclicReading n).2.1,(cyclicReading m).2.1,
    readTable u p grp,sub_self]

theorem inspectRim :
    open Finset Module Function Cap Saturation in
    open scoped Classical in
    open Block Interpolation in
    ∀ {E J : Type} [Fintype E] [Fintype J] {m n : ℕ} (T : Relations.Rel E (Fin (n+1)))
      (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits (Fin (n+1))) (D : Set E)
      (v : E → Bits E) (q : J → E) (u : Fin (m+1) ↪o Fin (n+1)) (p : Fin (n+1) → Fin (m+1)),
      Coordinates T W H (cyclic n) (derivative n) → IdentityRows W D v →
      Set.range q ⊆ D → groups u p →
      observe (restrictTo p T) D q = rim (select (H ∘ v ∘ q) u) := by
  intro E J _ _ m n T W H D v q u p coord rowsV sub grp
  rw [commute,observation _ _ _ _ _ _ coord.2.2 rowsV sub,← restrictRim u p _ grp]
  rfl

theorem inspectLevel :
    open Finset Module Function Cap Saturation in
    open scoped Classical in
    open Block Interpolation in
    ∀ {E J M N : Type} [Fintype E] [Fintype J] [Fintype M] [Fintype N]
      (T : Relations.Rel E M) (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M)
      (D : Set E) (v : E → Bits E) (q : J → E) (p : M → N),
      dual T = display W H → IdentityRows W D v → Set.range q ⊆ D →
      observe (restrictTo p T) D q = table (push p ∘ H ∘ v ∘ q) := by
  intro E J M N _ _ _ _ T W H D v q p eq rowsV sub
  rw [commute,observation _ _ _ _ _ _ eq rowsV sub,restrictTable]

end GroupOptimization.DeltaModularIP.Shared.Exterior

/-! # From a bounded set of observations to tests on all bases -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

open CyclicTest

theorem diskBasis :
    ∀ {E : Type} [Fintype E] {n : ℕ} (W : Space E)
      (H : Bits E →ₗ[ZMod 2] Bits (Fin (n+1))) (D : Set E) (v : E → Bits E) (k : ℕ),
      IdentityRows W D v → good (fun i : D ↦ H (v i.val)) k →
      low W ((derivative n).comp H) D k ∨ forest W H D k := by
  intro E _ n W H D v k idn h
  have agree (z) (hz : IdentityRows W D z) (i : D) : z i.val = v i.val := by
    obtain ⟨mem,unit⟩ := hz.2 _ i.property
    obtain ⟨other,test⟩ := idn.2 _ i.property
    exact idn.1.1.agree mem other (fun j hj ↦ (unit j hj).trans (test j hj).symm)
  rcases h with ⟨A,rk,ed⟩ | lam
  · left
    intro z hz
    refine ⟨A,rk,?_⟩
    intro i hi
    change ∃ x ∈ A, wt (derivative n (H (z i)) - x) ≤ 2
    rw [agree z hz ⟨i,hi⟩]
    exact ed ⟨i,hi⟩ trivial
  right
  intro z hz
  apply (Laminar.onRows (H ∘ z) D k).mp
  have same : (fun i : D ↦ (H ∘ z) i.val) = (fun i : D ↦ H (v i.val)) :=
    funext fun i ↦ congrArg H (agree z hz i)
  rwa [same]

theorem diskTables_of_sample (test : (
    ∀ e : ℕ, ∃ b w : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (f : J → Bits (Fin (n+1))),
      (∀ {L : Type} [Fintype L] (q : L → J), Injective q → Fintype.card L ≤ 2^(w+1) →
        ∀ {m : ℕ} (u : Fin (m+1) ↪o Fin (n+1)), m ≤ w → within (rim (select (f ∘ q) u)) e) →
      good f b)) :
    ∀ e : ℕ, ∃ b w : ℕ, ∀ {E : Type} [Fintype E] {n : ℕ} (T : Relations.Rel E (Fin (n+1))),
      translation T → freeInput T → diskTests T (2^(w+1)) w e → cyclicTest T b := by
  intro e
  obtain ⟨b,w,reduce⟩ := test e
  refine ⟨b,w,?_⟩
  intro E _ n T inv free small
  let W := domain (dual T)
  obtain ⟨H,coord⟩ := putCoordinates T (cyclic n) (derivative n)
    (cyclicTranspose n).1 (cyclicReading n).2.1 (cycleLaws n).1 inv free
  refine ⟨W,H,_,coord,?_⟩
  intro D base
  choose! v mem unit using (onUnits W D).mp base.2
  have idn : IdentityRows W D v := ⟨base,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  apply diskBasis W H D v b idn
  apply reduce
  intro J _ q inj few m u size
  obtain ⟨p,spec⟩ := groupGaps u
  let l := (Subtype.val : D → E) ∘ q
  have sub : Set.range l ⊆ D := by
    rintro _ ⟨j,rfl⟩
    exact (q j).property
  have close := small D base l (Subtype.val_injective.comp inj) sub few u size p spec
  rw [inspectRim T W H D v l u p coord idn sub spec] at close
  exact close

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # Sparse obstructions after merging unused columns with the apex -/

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Relations PairRepair Interpolation Matrix Module Function
open scoped Classical

theorem keepColumn :
    open Finset Binary Cap Saturation in
    open Block Transport in
    ∀ {M : Type} [Fintype M] (a : M) (C : Set M) (x : Bits M) (i : ↥(insert a C)),
      i.val ≠ a → push (merge a C) x i = x i.val := by
  intro M _ a C x i ne
  have hit : i.val ∈ C := i.property.resolve_left ne
  have eq (j) : merge a C j = i ↔ j = i.val := by
    constructor
    · intro h
      by_cases hj : j ∈ C
      · simpa only [merge, dite_eq_left hj] using congrArg Subtype.val h
      have bad : a = i.val := by
        simpa only [merge, dite_eq_right hj] using congrArg Subtype.val h
      exact (ne bad.symm).elim
    rintro rfl
    apply Subtype.ext
    simp [merge, hit]
  have single : Replication.read (ZMod 2) (merge a C) (Pi.single i 1) =
      Pi.single i.val 1 := by
    funext j
    change (Pi.single i 1 : Bits ↥(insert a C)) (merge a C j) = (Pi.single i.val 1 : Bits M) j
    by_cases h : j = i.val
    · rw [eq j |>.mpr h, h, Pi.single_eq_same, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne (mt (eq j).mp h), Pi.single_eq_of_ne h]
  have paired := pushDot (merge a C) x (Pi.single i 1)
  rwa [single, dotProduct_single, dotProduct_single, mul_one, mul_one] at paired

theorem restoreApex :
    open Finset Binary Cap Saturation in
    open Block Transport in
    ∀ {M J : Type} [Fintype M] [Fintype J] (a : M) (C : Set M) (f : J → Bits M) (k : ℕ),
      editRows (push (merge a C) ∘ f) Set.univ k → cost f Set.univ C (k+1) := by
  intro M J _ _ a C f k fit
  have sub : C \ {a} ⊆ Set.range (Subtype.val : ↥(insert a C) → M) :=
    fun i hi ↦ ⟨⟨i, Set.mem_insert_of_mem a hi.1⟩, rfl⟩
  obtain ⟨V, rank, near⟩ := CyclicTest.pullCost f (C \ {a}) (push (merge a C) ∘ f)
    Subtype.val k Subtype.val_injective sub (fun j i hi ↦ keepColumn a C (f j) i hi.2) fit
  let e : Bits M := Pi.single a 1
  let L := Submodule.span (ZMod 2) {e}
  refine ⟨V ⊔ L, ?_, ?_⟩
  · have nz : e ≠ 0 := by
      intro eq
      have := congrFun eq a
      simp [e] at this
    have one : finrank (ZMod 2) L = 1 := finrank_span_singleton nz
    have := Submodule.finrank_sup_add_finrank_inf_eq V L
    omega
  intro j hj
  obtain ⟨y, hy, small⟩ := near j hj
  let c := f j a - y a
  refine ⟨y + c • e, Submodule.add_mem _ (Submodule.mem_sup_left hy)
    (Submodule.mem_sup_right (L.smul_mem c (Submodule.subset_span rfl))), ?_⟩
  refine le_trans (Set.ncard_le_ncard ?_) small
  rintro i ⟨nz, hi⟩
  have diff : i ≠ a := by
    rintro rfl
    apply nz
    simp [e, c]
  refine ⟨?_, hi, diff⟩
  simpa only [mem_support, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, e,
    Pi.single_eq_of_ne diff, smul_zero, add_zero] using nz

theorem levelSample :
    open Finset Binary Cap Saturation in
    open Block Transport in
    ∀ {M J : Type} [Fintype M] [Fintype J] (a : M) (f : J → Bits M) (D : Set J) (k : ℕ),
      ¬editRows f D (k+1) →
      ∃ R ⊆ D, R.ncard ≤ rowBound (k+1) ∧
        ∃ C, C.ncard ≤ columnBound (rowBound (k+1)) ∧
          ¬editRows (fun i : R ↦ push (merge a C) (f i.val)) Set.univ k := by
  intro M J _ _ a f D k fail
  obtain ⟨R, sub, rows, C, cols, bad⟩ := smallWitness f D (k+1) fail
  refine ⟨R, sub, rows, C, cols, ?_⟩
  intro fit
  obtain ⟨V, rank, near⟩ := restoreApex a C (fun j : R ↦ f j.val) k fit
  exact bad ⟨V, rank, fun j hj ↦ near ⟨j, hj⟩ (Set.mem_univ _)⟩

end GroupOptimization.DeltaModularIP.Shared.Exterior

/-! # Reindexing marks pinned to the selected gaps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

private theorem push_on_range [Fintype M] [Fintype N] [Nonempty N] (u : N → M)
    (one : Injective u) (x : Bits M) (pin : ∀ i ∉ Set.range u, x i = 0) :
    push (invFun u) x = Replication.read (ZMod 2) u x := by
  have same (z : Bits N) : push (invFun u) x ⬝ᵥ z = Replication.read (ZMod 2) u x ⬝ᵥ z := by
    rw [pushDot]
    symm
    refine Fintype.sum_of_injective u one _ _ ?_ ?_
    · intro i hi
      rw [pin i hi,zero_mul]
    intro j
    change x (u j) * z j = x (u j) * z (invFun u (u j))
    rw [leftInverse_invFun one j]
  exact funext fun i ↦ by simpa using same (Pi.single i 1)

private theorem map_same (W : Space M) (a b : Bits M →ₗ[ZMod 2] Bits N)
    (eq : ∀ x ∈ W, a x = b x) : W.map a = W.map b := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,(eq x hx).symm⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨x,hx,eq x hx⟩

theorem pinReadRepair :
    ∀ {E M N : Type} [Fintype E] [Fintype M] [Fintype N] [Nonempty N]
      (u : N → M) (T : Relations.Rel E M) (k : ℕ),
      Injective u → repair T k → repair (pinRead u T) k := by
  intro E M N _ _ _ _ u T k one h
  let D : Set (E ⊕ M) := Sum.inr '' (Set.range u)ᶜ
  have near : repair (center T D) k := by
    obtain ⟨R,ev,gen,cost⟩ := h
    exact ⟨center R D,fun x hx ↦ ev x (mem_cut.mp hx).1,pinMarks R _ gen,
      (distance_inf_le T R _).trans cost⟩
  have eq : pinRead u T = gaps (center T D) (push (invFun u)) := by
    apply map_same
    intro x hx
    have pin (i) (hi : i ∉ Set.range u) : marks E M x i = 0 :=
      (mem_cut.mp hx).2 _ ⟨i,hi,rfl⟩
    funext i
    cases i with
    | inl => rfl
    | inr j => exact (congrFun (push_on_range u one (marks E M x) pin) j).symm
  rw [eq]
  exact pushRepair _ _ _ near

theorem restrictBoth :
    ∀ {E : Type} [Fintype E] {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1))
      (p : Fin (n+1) → Fin (m+1)) (T : Relations.Rel E (Fin (n+1))) (k : ℕ),
      groups u p → within T k → within (restrictTo p T) k := by
  intro E _ m n u p T k spec h
  rcases h with h|h
  · exact Or.inl (restrictVertex p T k h)
  right
  rw [restrictGaps u p T spec]
  exact pinReadRepair u _ _ u.injective h

end GroupOptimization.DeltaModularIP.Shared.Exterior

end
