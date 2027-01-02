import GroupOptimization.DeltaModularIP.Shared.Interpolation.Minimal
import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairProduct

/-! # Product closure of laminar equations and pair generation of their solutions -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations PairRepair Function Binary
open scoped Classical

private theorem nested_product {I : Type} {x y : Bits I} (h : nested x y) :
    x*y = x ∨ x*y = y ∨ x*y = 0 := by
  have smaller (v w : Bits I) (sub : support v ⊆ support w) : v*w = v := by
    funext i
    change v i * w i = v i
    by_cases zero : v i = 0
    · rw [zero,zero_mul]
    have one : w i = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (sub zero)
    rw [one,mul_one]
  rcases h with sub|sub|apart
  · exact .inl (smaller x y sub)
  · exact .inr (.inl ((mul_comm x y).trans (smaller y x sub)))
  right
  right
  funext i
  change x i * y i = 0
  by_cases zero : x i = 0
  · rw [zero,zero_mul]
  exact mul_eq_zero_of_right _ (by_contra fun hit ↦ Set.disjoint_left.mp apart zero hit)

theorem laminarProduct :
    open Finset Matrix Module Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J),
      laminar f D → multiplicative (rows f D ⊔ Submodule.span (ZMod 2) {(1 : Bits I)}) := by
  intro I J _ _ f D lam
  let W := rows f D ⊔ Submodule.span (ZMod 2) {(1 : Bits I)}
  have row (i) (hi : i ∈ D) : f i ∈ W :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨i,hi,rfl⟩)
  -- Multiplication by a fixed word is linear, so it suffices to test the generators.
  have extend (x : Bits I) (hx : x ∈ W) (test : ∀ i ∈ D, x * f i ∈ W) :
      ∀ y ∈ W, x*y ∈ W := by
    let L : Bits I →ₗ[ZMod 2] Bits I :=
      LinearMap.pi fun i ↦ x i • (LinearMap.proj i : Bits I →ₗ[ZMod 2] ZMod 2)
    have stable : W ≤ W.comap L := by
      apply sup_le
      · apply Submodule.span_le.mpr
        rintro _ ⟨i,hi,rfl⟩
        exact test i hi
      apply Submodule.span_le.mpr
      rintro _ rfl
      change x * 1 ∈ W
      rwa [mul_one]
    exact fun _ hy ↦ stable hy
  intro x hx
  refine extend x hx ?_
  intro i hi
  rw [mul_comm]
  refine extend _ (row i hi) ?_ x hx
  intro j hj
  rcases nested_product (lam i hi j hj) with eq|eq|eq <;> rw [eq]
  · exact row i hi
  · exact row j hj
  exact W.zero_mem

theorem laminarPairs :
    open Finset Matrix Module Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
      laminarCost f D k → closePairs (parity (rows f D)) k := by
  rintro I J _ _ f D k ⟨g,lam,rank⟩
  refine ⟨parity (rows g D),(generatedDual _).mpr ?_,?_⟩
  · rw [parity,dual_dual]
    exact laminarProduct g D lam
  have bound := spanDistance f g D (rows (f-g) D)
    (fun i hi ↦ Submodule.subset_span ⟨i,hi,rfl⟩)
  unfold parity
  rw [dual_sup,dual_sup]
  exact (distance_inf_le _ _ _).trans ((distance_dual _ _).le.trans (bound.trans rank))

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # Pinned readings of a boundary relation in gap coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations PairRepair Binary Block

variable {E M J : Type}

theorem attainable_gaps (Q : Relations.Rel E M) (d : Bits M →ₗ[ZMod 2] Bits J) (S : Set E) :
    attainable (gaps Q d) S = (attainable Q S).map d := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨⟨x,hx,rfl⟩,pin⟩ := mem_cut.mp hw
    refine ⟨marks E M x,⟨x,mem_cut.mpr ⟨hx,?_⟩,rfl⟩,rfl⟩
    rintro _ ⟨e,he,rfl⟩
    exact pin _ ⟨e,he,rfl⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨mem,pin⟩ := mem_cut.mp hx
  refine ⟨boundaryMap E d x,mem_cut.mpr ⟨⟨x,mem,rfl⟩,?_⟩,rfl⟩
  rintro _ ⟨e,he,rfl⟩
  exact pin _ ⟨e,he,rfl⟩

theorem attainable_display (W : Space E) (Y : Bits E →ₗ[ZMod 2] Bits M) (S : Set E) :
    attainable (display W Y) S = (center W S).map Y := by
  have spec := (displaySpec W Y).2.2.2
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pin⟩ := mem_cut.mp hx
    obtain ⟨inside,eq⟩ := (spec x).mp mem
    exact ⟨_,mem_cut.mpr ⟨inside,fun i hi ↦ pin _ ⟨i,hi,rfl⟩⟩,eq.symm⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨mem,pin⟩ := mem_cut.mp hx
  refine ⟨Sum.elim x (Y x),mem_cut.mpr ⟨(spec _).mpr ⟨mem,rfl⟩,?_⟩,rfl⟩
  rintro _ ⟨e,he,rfl⟩
  exact pin e he

private theorem parity_image [Fintype M] (V : Space M) (d δ : Bits M →ₗ[ZMod 2] Bits M)
    (full : fullEven d) (tr : transposes d δ) :
    (dual (V.map δ)).map d = parity V := by
  rw [parity,dual_sup]
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨mem_dual.mpr (fun x hx ↦ (tr x y).symm.trans
      (mem_dual.mp hy _ ⟨x,hx,rfl⟩)),mem_dual.mpr ?_⟩
    intro w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have zero := (full (d y)).mp ⟨y,rfl⟩
    rw [smul_dotProduct]
    simp [dotProduct,zero]
  rintro ⟨orth,even⟩
  have zero := mem_dual.mp even _ (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨y,rfl⟩ := (full z).mpr (by simpa [dotProduct] using zero)
  refine ⟨y,mem_dual.mpr ?_,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (tr x y).trans (mem_dual.mp orth x hx)

theorem gapPins :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (Q : Relations.Rel E M)
      (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M) (d δ : Bits M →ₗ[ZMod 2] Bits M),
      Coordinates Q W H d δ →
      ∀ S, attainable (gaps Q d) S = parity ((center W Sᶜ).map H) := by
  rintro E M _ _ Q W H d δ ⟨full,tr,eq⟩ S
  have pins := coeffImage Q Set.univ Sᶜ
  rw [coeff,Set.compl_univ,Set.image_empty,cut_empty,show Set.univ \ Sᶜ = S by ext; simp] at pins
  rw [attainable_gaps,← pins,eq,attainable_display,Submodule.map_comp]
  exact parity_image _ _ _ full tr

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # Lifting even mark rows through the transpose of a boundary map -/

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Relations PairRepair Binary Matrix

private theorem even_range {M : Type} [Fintype M] {d δ : Bits M →ₗ[ZMod 2] Bits M}
    (adj : transposes d δ) (kernel : constantsOnly d) (y : Bits M)
    (total : (∑ i, y i) = 0) : y ∈ LinearMap.range δ := by
  rw [← dual_dual (LinearMap.range δ)]
  refine mem_dual.mpr fun x hx ↦ ?_
  have zero : d x = 0 := by
    apply dotProduct_eq_zero
    intro z
    rw [dotProduct_comm, ← adj]
    exact mem_dual.mp hx _ ⟨z, rfl⟩
  obtain ⟨c, eq⟩ := kernel x zero
  simp only [dotProduct, eq, ← Finset.mul_sum, total, mul_zero]

theorem putCoordinates :
    open Finset Module Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (Q : Relations.Rel E M)
      (d δ : Bits M →ₗ[ZMod 2] Bits M), fullEven d → transposes d δ →
      constantsOnly d → translation Q → freeInput Q →
      ∃ (H : Bits E →ₗ[ZMod 2] Bits M), Coordinates Q (domain (dual Q)) H d δ := by
  intro E M _ _ Q d δ full adj kernel shift free
  obtain ⟨_, even, faithful⟩ := coeffBasics Q Set.univ
  simp only [coeff, Set.compl_univ, Set.image_empty, cut_empty] at even faithful
  obtain ⟨g, eq, _⟩ :=
    mapCorrection ⊥ 0 (dual Q) (dual Q) _ le_rfl le_rfl (faithful free)
  let W := domain (dual Q)
  have mem := (displaySpec W g).2.2.2
  have range (x : Bits E) (hx : x ∈ W) : g x ∈ LinearMap.range δ := by
    have hit : Sum.elim x (g x) ∈ dual Q := eq.symm ▸
      (show Sum.elim x (g x) ∈ display W g from (mem _).mpr ⟨hx, rfl⟩)
    exact even_range adj kernel (g x) (even shift _ hit)
  obtain ⟨lift, right⟩ :=
    δ.rangeRestrict.exists_rightInverse_of_surjective δ.range_rangeRestrict
  obtain ⟨p, agree⟩ := lift.exists_extend
  let H := p.comp g
  have value (x : Bits E) (hx : x ∈ W) : (δ.comp H) x = g x := by
    let y : LinearMap.range δ := ⟨g x, range x hx⟩
    have matchLift : p (g x) = lift y := DFunLike.congr_fun agree y
    change δ (p (g x)) = g x
    rw [matchLift]
    exact congrArg Subtype.val (DFunLike.congr_fun right y)
  refine ⟨H, full, adj, eq.trans ?_⟩
  ext x
  rw [mem, (displaySpec W (δ.comp H)).2.2.2]
  exact ⟨fun h ↦ ⟨h.1, h.2.trans (value _ h.1).symm⟩,
    fun h ↦ ⟨h.1, h.2.trans (value _ h.1)⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Interpolation

/-! # Interpolation followed by repair on the chosen boundary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem forestPins :
    ∀ {I J : Type} [Fintype I] [Fintype J]
      (W : Space J) (H : Bits J →ₗ[ZMod 2] Bits I) (k : ℕ),
      (∀ D, chart W D → forest W H D k) →
      ∀ F, closePairs (parity ((center W F).map H)) k := forestPins_of_laminar laminarPairs

theorem eitherLimit :
    ∀ {E M : Type} [Fintype E] [Fintype M] (Q : Relations.Rel E M)
      (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M) (d δ : Bits M →ₗ[ZMod 2] Bits M)
      (k : ℕ), Coordinates Q W H d δ → alternatives W H δ k →
      Limit (dual Q) (output E M) (threshold k) ∨ Limit (gaps Q d) (output E M) (threshold k) := by
  intro E M _ _ Q W H d δ k coord alt
  rcases uniform W H δ k (transposeRank d δ coord.1 coord.2.1) alt with sparse | lam
  · left
    rw [coord.2.2]
    have test := (chartTable W (δ.comp H) k).mpr sparse
    have small := tableBound _ _ (displaySpec W (δ.comp H)).1 test
    intro V sec three
    refine (small V sec three).trans (Nat.mul_le_mul_left 3 ?_)
    unfold uniformBound
    omega
  right
  apply boundPinned _ (uniformBound k)
  intro S
  rw [gapPins Q W H d δ coord S]
  exact forestPins W H _ lam Sᶜ

theorem eitherRepair :
    ∀ {E M : Type} [Fintype E] [Fintype M] (Q : Relations.Rel E M)
      (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M) (d δ : Bits M →ₗ[ZMod 2] Bits M)
      (k : ℕ), translation Q → Coordinates Q W H d δ → alternatives W H δ k →
      repair (dual Q) (repairCost (threshold k)) ∨ repair (gaps Q d) (repairCost (threshold k)) := by
  intro E M _ _ Q W H d δ k inv coord alt
  rcases eitherLimit Q W H d δ k coord alt with h|h
  · left
    apply evenRepair _ _ _ h
    intro x hx
    unfold translation at inv
    simpa [dotProduct, Fintype.sum_sum_type] using mem_dual.mp hx _ inv
  right
  apply evenRepair _ _ _ h
  rintro _ ⟨x,_,rfl⟩
  exact (coord.1 _).mp ⟨marks E _ x,rfl⟩

theorem cyclicCoordinates :
    ∀ {E : Type} [Fintype E] (n : ℕ) (Q : Relations.Rel E (Fin (n+1))),
      translation Q → freeInput Q →
      ∃ (H : Bits E →ₗ[ZMod 2] Bits (Fin (n+1))), ∃ δ,
        Coordinates Q (domain (dual Q)) H (cyclic n) δ := by
  intro E _ n Q inv free
  obtain ⟨even,δ,adj⟩ := cyclicTranspose n
  obtain ⟨H,coord⟩ := putCoordinates Q (cyclic n) δ even adj (cycleLaws n).1 inv free
  exact ⟨H,δ,coord⟩

end GroupOptimization.DeltaModularIP.Shared.Interpolation

end
