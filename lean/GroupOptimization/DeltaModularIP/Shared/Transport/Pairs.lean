import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairProduct
import GroupOptimization.DeltaModularIP.Shared.Transport.Minor

/-! # Composition and arbitrary physical pins -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

theorem expand (x : Bits (E ⊕ M)) : Sum.elim (phys E M x) (marks E M x) = x := by
  funext i
  cases i <;> rfl

theorem attain_iff (T : Relations.Rel E M) (S : Set E) (x : Bits M) :
    x ∈ attainable T S ↔ ∃ a, Sum.elim a x ∈ T ∧ zeroOn S a := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨mem,pin⟩ := mem_cut.mp hw
    exact ⟨_,(expand w).symm ▸ mem,fun i hi ↦ pin _ ⟨i,hi,rfl⟩⟩
  rintro ⟨a,mem,pin⟩
  refine ⟨Sum.elim a x,mem_cut.mpr ⟨mem,?_⟩,rfl⟩
  rintro _ ⟨i,hi,rfl⟩
  exact pin i hi

theorem seriesPins :
    ∀ {E F M N : Type} (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)) (D : Set (E ⊕ F)),
      attainable (series T Q) D =
        plug (attainable T (Sum.inl ⁻¹' D)) (attainable Q (Sum.inr ⁻¹' D)) := by
  intro E F M N T Q D
  ext z
  rw [attain_iff,plugSpec]
  constructor
  · rintro ⟨a,mem,pin⟩
    have both := (seriesSpec T Q (phys E F a) (marks E F a) z).mp (by rwa [expand])
    obtain ⟨y,hy,hq⟩ := both
    exact ⟨y,(attain_iff ..).mpr ⟨_,hy,fun i hi ↦ pin (.inl i) hi⟩,
      (attain_iff ..).mpr ⟨_,hq,fun i hi ↦ pin (.inr i) hi⟩⟩
  rintro ⟨y,hy,hq⟩
  obtain ⟨a,mem,pin⟩ := (attain_iff ..).mp hy
  obtain ⟨b,mem',pin'⟩ := (attain_iff ..).mp hq
  refine ⟨Sum.elim a b,(seriesSpec ..).mpr ⟨y,mem,mem'⟩,?_⟩
  rintro (i|j) h
  · exact pin i h
  exact pin' j h

theorem seriesEven :
    ∀ {E F M N : Type} [Fintype M] [Fintype N]
      (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)),
      EvenMarks T → EvenMarks Q → EvenMarks (series T Q) := by
  intro E F M N _ _ T Q even other x hx
  have rep := (seriesSpec T Q (phys E F (phys _ N x))
    (marks E F (phys _ N x)) (marks _ N x)).mp (by rwa [expand,expand])
  obtain ⟨y,hy,hq⟩ := rep
  have zero : (∑ i, y i) = 0 := even _ hy
  have both : (∑ i, Sum.elim y (marks _ N x) i) = 0 := other _ hq
  rw [Fintype.sum_sum_type] at both
  change (∑ i, y i) + (∑ i, x (.inr i)) = 0 at both
  rwa [zero,zero_add] at both

theorem plugPairs_of_dual (adj : (
    ∀ {M N : Type} [Fintype M] [Fintype N] (U : Space M) (V : Space (M ⊕ N)),
      dual (plug U V) = plug (dual U) (dual V))) :
    ∀ {M N : Type} [Fintype M] [Fintype N] (U : Space M) (V : Space (M ⊕ N)),
      Generated U → Generated V → Generated (plug U V) := by
  intro M N _ _ U V gen other
  apply (generatedDual _).mpr
  rw [adj]
  intro x hx y hy
  obtain ⟨a,ha,ax⟩ := (plugSpec ..).mp hx
  obtain ⟨b,hb,by'⟩ := (plugSpec ..).mp hy
  apply (plugSpec ..).mpr
  refine ⟨a*b,(generatedDual U).mp gen _ ha _ hb,?_⟩
  have eq : Sum.elim (a*b) (x*y) = Sum.elim a x * Sum.elim b y := by
    funext i
    cases i <;> rfl
  rw [eq]
  exact (generatedDual V).mp other _ ax _ by'

end GroupOptimization.DeltaModularIP.Shared.Transport

end

/-! # Vertex transport through an arbitrary network -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

theorem dualSeries :
    ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
      (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)),
      dual (series T Q) = series (dual T) (dual Q) := dualSeries_of_spec seriesSpec descendDot

theorem dualPlug :
    ∀ {M N : Type} [Fintype M] [Fintype N] (U : Space M) (V : Space (M ⊕ N)),
      dual (plug U V) = plug (dual U) (dual V) := dualPlug_of_spec plugSpec

theorem plugPairs :
    ∀ {M N : Type} [Fintype M] [Fintype N] (U : Space M) (V : Space (M ⊕ N)),
      Generated U → Generated V → Generated (plug U V) := plugPairs_of_dual dualPlug

theorem seriesPairs :
    ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
      (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)),
      PairGen T → PairGen Q → PairGen (series T Q) := by
  intro E F M N _ _ _ _ T Q left right D
  rw [seriesPins]
  exact plugPairs _ _ (left _) (right _)

theorem seriesRepair :
    ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
      (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)) (k r : ℕ),
      repair T k → repair Q r → repair (series T Q) (k+r) := by
  rintro E F M N _ _ _ _ T Q k r ⟨T',et,pt,ct⟩ ⟨Q',eq,pq,cq⟩
  exact ⟨_,seriesEven T' Q' et eq,seriesPairs T' Q' pt pq,
    (seriesDistance ..).trans (Nat.add_le_add ct cq)⟩

theorem vertexTransfer :
    ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
      (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)) (k : ℕ),
      repair (dual T) k → EvenMarks (dual Q) → PairGen (dual Q) →
      repair (dual (series T Q)) k := by
  intro E F M N _ _ _ _ T Q k near even gen
  rw [dualSeries]
  exact seriesRepair _ _ k 0 near ⟨_,even,gen,(distance_self _).le⟩

theorem edgeTransfer :
    ∀ {E F M N I : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N] [Fintype I]
      (T : Relations.Rel E M) (a b : F → I) (p : M ⊕ N → I) (k : ℕ),
      repair (dual T) k →
      repair (dual (series T (edgeSide a b p Set.univ))) k := by
  intro E F M N I _ _ _ _ _ T a b p k near
  have good := edgePairs a b p Set.univ
  dsimp only at good
  rw [coeff,Set.compl_univ,Set.image_empty,cut_empty] at good
  exact vertexTransfer _ _ k near good.1 good.2

end GroupOptimization.DeltaModularIP.Shared.Transport

end

/-! # Why no cap equation is needed before the two systems are composed -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

theorem capLaws :
    ∀ {F M N : Type} [Fintype F] [Fintype M] [Fintype N]
      (Q : Relations.Rel F (M ⊕ N)) (b : Bits F) (y : Bits M) (z : Bits N),
      Sum.elim b (Sum.elim y z) ∈ dual (capped Q) ↔
        Sum.elim b (Sum.elim y z) ∈ dual Q ∧ (∑ i, y i) = 0 ∧ (∑ j, z j) = 0 := by
  intro F M N _ _ _ Q b y z
  let X := Sum.elim b (Sum.elim y z)
  let u := cap F M N 1 0
  let v := cap F M N 0 1
  have eq : Submodule.span (ZMod 2) {u,v} =
      Submodule.span (ZMod 2) {u} ⊔ Submodule.span (ZMod 2) {v} := by
    rw [← Submodule.span_union]
    congr 1
  have single (w : Bits (F ⊕ (M ⊕ N))) :
      X ∈ dual (Submodule.span (ZMod 2) {w}) ↔ w ⬝ᵥ X = 0 := by
    refine ⟨fun mem ↦ mem_dual.mp mem w (Submodule.subset_span rfl),fun dot ↦ mem_dual.mpr ?_⟩
    intro a ha
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [smul_dotProduct,dot,smul_zero]
  change X ∈ dual (Q ⊔ Submodule.span (ZMod 2) {u,v}) ↔ _
  rw [eq,dual_sup,dual_sup,Submodule.mem_inf,Submodule.mem_inf,single,single]
  simp [u,v,X,cap,dotProduct,Fintype.sum_sum_type]

theorem dropCaps :
    ∀ {E F M N : Type} [Fintype F] [Fintype M] [Fintype N]
      (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)), EvenMarks T → EvenMarks (dual Q) →
      series T (dual (capped Q)) = series T (dual Q) := by
  intro E F M N _ _ _ T Q et eq
  ext x
  let a := phys E F (phys (E ⊕ F) N x)
  let b := marks E F (phys (E ⊕ F) N x)
  let z := marks (E ⊕ F) N x
  have split : Sum.elim (Sum.elim a b) z = x := by
    unfold a b z
    rw [expand,expand]
  rw [← split,seriesSpec,seriesSpec]
  constructor
  · rintro ⟨y,hy,hq⟩
    exact ⟨y,hy,((capLaws ..).mp hq).1⟩
  rintro ⟨y,hy,hq⟩
  have anc : (∑ i, y i) = 0 := et _ hy
  have both := eq _ hq
  rw [Fintype.sum_sum_type] at both
  change (∑ i, y i) + (∑ j, z j) = 0 at both
  rw [anc,zero_add] at both
  exact ⟨y,hy,(capLaws ..).mpr ⟨hq,anc,both⟩⟩

theorem gapTransfer_of_series (glue' : (
    ∀ {E F M N : Type} (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N))
      (d : Bits M →ₗ[ZMod 2] Bits M) (e : Bits N →ₗ[ZMod 2] Bits N),
      translation T → constantsOnly d →
      gaps (series T Q) e = series (gaps T d) (gaps Q (both d e)))) :
    ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
      (T : Relations.Rel E M) (Q R : Relations.Rel F (M ⊕ N))
      (d : Bits M →ₗ[ZMod 2] Bits M) (e : Bits N →ₗ[ZMod 2] Bits N) (k : ℕ),
      translation T → constantsOnly d → EvenMarks (gaps T d) →
      gaps Q (both d e) = dual (capped R) → EvenMarks (dual R) → PairGen (dual R) →
      repair (gaps T d) k → repair (gaps (series T Q) e) k := by
  intro E F M N _ _ _ _ T Q R d e k shift const even close eq pairs near
  rw [glue' T Q d e shift const,close,dropCaps _ _ even eq]
  exact seriesRepair _ _ k 0 near ⟨_,eq,pairs,(distance_self _).le⟩

end GroupOptimization.DeltaModularIP.Shared.Transport

end

/-! # Composing two systems in boundary difference coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Relations PairRepair

variable {E F M N : Type}

private theorem gap_mem (T : Relations.Rel E M) (d : Bits M →ₗ[ZMod 2] Bits M)
    (a : Bits E) (y : Bits M) :
    Sum.elim a y ∈ gaps T d ↔ ∃ u, Sum.elim a u ∈ T ∧ d u = y := by
  constructor
  · rintro ⟨w,hw,eq⟩
    have h : phys E M w = a := congrArg (phys E M) eq
    refine ⟨marks E M w,?_,congrArg (marks E M) eq⟩
    rwa [← h,expand]
  rintro ⟨u,hu,rfl⟩
  refine ⟨_,hu,?_⟩
  funext i
  cases i <;> rfl

/-- Any two representatives of the same inner differences are
interchangeable in the first relation. -/
private theorem replace_inner {T : Relations.Rel E M} {d : Bits M →ₗ[ZMod 2] Bits M}
    (inv : translation T) (ker : constantsOnly d) {a : Bits E} {u v : Bits M}
    (hu : Sum.elim a u ∈ T) (same : d u = d v) : Sum.elim a v ∈ T := by
  obtain ⟨c,flat⟩ := ker (v-u) (by rw [map_sub,same,sub_self])
  have eq : Sum.elim a v = Sum.elim a u + c • Sum.elim (0 : Bits E) (1 : Bits M) := by
    funext i
    cases i with
    | inl e => simp
    | inr m =>
      have atM : v m - u m = c := flat m
      simpa [add_comm] using sub_eq_iff_eq_add.mp atM
  rw [eq]
  exact T.add_mem hu (T.smul_mem c inv)

private theorem gap_compose (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N))
    (d : Bits M →ₗ[ZMod 2] Bits M) (e : Bits N →ₗ[ZMod 2] Bits N)
    (inv : translation T) (ker : constantsOnly d) (a : Bits E) (b : Bits F) (z : Bits N) :
    Sum.elim (Sum.elim a b) z ∈ gaps (series T Q) e ↔
      Sum.elim (Sum.elim a b) z ∈ series (gaps T d) (gaps Q (both d e)) := by
  rw [gap_mem,seriesSpec]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨u,hu,hq⟩ := (seriesSpec ..).mp hw
    refine ⟨d u,(gap_mem ..).mpr ⟨u,hu,rfl⟩,(gap_mem ..).mpr ⟨_,hq,?_⟩⟩
    funext i
    cases i <;> rfl
  rintro ⟨y,hy,hq⟩
  obtain ⟨u,hu,rfl⟩ := (gap_mem ..).mp hy
  obtain ⟨w,hw,eq⟩ := (gap_mem ..).mp hq
  have left : d (phys M N w) = d u := congrArg (phys M N) eq
  have right : e (marks M N w) = z := congrArg (marks M N) eq
  refine ⟨_,(seriesSpec ..).mpr ⟨_,replace_inner inv ker hu left.symm,?_⟩,right⟩
  rwa [expand]

theorem gapSeries :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E F M N : Type} (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N))
      (d : Bits M →ₗ[ZMod 2] Bits M) (e : Bits N →ₗ[ZMod 2] Bits N),
      translation T → constantsOnly d →
      gaps (series T Q) e = series (gaps T d) (gaps Q (both d e)) := by
  intro E F M N T Q d e inv ker
  ext x
  have h := gap_compose T Q d e inv ker (phys E F (phys _ N x))
    (marks E F (phys _ N x)) (marks _ N x)
  rwa [expand,expand] at h

end GroupOptimization.DeltaModularIP.Shared.Transport

/-! # Transferring either repair across an annulus with dual incidence data -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

theorem gapTransfer :
    ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
      (T : Relations.Rel E M) (Q R : Relations.Rel F (M ⊕ N))
      (d : Bits M →ₗ[ZMod 2] Bits M) (e : Bits N →ₗ[ZMod 2] Bits N) (k : ℕ),
      translation T → constantsOnly d → EvenMarks (gaps T d) →
      gaps Q (both d e) = dual (capped R) → EvenMarks (dual R) → PairGen (dual R) →
      repair (gaps T d) k → repair (gaps (series T Q) e) k := gapTransfer_of_series gapSeries

theorem annularTransfer_of_sphere (sphere : (
    open Clique WallGraph in
    ∀ {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
      (a b : E → I) (c d : E → J), Sphere a b c d ↔ graph a b = dual (graph c d))) (inside : (
    open Clique WallGraph in
    ∀ {F M N I : Type} (a b : F → I) (p : M ⊕ N → I) (s : M → M) (t : N → N),
      graph (starts a p) (ends b p s t) =
        gaps (edgeSide a b p Set.univ) (both (cuts id s) (cuts id t))))
    (outside : (
    open Clique WallGraph in
    ∀ {F M N J : Type} (c d : F → J) (q : M ⊕ N → J),
      graph (faces c q) (caps M N d) = capped (edgeSide c d q Set.univ))) :
    open Clique WallGraph in
    ∀ {E F I : Type} [Fintype E] [Fintype F] [Fintype I] {m n : ℕ}
      (T : Relations.Rel E (Fin (m+1))) (a b : F → I) (p : Fin (m+1) ⊕ Fin (n+1) → I)
      (k : ℕ), translation T → Annulus a b p →
      let Q := series T (edgeSide a b p Set.univ)
      (repair (dual T) k → repair (dual Q) k) ∧
      (repair (gaps T (cyclic m)) k → repair (gaps Q (cyclic n)) k) := by
  rintro E F I _ _ _ m n T a b p k inv ⟨J,_,c,d,q,cert⟩
  refine ⟨edgeTransfer T a b p k,?_⟩
  have exactEntry := (sphere ..).mp cert
  rw [inside,outside] at exactEntry
  have even : EvenMarks (gaps T (cyclic m)) := by
    rintro _ ⟨x,_,rfl⟩
    exact (cycleLaws m).2.1 (marks E _ x)
  have good := edgePairs c d q Set.univ
  dsimp only at good
  rw [coeff,Set.compl_univ,Set.image_empty,cut_empty] at good
  exact gapTransfer T (edgeSide a b p Set.univ) (edgeSide c d q Set.univ)
    (cyclic m) (cyclic n) k inv (cycleLaws m).1 even exactEntry good.1 good.2

end GroupOptimization.DeltaModularIP.Shared.Transport

end

/-! # Either boundary repair survives the annular extension -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem annularTransfer :
    open Relations Block PairRepair in
    open Clique WallGraph in
    ∀ {E F I : Type} [Fintype E] [Fintype F] [Fintype I] {m n : ℕ}
      (T : Relations.Rel E (Fin (m+1))) (a b : F → I) (p : Fin (m+1) ⊕ Fin (n+1) → I)
      (k : ℕ), translation T → Annulus a b p →
      let Q := series T (edgeSide a b p Set.univ)
      (repair (dual T) k → repair (dual Q) k) ∧
      (repair (gaps T (cyclic m)) k → repair (gaps Q (cyclic n)) k) := annularTransfer_of_sphere sphereDual rimGraph faceGraph

end GroupOptimization.DeltaModularIP.Shared.Transport

end
