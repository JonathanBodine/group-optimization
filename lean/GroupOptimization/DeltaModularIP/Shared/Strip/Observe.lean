import GroupOptimization.DeltaModularIP.Shared.Exterior.Commute
import GroupOptimization.DeltaModularIP.Shared.Traversal.Side

/-! # A labelled minor determined by a unique choice of pins -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Replication

variable {E F I J M N L : Type} {A B C D S R X Y H V P Q : Set I}
    {U W : Space I} {x y : Bits I} {k m n r w : ℕ}

def response (U : Space I) (P S : Set I) := project (center U P) S

def uniqueOn (U : Space I) (S R C : Set I) :=
  C ⊆ R ∧ ∀ D ⊆ R, response U D S = response U C S → D = C

def UniqueWidth : Prop :=
  ∀ h : ℕ, 3 ≤ h → ∃ w : ℕ, ∀ {I : Type} [Fintype I] (U : Space I) (S C : Set I),
    3 ≤ S.ncard → S.ncard ≤ h → uniqueOn U S Sᶜ C → linearWidth U ≤ w

end GroupOptimization.DeltaModularIP.Shared.Strip

end

/-! # Changing the pin set while preserving all terminal readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Replication

variable {E F I J M N L : Type} {A B C D S R X Y H V P Q : Set I}
    {U W : Space I} {x y : Bits I} {k m n r w : ℕ}

def leftOver (H V P : Set I) := (H \ P) ∪ (V ∩ P)

def improves (H V P P' : Set I) := leftOver H V P' ⊂ leftOver H V P

def optimal (U : Space I) (S H V P : Set I) :=
  P ⊆ H ∪ V ∧ ∀ D ⊆ H ∪ V, response U D S = response U P S → ¬improves H V P D

def clear (U : Space I) (S H V P : Set I) :=
  project (center U (H ∩ P)) (S ∪ leftOver H V P)

end GroupOptimization.DeltaModularIP.Shared.Strip

end

/-! # Minimizing the number of edges left while keeping the response -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Replication

variable {E F I J M N L : Type} {A B C D S R X Y H V P Q : Set I}
    {U W : Space I} {x y : Bits I} {k m n r w : ℕ}

theorem choosePins :
    ∀ {I : Type} [Fintype I] (U : Space I) (S H V P : Set I), P ⊆ H ∪ V →
      ∃ C, response U C S = response U P S ∧ optimal U S H V C := by
  intro I _ U S H V P sub
  let F := {C | C ⊆ H ∪ V ∧ response U C S = response U P S}
  obtain ⟨C,⟨le,eq⟩,min⟩ := Set.exists_min_image F
    (fun C ↦ (leftOver H V C).ncard) F.toFinite ⟨P,sub,rfl⟩
  refine ⟨C,eq,le,?_⟩
  intro D small same better
  exact not_lt_of_ge (min D ⟨small,same.trans eq⟩) (Set.ncard_lt_ncard better)

theorem better :
    ∀ {I : Type} (H V P D : Set I), Disjoint H V → D ⊆ leftOver H V P →
      D ≠ V ∩ P → improves H V P ((H ∩ P) ∪ D) := by
  intro I H V P D dis sub ne
  have sep := Set.disjoint_left.mp dis
  unfold improves leftOver
  unfold leftOver at sub
  simp only [Set.ssubset_def,Set.subset_def,Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff] at *
  constructor
  · grind
  intro hin
  apply ne
  ext i
  simp only [Set.mem_inter_iff]
  grind

theorem uniqueRemainder :
    ∀ {I : Type} (U : Space I) (S H V P : Set I), Disjoint H V → optimal U S H V P →
      uniqueOn (center U (H ∩ P)) S (leftOver H V P) (V ∩ P) := by
  intro I U S H V P dis opt
  have full : (H ∩ P) ∪ (V ∩ P) = P := by
    rw [← Set.union_inter_distrib_right,Set.inter_eq_self_of_subset_right opt.1]
  refine ⟨Set.subset_union_right,?_⟩
  intro D sub same
  by_contra ne
  have left : leftOver H V P ⊆ H ∪ V :=
    Set.union_subset_union Set.sdiff_subset Set.inter_subset_left
  apply opt.2 ((H ∩ P) ∪ D) (Set.union_subset
    (Set.inter_subset_left.trans Set.subset_union_left) (sub.trans left)) _ (better H V P D dis sub ne)
  unfold response at same ⊢
  rwa [← cut_union,← cut_union,full] at same

end GroupOptimization.DeltaModularIP.Shared.Strip

end

/-! # Visible graph edges in a cleared strip -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Replication

variable {E F I J M N L : Type} {A B C D S R X Y H V P Q : Set I}
    {U W : Space I} {x y : Bits I} {k m n r w : ℕ}

open WallGraph Clique Traversal

def visible (U : Space I) (R : Set I) (a b : E → J) :=
  ∃ p : E → I, Injective p ∧ Set.range p ⊆ R ∧ copies U p = graph a b

end GroupOptimization.DeltaModularIP.Shared.Strip

end

/-! # Bounding crossings in an injectively read portion of a cleared strip -/

namespace GroupOptimization.DeltaModularIP.Shared.Strip

open Binary Replication Function
open scoped Classical

theorem widthRead :
    open Finset Matrix Module Cap Saturation in
    open Relations Block PairRepair in
    open WallGraph Clique Traversal in
    ∀ {I J : Type} [Fintype I] [Fintype J] (U : Space I) (D : Set I) (p : J → I),
      Injective p → Set.range p ⊆ D → linearWidth (copies U p) ≤ linearWidth (project U D) := by
  intro I J _ _ U D p inj sub
  let q (j : J) : D := ⟨p j, sub (Set.mem_range_self j)⟩
  have iq : Injective q := fun _ _ eq ↦ inj (congrArg Subtype.val eq)
  let e := Equiv.ofInjective q iq
  have eq : copies U p = copies (project (project U D) (Set.range q)) e := by
    change copies U p = copies (copies (copies U (Subtype.val : D → I))
      (Subtype.val : Set.range q → D)) e
    rw [copies_comp, copies_comp]
    rfl
  rw [eq, linearWidth_equiv]
  exact linearWidth_project_le _ _

end GroupOptimization.DeltaModularIP.Shared.Strip

/-! # Returning from strip pins to a prescribed list of observations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Replication

variable {E F I J M N L : Type} {A B C D S R X Y H V P Q : Set I}
    {U W : Space I} {x y : Bits I} {k m n r w : ℕ}

open Exterior

def ends (M : Type) (q : J → E) := Set.range (Sum.map q (id : M → M))

def stripSystem (T : Relations.Rel E M) (D H V : Set E) :=
  center T (Sum.inl '' (Dᶜ \ (H ∪ V)))

def clears [Fintype E] [Fintype M] (T : Relations.Rel E M) (D H V C : Set E)
    (q : J → E) (w : ℕ) :=
  linearWidth (clear (stripSystem T D H V) (ends M q) (Sum.inl '' H) (Sum.inl '' V)
    (Sum.inl '' C)) ≤ w

def finalPins (D H V C : Set E) := (Dᶜ \ (H ∪ V)) ∪ C

end GroupOptimization.DeltaModularIP.Shared.Strip

end

/-! # Preserving a list of observations when changing strip pins -/

namespace GroupOptimization.DeltaModularIP.Shared.Strip

open Relations Binary Replication PairRepair Exterior
open scoped Classical

theorem endsBound :
    open Finset Matrix Module Function Cap Saturation in
    open Block in
    ∀ {E J M : Type} [Fintype E] [Fintype J] [Fintype M] (q : J → E),
      (ends M q).ncard ≤ Fintype.card J + Fintype.card M := by
  intro E J M _ _ _ q
  rw [ends, ← Set.image_univ]
  exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sum])

private theorem read_le {I J : Type} (U W : Space I) (f : J → I) :
    project U (Set.range f) ≤ project W (Set.range f) ↔ copies U f ≤ copies W f := by
  constructor
  · rintro incl _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,eq⟩ := mem_project.mp (incl (mem_project.mpr ⟨x,hx,rfl⟩))
    exact ⟨y,hy,funext fun j ↦ congrFun eq ⟨f j,Set.mem_range_self j⟩⟩
  rintro incl _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,eq⟩ := mem_copies.mp (incl (mem_copies.mpr ⟨x,hx,rfl⟩))
  refine ⟨y,hy,?_⟩
  funext i
  obtain ⟨i,j,rfl⟩ := i
  exact congrFun eq j

theorem sameObservation :
    open Finset Matrix Module Function Cap Saturation in
    open Block in
    ∀ {E J M : Type} (T : Relations.Rel E M) (P Q : Set E) (q : J → E),
      response T (Sum.inl '' P) (ends M q) = response T (Sum.inl '' Q) (ends M q) ↔
        observe T Pᶜ q = observe T Qᶜ q := by
  intro E J M T P Q q
  simp only [observe, compl_compl]
  have incl (A B : Set E) := read_le (Block.center T (Sum.inl '' A))
    (Block.center T (Sum.inl '' B)) (Sum.map q (id : M → M))
  rw [le_antisymm_iff,le_antisymm_iff]
  exact and_congr (incl P Q) (incl Q P)

theorem clearObservations_of_width (wid : (
    open Finset Matrix Module Function Cap Saturation in
    open Block in
    UniqueWidth → ∀ h : ℕ, ∃ w : ℕ, ∀ {I : Type} [Fintype I]
      (U : Space I) (S H V P : Set I), S.ncard ≤ h → Disjoint S (H ∪ V) → Disjoint H V →
      P ⊆ H ∪ V → ∃ C, response U C S = response U P S ∧ optimal U S H V C ∧
        linearWidth (clear U S H V C) ≤ w)) :
    open Finset Matrix Module Function Cap Saturation in
    open Block in
    UniqueWidth → ∀ h : ℕ, ∃ w : ℕ,
      ∀ {E J M : Type} [Fintype E] [Fintype J] [Fintype M] (T : Relations.Rel E M)
        (D H V : Set E) (q : J → E), Fintype.card J + Fintype.card M ≤ h →
      Disjoint H V → Disjoint (Set.range q) (H ∪ V) →
      ∃ C ⊆ H ∪ V, observe T (finalPins D H V C)ᶜ q = observe T D q ∧ clears T D H V C q w := by
  intro unique h
  obtain ⟨w,limit⟩ := wid unique h
  refine ⟨w,?_⟩
  intro E J M _ _ _ T D H V q small apart off
  let l : E → E ⊕ M := Sum.inl
  have dis : Disjoint (l '' H) (l '' V) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
    exact Set.disjoint_left.mp apart hi (Sum.inl.inj eq ▸ hj)
  have free : Disjoint (ends M q) (l '' H ∪ l '' V) := by
    rw [← Set.image_union,Set.disjoint_right]
    rintro _ ⟨i,hi,rfl⟩ ⟨j,eq⟩
    apply Set.disjoint_right.mp off hi
    cases j with
    | inl j => exact ⟨j,Sum.inl.inj eq⟩
    | inr j => contradiction
  let P := Dᶜ ∩ (H ∪ V)
  have sub : l '' P ⊆ l '' H ∪ l '' V := by
    rw [← Set.image_union]
    exact Set.image_mono Set.inter_subset_right
  obtain ⟨B,same,opt,width⟩ := limit (stripSystem T D H V) (ends M q) _ _ _
    ((endsBound q).trans small) free dis sub
  have within : B ⊆ l '' (H ∪ V) := by rw [Set.image_union]; exact opt.1
  obtain ⟨C,inside,rfl⟩ : ∃ C ⊆ H ∪ V, l '' C = B := by
    refine ⟨l ⁻¹' B,?_,Set.image_preimage_eq_of_subset
      (within.trans (Set.image_subset_range _ _))⟩
    intro i hi
    obtain ⟨j,hj,hit⟩ := within (show l i ∈ B from hi)
    exact Sum.inl.inj hit ▸ hj
  refine ⟨C,inside,?_,?_⟩
  case refine_2 =>
    unfold clears
    convert width using 2
  have split : finalPins D H V P = Dᶜ := by
    ext i
    simp [finalPins,P]
  have keep : response T (l '' (finalPins D H V C)) (ends M q) =
      response T (l '' (finalPins D H V P)) (ends M q) := by
    simp only [response,finalPins,Set.image_union,cut_union]
    exact same
  rw [split] at keep
  simpa only [compl_compl] using (sameObservation T (finalPins D H V C) Dᶜ q).mp keep

end GroupOptimization.DeltaModularIP.Shared.Strip

/-! # Unique pins are preserved after projecting to the tested coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.Strip

open Relations Binary Wing
open scoped Classical

private theorem read_response {I : Type} (U : Space I) {S B : Set I} (sub : S ⊆ B)
    (D : Set ↥B) (x : Bits ↥S) :
    x ∈ response U (Subtype.val '' D) S ↔
      (fun i : ↥(Subtype.val ⁻¹' S : Set ↥B) ↦ x ⟨i.val.val, i.property⟩) ∈
        response (project U B) D (Subtype.val ⁻¹' S) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨mem, pin⟩ := mem_center_iff.mp hy
    exact ⟨restrictCoords (ZMod 2) B y,
      mem_center_iff.mpr ⟨⟨y, mem, rfl⟩, fun i hi ↦ pin _ ⟨i, hi, rfl⟩⟩, rfl⟩
  rintro ⟨y, hy, eq⟩
  obtain ⟨⟨z, hz, rfl⟩, pin⟩ := mem_center_iff.mp hy
  refine ⟨z, mem_center_iff.mpr ⟨hz, ?_⟩, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact pin i hi
  funext i
  exact congrFun eq ⟨⟨i.val, sub i.property⟩, i.property⟩

theorem restrictUnique :
    open Finset Matrix Module Function Cap Saturation in
    open Block PairRepair Replication in
    ∀ {I : Type} (U : Space I) (S R C : Set I), Disjoint S R → uniqueOn U S R C →
      let T : Set ↥(S ∪ R) := Subtype.val ⁻¹' S
      uniqueOn (project U (S ∪ R)) T Tᶜ (Subtype.val ⁻¹' C) := by
  intro I U S R C dis unique T
  refine ⟨fun i hi ↦ Set.disjoint_right.mp dis (unique.1 hi), ?_⟩
  intro D sub same
  have inc : Subtype.val '' D ⊆ R := by
    rintro _ ⟨i, hi, rfl⟩
    exact i.property.resolve_left (sub hi)
  have image : Subtype.val '' (Subtype.val ⁻¹' C : Set ↥(S ∪ R)) = C := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i, hi, rfl⟩
      exact hi
    exact fun i hi ↦ ⟨⟨i, .inr (unique.1 hi)⟩, hi, rfl⟩
  have eq : Subtype.val '' D = C := by
    apply unique.2 _ inc
    ext x
    have right := read_response U Set.subset_union_left
      (Subtype.val ⁻¹' C : Set ↥(S ∪ R)) x
    rw [image] at right
    rw [read_response U Set.subset_union_left D x, same, ← right]
  rw [← eq, Set.preimage_image_eq _ Subtype.val_injective]

theorem interiorWidth_of_small (small : (
    open Finset Matrix Module Function Cap Saturation in
    open Block PairRepair Replication in
    UniqueWidth → ∀ h : ℕ, ∃ w : ℕ, ∀ {I : Type} [Fintype I] (U : Space I) (S C : Set I),
      S.ncard ≤ h → uniqueOn U S Sᶜ C → linearWidth U ≤ w)) :
    open Finset Matrix Module Function Cap Saturation in
    open Block PairRepair Replication in
    UniqueWidth → ∀ h : ℕ, ∃ w : ℕ, ∀ {I : Type} [Fintype I]
      (U : Space I) (S R C : Set I), S.ncard ≤ h → Disjoint S R →
      uniqueOn U S R C → linearWidth (project U (S ∪ R)) ≤ w := by
  intro width h
  obtain ⟨w, bound⟩ := small width h
  refine ⟨w, ?_⟩
  intro I _ U S R C size dis unique
  apply bound _ _ _ _ (restrictUnique U S R C dis unique)
  exact le_trans (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hi ↦ hi)
    Subtype.val_injective.injOn) size

end GroupOptimization.DeltaModularIP.Shared.Strip

/-! # Enlarging the observed border of a unique minor -/

namespace GroupOptimization.DeltaModularIP.Shared.Strip

open Binary Block Relations PairRepair

/-- A comparison on a larger border persists after imposing the same new
pins on that border and reading a subset of its coordinates. -/
private theorem compare {I : Type} {U : Space I} {S T P Q A : Set I}
    (sub : S ⊆ T) (pins : A ⊆ T) (incl : response U P T ≤ response U Q T) :
    response U (P ∪ A) S ≤ response U (Q ∪ A) S := by
  rintro _ ⟨x,hx,rfl⟩
  rw [cut_union] at hx
  obtain ⟨mem,zero⟩ := mem_cut.mp hx
  obtain ⟨y,hy,same⟩ := mem_project.mp
    (incl (show restrictCoords (ZMod 2) T x ∈ response U P T from ⟨x,mem,rfl⟩))
  have eq (i) (hi : i ∈ T) : y i = x i := congrFun same ⟨i,hi⟩
  refine ⟨y,?_,funext fun i ↦ eq i (sub i.property)⟩
  rw [cut_union]
  exact mem_cut.mpr ⟨hy,fun i hi ↦ (eq i (pins hi)).trans (zero i hi)⟩

theorem enlarge :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {I : Type} (U : Space I) (S C T : Set I), S ⊆ T →
      uniqueOn U S Sᶜ C → uniqueOn U T Tᶜ (C \ T) := by
  intro I U S C T sub unique
  refine ⟨fun i hi ↦ hi.2,?_⟩
  intro D off eq
  have lifted : response U (D ∪ (C ∩ T)) S = response U ((C \ T) ∪ (C ∩ T)) S :=
    le_antisymm (compare sub Set.inter_subset_right eq.le)
      (compare sub Set.inter_subset_right eq.ge)
  have split : (C \ T) ∪ (C ∩ T) = C := by ext; simp
  rw [split] at lifted
  have same := unique.2 _ (Set.union_subset (off.trans (Set.compl_subset_compl.mpr sub))
    (Set.inter_subset_left.trans unique.1)) lifted
  ext i
  rw [← same]
  exact ⟨fun hi ↦ ⟨.inl hi,off hi⟩, fun hi ↦ hi.1.resolve_right (fun h ↦ hi.2 h.2)⟩

theorem smallBorder :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Replication in
    UniqueWidth → ∀ h : ℕ, ∃ w : ℕ, ∀ {I : Type} [Fintype I] (U : Space I) (S C : Set I),
      S.ncard ≤ h → uniqueOn U S Sᶜ C → linearWidth U ≤ w := by
  intro bound h
  obtain ⟨w,limit⟩ := bound (h+3) (by omega)
  refine ⟨max 3 w,?_⟩
  intro I _ U S C size unique
  by_cases big : 3 ≤ Nat.card I
  · obtain ⟨A,three,_⟩ := linearWidth_bisect U 3 big
    rw [Nat.card_coe_set_eq] at three
    have lower : 3 ≤ (S ∪ A).ncard := three ▸ Set.ncard_le_ncard Set.subset_union_right
    have upper := (Set.ncard_union_le S A).trans (Nat.add_le_add size three.le)
    exact (limit U _ _ lower upper (enlarge U S C _ Set.subset_union_left unique)).trans
      (le_max_right _ _)
  exact (linearWidth_le_card U).trans ((le_of_not_ge big).trans (le_max_left _ _))

end GroupOptimization.DeltaModularIP.Shared.Strip

/-! # Width of a minimum strip after clearing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Replication

variable {E F I J M N L : Type} {A B C D S R X Y H V P Q : Set I}
    {U W : Space I} {x y : Bits I} {k m n r w : ℕ}

theorem interiorWidth :
    UniqueWidth → ∀ h : ℕ, ∃ w : ℕ, ∀ {I : Type} [Fintype I]
      (U : Space I) (S R C : Set I), S.ncard ≤ h → Disjoint S R →
      uniqueOn U S R C → linearWidth (project U (S ∪ R)) ≤ w := interiorWidth_of_small smallBorder

theorem clearWidth :
    UniqueWidth → ∀ h : ℕ, ∃ w : ℕ, ∀ {I : Type} [Fintype I]
      (U : Space I) (S H V P : Set I), S.ncard ≤ h → Disjoint S (H ∪ V) → Disjoint H V →
      P ⊆ H ∪ V → ∃ C, response U C S = response U P S ∧ optimal U S H V C ∧
        linearWidth (clear U S H V C) ≤ w := by
  intro unique h
  obtain ⟨w,bound⟩ := interiorWidth unique h
  refine ⟨w,?_⟩
  intro I _ U S H V P small apart dis sub
  obtain ⟨C,same,opt⟩ := choosePins U S H V P sub
  have le : leftOver H V C ⊆ H ∪ V :=
    Set.union_subset_union Set.sdiff_subset Set.inter_subset_left
  exact ⟨C,same,opt,bound _ _ _ _ small (apart.mono_right le)
    (uniqueRemainder U S H V C dis opt)⟩

end GroupOptimization.DeltaModularIP.Shared.Strip

end

/-! # Clearing an arbitrary set of observations from the unique minor bound -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem clearObservations :
    open Relations Block PairRepair Replication in
    open Exterior in
    UniqueWidth → ∀ h : ℕ, ∃ w : ℕ,
      ∀ {E J M : Type} [Fintype E] [Fintype J] [Fintype M] (T : Relations.Rel E M)
        (D H V : Set E) (q : J → E), Fintype.card J + Fintype.card M ≤ h →
      Disjoint H V → Disjoint (Set.range q) (H ∪ V) →
      ∃ C ⊆ H ∪ V, observe T (finalPins D H V C)ᶜ q = observe T D q ∧ clears T D H V C q w := clearObservations_of_width clearWidth

end GroupOptimization.DeltaModularIP.Shared.Strip

end
