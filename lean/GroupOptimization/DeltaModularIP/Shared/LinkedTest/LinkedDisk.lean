import GroupOptimization.DeltaModularIP.Shared.Exterior.Route
import GroupOptimization.DeltaModularIP.Shared.LinkedTest.LinkedShort
import GroupOptimization.DeltaModularIP.Shared.SquareTest.Finish

/-! # Every sampled cyclic table occurs at a square -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

theorem edgeTestOf (run : (
    ∀ {n : ℕ} (x : Bits (Grid.Vertex (n+1))),
      cyclic (4*n+3) (edges x) = Grid.difference (n+1) x ∘ rimEdge)) :
    ∀ {J : Type} {n : ℕ} (f : J → Bits (Rim n)),
      test (derivative (4*n+3) ∘ f) edges (Grid.difference (n+1)) = around f := by
  intro J n f
  funext x
  unfold test around
  congr 1
  funext j
  rw [Function.comp_apply,(cyclicReading _).2.1,run]

theorem testSamplesOf (capture : (
    ∀ {E M J I X : Type} [Fintype M] [Fintype J] (T : Relations.Rel E M)
      (r : X → Bits M) (g : X → Bits I) (D : Set E) (q : J → E) (f : J → Bits M),
      observe T D q = table f → extracts (attachedTo T r g) (test f r g))) (edgeEq : (
    ∀ {J : Type} {n : ℕ} (f : J → Bits (Rim n)),
      test (derivative (4*n+3) ∘ f) edges (Grid.difference (n+1)) = around f)) :
    ∀ {E : Type} [Fintype E] {n m k : ℕ} (T : Relations.Rel E (Fin (n+1))),
      square T m k → ∀ (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits (Fin (n+1)))
        (D : Set E) (v : E → Bits E),
      Coordinates T W H (cyclic n) (derivative n) → IdentityRows W D v →
      ∀ u : Rim m ↪o Fin (n+1), limited (around (select (fun i : D ↦ H (v i.val)) u)) k := by
  intro E _ n m k T sq W H D v coord rows u
  obtain ⟨p,grp,small⟩ := sq u
  let f := select (fun i : D ↦ H (v i.val)) u
  have sub : Set.range (Subtype.val : D → E) ⊆ D := by
    rintro _ ⟨i,rfl⟩
    exact i.property
  have seen : observe (restrictTo p T) D Subtype.val = rim f :=
    inspectRim T W H D v Subtype.val u p coord rows sub grp
  have part := capture _ edges (Grid.difference (m+1)) D Subtype.val
    (derivative (4*m+3) ∘ f) seen
  rw [edgeEq (n := m) f] at part
  exact inheritFlags _ _ part _ small

theorem diskTablesOf (sample : (
    ∀ {E : Type} [Fintype E] {n m k : ℕ} (T : Relations.Rel E (Fin (n+1))),
      square T m k → ∀ (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits (Fin (n+1)))
        (D : Set E) (v : E → Bits E),
      Coordinates T W H (cyclic n) (derivative n) → IdentityRows W D v →
      ∀ u : Rim m ↪o Fin (n+1), limited (around (select (fun i : D ↦ H (v i.val)) u)) k)) :
    ∀ k : ℕ, ∃ b m : ℕ, 2 ≤ m ∧
      ∀ {E : Type} [Fintype E] {n : ℕ} (T : Relations.Rel E (Fin (n+1))),
      4*m+3 ≤ n → translation T → freeInput T → square T m k → cyclicTest T b := by
  intro k
  obtain ⟨c,testSquare⟩ := SquareTest.perimeter k
  obtain ⟨b,s,reduce⟩ := sampleBoth c
  let m := s+2
  refine ⟨b,m,by omega,?_⟩
  intro E _ n T size inv free sq
  let W := domain (dual T)
  obtain ⟨H,coord⟩ := putCoordinates T (cyclic n) (derivative n)
    (cyclicTranspose n).1 (cyclicReading n).2.1 (cycleLaws n).1 inv free
  refine ⟨W,H,_,coord,?_⟩
  intro D base
  choose! v mem unit using (onUnits W D).mp base.2
  have idn : IdentityRows W D v := ⟨base,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  apply diskBasis W H D v b idn
  apply reduce (m := 4*m+3) (by omega) size
  intro u
  exact testSquare _ (sample T sq W H D v coord idn u)

theorem diskRepairOf (tables : (
    ∀ k : ℕ, ∃ b m : ℕ, 2 ≤ m ∧
      ∀ {E : Type} [Fintype E] {n : ℕ} (T : Relations.Rel E (Fin (n+1))),
      4*m+3 ≤ n → translation T → freeInput T → square T m k → cyclicTest T b)) (small : (
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
      repair (dual T) (Fintype.card M))) :
    ∀ k : ℕ, ∃ e m : ℕ, 2 ≤ m ∧
      ∀ {E : Type} [Fintype E] {n : ℕ} (T : Relations.Rel E (Fin (n+1))),
      translation T → freeInput T → square T m k → within T e := by
  intro k
  obtain ⟨b,m,pos,tests⟩ := tables k
  refine ⟨max (repairCost (threshold b)) (4*m+3),m,pos,?_⟩
  intro E _ n T inv free sq
  by_cases size : 4*m+3 ≤ n
  · obtain ⟨W,H,d,coord,alt⟩ := tests T size inv free sq
    rcases eitherRepair T W H (cyclic n) d b inv coord alt with
      ⟨Q,even,pair,cost⟩ | ⟨Q,even,pair,cost⟩
    · exact .inl ⟨Q,even,pair,cost.trans (le_max_left _ _)⟩
    · exact .inr ⟨Q,even,pair,cost.trans (le_max_left _ _)⟩
  obtain ⟨Q,even,pair,cost⟩ := small T
  rw [Fintype.card_fin] at cost
  exact .inl ⟨Q,even,pair,cost.trans (le_trans (by omega) (le_max_right _ _))⟩

end GroupOptimization.DeltaModularIP.Shared.LinkedTest

end

/-! # Tracing the four oriented sides, including each corner once -/

namespace GroupOptimization.DeltaModularIP.Shared.LinkedTest

open Relations PairRepair SquareTest

variable {n : ℕ}

private theorem step {i j : Fin (n+1)} (h : i.val + 1 = j.val) : after n i = j := by
  cases i using Fin.lastCases with
  | last => simp at h; omega
  | cast i => simp [after, Fin.ext_iff, ← h]

private theorem next_slot (s : Fin 4) (t : Fin n) :
    after (4*n+3) (slot s t.castSucc) = slot s t.succ := by
  apply step
  change (slot s t.castSucc).val + 1 = (slot s t.succ).val
  rw [(rimLabels.2 _ _).2.2, (rimLabels.2 _ _).2.2]
  simp [Nat.add_assoc]

private theorem last_slot (s : Fin 4) :
    after (4*n+3) (slot s (Fin.last n)) = slot (after 3 s) 0 := by
  cases s using Fin.lastCases with
  | last =>
    have last : slot (Fin.last 3) (Fin.last n) = Fin.last (4*n+3) := by
      apply Fin.ext
      rw [(rimLabels.2 _ _).2.2]
      simp
      omega
    rw [last]
    simp only [after, Fin.lastCases_last]
    symm
    apply Fin.ext
    rw [(rimLabels.2 _ _).2.2]
    simp
  | cast s =>
    apply step
    change (slot s.castSucc (Fin.last n)).val + 1 = (slot (after 3 s.castSucc) (0 : Fin (n+1))).val
    rw [(rimLabels.2 _ _).2.2, (rimLabels.2 _ _).2.2]
    simp [after, Nat.add_mul, Nat.add_assoc]

private def finish (s : Fin 4) (t : Fin (n+1)) : Grid.Vertex (n+1) :=
  ![(t.succ,0),(Fin.last _,t.succ),(t.rev.castSucc,Fin.last _),(0,t.rev.castSucc)] s

private theorem at_slot (s : Fin 4) (t : Fin (n+1)) :
    boundary (slot s t) = start s t := by
  simp [boundary, slot, Function.uncurry]

private theorem arrive (s : Fin 4) (t : Fin (n+1)) :
    boundary (n := n) (after (4*n+3) (slot s t)) = finish s t := by
  cases t using Fin.lastCases with
  | last =>
    rw [last_slot, at_slot]
    fin_cases s <;> simp [finish, start, after] <;> rfl
  | cast i =>
    rw [next_slot, at_slot]
    fin_cases s <;> simp [finish, start, Fin.ext_iff, Fin.val_rev] <;> omega

theorem traceBoundary :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block CyclicTest Exterior Readout Interpolation in
    ∀ {n : ℕ} (x : Bits (Grid.Vertex (n+1))),
      cyclic (4*n+3) (edges x) = Grid.difference (n+1) x ∘ rimEdge := by
  intro n x
  funext i
  obtain ⟨⟨s,t⟩,rfl⟩ := finProdFinEquiv.surjective (show Rim n from i)
  change x (boundary (slot s t)) + x (boundary (after (4*n+3) (slot s t))) =
    Grid.difference (n+1) x (rimEdge (slot s t))
  rw [at_slot, arrive, (rimLabels.2 _ _).1, Interior.value]
  fin_cases s <;> first | rfl | exact add_comm _ _

end GroupOptimization.DeltaModularIP.Shared.LinkedTest

/-! # Bounding every basis of a spoked exterior -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

theorem spokeTablesOf (capture : (
    ∀ {E M J I X : Type} [Fintype M] [Fintype J] (T : Relations.Rel E M)
      (r : X → Bits M) (g : X → Bits I) (D : Set E) (q : J → E) (f : J → Bits M),
      observe T D q = table f → extracts (attachedTo T r g) (test f r g))) (eq : (
    ∀ {M J : Type} [Fintype M] {n : ℕ} (j : M → Option (Fin (n+1))) (f : J → Bits M),
      test f (axle j) spokeGrid = wheel (pad j f))) (recover : (
    ∀ {M J : Type} [Fintype M] [Fintype J] {n k : ℕ}
      (j : M → Option (Fin (n+1))) (f : J → Bits M),
      Injective j → editRows (pad j f) Set.univ k → editRows f Set.univ (k+1))) :
    ∀ k : ℕ, ∃ c : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
      (T : Relations.Rel E M) (j : M → Option (Fin (n+1))), Injective j → freeInput T →
      limit T (axle j) spokeGrid k → tableCost (dual T) c := by
  intro k
  obtain ⟨c,testSpokes⟩ := SquareTest.spokes k
  refine ⟨c+1,?_⟩
  intro E M _ _ n T j inj free small
  obtain ⟨_,_,faithful⟩ := coeffBasics T Set.univ
  simp only [coeff,Set.compl_univ,Set.image_empty,cut_empty] at faithful
  obtain ⟨H,graph,_⟩ :=
    mapCorrection ⊥ 0 (dual T) (dual T) _ le_rfl le_rfl (faithful free)
  rw [graph,chartTable]
  intro D _ v rows
  let f := H ∘ v ∘ (Subtype.val : D → E)
  have sub : Set.range (Subtype.val : D → E) ⊆ D := by
    rintro _ ⟨i,rfl⟩
    exact i.property
  have seen : observe T D Subtype.val = table f :=
    observation T _ H D v Subtype.val graph rows sub
  have part := capture T (axle j) spokeGrid D Subtype.val f seen
  rw [eq] at part
  have test := testSpokes _ (inheritFlags _ _ part k small)
  obtain ⟨F,rk,edit⟩ := recover j f inj test
  exact ⟨F,rk,fun i hi ↦ edit ⟨i,hi⟩ trivial⟩

theorem spokeRepairOf (tables : (
    ∀ k : ℕ, ∃ c : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
      (T : Relations.Rel E M) (j : M → Option (Fin (n+1))), Injective j → freeInput T →
      limit T (axle j) spokeGrid k → tableCost (dual T) c)) :
    ∀ k : ℕ, ∃ e : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
      (T : Relations.Rel E M) (j : M → Option (Fin (n+1))), Injective j →
      translation T → freeInput T → limit T (axle j) spokeGrid k → repair (dual T) e := by
  intro k
  obtain ⟨c,tests⟩ := tables k
  refine ⟨repairCost (3*c),?_⟩
  intro E M _ _ n T j inj inv free small
  obtain ⟨_,even,faithful⟩ := coeffBasics T Set.univ
  simp only [coeff,Set.compl_univ,Set.image_empty,cut_empty] at even faithful
  exact tableRepair _ _ (faithful free) (even inv) (tests T j inj free small)

end GroupOptimization.DeltaModularIP.Shared.LinkedTest

end

/-! # Passing a table observation through a graph attachment -/

namespace GroupOptimization.DeltaModularIP.Shared.LinkedTest

open Relations Block PairRepair Exterior Readout

theorem observeTest :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open CyclicTest SquareTest Interpolation in
    ∀ {E M J I X : Type} [Fintype M] [Fintype J] (T : Relations.Rel E M)
      (r : X → Bits M) (g : X → Bits I) (D : Set E) (q : J → E) (f : J → Bits M),
      observe T D q = table f → extracts (attachedTo T r g) (test f r g) := by
  intro E M J I X _ _ T r g D q f obs
  refine ⟨Sum.inl '' Dᶜ, Sum.map q id, ?_, ?_⟩
  · rintro ⟨⟨b,x⟩,hx⟩ off
    have mem : Sum.elim (b ∘ q) (r x) ∈ table f := by
      rw [← obs]
      refine ⟨_,mem_cut.mpr ⟨hx,?_⟩,?_⟩
      · rintro _ ⟨e,he,rfl⟩
        exact off _ ⟨e,he,rfl⟩
      funext j
      cases j <;> rfl
    refine ⟨x,?_⟩
    funext j
    cases j with
    | inl j => exact (tableSpec f _ _).mp mem j
    | inr _ => rfl
  intro x
  have mem : Sum.elim (fun j ↦ f j ⬝ᵥ r x) (r x) ∈ observe T D q := by
    rw [obs,tableSpec]
    exact fun _ ↦ rfl
  obtain ⟨z,hz,eq⟩ := mem
  obtain ⟨zt,off⟩ := mem_cut.mp hz
  have lift : Sum.elim (phys E M z) (r x) = z := by
    funext i
    cases i with
    | inl _ => rfl
    | inr i => exact (congrFun eq (.inr i)).symm
  refine ⟨⟨(phys E M z,x),show Sum.elim (phys E M z) (r x) ∈ T from lift.symm ▸ zt⟩,?_,?_⟩
  · rintro _ ⟨e,he,rfl⟩
    exact off _ ⟨e,he,rfl⟩
  funext j
  cases j with
  | inl j => exact congrFun eq (.inl j)
  | inr _ => rfl

end GroupOptimization.DeltaModularIP.Shared.LinkedTest

/-! # Bounding the cost of a disk exterior by sampled squares -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem edgeTest :
    open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation in
    ∀ {J : Type} {n : ℕ} (f : J → Bits (Rim n)),
      test (derivative (4*n+3) ∘ f) edges (Grid.difference (n+1)) = around f := edgeTestOf traceBoundary

theorem testSamples :
    open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation in
    ∀ {E : Type} [Fintype E] {n m k : ℕ} (T : Relations.Rel E (Fin (n+1))),
      square T m k → ∀ (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits (Fin (n+1)))
        (D : Set E) (v : E → Bits E),
      Coordinates T W H (cyclic n) (derivative n) → IdentityRows W D v →
      ∀ u : Rim m ↪o Fin (n+1), limited (around (select (fun i : D ↦ H (v i.val)) u)) k := testSamplesOf observeTest edgeTest

theorem diskTables :
    open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation in
    ∀ k : ℕ, ∃ b m : ℕ, 2 ≤ m ∧
      ∀ {E : Type} [Fintype E] {n : ℕ} (T : Relations.Rel E (Fin (n+1))),
      4*m+3 ≤ n → translation T → freeInput T → square T m k → cyclicTest T b := diskTablesOf testSamples

theorem diskRepair :
    open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation in
    ∀ k : ℕ, ∃ e m : ℕ, 2 ≤ m ∧
      ∀ {E : Type} [Fintype E] {n : ℕ} (T : Relations.Rel E (Fin (n+1))),
      translation T → freeInput T → square T m k → within T e := diskRepairOf diskTables short

end GroupOptimization.DeltaModularIP.Shared.LinkedTest

end

/-! # Padding a table on the spoke vertices and restoring the apex column -/

namespace GroupOptimization.DeltaModularIP.Shared.LinkedTest

open Relations Exterior SquareTest CyclicTest Function Matrix
open scoped Classical

theorem padTest :
    open Finset Module Binary Cap Saturation in
    open Block PairRepair Readout Interpolation in
    ∀ {M J : Type} [Fintype M] {n : ℕ} (j : M → Option (Fin (n+1))) (f : J → Bits M),
      test f (axle j) spokeGrid = wheel (pad j f) := by
  intro M J _ n j f
  funext x e
  rcases e with i | e
  · let y := fun a ↦ x (a,0)
    change f i ⬝ᵥ Replication.read (ZMod 2) j (zeroAtApex y) = (push j (f i) ∘ some) ⬝ᵥ y
    rw [← pushDot, dotProduct, Fintype.sum_option]
    simp [zeroAtApex,dotProduct]
  · rfl

private theorem push_at {M N : Type} [Fintype M] [Fintype N]
    (j : M → N) (inj : Injective j) (x : Bits M) (i : M) : push j x (j i) = x i := by
  have single : Replication.read (ZMod 2) j (Pi.single (j i) 1) = Pi.single i 1 := by
    funext a
    change (Pi.single (j i) 1 : Bits N) (j a) = (Pi.single i 1 : Bits M) a
    simp only [Pi.single_apply, inj.eq_iff]
  have eq := pushDot j x (Pi.single (j i) 1)
  rwa [single, dotProduct_single, dotProduct_single, mul_one, mul_one] at eq

theorem restore :
    open Finset Module Binary Cap Saturation in
    open Block PairRepair Readout Interpolation in
    ∀ {M J : Type} [Fintype M] [Fintype J] {n k : ℕ}
      (j : M → Option (Fin (n+1))) (f : J → Bits M),
      Injective j → editRows (pad j f) Set.univ k → editRows f Set.univ (k+1) := by
  intro M J _ _ n k j f inj cheap
  let B : Set (Option (Fin (n+1))) := {none}
  have cover : Bᶜ ⊆ Set.range some := by
    rintro (_ | i) out
    · exact (out rfl).elim
    · exact ⟨i,rfl⟩
  have cost := pullCost (push j ∘ f) Bᶜ (pad j f) some k
    (fun _ _ h ↦ Option.some.inj h) cover (fun _ _ _ ↦ rfl) cheap
  obtain ⟨V,rank,close⟩ := PrefixTest.extra _ B k cost
  refine ⟨V.map (readCols j), (Submodule.finrank_map_le _ _).trans ?_, ?_⟩
  · simpa [B] using rank
  intro i hi
  obtain ⟨v,hv,small⟩ := close i hi
  refine ⟨readCols j v, Submodule.mem_map_of_mem hv, ?_⟩
  unfold wt
  rw [← Set.ncard_image_of_injective _ inj]
  refine le_trans (Set.ncard_le_ncard ?_) small
  rintro _ ⟨a,hit,rfl⟩
  change push j (f i) (j a) - v (j a) ≠ 0
  rw [push_at j inj]
  exact hit

end GroupOptimization.DeltaModularIP.Shared.LinkedTest

/-! # A uniform vertex repair for a linked spoked grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem spokeTables :
    open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation in
    ∀ k : ℕ, ∃ c : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
      (T : Relations.Rel E M) (j : M → Option (Fin (n+1))), Injective j → freeInput T →
      limit T (axle j) spokeGrid k → tableCost (dual T) c := spokeTablesOf observeTest padTest restore

theorem spokeRepair :
    open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation in
    ∀ k : ℕ, ∃ e : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
      (T : Relations.Rel E M) (j : M → Option (Fin (n+1))), Injective j →
      translation T → freeInput T → limit T (axle j) spokeGrid k → repair (dual T) e := spokeRepairOf spokeTables

end GroupOptimization.DeltaModularIP.Shared.LinkedTest

end
