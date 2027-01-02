import GroupOptimization.DeltaModularIP.Shared.Mark.Bond
import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairDrop
import GroupOptimization.DeltaModularIP.Shared.PotentialTable.TableRecovery
import GroupOptimization.DeltaModularIP.Shared.Relations.GroupExposure

/-! # Bounding the terminal repair and summing the costs of rank reductions -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Binary Function Finset
open scoped Classical

/-- Every active coordinate in a section is witnessed by an elementary
word in the original space. Its output is short by hypothesis. -/
theorem quiet :
    open Matrix Module Cap Saturation in
    ∀ {I : Type} [Fintype I] (U V : Space I) (O : Set I) (m s : ℕ),
      Section U V → finrank (ZMod 2) V ≤ s →
      (∀ x, Pair.Elementary U x → size O x ≤ m) →
      (live V ∩ O).ncard ≤ m * 2^s := by
  rintro I _ U _ O m s ⟨H, rfl⟩ dim short
  apply smallActive _ O m s ((Submodule.finrank_map_le _ _).trans dim)
  apply smallOnPins U O Set.univ H m (fun x _ zero ↦ funext fun i ↦ zero i trivial)
    (Set.subset_univ H)
  intro x atom
  apply short
  refine ⟨atom.1, fun eq ↦ atom.2.1 (fun i _ ↦ congrFun eq i), ?_⟩
  intro y hy nz sub
  have same : y = x := funext fun i ↦ atom.2.2 y hy
    (fun zero ↦ nz (funext fun j ↦ zero j trivial)) (fun _ h ↦ ⟨sub h.1, h.2⟩)
    i trivial
  rw [same]

/-- A maximum clean section controls the number of groups needed in the
enlargement. Passing to its even subspace preserves the distance bound. -/
theorem endRepair_of_rules (act : (
    open Matrix Module Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
      (active T).ncard = (live T ∩ output E M).ncard))
    (ex : (
    open Matrix Module Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T W : Relations.Rel E M),
      T ≤ W → EvenMarks T → PairGen W →
      ∃ R, T ≤ R ∧ R ≤ W ∧ EvenMarks R ∧ PairGen R)) (mx : (
    open Matrix Module Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M), ∃ s r, Maximum T s r)) :
    open Matrix Module Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (n : ℕ),
      EvenMarks T → (∀ x, Pair.Elementary T x → size (output E M) x ≤ longBound n) →
      (∀ L, Section T L → Clean L → finrank (ZMod 2) L ≤ cleanBound n) →
      ∃ R, EvenMarks R ∧ PairGen R ∧ distance T R ≤ finishCost n := by
  intro E M _ _ T n even short bound
  obtain ⟨s, r, best⟩ := mx T
  obtain ⟨L, sec, clean, _, count⟩ := best.1
  have few := quiet T L _ _ _ sec (bound L sec clean) short
  rw [← act L, count] at few
  obtain ⟨W, sub, cost, gen⟩ := enlarge T s r even best
  obtain ⟨R, low, high, parity, pairs⟩ := ex T W sub even gen
  refine ⟨R, parity, pairs, ?_⟩
  rw [distance_of_le low, Nat.sub_le_iff_le_add, add_comm]
  exact (Submodule.finrank_mono high).trans (cost.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 3 few) _))

/-- Every reduction spends at most the decrease in rank. A single final
repair is charged at the maximum finishing cost over all smaller ranks. -/
theorem evenRepair_of_reduce (step : (
    open Matrix Module Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (n : ℕ),
      EvenMarks T → Limit T (output E M) n →
      (∃ R, EvenMarks R ∧ PairGen R ∧ distance T R ≤ finishCost n) ∨
        ∃ R, EvenMarks R ∧ ∃ s < n, Limit R (output E M) s ∧ distance T R ≤ n-s)) :
    open Matrix Module Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (n : ℕ),
      EvenMarks T → Limit T (output E M) n →
      ∃ R, EvenMarks R ∧ PairGen R ∧ distance T R ≤ repairCost n := by
  intro E M _ _ T n even bound
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    rcases step T n even bound with ⟨R, parity, gen, cost⟩ | ⟨W, parity, s, lt, lim, cost⟩
    · refine ⟨R, parity, gen, cost.trans ?_⟩
      exact (Finset.le_sup (f := finishCost) (mem_range.mpr (Nat.lt_succ_self n))).trans
        (Nat.le_add_left _ n)
    obtain ⟨R, ok, gen, spent⟩ := ih s lt W parity lim
    refine ⟨R, ok, gen, (distance_triangle T W R).trans ((Nat.add_le_add cost spent).trans ?_)⟩
    have mono : (range (s+1)).sup finishCost ≤ (range (n+1)).sup finishCost :=
      Finset.sup_mono (Finset.range_mono (by omega))
    unfold repairCost
    omega

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Restoring even marks inside a pair-generated extension -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations

theorem evenExtension :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T W : Relations.Rel E M),
      T ≤ W → EvenMarks T → PairGen W →
      ∃ R, T ≤ R ∧ R ≤ W ∧ EvenMarks R ∧ PairGen R := by
  intro E M _ _ T W sub even gen
  refine ⟨Parity.evenPart W,?_,inf_le_left,?_,Parity.pairGen gen⟩
  · exact fun x hx ↦ ⟨sub hx,LinearMap.mem_ker.mpr (even x hx)⟩
  exact fun _ hx ↦ LinearMap.mem_ker.mp hx.2

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Repair of an even relation at bounded witness rank -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

theorem endRepair :
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (n : ℕ),
      EvenMarks T → (∀ x, Pair.Elementary T x → size (output E M) x ≤ longBound n) →
      (∀ L, Section T L → Clean L → finrank (ZMod 2) L ≤ cleanBound n) →
      ∃ R, EvenMarks R ∧ PairGen R ∧ distance T R ≤ finishCost n := endRepair_of_rules activeIdentity evenExtension maxClean

theorem reduceOrFinish :
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (n : ℕ),
      EvenMarks T → Limit T (output E M) n →
      (∃ R, EvenMarks R ∧ PairGen R ∧ distance T R ≤ finishCost n) ∨
        ∃ R, EvenMarks R ∧ ∃ s < n, Limit R (output E M) s ∧ distance T R ≤ n-s := by
  intro E M _ _ T n even lim
  by_cases short : ∀ x, Pair.Elementary T x → size (output E M) x ≤ longBound n
  · by_cases small : ∀ L, Section T L → Clean L → finrank (ZMod 2) L ≤ cleanBound n
    · exact .inl (endRepair T n even short small)
    push Not at small
    obtain ⟨L,sec,clean,high⟩ := small
    obtain ⟨J,inst,P,blocks,many⟩ := findBlocks T L _ n lim sec ((markIdentities L).mp clean) high
    obtain ⟨pos,i,low⟩ := blockStep T _ P n lim blocks many
    have dim := (addFlag T _ P blocks i).2
    refine .inr ⟨_,evenFlag T _ even (blocks.pair i),n-1,by omega,low,?_⟩
    rw [distance_of_le le_sup_left,dim]
    omega
  push Not at short
  obtain ⟨x,elem,long⟩ := short
  obtain ⟨R,sub,s,pos,le,dim,low⟩ := longStep T _ n lim x elem long
  refine .inr ⟨R,fun y hy ↦ even y (sub hy),n-s,by omega,low,?_⟩
  rw [distance_comm,distance_of_le sub,dim]
  omega

theorem evenRepair :
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (n : ℕ),
      EvenMarks T → Limit T (output E M) n →
      ∃ R, EvenMarks R ∧ PairGen R ∧ distance T R ≤ repairCost n := evenRepair_of_reduce reduceOrFinish

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Pinned comparisons and repair with arbitrary initial parity -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Binary Relations Module Block

theorem converse :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      repair T k → pinned T k := by
  rintro E M _ _ T k ⟨R, _, gen, cost⟩ D
  refine ⟨attainable R D, gen D, ?_⟩
  exact (distance_map_le (center T (Sum.inl '' D)) (center R (Sum.inl '' D))
    (marks E M)).trans ((distance_inf_le T R _).trans cost)

theorem pinnedRepair_of_limit (bd : (
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      pinned T k → Limit T (output E M) (3*k))) :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      EvenMarks T → pinned T k → repair T (repairCost (3*k)) := by
  intro E M _ _ T k even pins
  exact evenRepair T (3*k) even (bd T k pins)

theorem zeroLimit_of_bound (bd : (
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      pinned T k → Limit T (output E M) (3*k))) :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
      Limit T (output E M) 0 ↔ PairGen T := by
  intro E M _ _ T
  constructor
  · intro limit
    apply (pairCriterion T).mpr
    intro x elem
    rw [← size_output]
    by_contra! long
    obtain ⟨L, sec, three, _, rank⟩ := elementaryLine T (output E M) 2 le_rfl x elem long
    exact Nat.not_succ_le_zero 0 (rank.ge.trans (limit L sec three))
  intro gen
  have pins : pinned T 0 := fun D ↦ ⟨_, gen D, (distance_self _).le⟩
  exact bd T 0 pins

private theorem evenPins {E M : Type} [Fintype M] {T : Relations.Rel E M} {k : ℕ}
    (pins : pinned T k) : pinned (Parity.evenPart T) k := by
  intro D
  have eq : attainable (Parity.evenPart T) D =
      attainable T D ⊓ LinearMap.ker (Parity.total M) := by
    ext y
    constructor
    · rintro ⟨x, ⟨⟨hx, he⟩, pin⟩, rfl⟩
      exact ⟨⟨x, ⟨hx, pin⟩, rfl⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp he)⟩
    rintro ⟨⟨x, ⟨hx, pin⟩, rfl⟩, he⟩
    exact ⟨x, ⟨⟨hx, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp he)⟩, pin⟩, rfl⟩
  obtain ⟨W, gen, cost⟩ := pins D
  rw [eq]
  exact ⟨_, Parity.generated gen, (distance_inf_le _ _ _).trans cost⟩

theorem generalRepair_of_even (rep : (
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      EvenMarks T → pinned T k → repair T (repairCost (3*k)))) :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      pinned T k → repair T (1 + repairCost (3*k)) := by
  intro E M _ _ T k pins
  have even : EvenMarks (Parity.evenPart T) := fun _ hx ↦ LinearMap.mem_ker.mp hx.2
  obtain ⟨R, good, gen, cost⟩ := rep _ k even (evenPins pins)
  have one : distance T (Parity.evenPart T) ≤ 1 := by
    let f := (Parity.total M).comp (marks E M)
    change distance T (T ⊓ LinearMap.ker f) ≤ 1
    rw [distance_comm, distance_of_le inf_le_left, ← finrank_map_add_finrank_inf_ker T f,
      Nat.add_sub_cancel]
    simpa only [finrank_self] using (T.map f).finrank_le
  exact ⟨R, good, gen, (distance_triangle _ _ _).trans (Nat.add_le_add one cost)⟩

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Coefficients and matching modulo constant potentials -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Binary Relations

theorem coeffBasics :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (S : Set E),
      Pair.Supported (domain (coeff T S)) S ∧
        (translation T → EvenMarks (coeff T S)) ∧ (freeInput T → Faithful (coeff T S)) := by
  intro E M _ _ T S
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ i hit
    exact by_contra fun off ↦ hit ((mem_cut.mp hx).2 _ ⟨i, off, rfl⟩)
  · intro shift x hx
    unfold translation at shift
    simpa [dotProduct, Fintype.sum_sum_type] using mem_dual.mp hx.1 _ shift
  intro free
  have inj : Faithful (dual T) := by
    apply (PotentialTable.faithful_iff_full _).mpr
    rw [dual_dual]
    exact free
  exact fun _ hx _ hy eq ↦ inj hx.1 hy.1 eq

theorem gapMatch :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E M J : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M)
      (p : Bits (E ⊕ M) →ₗ[ZMod 2] Bits (E ⊕ J)) (d : Bits M →ₗ[ZMod 2] Bits J),
      (∀ x, phys E J (p x) = phys E M x) → (∀ x, marks E J (p x) = d (marks E M x)) →
      (∀ x, d x = 0 → ∃ c : ZMod 2, ∀ i, x i = c) →
      translation T → matching (T.map p) (R.map p) = matching T R := by
  intro E M J _ _ T R p d first last gap shift
  ext z
  rw [matchSpec, matchSpec]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, eq, out⟩
    rw [last, last] at eq
    obtain ⟨c, constant⟩ := gap (marks E M x - marks E M y) (by rw [map_sub, eq, sub_self])
    let t := Sum.elim (0 : Bits E) (1 : Bits M)
    have zero : phys E M t = 0 := rfl
    have delta : marks E M x - marks E M y = c • marks E M t := by
      funext i
      rw [Pi.smul_apply]
      change _ = c * (1 : ZMod 2)
      rw [mul_one]
      exact constant i
    refine ⟨x - c • t, T.sub_mem hx (T.smul_mem c shift), y, hy, ?_, ?_⟩
    · rw [map_sub, map_smul, ← delta, sub_sub_cancel]
    rw [map_sub, map_smul, zero, smul_zero, sub_zero, out, first, first]
  rintro ⟨x, hx, y, hy, eq, out⟩
  refine ⟨p x, ⟨x, hx, rfl⟩, p y, ⟨y, hy, rfl⟩, ?_, ?_⟩
  · rw [last, last, eq]
  rw [first, first, out]

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Testing coefficient spaces via pinned potentials -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Binary Relations Block Replication Function
open scoped Classical

theorem coeffImage :
    open Finset Matrix Module Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (S D : Set E),
      dual (attainable (coeff T S) D) = attainable T (S \ D) := by
  intro E M _ _ T S D
  let H := (Sum.inl : E → E ⊕ M) '' Sᶜ ∪ Sum.inl '' D
  have off (i : M) : Sum.inr i ∉ H := by simp [H]
  have eq : (H ∪ Set.range (Sum.inr : M → E ⊕ M))ᶜ = Sum.inl '' (S \ D) := by
    ext i
    cases i <;> simp [H]
  rw [attainable, coeff, ← cut_union]
  change dual (copies (center (dual T) H) Sum.inr) = _
  rw [Mark.PanelDuality.dual_copies Sum.inr_injective off, dual_dual, eq]
  rfl

theorem coeffTest_of_product (h : (
    open Finset Matrix Module Cap Saturation in
    ∀ {I : Type} [Fintype I] (W : Space I), Generated W ↔ multiplicative (dual W))) :
    open Finset Matrix Module Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (S : Set E),
      PairGen (coeff T S) ↔ ∀ D ⊆ S, multiplicative (attainable T D) := by
  intro E M _ _ T S
  constructor
  · intro gen D sub
    have mult := (h _).mp (gen (S \ D))
    rwa [coeffImage, Set.sdiff_sdiff_cancel_left sub] at mult
  intro mult D
  apply (h _).mpr
  rw [coeffImage]
  exact mult _ Set.sdiff_subset

theorem edgeSide_spec :
    open Finset Matrix Module Cap Saturation in
    ∀ {E M J : Type} [Fintype E] [Fintype M] [Fintype J]
      (a b : E → J) (p : M → J) (S : Set E),
      let T := edgeSide a b p S
      Pair.Supported (domain T) S ∧ translation T ∧ (Injective p → freeInput T) ∧
        ∀ D ⊆ S, multiplicative (attainable T D) := by
  intro E M J _ _ _ a b p S T
  have value (x : Bits J) (e : E) (he : e ∈ S) :
      edgeRead a b p S x (.inl e) = x (a e) + x (b e) := by
    simp [edgeRead, he]
  have zero (x : Bits J) (e : E) (he : e ∉ S) :
      edgeRead a b p S x (.inl e) = 0 := by
    simp [edgeRead, he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ e hit
    exact by_contra fun off ↦ hit (zero x e off)
  · refine ⟨1, ?_⟩
    funext i
    cases i with
    | inr _ => rfl
    | inl e =>
      by_cases he : e ∈ S
      · rw [value _ _ he]
        exact CharTwo.add_self_eq_zero _
      exact zero _ _ he
  · intro inj
    apply top_unique
    intro y _
    exact ⟨_, ⟨extend p y 0, rfl⟩, funext fun i ↦ inj.extend_apply y 0 i⟩
  intro D sub
  have equal (x : Bits J) (hx : edgeRead a b p S x ∈ center T (Sum.inl '' D))
      (e : E) (he : e ∈ D) : x (a e) = x (b e) := by
    have z := (mem_cut.mp hx).2 _ ⟨e, he, rfl⟩
    rw [value _ _ (sub he)] at z
    exact add_right_cancel (z.trans (CharTwo.add_self_eq_zero (x (b e))).symm)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨u, rfl⟩ := (mem_cut.mp hx).1
  obtain ⟨v, rfl⟩ := (mem_cut.mp hy).1
  refine ⟨edgeRead a b p S (u*v), mem_cut.mpr ⟨⟨_, rfl⟩, ?_⟩, rfl⟩
  rintro _ ⟨e, he, rfl⟩
  rw [value _ _ (sub he), Pi.mul_apply, Pi.mul_apply, equal u hx e he, equal v hy e he,
    CharTwo.add_self_eq_zero]

theorem edgePairs_of_test (h : (
    open Finset Matrix Module Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (S : Set E),
      PairGen (coeff T S) ↔ ∀ D ⊆ S, multiplicative (attainable T D))) :
    open Finset Matrix Module Cap Saturation in
    ∀ {E M J : Type} [Fintype E] [Fintype M] [Fintype J]
      (a b : E → J) (p : M → J) (S : Set E),
      let T := coeff (edgeSide a b p S) S
      EvenMarks T ∧ PairGen T := by
  intro E M J _ _ _ a b p S
  obtain ⟨_, shift, _, mult⟩ := edgeSide_spec a b p S
  exact ⟨(coeffBasics _ S).2.1 shift, (h _ S).mpr mult⟩

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Descending marked readings to a pair map on the physical domain -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Function

theorem collapseSum :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M),
      PairGen T → PairGen R → Generated (nullMarks T ⊔ nullMarks R) := by
  intro E M _ _ T R genT genR
  apply sup_le
  · have incl : nullMarks T ≤ nullMarks T ⊔ nullMarks R := le_sup_left
    exact (genT Set.univ).trans (Submodule.span_mono fun _ hx ↦ ⟨incl hx.1, hx.2⟩)
  have incl : nullMarks R ≤ nullMarks T ⊔ nullMarks R := le_sup_right
  exact (genR Set.univ).trans (Submodule.span_mono fun _ hx ↦ ⟨incl hx.1, hx.2⟩)

theorem descend :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M)
      (h : Bits M →ₗ[ZMod 2] Bits M), nullMarks T ≤ LinearMap.ker h →
      ∃ f : Bits E →ₗ[ZMod 2] Bits M, ∀ x ∈ T, f (phys E M x) = h (marks E M x) := by
  intro E M _ _ T h kill
  let r := (phys E M).comp T.subtype
  obtain ⟨lift, inv⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q, agree⟩ := lift.exists_extend
  refine ⟨(h.comp (marks E M)).comp (T.subtype.comp q), ?_⟩
  intro x hx
  let v : T := ⟨x, hx⟩
  have right : r (q (r v)) = r v := by
    have eq : q (r v) = lift (r.rangeRestrict v) := DFunLike.congr_fun agree (r.rangeRestrict v)
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun inv (r.rangeRestrict v))
  have zero : marks E M ((q (r v)).val - x) ∈ nullMarks T := by
    refine ⟨_, mem_cut.mpr ⟨T.sub_mem (q (r v)).property hx, ?_⟩, rfl⟩
    rintro _ ⟨i, _, rfl⟩
    exact sub_eq_zero.mpr (congrFun right i)
  have eq := LinearMap.mem_ker.mp (kill zero)
  rw [map_sub, map_sub] at eq
  exact sub_eq_zero.mp eq

theorem pairMap :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M)
      (h : Bits M →ₗ[ZMod 2] Bits M) (f : Bits E →ₗ[ZMod 2] Bits M),
      PairGen T → EvenMarks T → (∀ x, wt (h x) ≤ wt x) →
      (∀ x, ∑ i, h x i = ∑ i, x i) →
      (∀ x ∈ T, f (phys E M x) = h (marks E M x)) → Pair.Mapping (domain T) f := by
  intro E M _ _ T h f gen even weight parity read
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    rw [read x hx, parity]
    exact even x hx
  intro x elem
  rw [Nat.card_coe_set_eq]
  change wt (f x) ≤ 2
  let D := (support x)ᶜ
  -- Pinning off an elementary support leaves just zero and the original word.
  have choices (z) (hz : z ∈ attainable T D) : h z = 0 ∨ h z = f x := by
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨mem, zero⟩ := mem_cut.mp hy
    rw [← read y mem]
    by_cases trivialWord : phys E M y = 0
    · exact .inl (by rw [trivialWord, map_zero])
    have sub : support (phys E M y) ⊆ support x := by
      intro i hi
      exact by_contra fun off ↦ hi (zero _ ⟨i, off, rfl⟩)
    have rev := elem.2.2 _ ⟨y, mem, rfl⟩ trivialWord sub
    exact .inr (congrArg f (bits_equal (Set.Subset.antisymm sub rev)))
  by_contra! big
  have vanishes : attainable T D ≤ LinearMap.ker h := by
    refine (gen D).trans (Submodule.span_le.mpr ?_)
    rintro z ⟨hz, small⟩
    apply LinearMap.mem_ker.mpr
    exact (choices z hz).resolve_right fun eq ↦ big.not_ge (eq ▸ (weight z).trans small)
  obtain ⟨y, hy, eq⟩ := elem.1
  have mem : marks E M y ∈ attainable T D := by
    refine ⟨y, mem_cut.mpr ⟨hy, ?_⟩, rfl⟩
    rintro _ ⟨i, off, rfl⟩
    exact (congrFun eq i).trans (not_ne_iff.mp off)
  have zero : f x = 0 := by
    rw [← eq, read y hy]
    exact LinearMap.mem_ker.mp (vanishes mem)
  simp [zero, wt] at big

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Pair joins by matching two relations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

theorem null_even [Fintype M] (even : EvenMarks T) :
    ∀ x ∈ nullMarks T, ∑ i, x i = 0 := by
  rintro _ ⟨x,hx,rfl⟩
  exact even x (cut_le _ _ hx)

theorem matchJoin :
    ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M) (S : Set E),
      Pair.Supported (domain T) S → Pair.Supported (domain R) Sᶜ →
      EvenMarks T → PairGen T → EvenMarks R → PairGen R → Pair.Join (matching T R) S := by
  intro E M _ _ T R S left right et genT er genR
  let W := nullMarks T ⊔ nullMarks R
  have evenW : ∀ x ∈ W, ∑ i, x i = 0 := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    simp only [Pi.add_apply,Finset.sum_add_distrib,null_even et a ha,null_even er b hb,add_zero]
  obtain ⟨h,⟨ker,weight⟩,parity⟩ := collapseEven W (collapseSum T R genT genR) evenW
  obtain ⟨f,rf⟩ := descend T h (by rw [ker]; exact le_sup_left)
  obtain ⟨g,rg⟩ := descend R h (by rw [ker]; exact le_sup_right)
  refine ⟨M,inferInstance,domain T,domain R,f,g,left,right,
    pairMap T h f genT et weight parity rf,pairMap R h g genR er weight parity rg,?_⟩
  intro z
  rw [matchQuotient T R h ker z]
  constructor
  · rintro ⟨x,hx,y,hy,eq,out⟩
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,out,?_⟩
    rw [rf x hx,rg y hy,eq]
  rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,out,eq⟩
  exact ⟨x,hx,y,hy,by rwa [← rf x hx,← rg y hy],out⟩

theorem matchNear :
    ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M) (S : Set E) (k l : ℕ),
      Pair.Supported (domain T) S → Pair.Supported (domain R) Sᶜ →
      repair T k → repair R l →
      ∃ W, Pair.Join W S ∧ distance (matching T R) W ≤ k + l := matchNear_of_join matchJoin

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Output-space comparison on sections with three detecting lists -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Binary Block Module

/-- The same output pins can be imposed on the pair-generated approximation. -/
theorem closePins :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {M : Type} [Fintype M] (U : Space M) (k : ℕ), closePairs U k →
      ∀ A : Set M, closePairs (center U A) k := by
  rintro M _ U k ⟨W, gen, bound⟩ A
  exact ⟨center W A, pinOutputs W A gen,
    (distance_inf_le U W (LinearMap.ker (restrictCoords (ZMod 2) A))).trans bound⟩

/-- Split the pins of a section into physical pins before the output map
and output pins after it. -/
theorem pinSection :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T V : Relations.Rel E M) (k : ℕ),
      pinned T k → Section T V → closePairs (V.map (marks E M)) k := by
  rintro E M _ _ T _ k near ⟨S, rfl⟩
  let D := Sum.inl ⁻¹' S
  let A := Sum.inr ⁻¹' S
  have eq : (center T S).map (marks E M) = center (attainable T D) A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨mem, zero⟩ := mem_cut.mp hx
      refine mem_cut.mpr ⟨⟨x, mem_cut.mpr ⟨mem, ?_⟩, rfl⟩, fun i hi ↦ zero (.inr i) hi⟩
      rintro _ ⟨i, hi, rfl⟩
      exact zero (.inl i) hi
    intro hy
    obtain ⟨⟨x, hx, rfl⟩, out⟩ := mem_cut.mp hy
    obtain ⟨mem, physZero⟩ := mem_cut.mp hx
    refine ⟨x, mem_cut.mpr ⟨mem, ?_⟩, rfl⟩
    rintro (i|j) h
    · exact physZero _ ⟨i, h, rfl⟩
    exact out j h
  rw [eq]
  exact closePins _ k (near D) A

/-- Detecting lists on the output shore descend along the projection,
and any one of the lists rules out a hidden kernel. -/
theorem readWitness :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
      Three T (output E M) →
      Three (T.map (marks E M)) Set.univ ∧
      finrank (ZMod 2) (T.map (marks E M)) = finrank (ZMod 2) T := by
  rintro E M _ _ T ⟨B, dis, info⟩
  have detect (i : Fin 3) (x) (hx : x ∈ T)
      (zero : zeroOn (Sum.inr ⁻¹' B i) (marks E M x)) : x = 0 := by
    apply (info i).2 x hx
    intro j hj
    obtain ⟨a, rfl⟩ := (info i).1 hj
    exact zero a hj
  constructor
  · refine ⟨fun i ↦ Sum.inr ⁻¹' B i, ?_, fun i ↦ ⟨Set.subset_univ _, ?_⟩⟩
    · exact fun _ _ ne ↦ (dis ne).preimage Sum.inr
    rintro _ ⟨x, hx, rfl⟩ zero
    rw [detect i x hx zero, map_zero]
  have trivialKer : T ⊓ LinearMap.ker (marks E M) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx, ker⟩
    exact detect 0 x hx (fun a _ ↦ congrFun (LinearMap.mem_ker.mp ker) a)
  have eq := finrank_map_add_finrank_inf_ker T (marks E M)
  rwa [trivialKer, finrank_bot, add_zero] at eq

theorem boundPinned_of_witness (h : (
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {M : Type} [Fintype M] (U : Space M) (k : ℕ), Three U Set.univ →
      closePairs U k → finrank (ZMod 2) U ≤ 3*k)) :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      pinned T k → Limit T (output E M) (3*k) := by
  intro E M _ _ T k near L sectionL three
  obtain ⟨reads, rank⟩ := readWitness L three
  rw [← rank]
  exact h _ k reads (pinSection T L k near sectionL)

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # From individual table edits to a simultaneous relation repair -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem boundPinned :
    open Relations Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      pinned T k → Limit T (output E M) (3*k) := boundPinned_of_witness witnessBound

theorem zeroLimit :
    open Relations Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
      Limit T (output E M) 0 ↔ PairGen T := zeroLimit_of_bound boundPinned

theorem pinnedRepair :
    open Relations Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      EvenMarks T → pinned T k → repair T (repairCost (3*k)) := pinnedRepair_of_limit boundPinned

theorem generalRepair :
    open Relations Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      pinned T k → repair T (1 + repairCost (3*k)) := generalRepair_of_even pinnedRepair

theorem tableBound :
    open Relations Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      Faithful T → tableCost T k → Limit T (output E M) (3*k) := by
  intro E M _ _ T k faithful cost
  exact boundPinned T k (tablePinned T k faithful cost)

theorem tableRepair :
    open Relations Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      Faithful T → EvenMarks T → tableCost T k → repair T (repairCost (3*k)) := by
  intro E M _ _ T k faithful even cost
  exact pinnedRepair T k even (tablePinned T k faithful cost)

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Controlling a table by its largest three-list witness -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

theorem write_witness [Fintype E] [Fintype M]
    (read : Three (T.map (marks E M)) Set.univ)
    (rank : finrank (ZMod 2) (T.map (marks E M)) = finrank (ZMod 2) T) :
    Three T (output E M) := by
  have dim := finrank_map_add_finrank_inf_ker T (marks E M)
  have ker : T ⊓ LinearMap.ker (marks E M) = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    exact Nat.add_left_cancel (dim.trans (rank.symm.trans (Nat.add_zero _).symm))
  obtain ⟨B,apart,info⟩ := read
  refine ⟨fun i ↦ Sum.inr '' B i,?_,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
    exact Set.disjoint_left.mp (apart ne) ha ((Sum.inr.inj eq) ▸ hb)
  intro i
  refine ⟨Set.image_subset_range _ _,?_⟩
  intro x hx hz
  have zero : marks E M x = 0 := (info i).2 _ (Submodule.mem_map_of_mem hx)
    (fun a ha ↦ hz _ ⟨a,ha,rfl⟩)
  have mem : x ∈ T ⊓ LinearMap.ker (marks E M) := ⟨hx,LinearMap.mem_ker.mpr zero⟩
  rwa [ker,Submodule.mem_bot] at mem

theorem tableConverse :
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (n : ℕ),
      Limit T (output E M) n → tableCost T (4*n) := by
  intro E M _ _ T n limit B _ base
  choose! f mem unit using (onUnits T B).mp base.2
  have idn : IdentityRows T B f := ⟨base,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  have low (D : Set (E ⊕ M)) (sub : D ⊆ B)
      (tr : Triple (marks E M ∘ f) D Set.univ) : D.ncard ≤ n := by
    obtain ⟨eq,sq⟩ := rowsSection T B f idn D sub
    have three : Three (rows f D) (output E M) := by
      apply write_witness
      · rw [map_rows]
        exact tr.1
      rw [map_rows,tr.2,sq.2]
    rw [← sq.2]
    exact limit _ ⟨_,eq⟩ three
  obtain ⟨F,r,edit⟩ := fourCost _ B n low
  refine ⟨F,r,?_⟩
  intro i hi x rel
  have eq := base.1.agree rel.1 (mem i hi) (fun j hj ↦
    (rel.2 j hj).trans (unit i hi j hj).symm)
  rw [eq]
  exact edit i hi

theorem repairedTables :
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      repair T k → tableCost T (12*k) := by
  intro E M _ _ T k fixed
  rw [show 12*k = 4*(3*k) by omega]
  exact tableConverse T _ (boundPinned T k (converse T k fixed))

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Matrix representatives for corrections in a common row space -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Matrix Module Relations
open scoped Classical

/-- A common correction space can be taken to be the row span of the
difference between the original and the edited matrices. -/
private theorem byRows {I J : Type} [Fintype I] [Fintype J] (A : Matrix J I (ZMod 2)) (k : ℕ) :
    matrixCost A k ↔ ∃ F : Space I, finrank (ZMod 2) F ≤ k ∧
      ∀ i, ∃ e ∈ F, wt (A i - e) ≤ 2 := by
  constructor
  · rintro ⟨B, rank, small⟩
    rw [rank_eq_finrank_span_row] at rank
    refine ⟨_, rank, fun i ↦ ⟨A i - B i, Submodule.subset_span ⟨i, rfl⟩, ?_⟩⟩
    rw [sub_sub_cancel]
    exact small i
  rintro ⟨F, dim, edit⟩
  choose e mem small using edit
  let B := Matrix.of (fun i ↦ A i - e i)
  refine ⟨B, ?_, small⟩
  rw [rank_eq_finrank_span_row]
  apply le_trans _ dim
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change A i - (A i - e i) ∈ F
  rw [sub_sub_cancel]
  exact mem i

theorem matrixEdit :
    open Finset Binary Function Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (D : Set J) (k : ℕ),
      editRows f D k ↔ matrixCost (Matrix.of (fun i : D ↦ f i.val)) k := by
  intro I J _ _ f D k
  rw [byRows]
  constructor
  · rintro ⟨F, dim, edit⟩
    exact ⟨F, dim, fun i ↦ edit i i.property⟩
  rintro ⟨F, dim, edit⟩
  exact ⟨F, dim, fun i hi ↦ edit ⟨i, hi⟩⟩

theorem matrixTables :
    open Finset Binary Function Cap Saturation in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (k : ℕ),
      tableCost T k ↔ ∀ B A, OutputTable T B A → matrixCost A k := by
  intro E M _ _ T k
  constructor
  · rintro cost B A ⟨sub, base, table⟩
    obtain ⟨F, dim, edit⟩ := cost B sub base
    refine (byRows A k).mpr ⟨F, dim, ?_⟩
    intro i
    obtain ⟨x, hx, unit⟩ := (onUnits T B).mp base.2 i i.property
    rw [table i x ⟨hx, unit⟩]
    exact edit i i.property x ⟨hx, unit⟩
  intro all B sub base
  choose f mem unit using fun i : B ↦ (onUnits T B).mp base.2 i i.property
  let A := Matrix.of (fun i : B ↦ marks E M (f i))
  have table : OutputTable T B A := by
    refine ⟨sub, base, ?_⟩
    intro i x rel
    have eq := base.1.agree (mem i) rel.1 (fun j hj ↦ (unit i j hj).trans (rel.2 j hj).symm)
    exact congrArg (marks E M) eq
  obtain ⟨F, dim, edit⟩ := (byRows A k).mp (all B A table)
  refine ⟨F, dim, ?_⟩
  intro i hi x rel
  rw [← table.2.2 ⟨i, hi⟩ x rel]
  exact edit ⟨i, hi⟩

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Repairing a display while controlling its domain, kernel and map -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

theorem extract :
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (k : ℕ),
      repair (display U f) k → DisplayRepair U f k := by
  rintro E M _ _ U f k ⟨R,even,gen,near⟩
  obtain ⟨faithful,dom,ker,_⟩ := displaySpec U f
  obtain ⟨Q,sub,inj,pairs,proj,vanish,spent⟩ :=
    clearVertical (display U f) R k faithful near gen
  obtain ⟨g,eq,rank⟩ := mapCorrection U f R Q k near sub inj
  have read (x) (hx : x ∈ Q) : g (phys E M x) = marks E M x :=
    (((displaySpec (domain Q) g).2.2.2 x).mp (eq ▸ hx)).2.symm
  have map := pairMap Q (LinearMap.id) g pairs (fun _ h ↦ even _ (sub h))
    (fun _ ↦ le_rfl) (fun _ ↦ rfl) read
  refine ⟨domain Q,g,map,?_,?_,?_,rank⟩
  · rw [← eq,two_mul]
    exact (distance_triangle _ R _).trans (Nat.add_le_add near spent)
  · have bound := (distance_map_le _ _ (phys E M)).trans near
    rw [proj,← dom]
    exact bound
  have bound := (distance_map_le _ _ (phys E M)).trans
    ((distance_inf_le _ _ (LinearMap.ker (marks E M))).trans near)
  have kg := (displaySpec (domain Q) g).2.2.1
  rw [← eq,vanish] at kg
  rw [← kg,← ker]
  exact bound

theorem displayBound :
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (k : ℕ),
      EvenMarks (display U f) → tableCost (display U f) k →
      DisplayRepair U f (repairCost (3*k)) := by
  intro E M _ _ U f k even tables
  exact extract U f _ (tableRepair _ _ (displaySpec U f).1 even tables)

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Pair generation and closure of the dual under pointwise products -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Binary Function Finset
open scoped Classical

variable {I : Type} [Fintype I] {W : Space I}

/-- A single equation of weight at most two imposes a zero or an equality. -/
private theorem lightProduct {x y z : Bits I} (small : wt z ≤ 2)
    (left : z ⬝ᵥ x = 0) (right : z ⬝ᵥ y = 0) : z ⬝ᵥ (x*y) = 0 := by
  by_cases eq : (support z).ncard = 2
  · obtain ⟨a, b, ne, supp⟩ := Set.ncard_eq_two.mp eq
    have same : z = pair a b := bits_equal (supp.trans (support_pair ne).symm)
    simp only [same, pair, add_dotProduct, single_dotProduct, one_mul, Pi.mul_apply] at left right ⊢
    exact (by decide : ∀ a b c d : ZMod 2, a+b = 0 → c+d = 0 → a*c + b*d = 0)
      _ _ _ _ left right
  have single : (support z).Subsingleton :=
    Set.ncard_le_one_iff_subsingleton.mp (by unfold wt at small; omega)
  unfold dotProduct at left ⊢
  apply sum_eq_zero
  intro a _
  by_cases ha : z a = 0
  · rw [ha, zero_mul]
  rw [sum_eq_single_of_mem a (mem_univ _)] at left
  · rw [Pi.mul_apply, ← mul_assoc, left, zero_mul]
  intro b _ ne
  exact mul_eq_zero_of_left (by_contra fun hb ↦ ne (single hb ha)) _

/-- A smallest dual support through a given coordinate consists of
coordinates that agree with it under every dual reading. -/
private theorem sameOnSupport (closed : multiplicative (dual W)) {a : I}
    (live : ∃ y ∈ dual W, y a ≠ 0) :
    ∃ y ∈ dual W, y a ≠ 0 ∧ ∀ b ∈ support y, ∀ z ∈ dual W, z a = z b := by
  let A := {y ∈ dual W | y a ≠ 0}
  obtain ⟨y, ⟨hy, hit⟩, least⟩ := Set.exists_min_image A wt A.toFinite live
  refine ⟨y, hy, hit, ?_⟩
  intro b hb z hz
  by_contra ne
  let t := y + y*z - z a • y
  have mem : t ∈ dual W := (dual W).sub_mem ((dual W).add_mem hy (closed y hy z hz))
    ((dual W).smul_mem _ hy)
  have keep : t a ≠ 0 := by
    simpa [t, mul_comm] using hit
  have clear : t b = 0 := by
    change y b + y b * z b - z a * y b = 0
    exact (by decide : ∀ u v w : ZMod 2, v ≠ w → u + u*w - v*u = 0) _ _ _ ne
  have smaller : support t ⊂ support y := by
    refine ⟨?_, fun sub ↦ sub hb clear⟩
    intro i hi off
    apply hi
    simp [t, off]
  exact (Set.ncard_lt_ncard smaller).not_ge (least t ⟨mem, keep⟩)

/-- An elementary word meeting a live dual coordinate must meet a second
one in its minimal dual support, and those two already form a word. -/
private theorem elementaryLight (closed : multiplicative (dual W))
    {x : Bits I} (elem : Pair.Elementary W x) : wt x ≤ 2 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp elem.2.1
  change x a ≠ 0 at ha
  by_cases live : ∃ y ∈ dual W, y a ≠ 0
  · obtain ⟨y, hy, hit, same⟩ := sameOnSupport closed live
    have second : ∃ b, b ≠ a ∧ x b ≠ 0 ∧ y b ≠ 0 := by
      by_contra none
      have zero := mem_dual.mp hy x elem.1
      rw [dotProduct, sum_eq_single_of_mem a (mem_univ _)] at zero
      · exact mul_ne_zero ha hit zero
      intro b _ ne
      by_contra nz
      exact none ⟨b, ne, left_ne_zero_of_mul nz, right_ne_zero_of_mul nz⟩
    obtain ⟨b, ne, hb, hb'⟩ := second
    have mem : pair a b ∈ W := by
      rw [← dual_dual W]
      apply mem_dual.mpr
      intro z hz
      rw [pair, dotProduct_add, dotProduct_single, dotProduct_single, mul_one, mul_one,
        same b hb' z hz]
      exact (by decide : ∀ a : ZMod 2, a + a = 0) _
    have nz : pair a b ≠ 0 := by
      intro zero
      have h : a ∈ support (pair a b) := by rw [support_pair ne.symm]; simp
      exact h (congrFun zero a)
    have sub : support (pair a b) ⊆ support x := by
      rw [support_pair ne.symm]
      exact Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
    apply (Set.ncard_le_ncard (elem.2.2 _ mem nz sub)).trans
    rw [support_pair ne.symm, Set.ncard_pair ne.symm]
  push Not at live
  have mem : Pi.single a 1 ∈ W := by
    rw [← dual_dual W]
    apply mem_dual.mpr
    intro z hz
    rw [dotProduct_single, live z hz, zero_mul]
  have nz : (Pi.single a 1 : Bits I) ≠ 0 := by
    intro eq
    simpa using congrFun eq a
  have sub : support (Pi.single a 1 : Bits I) ⊆ {a} := by
    intro i hi
    by_contra miss
    exact hi (Pi.single_eq_of_ne (show i ≠ a from miss) _)
  have small := elem.2.2 _ mem nz (sub.trans (Set.singleton_subset_iff.mpr ha))
  exact (Set.ncard_le_ncard (small.trans sub)).trans (by simp)

theorem generatedDual :
    open Matrix Module Cap Saturation in
    open Block in
    ∀ {I : Type} [Fintype I] (W : Space I), Generated W ↔ multiplicative (dual W) := by
  intro I _ W
  constructor
  · intro gen x hx y hy
    have all : W ≤ LinearMap.ker (dotProductBilin (ZMod 2) (ZMod 2) (x*y)) := by
      apply gen.trans
      apply Submodule.span_le.mpr
      rintro z ⟨mem, small⟩
      apply LinearMap.mem_ker.mpr
      exact (dotProduct_comm (x*y) z).trans
        (lightProduct small (mem_dual.mp hx z mem) (mem_dual.mp hy z mem))
    exact mem_dual.mpr fun z hz ↦ (dotProduct_comm z (x*y)).trans (all hz)
  intro closed
  exact (span_elementary W).trans (Submodule.span_mono fun _ h ↦ ⟨h.1, elementaryLight closed h⟩)

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Duality for matching two relations along their common marks -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Binary Block Replication
open scoped Classical

theorem matchSum :
    open Finset Matrix Module Function Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M),
      matching T R = vanishing (T ⊔ R) := by
  intro E M _ _ T R
  ext z
  rw [matchSpec]
  constructor
  · rintro ⟨x,hx,y,hy,eq,rfl⟩
    refine ⟨x+y,⟨Submodule.mem_sup.mpr ⟨x,hx,y,hy,rfl⟩,LinearMap.mem_ker.mpr ?_⟩,
      map_add _ _ _⟩
    rw [map_add,eq]
    funext i
    exact CharTwo.add_self_eq_zero _
  rintro ⟨w,⟨hw,zero⟩,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  refine ⟨x,hx,y,hy,?_,map_add _ _ _⟩
  have vanish := LinearMap.mem_ker.mp zero
  rw [map_add] at vanish
  funext i
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (congrFun vanish i)

theorem vanishDual :
    open Finset Matrix Module Function Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
      dual (vanishing T) = domain (dual T) := by
  intro E M _ _ T
  have pin : T ⊓ LinearMap.ker (marks E M) = center T (output E M) := by
    ext x
    rw [mem_cut,Submodule.mem_inf,LinearMap.mem_ker]
    refine and_congr_right fun _ ↦ ⟨?_,fun zero ↦ funext fun i ↦ zero _ ⟨i,rfl⟩⟩
    rintro eq _ ⟨i,rfl⟩
    exact congrFun eq i
  let f : E → E ⊕ M := Sum.inl
  have off : ∀ i, f i ∉ output E M := by simp [output,f]
  have rest : (output E M ∪ Set.range f)ᶜ = ∅ := by
    ext i
    cases i <;> simp [output,f]
  rw [vanishing,pin]
  change dual (copies (center T (output E M)) f) = copies (dual T) f
  rw [Mark.PanelDuality.dual_copies Sum.inl_injective off,rest,cut_empty]

variable {E M : Type} [Fintype E] [Fintype M] {T : Relations.Rel E M} {S : Set E}
    {x y : Bits (E ⊕ M)}

/-- A dual test may be modified freely at physical coordinates off the shore. -/
private theorem change_off (sub : Pair.Supported (domain T) S) (mem : x ∈ dual T)
    (same : marks E M x = marks E M y) (onS : ∀ i ∈ S, x (.inl i) = y (.inl i)) :
    y ∈ dual T := by
  apply mem_dual.mpr
  intro z hz
  refine Eq.trans ?_ (mem_dual.mp mem _ hz)
  apply Finset.sum_congr rfl
  rintro (i|i) _
  · by_cases hi : i ∈ S
    · rw [onS i hi]
    have zero : z (.inl i) = 0 := by_contra fun ne ↦ hi (sub _ ⟨z,hz,rfl⟩ ne)
    rw [zero,zero_mul,zero_mul]
  exact congrArg (z (.inr i) * ·) (congrFun same i).symm

private theorem split_test (sub : Pair.Supported (domain T) S) (mem : x ∈ dual T) :
    Sum.elim (S.indicator (phys E M x)) (marks E M x) ∈ coeff T S := by
  apply mem_cut.mpr
  refine ⟨change_off sub mem rfl
    (fun i hi ↦ (Set.indicator_of_mem hi (phys E M x)).symm),?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact Set.indicator_of_notMem hi _

theorem dualMatch :
    open Finset Matrix Module Function Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M) (S : Set E),
      Pair.Supported (domain T) S → Pair.Supported (domain R) Sᶜ →
      dual (matching T R) = matching (coeff T S) (coeff R Sᶜ) := by
  intro E M _ _ T R S left right
  rw [matchSum,vanishDual,dual_sup]
  ext z
  rw [matchSpec]
  constructor
  · rintro ⟨x,⟨ht,hr⟩,rfl⟩
    refine ⟨_,split_test left ht,_,split_test right hr,rfl,?_⟩
    change phys E M x = S.indicator (phys E M x) + Sᶜ.indicator (phys E M x)
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  rintro ⟨x,hx,y,hy,same,rfl⟩
  obtain ⟨ht,offT⟩ := mem_cut.mp hx
  obtain ⟨hr,offR⟩ := mem_cut.mp hy
  let w := Sum.elim (phys E M x + phys E M y) (marks E M x)
  refine ⟨w,⟨change_off left ht rfl ?_,change_off right hr same.symm ?_⟩,rfl⟩
  · intro i hi
    change x (.inl i) = x (.inl i) + y (.inl i)
    rw [offR _ ⟨i,by simpa using hi,rfl⟩,add_zero]
  intro i hi
  change y (.inl i) = x (.inl i) + y (.inl i)
  rw [offT _ ⟨i,hi,rfl⟩,zero_add]

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Passing exterior error bounds through a fixed interface -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

theorem coeffTest :
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (S : Set E),
      PairGen (coeff T S) ↔ ∀ D ⊆ S, multiplicative (attainable T D) := coeffTest_of_product generatedDual

theorem edgePairs :
    ∀ {E M J : Type} [Fintype E] [Fintype M] [Fintype J]
      (a b : E → J) (p : M → J) (S : Set E),
      let T := coeff (edgeSide a b p S) S
      EvenMarks T ∧ PairGen T := edgePairs_of_test coeffTest

theorem vertexJoin :
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (a b : E → I) (p : M → I) (S : Set E) (R : Relations.Rel E M) (k : ℕ),
      Pair.Supported (domain R) Sᶜ → repair (coeff R Sᶜ) k →
      ∃ W, Pair.Join W S ∧ distance (dual (matching (edgeSide a b p S) R)) W ≤ k := by
  intro E M I _ _ _ a b p S R k right near
  let T := edgeSide a b p S
  have left := (edgeSide_spec a b p S).1
  have even := edgePairs a b p S
  have fixed : repair (coeff T S) 0 := ⟨_,even.1,even.2,(distance_self _).le⟩
  rw [dualMatch T R S left right]
  simpa only [zero_add] using matchNear _ _ S 0 k (coeffBasics T S).1
    (coeffBasics R Sᶜ).1 fixed near

theorem domain_gaps (T : Relations.Rel E M) (d : Bits M →ₗ[ZMod 2] Bits J) :
    domain (gaps T d) = domain T := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨_,⟨y,hy,rfl⟩,rfl⟩

theorem gapJoin :
    ∀ {E M J : Type} [Fintype E] [Fintype M] [Fintype J]
      (T R : Relations.Rel E M) (S : Set E) (d : Bits M →ₗ[ZMod 2] Bits J) (k : ℕ),
      Pair.Supported (domain T) S → Pair.Supported (domain R) Sᶜ → translation T →
      constantsOnly d → EvenMarks (gaps T d) → PairGen (gaps T d) → repair (gaps R d) k →
      ∃ W, Pair.Join W S ∧ distance (matching T R) W ≤ k := by
  intro E M J _ _ _ T R S d k left right inv kernel even gen near
  have eq : matching (gaps T d) (gaps R d) = matching T R :=
    gapMatch T R (boundaryMap E d) d (fun _ ↦ rfl) (fun _ ↦ rfl) kernel inv
  rw [← eq]
  have fixed : repair (gaps T d) 0 := ⟨_,even,gen,(distance_self _).le⟩
  simpa only [zero_add] using matchNear (gaps T d) (gaps R d) S 0 k
    (by rwa [domain_gaps]) (by rwa [domain_gaps]) fixed near

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # The gap relation of a disk with no alternating connections -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

open WallGraph

theorem diskPairs_of_boundary (law : (
    ∀ n, constantsOnly (cyclic n) ∧
      (∀ x, (∑ i, cyclic n x i) = 0) ∧
      ∀ y : Bits (Fin (n+1)), (∑ i, y i) = 0 → ∃ x, cyclic n x = y)) (alt : (
    ∀ n (x : Bits (Fin (n+1))), 2 < wt (cyclic n x) →
      ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ x i = x k ∧ x j = x l ∧ x i ≠ x j))
    (component : (
    ∀ {E I : Type} [Fintype E] [Fintype I] (a b : E → I) (S : Set E)
      (n : ℕ) (p : Fin (n+1) → I), DiskOrder a b S p →
      ∀ u, Pair.Elementary (edgeGaps a b S p) (gapRead a b S p u) →
      ∀ i j, u (p i) ≠ u (p j) → ∃ A ⊆ {v | u v = u (p i)}, Tied a b S A ∧
        ∀ k, u (p k) = u (p i) → p k ∈ A)) :
    ∀ {E I : Type} [Fintype E] [Fintype I] (a b : E → I) (S : Set E)
      (n : ℕ) (p : Fin (n+1) → I), DiskOrder a b S p →
      EvenMarks (edgeGaps a b S p) ∧ PairGen (edgeGaps a b S p) := by
  intro E I _ _ a b S n p order
  constructor
  · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    exact (law n).2.1 (u ∘ p)
  apply (pairCriterion _).mpr
  intro x hx
  obtain ⟨_,⟨u,rfl⟩,rfl⟩ := hx.1
  change wt (cyclic n (u ∘ p)) ≤ 2
  by_contra! large
  obtain ⟨i,j,k,l,ij,jk,kl,ik,jl,ne⟩ := alt n (u ∘ p) large
  obtain ⟨A,left,conn,onA⟩ := component a b S n p order u hx i j ne
  obtain ⟨B,right,conn',onB⟩ := component a b S n p order u hx j i ne.symm
  have apart : Disjoint A B := Set.disjoint_left.mpr fun _ hi hj ↦
    ne ((show u _ = u (p i) from left hi).symm.trans (right hj))
  exact order.avoid A B conn conn' apart i j k l ij jk kl (onA i rfl) (onB j rfl)
    (onA k ik.symm) (onB l jl.symm)

theorem diskJoin_of_pairs (law : (
    ∀ n, constantsOnly (cyclic n) ∧
      (∀ x, (∑ i, cyclic n x i) = 0) ∧
      ∀ y : Bits (Fin (n+1)), (∑ i, y i) = 0 → ∃ x, cyclic n x = y)) (pairs : (
    ∀ {E I : Type} [Fintype E] [Fintype I] (a b : E → I) (S : Set E)
      (n : ℕ) (p : Fin (n+1) → I), DiskOrder a b S p →
      EvenMarks (edgeGaps a b S p) ∧ PairGen (edgeGaps a b S p))) :
    ∀ {E I : Type} [Fintype E] [Fintype I] (a b : E → I) (S : Set E)
      (n : ℕ) (p : Fin (n+1) → I) (R : Relations.Rel E (Fin (n+1))) (k : ℕ),
      DiskOrder a b S p → Pair.Supported (domain R) Sᶜ → repair (gaps R (cyclic n)) k →
      ∃ W, Pair.Join W S ∧ distance (matching (edgeSide a b p S) R) W ≤ k := by
  intro E I _ _ a b S n p R k order right near
  obtain ⟨left,translation,_⟩ := edgeSide_spec a b p S
  obtain ⟨even,gen⟩ := pairs a b S n p order
  exact gapJoin _ _ S (cyclic n) k left right translation (law n).1 even gen near

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # A disk boundary stated in terms of disjoint connected sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem boundaryComponent :
    open Relations Block in
    open WallGraph in
    ∀ {E I : Type} [Fintype E] [Fintype I] (a b : E → I) (S : Set E)
      (n : ℕ) (p : Fin (n+1) → I), DiskOrder a b S p →
      ∀ u, Pair.Elementary (edgeGaps a b S p) (gapRead a b S p u) →
      ∀ i j, u (p i) ≠ u (p j) → ∃ A ⊆ {v | u v = u (p i)}, Tied a b S A ∧
        ∀ k, u (p k) = u (p i) → p k ∈ A := boundaryComponent_of_cycle cycleLaws

theorem diskPairs :
    open Relations Block in
    open WallGraph in
    ∀ {E I : Type} [Fintype E] [Fintype I] (a b : E → I) (S : Set E)
      (n : ℕ) (p : Fin (n+1) → I), DiskOrder a b S p →
      EvenMarks (edgeGaps a b S p) ∧ PairGen (edgeGaps a b S p) := diskPairs_of_boundary cycleLaws alternating boundaryComponent

theorem diskJoin :
    open Relations Block in
    open WallGraph in
    ∀ {E I : Type} [Fintype E] [Fintype I] (a b : E → I) (S : Set E)
      (n : ℕ) (p : Fin (n+1) → I) (R : Relations.Rel E (Fin (n+1))) (k : ℕ),
      DiskOrder a b S p → Pair.Supported (domain R) Sᶜ → repair (gaps R (cyclic n)) k →
      ∃ W, Pair.Join W S ∧ distance (matching (edgeSide a b p S) R) W ≤ k := diskJoin_of_pairs cycleLaws diskPairs

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end
