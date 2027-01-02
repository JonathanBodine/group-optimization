import GroupOptimization.DeltaModularIP.Shared.Interpolation.Minimal
import GroupOptimization.DeltaModularIP.Shared.Laminar.Sample

/-! # Reading a smaller cyclic list -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.CyclicTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Interpolation

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def readCols (p : L → I) : Bits I →ₗ[ZMod 2] Bits L := LinearMap.pi (fun l ↦ LinearMap.proj (p l))

def select (f : J → Bits I) (p : L → I) := readCols p ∘ f

def derivative (n : ℕ) := (LinearMap.toMatrix' (cyclic n)).vecMulLinear

def changesAt (f : J → Bits (Fin (n+1))) (k : ℕ) :=
  editRows (derivative n ∘ f) Set.univ k

def good (f : J → Bits (Fin (n+1))) (k : ℕ) :=
  changesAt f k ∨ laminarCost f Set.univ k

end GroupOptimization.DeltaModularIP.Shared.CyclicTest

end

/-! # Cyclic differences and increasing selections of columns -/

namespace GroupOptimization.DeltaModularIP.Shared.CyclicTest

open Relations PairRepair Interpolation Function Matrix
open scoped Classical

private theorem successor_cases {n : ℕ} (i : Fin (n+1)) :
    (i = Fin.last n ∧ after n i = 0) ∨ (after n i).val = i.val + 1 := by
  cases i using Fin.lastCases with
  | last => exact .inl ⟨rfl,by simp [after]⟩
  | cast i => right; simp [after]

private theorem after_injective (n : ℕ) : Injective (after n) := by
  intro i j eq
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [after] at eq ⊢ <;> first | exact eq | exact (Fin.succ_ne_zero _ eq.symm).elim

private theorem read_single (n : ℕ) (i : Fin (n+1)) :
    cyclic n (Pi.single (after n i) 1) =
      Pi.single (after n i) 1 + Pi.single i 1 := by
  funext j
  let e (k : Fin (n+1)) : Bits (Fin (n+1)) := Pi.single k 1
  change e (after n i) j + e (after n i) (after n j) = e (after n i) j + e i j
  simp only [e,Pi.single_apply,(after_injective n).eq_iff]

private theorem transpose_entry {n : ℕ} {d : Bits (Fin (n+1)) →ₗ[ZMod 2] Bits (Fin (n+1))}
    (tr : transposes (cyclic n) d) (x : Bits (Fin (n+1))) (i : Fin (n+1)) :
    d x (after n i) = x (after n i) + x i := by
  -- Test the transpose against a single potential at the next vertex.
  have test := tr x (Pi.single (after n i) 1)
  rw [read_single,dotProduct_add,dotProduct_single,dotProduct_single,dotProduct_single,
    mul_one,mul_one,mul_one] at test
  exact test

theorem cyclicReading :
    open Finset Module Binary Cap Saturation in
    open Block in
    ∀ n, Bijective (after n) ∧ transposes (cyclic n) (derivative n) ∧
      ∀ x i, derivative n x (after n i) = x (after n i) + x i := by
  intro n
  have tr : transposes (cyclic n) (derivative n) := by
    intro x y
    change x ᵥ* LinearMap.toMatrix' (cyclic n) ⬝ᵥ y = _
    rw [← dotProduct_mulVec,LinearMap.toMatrix'_mulVec]
  exact ⟨Finite.injective_iff_bijective.mp (after_injective n),tr,transpose_entry tr⟩

theorem keepAdjacent :
    open Finset Module Binary Cap Saturation in
    open Block in
    ∀ {m n : ℕ} (p : Fin (m+1) ↪o Fin (n+1)) (i j : Fin (m+1)),
      after n (p i) = p j → after m i = j := by
  intro m n p i j eq
  rcases successor_cases (p i) with ⟨last,first⟩|step
  · have top : i = Fin.last m := p.injective (le_antisymm (p.monotone (Fin.le_last _))
      (last.symm ▸ Fin.le_last (p (Fin.last m))))
    have low : j = 0 := p.injective (le_antisymm
      (by rw [← eq,first]; exact Fin.zero_le _) (p.monotone (Fin.zero_le _)))
    rw [top,low,after,Fin.lastCases_last]
  rw [eq] at step
  have lt : i < j := p.lt_iff_lt.mp (by omega)
  have next : j.val = i.val + 1 := by
    by_contra ne
    let l : Fin (m+1) := ⟨i.val+1,by omega⟩
    have left := p.strictMono (show i < l by change i.val < i.val+1; omega)
    have right := p.strictMono (show l < j by change i.val+1 < j.val; omega)
    omega
  rcases successor_cases i with ⟨last,_⟩|succ
  · exact (lt.not_ge (last.symm ▸ Fin.le_last j)).elim
  exact Fin.ext (succ.trans next.symm)

theorem pad :
    open Finset Module Binary Cap Saturation in
    open Block in
    ∀ {m n : ℕ} (C : Set (Fin (n+1))), C.ncard ≤ m+1 → m ≤ n →
      ∃ p : Fin (m+1) ↪o Fin (n+1), C ⊆ Set.range p := by
  intro m n C small room
  have extra : m+1 - C.ncard ≤ Cᶜ.ncard := by
    rw [Set.ncard_compl,Nat.card_fin]
    omega
  obtain ⟨D,sub,count⟩ := Set.exists_subset_card_eq extra
  have dis : Disjoint C D := Set.disjoint_left.mpr fun _ hc hd ↦ sub hd hc
  have card : (C ∪ D).toFinset.card = m+1 := by
    rw [← Set.ncard_coe_finset,Set.coe_toFinset,Set.ncard_union_eq dis,count]
    omega
  refine ⟨(C ∪ D).toFinset.orderEmbOfFin card,?_⟩
  rw [Finset.range_orderEmbOfFin,Set.coe_toFinset]
  exact Set.subset_union_left

end GroupOptimization.DeltaModularIP.Shared.CyclicTest

/-! # Retaining sparse obstructions under cyclic restriction -/

namespace GroupOptimization.DeltaModularIP.Shared.CyclicTest

open Relations PairRepair Interpolation Function
open scoped Classical

/-- Extend correction vectors by zero outside the read columns.
The errors on the tested set come from errors of the smaller table. -/
theorem pullCost :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (f : J → Bits I) (D : Set I)
      (g : J → Bits L) (p : L → I) (k : ℕ), Injective p → D ⊆ Set.range p →
      (∀ j i, p i ∈ D → g j i = f j (p i)) →
      editRows g Set.univ k → cost f Set.univ D k := by
  rintro I J L _ _ _ f D g p k inj sub read ⟨V,rank,fit⟩
  let extend : Bits L →ₗ[ZMod 2] Bits I := LinearMap.pi (fun i ↦
    if h : i ∈ Set.range p then LinearMap.proj h.choose else 0)
  have back (x : Bits L) (a : L) : extend x (p a) = x a := by
    have ha := Set.mem_range_self (f := p) a
    simp only [extend,LinearMap.pi_apply,dite_eq_left ha,LinearMap.proj_apply]
    exact congrArg x (inj ha.choose_spec)
  refine ⟨V.map extend,(Submodule.finrank_map_le _ _).trans rank,?_⟩
  intro j hj
  obtain ⟨x,hx,small⟩ := fit j hj
  refine ⟨_,Submodule.mem_map_of_mem (f := extend) hx,?_⟩
  have bound : support (f j - extend x) ∩ D ⊆ p '' support (g j - x) := by
    rintro i ⟨hit,hi⟩
    obtain ⟨a,rfl⟩ := sub hi
    refine ⟨a,?_,rfl⟩
    simpa only [mem_support,Pi.sub_apply,back,read j a hi] using hit
  exact (Set.ncard_le_ncard bound).trans (le_trans Set.ncard_image_le small)

/-- A witness for failure of sparse approximation only needs its columns
and their cyclic predecessors to preserve all tested differences. -/
theorem sparseWitness_of_order (cr : (
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ n, Bijective (after n) ∧ transposes (cyclic n) (derivative n) ∧
      ∀ x i, derivative n x (after n i) = x (after n i) + x i)) (adj : (
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {m n : ℕ} (p : Fin (m+1) ↪o Fin (n+1)) (i j : Fin (m+1)),
      after n (p i) = p j → after m i = j)) :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {J : Type} [Fintype J] {n : ℕ} (f : J → Bits (Fin (n+1))) (k : ℕ),
      ¬changesAt f k → ∃ C : Set (Fin (n+1)), C.ncard ≤ 2 * columnBound (rowBound k) ∧
        ∀ {m : ℕ} (p : Fin (m+1) ↪o Fin (n+1)), C ⊆ Set.range p → ¬changesAt (select f p) k := by
  intro J _ n f k fail
  obtain ⟨R,sub,_,D,few,bad⟩ := smallWitness (derivative n ∘ f) Set.univ k fail
  let prev := (Equiv.ofBijective (after n) (cr n).1).symm
  have next (i) : after n (prev i) = i :=
    (Equiv.ofBijective (after n) (cr n).1).apply_symm_apply i
  refine ⟨D ∪ prev '' D,?_,?_⟩
  · rw [two_mul]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add few (le_trans Set.ncard_image_le few))
  intro m p keep cheap
  apply bad
  refine (pullCost (derivative n ∘ f) D (derivative m ∘ select f p) p k
    p.injective (Set.subset_union_left.trans keep) ?_ cheap).restrict sub
  intro j i hi
  obtain ⟨a,ha⟩ := keep (Or.inr (Set.mem_image_of_mem prev hi))
  have step : after n (p a) = p i := ha ▸ next (p i)
  have step' := adj p a i step
  have small := (cr m).2.2 (select f p j) a
  have big := (cr n).2.2 (f j) (p a)
  rw [step'] at small
  rw [step] at big
  exact small.trans big.symm

end GroupOptimization.DeltaModularIP.Shared.CyclicTest

/-! # Reading an edit and retaining all columns of a forbidden pattern -/

namespace GroupOptimization.DeltaModularIP.Shared.CyclicTest

open Function PairRepair

theorem selectEdit :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block Interpolation in
    ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (f g : J → Bits I) (p : L → I)
      (r : ℕ), Laminar.edit f g Set.univ r → Laminar.edit (select f p) (select g p) Set.univ r := by
  intro I J L _ _ _ f g p r bound
  have diff : select f p - select g p = readCols p ∘ (f - g) :=
    funext fun i ↦ (map_sub (readCols p) (f i) (g i)).symm
  rw [Laminar.edit, diff, ← map_rows]
  exact (Submodule.finrank_map_le _ _).trans bound

theorem keepTriples :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block Interpolation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (t : ℕ),
      Laminar.forbidden f t →
      ∃ C : Set I, C.ncard ≤ 3*t ∧ ∀ {L : Type} [Fintype L] (p : L → I),
        C ⊆ Set.range p → Laminar.forbidden (select f p) t := by
  rintro I J _ _ f t ⟨u, v, T, B, rowsInj, colsInj, diag, upper, lower⟩
  refine ⟨Set.range (uncurry v), ?_, ?_⟩
  · rw [Set.ncard_range_of_injective colsInj, Nat.card_prod, Nat.card_fin, Nat.card_fin,
      mul_comm]
  intro L _ p sub
  have hit (i : Fin t) (b : Fin 3) : ∃ l, p l = v i b := sub ⟨(i,b), rfl⟩
  choose w eq using hit
  have read (j : J) (i : Fin t) (b : Fin 3) : select f p j (w i b) = f j (v i b) :=
    congrArg (f j) (eq i b)
  refine ⟨u, w, T, B, rowsInj, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ same
    apply colsInj
    exact (eq i a).symm.trans ((congrArg p same).trans (eq j b))
  · exact fun i a b ↦ (read _ _ _).trans (diag i a b)
  · exact fun i j lt a b ↦ (read _ _ _).trans (upper i j lt a b)
  exact fun i j lt a b ↦ (read _ _ _).trans (lower i j lt a b)

end GroupOptimization.DeltaModularIP.Shared.CyclicTest
