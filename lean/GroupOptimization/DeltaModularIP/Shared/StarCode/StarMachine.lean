import GroupOptimization.DeltaModularIP.Shared.Gain.GroundTest
import GroupOptimization.DeltaModularIP.Shared.StarRepair.StarSpan
import GroupOptimization.Minimization.Programs

/-! # Recovering a signed star by comparing pairs of readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

variable {E V : Type} {N m r D k : ℕ} {L : Submodule ℚ (E → ℚ)} {W : Space E}
    {a z : E → V} {S : Set E} {T B : Finset V}

def twin (W : Space E) (e f : E) := ∀ x ∈ W, x e = x f

def agree (L : Submodule ℚ (E → ℚ)) (e f : E) := ∀ x ∈ L, x e = x f

def opposite (L : Submodule ℚ (E → ℚ)) (e f : E) := ∀ x ∈ L, x e = -x f

def related (L : Submodule ℚ (E → ℚ)) (e f : E) := agree L e f ∨ opposite L e f

def Pieces (L : Submodule ℚ (E → ℚ)) :=
  ∀ e, ∃ x ∈ L, ∀ f, if related L e f then x f = 1 ∨ x f = -1 else x f = 0

end GroupOptimization.DeltaModularIP.Shared.StarCode

end

/-! # Fixing signs without choosing an elimination order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

variable {E V : Type} {N m r D k : ℕ} {L : Submodule ℚ (E → ℚ)} {W : Space E}
    {a z : E → V} {S : Set E} {T B : Finset V}

variable [LinearOrder E]

def first (L : Submodule ℚ (E → ℚ)) (e f : E) :=
  related L e f ∧ ∀ j, related L e j → f ≤ j

def sign (L : Submodule ℚ (E → ℚ)) (e : E) : ℚ :=
  if ∃ f, first L e f ∧ agree L e f then 1 else -1

end GroupOptimization.DeltaModularIP.Shared.StarCode

end

/-! # The first label of a class of equal or opposite readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

variable {E V : Type} {N m r D k : ℕ} {L : Submodule ℚ (E → ℚ)} {W : Space E}
    {a z : E → V} {S : Set E} {T B : Finset V}

variable {e f g : E}

theorem related_self (L : Submodule ℚ (E → ℚ)) (e : E) : related L e e :=
  Or.inl fun _ _ ↦ rfl

theorem related.symm (h : related L e f) : related L f e := by
  rcases h with h|h
  · exact Or.inl fun x hx ↦ (h x hx).symm
  exact Or.inr fun x hx ↦ by rw [h x hx, neg_neg]

theorem related.trans (h : related L e f) (k : related L f g) : related L e g := by
  rcases h with h|h <;> rcases k with k|k
  · exact Or.inl fun x hx ↦ (h x hx).trans (k x hx)
  · exact Or.inr fun x hx ↦ (h x hx).trans (k x hx)
  · exact Or.inr fun x hx ↦ by rw [h x hx,k x hx]
  exact Or.inl fun x hx ↦ by rw [h x hx,k x hx,neg_neg]

variable [LinearOrder E]

theorem first.unique (h : first L e f) (k : first L e g) : f = g :=
  le_antisymm (h.2 _ k.1) (k.2 _ h.1)

theorem first.self (h : first L e f) : first L f f :=
  ⟨related_self _ _,fun j hj ↦ h.2 j (h.1.trans hj)⟩

theorem first.extend (h : first L f f) (k : related L e f) : first L e f :=
  ⟨k,fun j hj ↦ h.2 j (k.symm.trans hj)⟩

theorem first.exists [Fintype E] (L : Submodule ℚ (E → ℚ)) (e : E) :
    ∃ f, first L e f := by
  let S := Finset.univ.filter (related L e)
  have ne : S.Nonempty := ⟨e,mem_filter.mpr ⟨mem_univ _,related_self _ _⟩⟩
  exact ⟨S.min' ne,(mem_filter.mp (S.min'_mem ne)).2,fun j hj ↦
    S.min'_le _ (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

theorem first.value (h : first L e f) (x : E → ℚ) (hx : x ∈ L)
    (unit : x f = 1 ∨ x f = -1) : x f * x e = sign L e := by
  unfold sign
  split_ifs with test
  · obtain ⟨g,hg,eq⟩ := test
    rw [← h.unique hg] at eq
    rw [eq x hx]
    rcases unit with h|h <;> rw [h] <;> norm_num
  have op := h.1.resolve_left fun eq ↦ test ⟨f,h,eq⟩
  rw [op x hx]
  rcases unit with h|h <;> rw [h] <;> norm_num

end GroupOptimization.DeltaModularIP.Shared.StarCode

end

/-! # Summing exactly one normalized piece per class -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

theorem assemble :
    ∀ {E : Type} [Fintype E] [LinearOrder E] (L : Submodule ℚ (E → ℚ)),
      Pieces L → sign L ∈ L := by
  intro E _ _ L pieces
  choose x mem shape using pieces
  let B := Finset.univ.filter fun f ↦ first L f f
  have eq : sign L = ∑ f ∈ B, x f f • x f := by
    funext e
    rw [Finset.sum_apply]
    obtain ⟨f,hf⟩ := first.exists L e
    rw [Finset.sum_eq_single_of_mem f (show f ∈ B from mem_filter.mpr ⟨mem_univ _,hf.self⟩)]
    · exact (hf.value _ (mem f) (by simpa only [ite_eq_left (related_self L f)] using shape f f)).symm
    intro g hg ne
    have no : ¬related L g e := fun r ↦ ne
      ((first.extend (mem_filter.mp hg).2 r.symm).unique hf)
    have zero : x g e = 0 := by simpa only [ite_eq_right no] using shape g e
    simp only [Pi.smul_apply,zero,smul_zero]
  rw [eq]
  exact Submodule.sum_mem L fun f _ ↦ L.smul_mem _ (mem f)

end GroupOptimization.DeltaModularIP.Shared.StarCode

end

/-! # Linear tests for signed equality and projected membership -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

variable {N m r D k : ℕ} {a z : Fin N → Fin m} {H : Matrix (Fin r) (Fin N) ℤ}
    {T B : Finset (Fin m)} {v : Fin m} {Y O : Set (Fin N)} {e f : Fin N}

def freeze (L : Submodule ℚ (Fin N → ℚ)) (O : Set (Fin N)) :=
  {x | x ∈ L ∧ ∀ i ∈ O, x i = 0}

def test (H : Matrix (Fin r) (Fin N) ℤ) (O : Set (Fin N)) (e f : Fin N) (b : Bool) :=
  ∀ x ∈ freeze (Cap.rowSpace H) O, x e = if b then -x f else x f

def clip (Y : Set (Fin N)) (x : Fin N → ℚ) : Fin N → ℚ :=
  fun i ↦ if i ∈ Y then x i else 0

def cutRows (Y : Set (Fin N)) (H : Matrix (Fin r) (Fin N) ℤ) :=
  Matrix.of fun j ↦ clip Y ((overQ H).row j)

def cutCols (O : Set (Fin N)) (H : Matrix (Fin r) (Fin N) ℤ) :=
  Matrix.of fun i ↦ if i ∈ O then (overQ H).col i else 0

def checkVec (H : Matrix (Fin r) (Fin N) ℤ) (e f : Fin N) (b : Bool) :=
  (overQ H).col e - if b then -(overQ H).col f else (overQ H).col f

end GroupOptimization.DeltaModularIP.Shared.StarCode

end

/-! # A test on original labels without reindexing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

variable {N m r D k : ℕ} {a z : Fin N → Fin m} {H : Matrix (Fin r) (Fin N) ℤ}
    {T B : Finset (Fin m)} {v : Fin m} {Y O : Set (Fin N)} {e f : Fin N}

def partner (H : Matrix (Fin r) (Fin N) ℤ) (Y S : Set (Fin N)) (e f : Fin N) :=
  f ∈ Y ∧ f ∈ S ∧ (test H (Y \ S) e f false ∨ test H (Y \ S) e f true)

def positive (H : Matrix (Fin r) (Fin N) ℤ) (Y S : Set (Fin N)) (e : Fin N) :=
  ∃ f, partner H Y S e f ∧ (∀ j, partner H Y S e j → f ≤ j) ∧ test H (Y \ S) e f false

def trial (H : Matrix (Fin r) (Fin N) ℤ) (Y S : Set (Fin N)) (e : Fin N) : ℚ :=
  if e ∈ S then (if positive H Y S e then 1 else -1) else 0

def accepts (H : Matrix (Fin r) (Fin N) ℤ) (Y S : Set (Fin N)) :=
  restrictCoords ℚ Y (trial H Y S) ∈ project (Cap.rowSpace H) Y

end GroupOptimization.DeltaModularIP.Shared.StarCode

end

/-! # Computing disjoint deletion sets by bounded iteration -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

variable {N m r D k : ℕ} {a z : Fin N → Fin m} {H : Matrix (Fin r) (Fin N) ℤ}
    {T B : Finset (Fin m)} {v : Fin m} {Y O : Set (Fin N)} {e f : Fin N}

def failures (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B T : Finset (Fin m)) : Finset (Fin m) :=
  {v | v ∉ B ∪ T ∧ ¬ accepts H (domain (star a z) T) (star a z v)}

def step (T F : Finset (Fin m)) : Finset (Fin m) :=
  if h : F.Nonempty then insert (F.min' h) T else T

def sweep (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B : Finset (Fin m)) : ℕ → Finset (Fin m)
  | 0 => ∅
  | j+1 => let T := sweep H a z B j; step T (failures H a z B T)

def sequence (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m) (c : ℕ) :
    (h : ℕ) → Fin h → Finset (Fin m)
  | 0 => Fin.elim0
  | h+1 => let A := sequence H a z c h; Fin.cons (sweep H a z (removed A) c) A

def row (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m) (T S : Finset (Fin m))
    (v : Fin m) : Fin N → ℚ :=
  if v ∈ S then 0 else trial H (domain (star a z) T) (star a z v)

def charts (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    {h : ℕ} (A : Fin h → Finset (Fin m)) := fun i ↦ row H a z (A i) (removed A)

end GroupOptimization.DeltaModularIP.Shared.StarCode

end

/-! # Uniform chart construction from endpoint lists and integer equations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r D k : ℕ} {a z : Fin N → Fin m} {H : Matrix (Fin r) (Fin N) ℤ}
    {T B : Finset (Fin m)} {v : Fin m} {Y O : Set (Fin N)} {e f : Fin N}

def pack (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m) :=
  Value.pair (.idx m) (.pair (.integerMatrix H) (.pair (Path.labels a) (Path.labels z)))

def makeChart (M : Fin m → Fin N → ℚ) := Value.vec m fun i ↦ .rats (M i)

end GroupOptimization.DeltaModularIP.Shared.StarCode

end

/-! # Testing membership in the rational row span by one extra row -/

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Matrix GroupSFM GroupSFM.Machine
open scoped Classical

private def appendRow {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℚ) (y : Fin n → ℚ) :
    Matrix (Fin (r+1)) (Fin n) ℚ :=
  Matrix.of (Fin.append A.row (fun _ : Fin 1 ↦ y))

private theorem rank_test {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℚ) (y : Fin n → ℚ) :
    A.rank = (appendRow A y).rank ↔ y ∈ Submodule.span ℚ (Set.range A.row) := by
  let B := appendRow A y
  have left (j : Fin r) : B.row (j.castAdd 1) = A.row j :=
    Fin.append_left A.row (fun _ : Fin 1 ↦ y) j
  have right (j : Fin 1) : B.row (j.natAdd r) = y :=
    Fin.append_right A.row (fun _ : Fin 1 ↦ y) j
  have sub : Submodule.span ℚ (Set.range A.row) ≤ Submodule.span ℚ (Set.range B.row) := by
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨_,left j⟩
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  constructor
  · intro rank
    rw [Submodule.eq_of_le_of_finrank_eq sub rank]
    exact Submodule.subset_span ⟨_,right 0⟩
  intro hy
  refine congrArg (fun U : Submodule ℚ (Fin n → ℚ) ↦ Module.finrank ℚ U)
    (le_antisymm sub (Submodule.span_le.mpr ?_))
  rintro _ ⟨j,rfl⟩
  cases j using Fin.addCases with
  | left j => exact Submodule.subset_span ⟨j,(left j).symm⟩
  | right j => rw [right]; exact hy

theorem inRowsCode {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ} {y : ∀ i, Fin (n i) → ℚ}
    (data : SP E (fun i ↦ .mat (A i))) (test : SP E (fun i ↦ .rats (y i))) :
    SP E (fun i ↦ .bit (decide (y i ∈ Submodule.span ℚ (Set.range (A i).row)))) := by
  have last : SP E (fun i ↦ .vec 1 fun _ ↦ .rats (y i)) :=
    (Run.one E).vec fun _ l _ ↦ test.pull l
  have aug : SP E (fun i ↦ .mat (appendRow (A i) (y i))) :=
    Run.concat (U := fun i ↦ Fin (n i) → ℚ) (encode := fun _ ↦ Value.rats)
      (x := fun i ↦ (A i).row) (y := fun i (_ : Fin 1) ↦ y i) data last
  exact (data.matrixRank.eq aug.matrixRank).iff fun i ↦ rank_test (A i) (y i)

end GroupOptimization.DeltaModularIP.Shared.StarCode

/-! # Dual and projected tests for rational star rows -/

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Matrix Binary
open scoped Classical

theorem testSpan :
    open Finset Module Function Cap Saturation in
    open StarRepair Subdivision Relations Replication in
    ∀ {N r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (O : Set (Fin N))
      (e f : Fin N) (b : Bool), test H O e f b ↔
      checkVec H e f b ∈ Submodule.span ℚ (Set.range (cutCols O H).row) := by
  intro N r H O e f b
  let W := Submodule.span ℚ (Set.range (cutCols O H).row)
  let read := (overQ H)ᵀ.mulVecLin
  have range : Cap.rowSpace H = LinearMap.range read := Cap.rowSpace_eq_range H
  have orth (u : Fin r → ℚ) : u ∈ dual W ↔ ∀ i ∈ O, read u i = 0 := by
    constructor
    · intro h i hi
      have hz := mem_dual.mp h _ (Submodule.subset_span ⟨i,rfl⟩)
      change (if i ∈ O then (overQ H).col i else 0) ⬝ᵥ u = 0 at hz
      rw [ite_eq_left hi] at hz
      exact hz
    intro h v hv
    have le : W ≤ LinearMap.ker (dotProductBilin ℚ ℚ u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      change u ⬝ᵥ (if i ∈ O then (overQ H).col i else 0) = 0
      rw [dotProduct_comm]
      split
      · exact h i ‹_›
      · exact zero_dotProduct _
    exact (dotProduct_comm v u).trans (LinearMap.mem_ker.mp (le hv))
  have evaluate (u : Fin r → ℚ) : u ⬝ᵥ checkVec H e f b = 0 ↔
      read u e = if b then -read u f else read u f := by
    rw [checkVec,dotProduct_comm,sub_dotProduct,sub_eq_zero]
    cases b
    · rfl
    simp only [ite_true,neg_dotProduct]
    rfl
  change test H O e f b ↔ checkVec H e f b ∈ W
  rw [← dual_dual W,mem_dual]
  constructor
  · intro h u hu
    apply (evaluate u).mpr
    exact h (read u) ⟨range.symm ▸ LinearMap.mem_range_self read u,(orth u).mp hu⟩
  intro h x hx
  obtain ⟨mem,off⟩ := hx
  rw [range] at mem
  obtain ⟨u,rfl⟩ := mem
  exact (evaluate u).mp (h u ((orth u).mpr off))

theorem checkProjection :
    open Finset Module Function Cap Saturation in
    open StarRepair Subdivision Relations Replication in
    ∀ {N r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (Y : Set (Fin N)) (x : Fin N → ℚ),
      restrictCoords ℚ Y x ∈ project (Cap.rowSpace H) Y ↔
        clip Y x ∈ Submodule.span ℚ (Set.range (cutRows Y H).row) := by
  intro N r H Y x
  let mask : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) :=
    { toFun := clip Y
      map_add' := by
        intro u v
        funext i
        by_cases h : i ∈ Y <;> simp [clip,h]
      map_smul' := by
        intro a u
        funext i
        by_cases h : i ∈ Y <;> simp [clip,h] }
  have span : (Cap.rowSpace H).map mask = Submodule.span ℚ (Set.range (cutRows Y H).row) := by
    rw [Cap.rowSpace,Submodule.map_span,← Set.range_comp]
    rfl
  rw [← span,Submodule.mem_map,mem_project]
  constructor
  · rintro ⟨u,hu,same⟩
    refine ⟨u,hu,?_⟩
    change clip Y u = clip Y x
    funext i
    by_cases h : i ∈ Y
    · simpa [clip,h] using congrFun same ⟨i,h⟩
    simp [clip,h]
  rintro ⟨u,hu,same⟩
  change clip Y u = clip Y x at same
  refine ⟨u,hu,?_⟩
  funext i
  simpa [clip,i.property] using congrFun same i.val

end GroupOptimization.DeltaModularIP.Shared.StarCode

/-! # Row span programs for signed equality and projection -/

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Matrix Binary GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r N : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ} {Y : ∀ i, Set (Fin (N i))}
    {e f : ∀ i, Fin (N i)} {x : ∀ i, Fin (N i) → ℚ}

private theorem clipCode (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (arg : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .rats (clip (Y i) (x i))) := by
  refine arg.len.vector fun F l j ↦ ?_
  have hit := (mask.pull l).mem (i := fun i ↦ i.2) j
  exact (hit.ite ((arg.pull l).entry j) (Run.zeroQ F)).congr fun i ↦ by
    by_cases h : i.2 ∈ Y i.1 <;> simp [clip,h]

theorem testCode (ht : (
    open Finset Module Function Cap Saturation in
    open StarRepair Subdivision Relations Replication in
    ∀ {N r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (O : Set (Fin N))
      (e f : Fin N) (b : Bool), test H O e f b ↔
      checkVec H e f b ∈ Submodule.span ℚ (Set.range (cutCols O H).row))) (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (left : SP E (fun i ↦ .idx (e i).val)) (right : SP E (fun i ↦ .idx (f i).val))
    (b : Bool) : SP E (fun i ↦ .bit (decide (test (H i) (Y i) (e i) (f i) b))) := by
  have src : SP E (fun i ↦ .mat (overQ (H i))) := data
  have rows : SP E (fun i ↦ .mat (cutCols (Y i) (H i))) := by
    refine mask.len.vec fun _ l j ↦ ?_
    have hit := (mask.pull l).mem (i := fun i ↦ i.2) j
    refine (src.len.pull l).vector fun F k t ↦ ?_
    have val := ((src.pull (k.trans l)).line t).entry (j.pull k)
    refine ((hit.pull k).ite val (Run.zeroQ F)).congr fun i ↦ ?_
    by_cases h : i.1.2 ∈ Y i.1.1 <;> simp [cutCols,h]
  have vec : SP E (fun i ↦ .rats (checkVec (H i) (e i) (f i) b)) := by
    refine src.len.vector fun _ l j ↦ ?_
    have row := (src.pull l).line j
    have a := row.entry (left.pull l)
    have c := row.entry (right.pull l)
    cases b
    · exact a.subQ c
    exact a.subQ c.negQ
  exact (inRowsCode rows vec).iff fun i ↦ (ht (H i) (Y i) (e i) (f i) b).symm

theorem projectionCode (hp : (
    open Finset Module Function Cap Saturation in
    open StarRepair Subdivision Relations Replication in
    ∀ {N r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (Y : Set (Fin N)) (x : Fin N → ℚ),
      restrictCoords ℚ Y x ∈ project (Cap.rowSpace H) Y ↔
        clip Y x ∈ Submodule.span ℚ (Set.range (cutRows Y H).row))) (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset)) (arg : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .bit (decide (restrictCoords ℚ (Y i) (x i) ∈
      project (Cap.rowSpace (H i)) (Y i)))) := by
  have src : SP E (fun i ↦ .mat (overQ (H i))) := data
  have rows : SP E (fun i ↦ .mat (cutRows (Y i) (H i))) := by
    refine src.len.vec fun _ l j ↦ ?_
    exact clipCode (mask.pull l) ((src.pull l).line j)
  exact (inRowsCode rows (clipCode mask arg)).iff fun i ↦ (hp (H i) (Y i) (x i)).symm

end GroupOptimization.DeltaModularIP.Shared.StarCode

/-! # Realizing a twin class by a potential on the opposite endpoints -/

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Binary Subdivision
open scoped Classical

theorem groups :
    open Finset Matrix Module Function Cap Saturation in
    open StarRepair Relations Replication in
    ∀ {E V : Type} [Fintype E] (a z : E → V) (v : V),
      let W := sectionSpace (tension (ZMod 2) a z) (star a z v)
      ∀ e, (fun f ↦ if twin W e f then (1 : ZMod 2) else 0) ∈ W := by
  intro E V _ a z v W e
  let S := StarRepair.star a z v
  let tip (i : S) := if a i = v then z i else a i
  have value (p : V → ZMod 2) (i : S) :
      diff (ZMod 2) a z p i = p (tip i) - p v := by
    change p (z i) - p (a i) = _
    unfold tip
    split
    next h => rw [h]
    next h =>
      rw [i.property.2.resolve_left h,← neg_sub,CharTwo.neg_eq]
  let flat (p : V → ZMod 2) := ∀ i ∉ S, p (a i) = p (z i)
  have off (p : V → ZMod 2) (h : flat p) :
      restrictCoords (ZMod 2) Sᶜ (diff (ZMod 2) a z p) = 0 := by
    funext i
    exact sub_eq_zero.mpr (h i i.property).symm
  let same (w : V) := ∀ p, flat p → p (tip e) = p w
  have equiv (i : S) : same (tip i) ↔ twin W e i := by
    constructor
    · intro h x hx
      obtain ⟨_,⟨p,rfl⟩,zero,rfl⟩ := mem_sectionSpace.mp hx
      have hp : flat p := by
        intro j hj
        exact (sub_eq_zero.mp (show p (z j) - p (a j) = 0 from congrFun zero ⟨j,hj⟩)).symm
      change diff (ZMod 2) a z p e = diff (ZMod 2) a z p i
      rw [value,value,h p hp]
    intro h p hp
    have eq := h _ (mem_sectionSpace.mpr ⟨diff (ZMod 2) a z p,⟨p,rfl⟩,off p hp,rfl⟩)
    change diff (ZMod 2) a z p e = diff (ZMod 2) a z p i at eq
    rwa [value,value,sub_left_inj] at eq
  have notBase : ¬ same v := by
    intro h
    have hv : flat (Pi.single v 1) := by
      intro i hi
      by_cases loop : a i = z i
      · rw [loop]
      have left : a i ≠ v := fun he ↦ hi ⟨loop,Or.inl he⟩
      have right : z i ≠ v := fun he ↦ hi ⟨loop,Or.inr he⟩
      simp [left,right]
    have ne : tip e ≠ v := by
      unfold tip
      split
      next he => exact fun hz ↦ e.property.1 (he.trans hz.symm)
      next he => exact he
    simpa [ne] using h _ hv
  let p (w : V) : ZMod 2 := if same w then 1 else 0
  have hp : flat p := by
    intro i hi
    have eq : same (a i) ↔ same (z i) :=
      ⟨fun h q hq ↦ (h q hq).trans (hq i hi),fun h q hq ↦ (h q hq).trans (hq i hi).symm⟩
    simp [p,eq]
  refine mem_sectionSpace.mpr ⟨diff (ZMod 2) a z p,⟨p,rfl⟩,off p hp,?_⟩
  funext i
  change diff (ZMod 2) a z p i = if twin W e i then 1 else 0
  rw [value]
  simp [p,notBase,equiv]

end GroupOptimization.DeltaModularIP.Shared.StarCode

/-! # Computing a star trial and checking it on the retained labels -/

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Matrix GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r N : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {Y S : ∀ i, Set (Fin (N i))} {e f : ∀ i, Fin (N i)}

private theorem diffCode (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (support : SP E (fun i ↦ .mask (S i).toFinset))
    (left : SP E (fun i ↦ .idx (e i).val)) (right : SP E (fun i ↦ .idx (f i).val))
    (b : Bool) : SP E (fun i ↦ .bit (decide (test (H i) (Y i \ S i) (e i) (f i) b))) := by
  refine testCode (Y := fun i ↦ Y i \ S i) testSpan data ?_ left right b
  refine mask.len.mask fun _ l j ↦ ?_
  exact (((mask.pull l).mem j).conj ((support.pull l).mem j).neg).iff fun i ↦ by simp

private theorem partnerCode (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (support : SP E (fun i ↦ .mask (S i).toFinset))
    (left : SP E (fun i ↦ .idx (e i).val)) (right : SP E (fun i ↦ .idx (f i).val)) :
    SP E (fun i ↦ .bit (decide (partner (H i) (Y i) (S i) (e i) (f i)))) := by
  have check := diffCode data mask support left right
  have both := (check false).disj (check true)
  refine ((mask.mem right).conj ((support.mem right).conj both)).iff fun i ↦ ?_
  rw [Set.mem_toFinset,Set.mem_toFinset]
  rfl

private theorem positiveCode (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (support : SP E (fun i ↦ .mask (S i).toFinset))
    (left : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (positive (H i) (Y i) (S i) (e i)))) := by
  refine (mask.len.any (R := fun i f ↦ partner (H i) (Y i) (S i) (e i) f ∧
    (∀ j, partner (H i) (Y i) (S i) (e i) j → f ≤ j) ∧
    test (H i) (Y i \ S i) (e i) f false) ?_).iff fun _ ↦ Iff.rfl
  intro _ l f
  have hit := partnerCode (data.pull l) (mask.pull l) (support.pull l)
    (left.pull l) f
  have pos := diffCode (data.pull l) (mask.pull l) (support.pull l) (left.pull l) f false
  have first := (mask.len.pull l).all (R := fun i j ↦ partner (H i.1) (Y i.1) (S i.1)
    (e i.1) j → i.2 ≤ j) ?_
  · exact (hit.conj (first.conj pos)).iff fun _ ↦ Iff.rfl
  intro _ k j
  have prev := partnerCode (data.pull (k.trans l)) (mask.pull (k.trans l))
    (support.pull (k.trans l)) (left.pull (k.trans l)) j
  exact (prev.imp ((f.pull k).le j)).iff fun _ ↦ Iff.rfl

theorem trialCode (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (support : SP E (fun i ↦ .mask (S i).toFinset)) :
    SP E (fun i ↦ .rats (trial (H i) (Y i) (S i))) := by
  refine mask.len.vector fun F l e ↦ ?_
  have pos := positiveCode (data.pull l) (mask.pull l) (support.pull l) e
  have sign := pos.ite (Run.oneQ F) (Run.oneQ F).negQ
  refine (((support.pull l).mem e).ite sign (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases h : i.2 ∈ S i.1 <;> simp [trial,h]
  split <;> simp [*]

theorem acceptsCode (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (support : SP E (fun i ↦ .mask (S i).toFinset)) :
    SP E (fun i ↦ .bit (decide (accepts (H i) (Y i) (S i)))) :=
  projectionCode checkProjection data mask (trialCode data mask support)

end GroupOptimization.DeltaModularIP.Shared.StarCode

/-! # The original label tests select the same sign as the local section -/

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Binary

theorem sameSign :
    open Finset Matrix Module Function Cap Saturation in
    open StarRepair Subdivision Relations Replication in
    open scoped Classical in
    ∀ {N r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (Y S : Set (Fin N)),
      let U := (Subtype.val : Y → Fin N) ⁻¹' S
      let W := sectionSpace (project (Cap.rowSpace H) Y) U
      ∀ e : U, trial H Y S e.val.val = sign W e := by
  intro N r H Y S U W e
  have check (f : U) (b : Bool) : test H (Y \ S) e.val.val f.val.val b ↔
      ∀ y ∈ W, y e = if b then -y f else y f := by
    constructor
    · intro h y hy
      obtain ⟨z,hz,off,rfl⟩ := mem_sectionSpace.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_project.mp hz
      exact h x ⟨hx,fun i hi ↦ congrFun off ⟨⟨i,hi.1⟩,hi.2⟩⟩
    intro h x hx
    have off : restrictCoords ℚ Uᶜ (restrictCoords ℚ Y x) = 0 :=
      funext fun i ↦ hx.2 i.val.val ⟨i.val.property,i.property⟩
    exact h _ (mem_sectionSpace.mpr ⟨_,mem_project.mpr ⟨x,hx.1,rfl⟩,off,rfl⟩)
  have plus (f : U) : test H (Y \ S) e.val.val f.val.val false ↔ agree W e f :=
    check f false
  have link (f : U) : partner H Y S e.val.val f.val.val ↔ related W e f := by
    have minus : test H (Y \ S) e.val.val f.val.val true ↔ opposite W e f := check f true
    rw [partner,plus,minus]
    exact ⟨fun h ↦ h.2.2,fun h ↦ ⟨f.val.property,f.property,h⟩⟩
  have eq : positive H Y S e.val.val ↔ ∃ f, first W e f ∧ agree W e f := by
    constructor
    · rintro ⟨i,hi,least,good⟩
      let f : U := ⟨⟨i,hi.1⟩,hi.2.1⟩
      exact ⟨f,⟨(link f).mp hi,fun j hj ↦ least _ ((link j).mpr hj)⟩,(plus f).mp good⟩
    rintro ⟨f,⟨hf,least⟩,good⟩
    refine ⟨f.val.val,(link f).mpr hf,?_,(plus f).mpr good⟩
    intro i hi
    let j : U := ⟨⟨i,hi.1⟩,hi.2.1⟩
    exact least j ((link j).mp hi)
  rw [trial,ite_eq_left (show e.val.val ∈ S from e.property),sign]
  split_ifs with h g g
  · rfl
  · exact (g (eq.mp h)).elim
  · exact (h (eq.mpr g)).elim
  rfl

end GroupOptimization.DeltaModularIP.Shared.StarCode

/-! # Signed charts from successive sweeps -/

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Binary Saturation StarRepair Subdivision
open scoped Classical

private theorem mem_removed {V : Type} {h : ℕ} {A : Fin h → Finset V} {v : V} :
    v ∈ removed A ↔ ∃ i, v ∈ A i := by
  simp [removed]

private theorem total_size {V : Type} {h r : ℕ} (A : Fin h → Finset V)
    (small : ∀ i, (A i).card ≤ r) : (removed A).card ≤ h*r := by
  simpa only [removed,card_univ,Fintype.card_fin] using
    card_biUnion_le_card_mul univ A r (fun i _ ↦ small i)

private theorem passes (hs : (
    open Matrix Module Function Cap in
    open Relations Replication in
    ∀ {N m r D k : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m),
      rho (Cap.rowSpace H) ≤ D → distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k →
      ∀ B : Finset (Fin m),
      let T := sweep H a z B (D * budget D k)
      Disjoint T B ∧ T.card ≤ D * budget D k ∧ failures H a z B T = ∅)) {N m r D k : ℕ}
    (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (cap : Cap.rho (Cap.rowSpace H) ≤ D)
    (close : distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k) (h : ℕ) :
    let A := sequence H a z (D * budget D k) h
    (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧ (∀ i, (A i).card ≤ D * budget D k) ∧
      ∀ i, ∀ v ∉ removed A, accepts H (domain (star a z) (A i)) (star a z v) := by
  induction h with
  | zero => exact ⟨fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ h ih =>
    let A := sequence H a z (D * budget D k) h
    let T := sweep H a z (removed A) (D * budget D k)
    obtain ⟨dis,bound,pass⟩ := hs H a z cap close (removed A)
    let C : Fin (h+1) → Finset (Fin m) := Fin.cons T A
    have head : C 0 = T := Fin.cons_zero ..
    have tail (i : Fin h) : C i.succ = A i := Fin.cons_succ ..
    have sep (i : Fin h) : Disjoint T (A i) :=
      dis.mono_right (fun v hv ↦ mem_removed.mpr ⟨i,hv⟩)
    have sub : removed A ∪ T ⊆ removed C := by
      intro v hv
      apply mem_removed.mpr
      rcases mem_union.mp hv with old | fresh
      · obtain ⟨i,hi⟩ := mem_removed.mp old
        exact ⟨i.succ,by rwa [tail]⟩
      exact ⟨0,by rwa [head]⟩
    change (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧ (∀ i, (C i).card ≤ D * budget D k) ∧
      ∀ i, ∀ v ∉ removed C, accepts H (domain (star a z) (C i)) (star a z v)
    refine ⟨?_,?_,?_⟩
    · intro i j ne
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (ne rfl).elim
        | succ j => rw [head,tail]; exact sep j
      | succ i =>
        cases j using Fin.cases with
        | zero => rw [head,tail]; exact (sep i).symm
        | succ j =>
          rw [tail,tail]
          exact ih.1 (fun eq ↦ ne (congrArg Fin.succ eq))
    · intro i
      cases i using Fin.cases with
      | zero => rw [head]; exact bound
      | succ j => rw [tail]; exact ih.2.1 j
    intro i v hv
    have out : v ∉ removed A ∪ T := fun h ↦ hv (sub h)
    cases i using Fin.cases with
    | zero =>
      rw [head]
      by_contra ne
      have bad : v ∈ failures H a z (removed A) T := mem_filter.mpr ⟨mem_univ _,out,ne⟩
      change failures H a z (removed A) T = ∅ at pass
      rw [pass] at bad
      exact (notMem_empty v) bad
    | succ j =>
      rw [tail]
      exact ih.2.2 j v (fun h ↦ out (mem_union.mpr (Or.inl h)))

theorem charts_of (hs : (
    open Matrix Module Function Cap in
    open Relations Replication in
    ∀ {N m r D k : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m),
      rho (Cap.rowSpace H) ≤ D → distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k →
      ∀ B : Finset (Fin m),
      let T := sweep H a z B (D * budget D k)
      Disjoint T B ∧ T.card ≤ D * budget D k ∧ failures H a z B T = ∅)) :
    open Matrix Module Function Cap in
    open Relations Replication in
    ∀ {N m r D k : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m),
      rho (Cap.rowSpace H) ≤ D → distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k →
      ∀ h : ℕ, let A := sequence H a z (D * budget D k) h
               Atlas (Cap.rowSpace H) a z A (charts H a z A) (D * budget D k) := by
  intro N m r D k H a z cap close h A
  obtain ⟨sep,small,good⟩ := passes hs H a z cap close h
  refine ⟨sep,small,total_size A small,?_,?_⟩
  · intro i v e
    by_cases hv : v ∈ removed A
    · simp [charts,row,hv]
    by_cases hit : e ∈ star a z v
    · by_cases pos : positive H (domain (star a z) (A i)) (star a z v) e <;>
        simp [charts,row,trial,hv,hit,pos]
    simp [charts,row,trial,hv,hit]
  intro i Y
  rw [project,generated,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  by_cases hv : v ∈ removed A
  · simp [charts,row,hv]
  simp only [charts,row,ite_eq_right hv]
  exact good i v hv

end GroupOptimization.DeltaModularIP.Shared.StarCode

/-! # Add the first unsuccessful vertex, leaving a finished set unchanged -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {v : ∀ i, Fin (m i)}
    {B T : ∀ i, Finset (Fin (m i))} {e : ∀ i, Fin (N i)}

theorem step_mem {m : ℕ} (T F : Finset (Fin m)) (v : Fin m) :
    (v ∈ T ∨ v ∈ F ∧ ∀ w, w ∈ F → v ≤ w) ↔ v ∈ step T F := by
  unfold step
  split
  · next h =>
    rw [mem_insert]
    constructor
    · rintro (old|⟨fail,least⟩)
      · exact Or.inr old
      exact Or.inl (le_antisymm (least _ (F.min'_mem h)) (F.min'_le v fail))
    rintro (rfl|old)
    · exact Or.inr ⟨F.min'_mem h,fun w hw ↦ F.min'_le w hw⟩
    exact Or.inl old
  next h =>
    simp [not_nonempty_iff_eq_empty.mp h]

theorem stepCode (mask : SP E (fun i ↦ .mask (T i)))
    (fail : SP E (fun i ↦ .mask (B i))) :
    SP E (fun i ↦ .mask (step (T i) (B i))) := by
  refine mask.len.mask fun _ l v ↦ ?_
  have least := (mask.len.pull l).all (R := fun (i : Machine.Steps m) w ↦ w ∈ B i.1 → i.2 ≤ w) ?_
  · have add := ((fail.pull l).mem v).conj least
    exact (((mask.pull l).mem v).disj add).iff fun i ↦ step_mem (T i.1) (B i.1) i.2
  intro _ k w
  exact (((fail.pull (k.trans l)).mem w).imp ((v.pull k).le w)).iff fun _ ↦ Iff.rfl

theorem unionCode (mask : SP E (fun i ↦ .mask (T i)))
    (other : SP E (fun i ↦ .mask (B i))) :
    SP E (fun i ↦ .mask (T i ∪ B i)) := by
  refine mask.len.mask fun _ l v ↦ ?_
  exact (((mask.pull l).mem v).disj ((other.pull l).mem v)).iff fun _ ↦ mem_union.symm

end GroupOptimization.DeltaModularIP.Shared.StarCode

end

/-! # Masks for stars, retained columns and failed trials -/

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open GroupSFM GroupSFM.Machine StarRepair
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r N m : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {v : ∀ i, Fin (m i)}
    {B T : ∀ i, Finset (Fin (m i))}

theorem starCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .mask (star (a i) (z i) (v i)).toFinset) := by
  have ends := src.snd.snd
  refine ends.fst.len.mask fun _ l e ↦ ?_
  have p := (ends.fst.pull l).get (i := fun i ↦ i.2) e
  have q := (ends.snd.pull l).get (i := fun i ↦ i.2) e
  refine ((p.eqFin q).neg.conj ((p.eqFin (key.pull l)).disj (q.eqFin (key.pull l)))).iff
    fun i ↦ ?_
  rw [Set.mem_toFinset]
  rfl

theorem domainCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (mask : SP E (fun i ↦ .mask (T i))) :
    SP E (fun i ↦ .mask (domain (star (a i) (z i)) (T i)).toFinset) := by
  refine src.snd.snd.fst.len.mask fun _ l e ↦ ?_
  refine ((mask.len.pull l).all (R := fun (i : Steps N) v ↦ v ∈ T i.1 →
    i.2 ∉ star (a i.1) (z i.1) v) ?_).iff fun _ ↦ by rw [Set.mem_toFinset]; rfl
  intro _ k v
  have hit := (starCode (src.pull (k.trans l)) v).mem (e.pull k)
  exact (((mask.pull (k.trans l)).mem v).imp hit.neg).iff fun _ ↦ by rw [Set.mem_toFinset]

theorem failuresCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (B i))) (mask : SP E (fun i ↦ .mask (T i))) :
    SP E (fun i ↦ .mask (failures (H i) (a i) (z i) (B i) (T i))) := by
  have cols := domainCode src mask
  refine src.fst.mask fun _ l v ↦ ?_
  have eligible := (((avoid.pull l).mem v).disj ((mask.pull l).mem v)).neg
  have ok := acceptsCode (src.snd.fst.pull l) (cols.pull l) (starCode (src.pull l) v)
  exact (eligible.conj ok.neg).iff fun _ ↦ by simp [failures]

end GroupOptimization.DeltaModularIP.Shared.StarCode

/-! # Constantly many sweeps with an expanding protected set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {v : ∀ i, Fin (m i)}
    {B T : ∀ i, Finset (Fin (m i))} {e : ∀ i, Fin (N i)}

theorem sweepCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (B i))) (c : ℕ) :
    SP E (fun i ↦ .mask (sweep (H i) (a i) (z i) (B i) c)) := by
  induction c with
  | zero => exact src.fst.empty
  | succ c ih => exact stepCode ih (failuresCode src avoid ih)

theorem removed_cons {m h : ℕ} (T : Finset (Fin m)) (A : Fin h → Finset (Fin m)) :
    removed (Fin.cons T A) = T ∪ removed A := by
  ext v
  simp only [removed,mem_biUnion,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨i,hi⟩
    cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ j => exact Or.inr ⟨j,hi⟩
  rintro (ht|⟨j,hj⟩)
  · exact ⟨0,ht⟩
  exact ⟨j.succ,hj⟩

theorem sequenceCode (src : SP E (fun i ↦ pack (H i) (a i) (z i))) (c h : ℕ) :
    let A := fun i ↦ sequence (H i) (a i) (z i) c h
    SP E (fun i ↦ .mask (removed (A i))) ∧ ∀ j : Fin h, SP E (fun i ↦ .mask (A i j)) := by
  induction h with
  | zero =>
    refine ⟨src.fst.empty.congr fun i ↦ ?_,fun j ↦ Fin.elim0 j⟩
    simp [removed]
  | succ h ih =>
    obtain ⟨old,each⟩ := ih
    have new := sweepCode src old c
    refine ⟨(unionCode new old).congr fun i ↦ ?_,?_⟩
    · simp only [sequence,removed_cons]
    intro j
    cases j using Fin.cases with
    | zero => exact new
    | succ j => exact each j

end GroupOptimization.DeltaModularIP.Shared.StarCode

end
