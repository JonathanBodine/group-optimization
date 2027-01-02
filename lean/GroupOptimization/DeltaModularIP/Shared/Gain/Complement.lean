import GroupOptimization.CongruencySubmodular.Data.Families
import GroupOptimization.DeltaModularIP.Shared.Gain.FiberCode
import GroupOptimization.DeltaModularIP.Shared.Pricing.Uniform
import GroupOptimization.Graphic.GridProgram
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import GroupOptimization.Tape.Tables
import Mathlib.Analysis.Convex.Hull
import TrimodularIP.SearchCode.Binary

/-! # Encoding a gain congruence and pricing on a regular factor

The original finite group is given by its numbered table. The gain
congruence contributes one residue per gain coordinate. The program
receives the original data, including the modulus, on its input tape.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP

def Task.Extends (J : Task) (L : Labelling.{0} J.n) : Prop :=
  L.m = J.L.m * J.S ^ J.r ∧ ∀ x : Fin J.n → ℤ,
    label L.γ x = L.r ↔
      label (augmentedLabel J.S J.W J.L.γ) x = augmentedTarget J.S J.t J.L.r

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Numbered residue groups

For each allowed dimension and modulus, compile the addition table
and coordinate vectors of the residue group. Evaluating the coordinate
vectors at an integer column then returns the index of all its residues.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.FactorTable

open GroupSFM GroupSFM.Machine

def basis (r S : ℕ) (hp : 0 < S) : Labelling.{0} r where
  m := S ^ r
  G := Fin r → ZMod S
  add := inferInstance
  e := by
    letI : NeZero S := ⟨hp.ne'⟩
    exact (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm
  γ j k := if j = k then 1 else 0
  r := 0

theorem evaluate {r S : ℕ} (hp : 0 < S) (x : Fin r → ℤ) :
    IP.evaluate (basis r S hp).γ x = (fun j ↦ (x j : ZMod S)) := by
  change (∑ j, x j • (fun k ↦ if j = k then (1 : ZMod S) else 0)) = _
  funext k
  simp [Finset.sum_apply,zsmul_eq_mul]

variable {Ω : Type*} {E : Env Ω}

/-- Each fixed numbered group and list of labels uses only index literals,
implemented by repeated addition from the seed. -/
private theorem constant {n : ℕ} (L : Labelling.{0} n) :
    SP E (fun _ ↦ L.input) := by
  have table : SP E (fun _ ↦ .fixedTable L.e) :=
    Run.fixedVector fun _ ↦ Run.fixedVector fun _ ↦ Run.const E _
  have labels : SP E (fun _ ↦ .labels L.e L.γ) :=
    Run.fixedVector fun _ ↦ Run.const E _
  exact table.both (labels.both (Run.const E _))

theorem basisCode {r S : Ω → ℕ} (R U : ℕ) (hr : ∀ i, r i ≤ R)
    (hp : ∀ i, 0 < S i) (hu : ∀ i, S i ≤ U)
    (rank : SP E (fun i ↦ .idx (r i))) (modulus : SP E (fun i ↦ .idx (S i))) :
    SP E (fun i ↦ (basis (r i) (S i) (hp i)).input) := by
  let Key := Fin (R+1) × {s : Fin (U+1) // 0 < s.val}
  let key : Ω → Key := fun i ↦
    (⟨r i,Nat.lt_succ_of_le (hr i)⟩,⟨⟨S i,Nat.lt_succ_of_le (hu i)⟩,hp i⟩)
  let table := fun a : Key ↦ basis a.1.val a.2.val.val a.2.property
  refine Run.finiteBranch (key := key) (body := fun a _ ↦ (table a).input) ?_
    (fun a ↦ constant (table a))
  intro a
  refine ((rank.eq (Run.const E a.1.val)).conj
    (modulus.eq (Run.const E a.2.val.val))).iff fun i ↦ ?_
  constructor
  · exact fun h ↦ Prod.ext (Fin.ext h.1) (Subtype.ext (Fin.ext h.2))
  · rintro rfl
    exact ⟨rfl,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.FactorTable

end

/-! # Products of numbered groups

Use the rectangular numbering of the two factors. Each sum requires
two table lookups. The same numbering combines the old label with the
index obtained by evaluating the second labelling on a column.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.FactorTable

open Matrix GroupSFM GroupSFM.Machine

section

variable {n r : ℕ} (L : Labelling.{0} n) (H : Labelling.{0} r)

def numbering : Fin (L.m * H.m) ≃ L.G × H.G :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr L.e H.e)

def adjoin (W : Matrix (Fin r) (Fin n) ℤ) (t : Fin r → ℤ) : Labelling.{0} n where
  m := L.m * H.m
  G := L.G × H.G
  add := inferInstance
  e := numbering L H
  γ j := (L.γ j,IP.evaluate H.γ (W.col j))
  r := (L.r,IP.evaluate H.γ t)

end

variable {Ω : Type*} {E : Env Ω} {n r : Ω → ℕ}
    {L : ∀ i, Labelling.{0} (n i)} {H : ∀ i, Labelling.{0} (r i)}

theorem table (left : SP E (fun i ↦ .fixedTable (L i).e))
    (right : SP E (fun i ↦ .fixedTable (H i).e)) :
    SP E (fun i ↦ .fixedTable (numbering (L i) (H i))) := by
  have count := left.len.mul right.len
  refine count.vec fun _ l a ↦ (count.pull l).vec fun _ k b ↦ ?_
  have g := left.pull (k.trans l)
  have h := right.pull (k.trans l)
  have row := g.get (g.len.gridRow h.len (a.pull k))
  have col := h.get (h.len.unpackVertex g.len (a.pull k))
  exact h.len.packIndex (row.get (g.len.gridRow h.len b))
    (col.get (h.len.unpackVertex g.len b))

theorem combine {v : ∀ i, Fin (r i) → ℤ} {x : ∀ i, (L i).G}
    (hs : ∀ i, E.oracle i = silent)
    (right : SP E (fun i ↦ (H i).input))
    (idx : SP E (fun i ↦ .groupIndex (L i).e (x i)))
    (word : SP E (fun i ↦ .integerVector (v i))) :
    ISP E (fun i ↦ .groupIndex (numbering (L i) (H i)) (x i,IP.evaluate (H i).γ (v i))) := by
  refine (right.evaluateZ word hs).share hs fun _ l val ↦ ?_
  exact ((right.fst.len.pull l).packIndex (idx.pull l) val).integer (l.silent hs)

theorem adjoinCode {W : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {t : ∀ i, Fin (r i) → ℤ}
    (hs : ∀ i, E.oracle i = silent)
    (left : SP E (fun i ↦ (L i).input)) (right : SP E (fun i ↦ (H i).input))
    (mat : SP E (fun i ↦ .integerMatrix (W i))) (target : SP E (fun i ↦ .integerVector (t i))) :
    ISP E (fun i ↦ (adjoin (L i) (H i) (W i) (t i)).input) := by
  have labels : ISP E (fun i ↦ .labels (numbering (L i) (H i))
      (adjoin (L i) (H i) (W i) (t i)).γ) := by
    refine (left.snd.fst.len.integer hs).vec fun D l j ↦ ?_
    have col : SP D (fun i ↦ .integerVector ((W i.1).col i.2)) := by
      refine (mat.len.pull l).vector fun _ k d ↦ ?_
      exact ((mat.pull (k.trans l)).get (i := fun i ↦ i.2) d).entry (j.pull k)
    exact combine (l.silent hs) (right.pull l) ((left.snd.fst.pull l).get (i := fun i ↦ i.2) j) col
  exact ((table left.fst right.fst).integer hs).pair
    (labels.pair (combine hs right left.snd.snd target))

end GroupOptimization.DeltaModularIP.Shared.Gain.FactorTable

end

/-! # Building the augmented group for constrained pricing

The gain rank and modulus have fixed upper bounds. The original
group order, the number of columns, and all entries of the gain
matrix and target may vary without a fixed bound.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

namespace FactorTable

def extend (J : Task) (hp : 0 < J.S) : Labelling.{0} J.n :=
  adjoin J.L (basis J.r J.S hp) J.W J.t

theorem correct (J : Task) (hp : 0 < J.S) : J.Extends (extend J hp) := by
  refine ⟨rfl,fun x ↦ ?_⟩
  have labels : (extend J hp).γ = augmentedLabel J.S J.W J.L.γ := by
    funext j
    change (J.L.γ j,IP.evaluate (basis J.r J.S hp).γ (J.W.col j)) = _
    rw [evaluate]
    rfl
  have target : (extend J hp).r = augmentedTarget J.S J.t J.L.r := by
    change (J.L.r,IP.evaluate (basis J.r J.S hp).γ J.t) = _
    rw [evaluate]
    rfl
  rw [labels,target]
  exact Iff.rfl

theorem program {Ω : Type*} {E : Env Ω} {J : Ω → Task}
    (R U : ℕ) (hr : ∀ i, (J i).r ≤ R) (hp : ∀ i, 0 < (J i).S) (hu : ∀ i, (J i).S ≤ U)
    (arg : Act E (fun i ↦ (J i).data)) :
    Act E (fun i ↦ (extend (J i) (hp i)).input) := by
  refine computeAct arg.fst arg fun _ hs a ↦ ?_
  have right := basisCode R U hr hp hu a.snd.fst.snd.len a.snd.snd.fst
  exact adjoinCode hs a.snd.snd.snd.fst right a.snd.fst.fst a.snd.fst.snd

end FactorTable

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Uniform pricing of exact gain equations

The programs here work for *every* tabulation of every finite abelian
group within the order bound. They compute the requisite modulus
internally. The modulus field of the external request may be zero.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM.Machine GroupConstrainedIP

/-- One program is required for the entire class of tasks. -/
def UniformExact (P : Task → Prop) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ J : Task, P J → ∀ (I : Box J.n) (c : Fin J.n → ℤ),
    let x := J.query I c
    Runs q d e (cost x) x (J.optimal I c)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Finite branching with an explicit comparison

The rows P complement the input equations H in their sum with the
comparison equations T. The rows W complement T in the same sum.
The initial values of f and t in the comparison task are placeholders.
The program will determine both right sides for each branch.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM.Machine GroupConstrainedIP

def Task.retarget (J : Task) (f : Fin J.h → ℤ) (t : Fin J.r → ℤ) : Task :=
  { J with f := f, t := t }

structure Panel where
  J : Task
  p : ℕ
  j : ℕ
  H : Matrix (Fin p) (Fin J.n) ℤ
  b : Fin p → ℤ
  P : Matrix (Fin j) (Fin J.n) ℤ

namespace Panel

variable (D : Panel)

def A : Matrix (Fin (D.p + D.j)) (Fin D.J.n) ℤ :=
  Matrix.of (Fin.append D.H D.P)

def rhs (v : Fin D.j → ℤ) : Fin (D.p + D.j) → ℤ := Fin.append D.b v

/-- Equality of kernels over the integers suffices to compare readings. -/
structure Valid (k L : ℕ) : Prop where
  few : D.j ≤ k
  entry : ∀ a i, |D.P a i| ≤ (L : ℤ)
  full : LinearIndependent ℚ (overQ D.A).row
  same : ∀ x : Fin D.J.n → ℤ, D.A *ᵥ x = 0 ↔ D.J.T *ᵥ x = 0 ∧ D.J.W *ᵥ x = 0

def Covers (P : Task → Prop) (M : ℕ) : Prop :=
  ∀ (f : Fin D.J.h → ℤ) (t : Fin D.J.r → ℤ),
    (∀ a, |t a| ≤ ((D.J.n * M : ℕ) : ℤ)) → P (D.J.retarget f t)

def input (I : Box D.J.n) (c : Fin D.J.n → ℤ) : Value :=
  .pair (D.J.query I c) (.pair (.integerMatrix D.H)
    (.pair (.integerVector D.b) (.integerMatrix D.P)))

def feasible (I : Box D.J.n) (x : Fin D.J.n → ℤ) : Prop :=
  I.Contains x ∧ D.H *ᵥ x = D.b ∧ label D.J.L.γ x = D.J.L.r

def optimal (I : Box D.J.n) (c : Fin D.J.n → ℤ) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, D.feasible I x) ∨
  ∃ x, out = withResult (.integerVector x) ∧ D.feasible I x ∧
    ∀ y, D.feasible I y → c ⬝ᵥ x ≤ c ⬝ᵥ y

end Panel

def PanelPricing (P : Panel → Prop) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ D : Panel, P D → ∀ (I : Box D.J.n) (c : Fin D.J.n → ℤ),
    let x := D.input I c
    Runs q d e (cost x) x (D.optimal I c)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Complementary rows and the stacked minor bound

A greedy scan can keep independent rows H and add only rows of K.
For the gain step, K is a scaled chart for the enlarged row space.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

def stack {N p q : ℕ} (H : Matrix (Fin p) (Fin N) ℤ)
    (K : Matrix (Fin q) (Fin N) ℤ) : Matrix (Fin (p+q)) (Fin N) ℤ :=
  Matrix.of (Fin.append H K)

structure Additional {N p q r : ℕ} (H : Matrix (Fin p) (Fin N) ℤ)
    (K : Matrix (Fin q) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ) : Prop where
  selected : ∃ f : Fin r → Fin q, P = K.submatrix f id
  full : LinearIndependent ℚ (overQ (stack H P)).row
  span : Cap.rowSpace (stack H P) = Cap.rowSpace H ⊔ Cap.rowSpace K

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Row indices for a greedy complement

Start the scan with every first-block row already selected. Restrict
the resulting mask to the second block and read it in increasing order.
The combined index map then has exactly the selected range.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Complement

open Matrix

variable {n p q : ℕ} (H : Matrix (Fin p) (Fin n) ℤ) (K : Matrix (Fin q) (Fin n) ℤ)

theorem rows :
    (overQ (stack H K)).row = Fin.append (overQ H).row (overQ K).row := by
  funext i j
  cases i using Fin.addCases <;> simp [stack,overQ]
  · exact congrFun (Fin.append_left H K _) j
  · exact congrFun (Fin.append_right H K _) j

theorem stack_space : Cap.rowSpace (stack H K) = Cap.rowSpace H ⊔ Cap.rowSpace K := by
  change Submodule.span ℚ (Set.range (overQ (stack H K)).row) = _
  rw [rows]
  have he : Set.range (Fin.append (overQ H).row (overQ K).row) =
      Set.range (overQ H).row ∪ Set.range (overQ K).row := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.addCases with
      | left i => exact Or.inl ⟨i,(Fin.append_left ..).symm⟩
      | right i => exact Or.inr ⟨i,(Fin.append_right ..).symm⟩
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨i.castAdd q,Fin.append_left ..⟩
      · exact ⟨i.natAdd p,Fin.append_right ..⟩
  rw [he,Submodule.span_union]
  rfl

def initial (p q : ℕ) : Finset (Fin (p+q)) :=
  Finset.univ.filter fun i ↦ i.val < p

theorem initial_independent (h : LinearIndependent ℚ (overQ H).row) :
    LinearIndepOn ℚ (overQ (stack H K)).row (initial p q : Set (Fin (p+q))) := by
  have hset : (initial p q : Set (Fin (p+q))) = Set.range (Fin.castAdd q : Fin p → _) := by
    ext i
    simp only [initial,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun hi ↦ ⟨⟨i.val,hi⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.isLt⟩
  rw [hset,linearIndepOn_range_iff (Fin.castAdd_injective p q)]
  have he : (overQ (stack H K)).row ∘ Fin.castAdd q = (overQ H).row :=
    funext fun i ↦ (congrFun (rows H K) (i.castAdd q)).trans (Fin.append_left ..)
  rwa [he]

/-- Number the second-block rows chosen by the scan. -/
def added (S : Finset (Fin (p+q))) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦ i.natAdd p ∈ S

def indices (S : Finset (Fin (p+q))) : Fin (p+(added S).card) → Fin (p+q) :=
  Fin.append (Fin.castAdd q) (Fin.natAdd p ∘ (added S).orderEmbOfFin rfl)

theorem indices_injective (S : Finset (Fin (p+q))) : Function.Injective (indices S) := by
  intro a b
  cases a using Fin.addCases <;> cases b using Fin.addCases <;>
    simp only [indices,Fin.append_left,Fin.append_right,Function.comp_apply] <;> intro he
  · exact congrArg _ (Fin.castAdd_injective p q he)
  · have h := congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd] at h
    omega
  · have h := congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd] at h
    omega
  · exact congrArg _ ((added S).orderEmbOfFin rfl |>.injective
      (Fin.natAdd_injective _ _ he))

theorem indices_range {S : Finset (Fin (p+q))} (h : initial p q ⊆ S) :
    Set.range (indices S) = (S : Set (Fin (p+q))) := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    cases b using Fin.addCases with
    | left i =>
      rw [indices,Fin.append_left]
      exact h (by simp [initial])
    | right i =>
      rw [indices,Fin.append_right,Function.comp_apply]
      exact (Finset.mem_filter.mp ((added S).orderEmbOfFin_mem rfl i)).2
  · cases a using Fin.addCases with
    | left i => exact fun _ ↦ ⟨i.castAdd _,Fin.append_left ..⟩
    | right i =>
      intro hi
      have hi' : i ∈ added S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      obtain ⟨j,hj⟩ := (Finset.range_orderEmbOfFin (added S) rfl).symm ▸
        (show i ∈ (added S : Set (Fin q)) from hi')
      exact ⟨j.natAdd p,by rw [indices,Fin.append_right,Function.comp_apply,hj]⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Complement

end

/-! # Independence and span of the extended block

The independence of the initial block permits a single greedy pass.
Its output mask spans every scanned row. Reindexing the selected
rows leaves this span unchanged.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Complement

open Matrix IP.Greedy

variable {n p q : ℕ} (H : Matrix (Fin p) (Fin n) ℤ) (K : Matrix (Fin q) (Fin n) ℤ)

def retained : Finset (Fin (p+q)) :=
  scan (overQ (stack H K)) (List.finRange (p+q)) (initial p q)

def extra : Matrix (Fin (added (retained H K)).card) (Fin n) ℤ :=
  K.submatrix ((added (retained H K)).orderEmbOfFin rfl) id

theorem selected_rows :
    (overQ (stack H (extra H K))).row =
      (overQ (stack H K)).row ∘ indices (retained H K) := by
  rw [rows,rows]
  funext i
  cases i using Fin.addCases <;>
    simp only [Function.comp_apply,indices,Fin.append_left,Fin.append_right]
  rfl

theorem correct (h : LinearIndependent ℚ (overQ H).row) : Additional H K (extra H K) := by
  obtain ⟨incl,_,indep,spans⟩ := scan_spec (overQ (stack H K)) (List.finRange (p+q))
    (S := initial p q) (initial_independent H K h)
  have range : Set.range (indices (retained H K)) = (retained H K : Set (Fin (p+q))) :=
    indices_range incl
  refine ⟨⟨_,rfl⟩,?_,?_⟩
  · rw [selected_rows,← linearIndepOn_range_iff (indices_injective _),range]
    exact indep
  · rw [← stack_space H K]
    change Submodule.span ℚ (Set.range (overQ (stack H (extra H K))).row) =
      Submodule.span ℚ (Set.range (overQ (stack H K)).row)
    rw [selected_rows,Set.range_comp,range]
    apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact spans i (List.mem_finRange i)

end GroupOptimization.DeltaModularIP.Shared.Gain.Complement

end

/-! # Computing complementary rows

Use the greedy Gram determinant scan on the stacked matrix. Read the
second part of its mask in order and copy exactly those rows of the
second input. No column count or rank is needed as a separate input.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM GroupSFM.Machine TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {p q n : Ω → ℕ}
  {H : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ}
  {K : ∀ i, Matrix (Fin (q i)) (Fin (n i)) ℤ}

namespace Complement

variable {E : Env Ω}

theorem concat (first : SP E (fun i ↦ .integerMatrix (H i)))
    (second : SP E (fun i ↦ .integerMatrix (K i))) :
    SP E (fun i ↦ .integerMatrix (stack (H i) (K i))) :=
  Run.concat (U := fun i ↦ Fin (n i) → ℤ) (encode := fun _ ↦ Value.integerVector)
    (x := fun i ↦ (H i).row) (y := fun i ↦ (K i).row) first second

theorem select (first : SP E (fun i ↦ .integerMatrix (H i)))
    (second : SP E (fun i ↦ .integerMatrix (K i))) :
    SP E (fun i ↦ .integerMatrix (extra (H i) (K i))) := by
  have data : SP E (fun i ↦ .mat (overQ (stack (H i) (K i)))) := concat first second
  have init : SP E (fun i ↦ .mask (initial (p i) (q i))) := by
    refine data.len.mask fun _ l j ↦ ?_
    exact (j.lt (first.len.pull l)).iff fun _ ↦ by simp [initial]
  have result := data.greedyScan data.len.finRange init
  have rows : SP E (fun i ↦ .mask (added (retained (H i) (K i)))) := by
    refine second.len.mask fun _ l j ↦ ?_
    have pos := (first.len.pull l).add j
    exact ((result.pull l).mem (i := fun i ↦ i.2.natAdd (p i.1)) pos).iff
      fun _ ↦ ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
        fun h ↦ (Finset.mem_filter.mp h).2⟩
  have source : SP E (fun i ↦ .mat (overQ (K i))) := second
  exact source.pickRows (rows.orderedIndices (r := fun i ↦ (added (retained (H i) (K i))).card)
    fun _ ↦ rfl)

end Complement

theorem stackCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (first : Binary src (fun i ↦ .integerMatrix (H i)))
    (second : Binary src (fun i ↦ .integerMatrix (K i))) :
    Binary src (fun i ↦ .integerMatrix (stack (H i) (K i))) :=
  Binary.map seed (first.pair second) fun _ a ↦ Complement.concat a.fst a.snd

theorem complementCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (first : Binary src (fun i ↦ .integerMatrix (H i)))
    (second : Binary src (fun i ↦ .integerMatrix (K i)))
    (h : ∀ i, LinearIndependent ℚ (overQ (H i)).row) :
    ∃ (r : Ω → ℕ) (P : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ),
      Binary src (fun i ↦ .integerMatrix (P i)) ∧ ∀ i, Additional (H i) (K i) (P i) := by
  refine ⟨_,fun i ↦ Complement.extra (H i) (K i),?_,fun i ↦ Complement.correct _ _ (h i)⟩
  exact Binary.map seed (first.pair second) fun _ a ↦ Complement.select a.fst a.snd

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Pricing given a totally unimodular comparison

This interface asks only for the equations of the comparison space.
Both sets of complementary rows and all the branch data are internal.
The two numbers k and a distinguish distance from the number of gains.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Module

/-- The TU special case of conformal splitting. Its constant must be
uniform in both dimensions of the equation matrix. -/
def TUSplitting (a d : ℕ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ), r ≤ a → T.IsTotallyUnimodular →
    LinearIndependent ℚ (overQ T).row →
    (∃ I, ((fromRows T W).submatrix id I).det ≠ 0) →
    (∀ I, ((fromRows T W).submatrix id I).det.natAbs ≤ d) → Splits T W B

structure Comparison where
  n : ℕ
  p : ℕ
  h : ℕ
  L : Labelling.{0} n
  H : Matrix (Fin p) (Fin n) ℤ
  b : Fin p → ℤ
  T : Matrix (Fin h) (Fin n) ℤ

namespace Comparison

variable (F : Comparison)

def input (I : Box F.n) (c : Fin F.n → ℤ) : Value :=
  .pair (.pair (.idx 1) (.rat 1))
    (.pair (.pair (.integerMatrix F.H) (.integerVector F.b))
      (.pair (.integerMatrix F.T) (.pair F.L.input (.pair I.input (.integerVector c)))))

def joint := Cap.rowSpace F.H ⊔ Cap.rowSpace F.T

def feasible (I : Box F.n) (x : Fin F.n → ℤ) : Prop :=
  I.Contains x ∧ F.H *ᵥ x = F.b ∧ label F.L.γ x = F.L.r

def optimal (I : Box F.n) (c : Fin F.n → ℤ) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, F.feasible I x) ∨
  ∃ x, out = withResult (.integerVector x) ∧ F.feasible I x ∧
    ∀ y, F.feasible I y → c ⬝ᵥ x ≤ c ⬝ᵥ y

end Comparison

def jointBound (D k : ℕ) := (2 * k).choose k * D

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Splitting large multiples in a TU kernel

These interfaces isolate the binary word problem
from the signed integral decomposition.
The common-basis determinant condition is stated on the whole stack.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)

structure BoundedStack (d : ℕ) : Prop where
  tu : T.IsTotallyUnimodular
  full : LinearIndependent ℚ (overQ T).row
  pivot : ∃ I, ((fromRows T W).submatrix id I).det ≠ 0
  bound : ∀ I, ((fromRows T W).submatrix id I).det.natAbs ≤ d

/-- A single proper cut of an integral word of large content. -/
def ProperCuts (B : ℕ) : Prop :=
  ∀ (u : Fin N → ℤ) (p q : Fin r → ℤ) (n : ℕ),
    T *ᵥ u = 0 → q ⬝ᵥ p = 1 → W *ᵥ u = (n : ℤ) • p → B < n →
    ∃ (v : Fin N → ℤ) (j : ℕ), 0 < j ∧ j < n ∧ T *ᵥ v = 0 ∧ W *ᵥ v = (j : ℤ) • p ∧
      ∀ i, min 0 (u i) ≤ v i ∧ v i ≤ max 0 (u i)

def WordCuts (B : ℕ) : Prop :=
  ∀ (u : Fin N → ℤ) (p q : Fin r → ℤ) (n : ℕ),
    (∀ i, u i = 0 ∨ u i = 1) → T *ᵥ u = 0 → q ⬝ᵥ p = 1 →
    W *ᵥ u = (n : ℤ) • p → B < n →
    ∃ (v : Fin N → ℤ) (j : ℕ), 0 < j ∧ j < n ∧ T *ᵥ v = 0 ∧ W *ᵥ v = (j : ℤ) • p ∧
      ∀ i, 0 ≤ v i ∧ v i ≤ u i

def BinarySplitting (a d B : ℕ) : Prop :=
  ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    r ≤ a → BoundedStack T W d → WordCuts T W B

/-- A uniform small-lift statement, specialized to TU equations with
no prescribed deletions and to supports of binary kernel words. -/
def WordRounding (a d : ℕ) : Prop :=
  ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ a → BoundedStack T W d →
      ∀ (z : Fin N → ℤ), (∀ i, z i = 0 ∨ z i = 1) → T *ᵥ z = 0 →
      ∀ (x : Fin N → ℝ) (p : Fin r → ℤ), (∀ i, 0 ≤ x i ∧ x i ≤ ε * (z i : ℝ)) →
      (T.map (Int.castRingHom ℝ)) *ᵥ x = 0 →
      (W.map (Int.castRingHom ℝ)) *ᵥ x = (L : ℝ) • (fun j ↦ (p j : ℝ)) →
      ∃ v : Fin N → ℤ, T *ᵥ v = 0 ∧ W *ᵥ v = (L : ℤ) • p ∧ ∀ i, 0 ≤ v i ∧ v i ≤ z i

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # One proper cut from a small nonnegative lift

If the content n is large, scale the binary word by L/n. Its support
does not grow and its gain is a prescribed L-multiple. Small-lift
rounding immediately gives a nontrivial subword of that gain.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

theorem scaled_reading {n h : ℕ} (H : Matrix (Fin h) (Fin n) ℤ) (z : Fin n → ℤ) (s : ℝ) :
    H.map (Int.castRingHom ℝ) *ᵥ (s • (fun j ↦ (z j : ℝ))) =
      s • (fun i ↦ ((H *ᵥ z) i : ℝ)) := by
  rw [mulVec_smul]
  exact congrArg (s • ·) (funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec H z i).symm)

theorem WordRounding.cuts {a d : ℕ} (round : WordRounding a d) :
    ∃ B, 0 < B ∧ BinarySplitting a d B := by
  obtain ⟨ε,L,hε,hL,h⟩ := round
  obtain ⟨b,hb⟩ := exists_nat_gt ((L : ℝ) / ε)
  refine ⟨max L b,hL.trans_le (le_max_left ..),?_⟩
  intro N m r T W hr stack z p _ n hz ht _ hw hn
  have hl := lt_of_le_of_lt (le_max_left ..) hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hL.trans hl
  have hs : (L : ℝ) / n ≤ ε := by
    rw [div_le_iff₀ hp, mul_comm]
    have hn' : (b : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans_lt hn
    exact (div_lt_iff₀ hε).mp (hb.trans hn') |>.le
  let x := (L / (n : ℝ)) • fun j ↦ (z j : ℝ)
  have box (i) : 0 ≤ x i ∧ x i ≤ ε * (z i : ℝ) := by
    have hzi : (0 : ℝ) ≤ z i := by rcases hz i with he|he <;> simp [he]
    exact ⟨mul_nonneg (by positivity) hzi,mul_le_mul_of_nonneg_right hs hzi⟩
  refine (h T W hr stack z hz ht x p box ?_ ?_).imp fun v hv ↦
    ⟨L,hL,hl,hv⟩
  · unfold x
    rw [scaled_reading,ht]
    funext i
    simp
  · unfold x
    rw [scaled_reading,hw]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast]
    field_simp

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Rounding on bounded unions of parts

In the splitting argument it suffices to round a
fractional vector constant on each part of a maximum partition. Signs
are assigned to whole parts. The integral result can use any subword
of the indicated signed union.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r m : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)

structure Partition (z : Fin N → ℤ) (f : Fin m → Fin N → ℤ) : Prop where
  binary : ∀ i j, f i j = 0 ∨ f i j = 1
  ker : ∀ i, T *ᵥ f i = 0
  nonempty : ∀ i, f i ≠ 0
  total : ∑ i, f i = z

structure Maximum (z : Fin N → ℤ) (f : Fin m → Fin N → ℤ) : Prop
    extends Partition T z f where
  maximal : ∀ {t : ℕ} (g : Fin t → Fin N → ℤ), Partition T z g → t ≤ m

def SignedUnion (f : Fin m → Fin N → ℤ) (s : Fin m → ℤ) : Fin N → ℤ :=
  ∑ i, s i • f i

def readings (W : Matrix (Fin r) (Fin N) ℤ) (f : Fin m → Fin N → ℤ) :
    Fin m → Fin r → ℤ := fun i ↦ W *ᵥ f i

def realGain (v : Fin r → ℤ) : Fin r → ℝ := fun i ↦ (v i : ℝ)

def OnParts (W : Matrix (Fin r) (Fin N) ℤ) (f : Fin m → Fin N → ℤ)
    (c L : ℕ) (ε : ℝ) : Prop :=
  ∀ (s : Fin m → ℤ) (b : Fin m → ℝ) (p : Fin r → ℤ),
    (∀ i, -1 ≤ s i ∧ s i ≤ 1) → (univ.filter (fun i ↦ s i ≠ 0)).card ≤ c →
    (∀ i, 0 ≤ b i ∧ b i ≤ ε) →
    (∑ i, (b i * (s i : ℝ)) • realGain (readings W f i)) = (L : ℝ) • realGain p →
    ∃ u : Fin N → ℤ, T *ᵥ u = 0 ∧ W *ᵥ u = (L : ℤ) • p ∧
      ∀ j, min 0 (SignedUnion f s j) ≤ u j ∧ u j ≤ max 0 (SignedUnion f s j)

def UnionRounding (a d : ℕ) : Prop :=
  ∀ c : ℕ, ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ a → BoundedStack T W d →
      ∀ (z : Fin N → ℤ), (∀ i, z i = 0 ∨ z i = 1) → T *ᵥ z = 0 →
      ∀ {m : ℕ} (f : Fin m → Fin N → ℤ), Maximum T z f → OnParts T W f c L ε

/-- A maximum partition can be chosen with boundedly many distinct gains. -/
def BoundedTypes (a d : ℕ) : Prop :=
  ∃ K : ℕ, ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ), r ≤ a → BoundedStack T W d →
    ∀ (z : Fin N → ℤ), (∀ i, z i = 0 ∨ z i = 1) → T *ᵥ z = 0 → z ≠ 0 →
      ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Maximum T z f ∧
        (univ.image (readings W f)).card ≤ K

def GeneralSplitting : Prop := ∀ a d, 0 < d → TUSplitting a d

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Small lifts under an absolute full-minor bound

The right side is integral. No assumption about total unimodularity is
needed to control denominators, restrict an integral preimage to the
support or delete a bounded set of coordinates.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {J : Type} [Fintype J] [DecidableEq J] {N : ℕ}

def realMatrix (A : Matrix J (Fin N) ℤ) : Matrix J (Fin N) ℝ :=
  A.map (Int.castRingHom ℝ)

structure MaxMinors (A : Matrix J (Fin N) ℤ) (d : ℕ) : Prop where
  pivot : ∃ I, (A.submatrix id I).det ≠ 0
  bound : ∀ I, (A.submatrix id I).det.natAbs ≤ d

def On (F : Finset (Fin N)) {K : Type} [Zero K] (x : Fin N → K) : Prop :=
  ∀ i, i ∉ F → x i = 0

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# Rank reduction for small lifts

The rank is measured on the retained labels, after discarding equations
that become dependent. The determinant bound may grow as a function of
the lower gain rank and the original bound. Neither ambient dimension
appears in that function.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset Module

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)

def restrictCols (F : Finset (Fin N)) {J : Type} (A : Matrix J (Fin N) ℤ) :
    Matrix J (Fin F.card) ℤ := A.submatrix id (F.orderEmbOfFin rfl)

/-- Dimension of the image by W on the kernel of T supported on F. -/
def gainRank (F : Finset (Fin N)) : ℕ :=
  finrank ℚ ↥(Cap.rowSpace (restrictCols F T) ⊔ Cap.rowSpace (restrictCols F W)) -
    finrank ℚ ↥(Cap.rowSpace (restrictCols F T))

def roundCap (a d : ℕ) := d * d.factorial ^ a

/-- Rounding in the full box. The output can use all columns. -/
def SmallLift (a d : ℕ) : Prop :=
  ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ a → BoundedStack T W d →
      ∀ (x : Fin N → ℝ) (p : Fin r → ℤ),
        (∀ i, 0 ≤ x i ∧ x i ≤ ε) → realMatrix T *ᵥ x = 0 →
        realMatrix W *ᵥ x = (L : ℝ) • realGain p →
        ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

/-- A lift may be rounded after deleting up to c columns whenever
the gain rank on the remaining support is at most a. -/
def ThinLift (a d c : ℕ) : Prop :=
  ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      BoundedStack T W d → ∀ F S : Finset (Fin N), S.card ≤ c → gainRank T W (F \ S) ≤ a →
      ∀ (x : Fin N → ℝ) (p : Fin r → ℤ), On F x →
        (∀ i, 0 ≤ x i ∧ x i ≤ ε) → realMatrix T *ᵥ x = 0 →
        realMatrix W *ᵥ x = (L : ℝ) • realGain p →
        ∃ y : Fin N → ℤ, On (F \ S) y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧
          T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

def GeneralLift : Prop := ∀ a d, 0 < d → SmallLift a d

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# Two separate inputs to the induction on gain rank

In the first step, a bounded union of parts loses gain rank after
boundedly many deletions. In the second, the support retains all the
rank after those deletions and has a point uniformly inside its box.
The constants may differ between the two steps.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

def unionSupport {N m : ℕ} (f : Fin m → Fin N → ℤ) (A : Finset (Fin m)) : Finset (Fin N) :=
  univ.filter (fun j ↦ ∃ i ∈ A, f i j ≠ 0)

/-- Losing one gain dimension on bounded unions of a maximum partition.
Only the unsigned supports enter the hypothesis. -/
def ThinUnions (a d : ℕ) : Prop :=
  ∀ c : ℕ, ∃ k : ℕ, ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ), r ≤ a + 1 → BoundedStack T W d →
    ∀ (z : Fin N → ℤ), (∀ i, z i = 0 ∨ z i = 1) → T *ᵥ z = 0 →
    ∀ {m : ℕ} (f : Fin m → Fin N → ℤ), Maximum T z f →
    ∀ A : Finset (Fin m), A.card ≤ c →
      ∃ S : Finset (Fin N), S.card ≤ k ∧ gainRank T W (unionSupport f A \ S) ≤ a

/-- On supports robust under c deletions, every sufficiently divisible
gain attained uniformly in the interior is attained by a word. -/
def InteriorWords (a d : ℕ) : Prop :=
  ∃ c L : ℕ, 0 < L ∧
    ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin a) (Fin N) ℤ),
      BoundedStack T W d → ∀ F : Finset (Fin N),
      (∀ S : Finset (Fin N), S.card ≤ c → gainRank T W (F \ S) = a) →
      ∀ (x : Fin N → ℝ) (p : Fin a → ℤ), On F x →
        (∀ i ∈ F, 1 / (2 * (d.factorial : ℝ)) ≤ x i ∧ x i ≤ 1 / 2) →
        realMatrix T *ᵥ x = 0 → realMatrix W *ᵥ x = (L : ℝ) • realGain p →
        ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

def ThinSupports : Prop := ∀ a d, 0 < a → 0 < d → ThinUnions a d

def InteriorRecovery : Prop :=
  ∀ a d, 2 ≤ a → 0 < d → TUSplitting a d → InteriorWords a d

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# Splitting and lifting on a class of equation spaces

Membership depends only on the rational row space. Both raw minor
bounds are explicit, including for a presentation which is not
saturated. Restriction may discard redundant equations and gains.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset Module

abbrev Family := (N : ℕ) → Submodule ℚ (Fin N → ℚ) → Prop

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)

structure Frame (d : ℕ) : Prop where
  top : MaxMinors T d
  joint : MaxMinors (fromRows T W) d

def signedCols (T : Matrix (Fin h) (Fin N) ℤ) (s : Fin N → ℤ) : Matrix (Fin h) (Fin N) ℤ :=
  Matrix.of fun i j ↦ T i j * s j

def Fits (P : Family) (T : Matrix (Fin h) (Fin N) ℤ) : Prop := P N (Cap.rowSpace T)

def CopyClosed (P : Family) : Prop :=
  ∀ {N h n : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits P T →
    ∀ (s : Fin N → ℤ), (∀ i, |s i| = 1) → ∀ π : Fin n → Fin N,
      Function.Surjective π → Fits P ((signedCols T s).submatrix id π)

def ClassSplitting (P : Family) (a d : ℕ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ), r ≤ a → Frame T W d → Fits P T → Splits T W B

def ClassWords (P : Family) (a d B : ℕ) : Prop :=
  ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    r ≤ a → Frame T W d → Fits P T → WordCuts T W B

def ClassRounding (P : Family) (a d : ℕ) : Prop :=
  ∀ c : ℕ, ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ a → Frame T W d → Fits P T →
      ∀ z, (∀ i, z i = 0 ∨ z i = 1) → T *ᵥ z = 0 →
      ∀ {m : ℕ} (f : Fin m → Fin N → ℤ), Maximum T z f → OnParts T W f c L ε

def ClassLift (P : Family) (a d : ℕ) : Prop :=
  ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ a → Frame T W d → Fits P T →
      ∀ (x : Fin N → ℝ) (p : Fin r → ℤ),
        (∀ i, 0 ≤ x i ∧ x i ≤ ε) → realMatrix T *ᵥ x = 0 →
        realMatrix W *ᵥ x = (L : ℝ) • realGain p →
        ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

def PinLift (P : Family) (a d c : ℕ) : Prop :=
  ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      Frame T W d → ∀ F S : Finset (Fin N), S.card ≤ c → gainRank T W (F \ S) ≤ a →
      Fits P (restrictCols (F \ S) T) →
      ∀ (x : Fin N → ℝ) (p : Fin r → ℤ), On F x →
        (∀ i, 0 ≤ x i ∧ x i ≤ ε) → realMatrix T *ᵥ x = 0 →
        realMatrix W *ᵥ x = (L : ℝ) • realGain p →
        ∃ y : Fin N → ℤ, On (F \ S) y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧
          T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# Interior recovery by testing the support function of the residue hull

The finite set consists of the gains of all words on the specified
support with gain zero modulo Q. The two geometric inputs are kept
independent of the arithmetic progressions supplied by splitting.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
  (F : Finset (Fin N))

def WordGain (v : Fin r → ℤ) : Prop :=
  ∃ x : Fin N → ℤ, On F x ∧ (∀ i, x i = 0 ∨ x i = 1) ∧ T *ᵥ x = 0 ∧ W *ᵥ x = v

def sites (Q : ℕ) : Set (Fin r → ℝ) :=
  {v | ∃ p : Fin r → ℤ, WordGain T W F ((Q : ℤ) • p) ∧ v = realGain ((Q : ℤ) • p)}

def ClosedGrid (Q : ℕ) : Prop :=
  ∀ p : Fin r → ℤ, realGain ((Q : ℤ) • p) ∈ convexHull ℝ (sites T W F Q) →
    WordGain T W F ((Q : ℤ) • p)

def Wide (S : Set (Fin r → ℝ)) (K : ℝ) : Prop :=
  ∀ a : Fin r → ℤ, a ≠ 0 → ∃ v ∈ S, ∃ w ∈ S, K ≤ realGain a ⬝ᵥ (v - w)

/-- The finite-hull form of lattice flatness. -/
def Flatness : Prop :=
  ∀ r : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ S : Set (Fin r → ℝ), S.Finite → S.Nonempty → Wide S K →
    ∃ z : Fin r → ℤ, realGain z ∈ convexHull ℝ S

def fraction (d : ℕ) : ℝ := 1 / (4 * (d.factorial : ℝ))

/-- Find a multiple of Q with a prescribed residue modulo 2Q+1 in
a contraction of the hull towards any one of its generating points. -/
def Hits (S : Set (Fin r → ℝ)) (Q : ℕ) (η : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v : Fin r → ℤ, ∃ (p z : Fin r → ℤ) (y : Fin r → ℝ),
    (Q : ℤ) • p + ((2 * Q + 1 : ℕ) : ℤ) • z = v ∧ y ∈ convexHull ℝ S ∧
      realGain ((Q : ℤ) • p) = (1 - η) • u + η • y

def InFace (d : ℕ) (y : Fin N → ℝ) : Prop :=
  On F y ∧ (∀ i ∈ F, 1 / (2 * (d.factorial : ℝ)) ≤ y i ∧ y i ≤ 1 / 2) ∧
    realMatrix T *ᵥ y = 0

def RobustWidth : Prop :=
  ∀ r d Q : ℕ, 2 ≤ r → 0 < d → 0 < Q → ∀ K : ℝ, 0 < K →
    ∃ c : ℕ, ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      BoundedStack T W d → ∀ F : Finset (Fin N),
      (∀ S : Finset (Fin N), S.card ≤ c → gainRank T W (F \ S) = r) →
      (∃ y, InFace T F d y) → Wide (sites T W F Q) K

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# Pinning bounded unions to a family with small lifts

The input family is indexed by rational equation spaces. Membership
of the remaining equations is required after the specified pins. The
target family may depend on the number of selected parts.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

def TUFamily : Family := fun _ X ↦ Cap.rho X ≤ 1

def Pinned (P Q : Family) (c : ℕ) : Prop :=
  ∃ k : ℕ, ∀ {N h m : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits P T →
    ∀ z, (∀ i, z i = 0 ∨ z i = 1) → ∀ f : Fin m → Fin N → ℤ, Maximum T z f →
    ∀ A : Finset (Fin m), A.card ≤ c → ∃ S : Finset (Fin N), S.card ≤ k ∧
      ∀ σ : Fin N → ℤ, (∀ i, |σ i| = 1) →
        Fits Q (restrictCols (unionSupport f A \ S) (signedCols T σ))

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# Two uses of a padded cover of signed literals

Each sheet consists of mutually consistent literals. Excluded literals
have an arc to ground. A test set may use a single sheet, but must be
closed under outgoing arcs of the entire graph.
-/


/-!
# Gain rank on the union of supports of nonnegative kernel vectors

Zeros imposed by nonnegativity may include more coordinates than the
explicit pins. Keeping the collective support accounts for these extra
zeros without counting them as paid pins.
-/


/-! # The collective support spans all supported kernel directions

Adding a sufficiently large multiple of a single positive witness
makes any supported kernel vector nonnegative. The sum of the coordinate
ratios gives such a multiple, including for empty support.
-/


/-!
# Support estimates for a class of small lifts

The estimate applies to a face after half of the guaranteed lower
margin has been spent on a perturbation. It is stated for all real
objectives on the original coordinates, independently of the choice
of gains or residues.
-/


/-!
# A three-way induction step for small lifts

Pins can simplify the family, reduce the rank after discarding forced
zeros, or leave an interior lifting problem with a support estimate.
The pin bound may depend on the chosen width and residue thresholds.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix

def RestrictClosed (P : Family) : Prop :=
  ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits P T →
    ∀ F : Finset (Fin N), Fits P (restrictCols F T)

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# The two sheets of a signed graph

A vertex is a literal. The involution reverses signs. Fixed points
represent ground and are isolated in the pair graph. A negative closed
walk in the original graph lifts to a path from a literal to its reverse.
Packing is measured on sets closed under sign reversal.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset
open scoped Classical

structure Mirror (V : Type) where
  rev : V → V
  inv : Function.Involutive rev
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  flip : ∀ {u v}, adj u v → adj (rev u) (rev v)
  free : ∀ {u v}, adj u v → rev u ≠ u

namespace Mirror

variable {V : Type} (G : Mirror V) (S : Finset V)

def Stable : Prop := ∀ v ∈ S, G.rev v ∈ S

inductive Walk : ℕ → V → V → Prop
  | here {v} (hv : v ∈ S) : Walk 0 v v
  | step {k u v w} (hu : u ∈ S) (edge : G.adj u v) (tail : Walk k v w) : Walk (k+1) u w

def Near (r : ℕ) (u v : V) : Prop := ∃ k ≤ r, G.Walk S k u v

def ball (r : ℕ) (u : V) : Finset V := S.filter fun v ↦ G.Near S r u v

def Short (r : ℕ) : Prop := ∃ v, G.rev v ≠ v ∧ G.Near S r v (G.rev v)

def Bad : Prop := ∃ r, G.Short S r

def Pack (q : ℕ) : Prop :=
  ∀ A : Finset (Finset V), (∀ X ∈ A, X ⊆ S ∧ G.Stable X ∧ G.Bad X) →
    (∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint X Y) → A.card ≤ q

def Coherent : Prop :=
  (∀ v ∈ S, G.rev v ≠ v → G.rev v ∉ S) ∧
  (∀ v ∈ S, ∀ w, G.adj v w → G.rev w ∉ S)

def Padded (r l : ℕ) : Prop :=
  ∃ A : Finset (Finset V), A.card ≤ l ∧
    (∀ X ∈ A, X ⊆ S ∧ G.Coherent X) ∧
    ∀ v ∈ S, ∃ X ∈ A, G.ball S r v ⊆ X

end Mirror

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Walks and balls in the two sheets

Reversing a walk preserves its length. On a stable set one can also
flip all its vertices, preserving the order of the endpoints. Both
operations descend to bounded reachability.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Mirror

open Finset
open scoped Classical

variable {V : Type} {G : Mirror V} {S T : Finset V} {r s : ℕ} {u v w : V}

@[simp] theorem rev_rev (G : Mirror V) (v : V) : G.rev (G.rev v) = v := G.inv v

theorem Stable.univ (G : Mirror V) [Fintype V] : G.Stable univ :=
  fun _ _ ↦ mem_univ _

namespace Walk

theorem left (p : G.Walk S r u v) : u ∈ S := by
  cases p with
  | here hv => exact hv
  | step hu _ _ => exact hu

theorem right (p : G.Walk S r u v) : v ∈ S := by
  induction p with
  | here hv => exact hv
  | step _ _ _ ih => exact ih

theorem mono (p : G.Walk S r u v) (h : S ⊆ T) : G.Walk T r u v := by
  induction p with
  | here hv => exact .here (h hv)
  | step hu e _ ih => exact .step (h hu) e ih

theorem flip (p : G.Walk S r u v) (h : G.Stable S) : G.Walk S r (G.rev u) (G.rev v) := by
  induction p with
  | here hv => exact .here (h _ hv)
  | step hu e _ ih => exact .step (h _ hu) (G.flip e) ih

theorem trans (p : G.Walk S r u v) (q : G.Walk S s v w) : G.Walk S (r+s) u w := by
  induction p with
  | here _ => rwa [Nat.zero_add]
  | step hu e _ ih =>
    rw [Nat.succ_add]
    exact .step hu e (ih q)

theorem symm (p : G.Walk S r u v) : G.Walk S r v u := by
  induction p with
  | here hv => exact .here hv
  | step hu e tail ih => exact ih.trans (.step tail.left (G.symm e) (.here hu))

end Walk

namespace Near

theorem left (p : G.Near S r u v) : u ∈ S := by
  obtain ⟨_, _, walk⟩ := p
  exact walk.left

theorem right (p : G.Near S r u v) : v ∈ S := by
  obtain ⟨_, _, walk⟩ := p
  exact walk.right

theorem mono (p : G.Near S r u v) (h : S ⊆ T) (le : r ≤ s) : G.Near T s u v := by
  obtain ⟨k, hk, walk⟩ := p
  exact ⟨k, hk.trans le, walk.mono h⟩

theorem flip (p : G.Near S r u v) (h : G.Stable S) : G.Near S r (G.rev u) (G.rev v) := by
  obtain ⟨k, hk, walk⟩ := p
  exact ⟨k, hk, walk.flip h⟩

theorem trans (p : G.Near S r u v) (q : G.Near S s v w) : G.Near S (r+s) u w := by
  obtain ⟨j, hj, first⟩ := p
  obtain ⟨k, hk, last⟩ := q
  exact ⟨j+k, Nat.add_le_add hj hk, first.trans last⟩

theorem symm (p : G.Near S r u v) : G.Near S r v u := by
  obtain ⟨k, hk, walk⟩ := p
  exact ⟨k, hk, walk.symm⟩

end Near

theorem mem_ball : v ∈ G.ball S r u ↔ G.Near S r u v :=
  ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨h.right, h⟩⟩

theorem Short.mono (p : G.Short S r) (h : S ⊆ T) (le : r ≤ s) : G.Short T s := by
  obtain ⟨v, ne, near⟩ := p
  exact ⟨v, ne, near.mono h le⟩

theorem Bad.mono (p : G.Bad S) (h : S ⊆ T) : G.Bad T := by
  obtain ⟨r, short⟩ := p
  exact ⟨r, short.mono h le_rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Mirror

/-! # Removing a set containing both lifts of a negative walk -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Mirror

open Finset Matrix Module Cap
open scoped Classical

variable {V : Type} {G : Mirror V} {S T D : Finset V} {r s n q : ℕ} {u v w : V}

theorem Stable.sdiff (hs : G.Stable S) (ht : G.Stable T) : G.Stable (S \ T) := by
  intro x hx
  obtain ⟨xs,xt⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hs x xs,fun e ↦ xt (by simpa using ht _ e)⟩

theorem Bad.nonempty (bad : G.Bad S) : S.Nonempty := by
  obtain ⟨_,v,_,near⟩ := bad
  exact ⟨v,near.left⟩

theorem Pack.zero (hp : G.Pack S 0) (hs : G.Stable S) : ¬ G.Bad S := by
  intro bad
  have h := hp {S} (fun X hx ↦ by
    rw [mem_singleton] at hx
    subst X
    exact ⟨Subset.rfl,hs,bad⟩) (by simp)
  simp at h

theorem Pack.sdiff (hp : G.Pack S (q+1)) (sub : D ⊆ S) (stable : G.Stable D)
    (bad : G.Bad D) : G.Pack (S \ D) q := by
  intro A ha hd
  have dis (X) (hx : X ∈ A) : Disjoint X D := by
    exact disjoint_left.mpr fun x mem ↦ (mem_sdiff.mp ((ha X hx).1 mem)).2
  have fresh : D ∉ A := by
    intro hd
    obtain ⟨x,hx⟩ := bad.nonempty
    exact disjoint_left.mp (dis D hd) hx hx
  have size : (insert D A).card ≤ q+1 := by
    apply hp
    · intro X hx
      rcases mem_insert.mp hx with rfl|mem
      · exact ⟨sub,stable,bad⟩
      exact ⟨(ha X mem).1.trans sdiff_subset,(ha X mem).2⟩
    intro X hx Y hy ne
    rcases mem_insert.mp hx with rfl|mem <;> rcases mem_insert.mp hy with rfl|mem'
    · exact (ne rfl).elim
    · exact (dis _ mem').symm
    · exact dis _ mem
    exact hd X mem Y mem' ne
  simpa [fresh] using size

theorem Pack.mono (hp : G.Pack S q) (sub : T ⊆ S) : G.Pack T q := by
  intro A ha
  exact hp A fun X hx ↦ ⟨(ha X hx).1.trans sub,(ha X hx).2⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Mirror

end

/-!
# From bounded width to loss of a gain dimension

The residual estimate is independent of the number of gains. The width
test uses only binary words. A linear form optimized on a TU face can
always be optimized by a word on that face.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix

/-- The finite-threshold version, using ordinary
word gains in the antecedent. It suffices to use the half-box margin
and gain ranks at least two. -/
def ResidueWidth : Prop :=
  ∀ r d Q : ℕ, 2 ≤ r → 0 < d → 0 < Q → ∀ K : ℝ, 0 < K →
    ∃ H : ℝ, 0 < H ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), BoundedStack T W d →
      (∃ y, InFace T univ d y) → Wide (sites T W univ 1) H → Wide (sites T W univ Q) K

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# An interface between signed potentials and gain recovery

The regular coordinates and the literal readings are evaluated on the
original columns. A height can be forced to zero by zeroing an anchor,
usually a short path to ground. All tests give supported words.
-/


/-!
# Packing positive circuits and covering positive words

The packing assumption is isolated from the width argument. It is
the uniform packing estimate on the allowed
columns. Families may repeat a circuit, with all its weights charged.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N))

def PositiveWord (x : Fin N → ℤ) : Prop :=
  On F x ∧ (∀ i, x i = 0 ∨ x i = 1) ∧ T *ᵥ x = 0 ∧ x ≠ 0

/-- Indicator of a nonempty minimal support in the real nonnegative kernel. -/
def PositiveCircuit (x : Fin N → ℤ) : Prop :=
  PositiveWord T F x ∧ ∀ y : Fin N → ℝ, (∀ i, 0 ≤ y i) → y ≠ 0 →
    realMatrix T *ᵥ y = 0 → (∀ i, x i = 0 → y i = 0) → ∀ i, y i = 0 → x i = 0

def PackLimit (k : ℕ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → Fin N → ℤ), (∀ j, PositiveWord T F (f j)) →
    (∀ i, ∑ j, f j i ≤ 1) → m ≤ k

def Packed (P : (Fin N → ℤ) → Prop) (b : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → Fin N → ℤ) (w : ι → ℝ),
    (∀ j, P (f j)) → (∀ j, 0 ≤ w j) → (∀ i, ∑ j, w j * (f j i : ℝ) ≤ 1) →
      ∑ j, w j ≤ (b : ℝ)

def PositivePacking : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, 0 < b ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (F : Finset (Fin N)), T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
    PackLimit T F k → Packed (PositiveCircuit T F) b

def WordCover (b : ℕ) : Prop :=
  ∃ c : Fin N → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) ≤ (b : ℝ) ∧
    ∀ x, PositiveWord T F x → 1 ≤ c ⬝ᵥ realGain x

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# Grounded signed potentials in literal coordinates

A measurement is a directed edge from one signed literal to another.
A fixed literal has potential zero. This permits several ground points,
zero measurements and edges between opposite literals. Only edges
between nonfixed literals contribute to the pair graph.
-/


/-! # Negative packing under contraction of connected classes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset
open scoped Classical

namespace Mirror

variable {V U : Type} (G : Mirror V) (J : Mirror U) (π : V → U)

def Contraction [Fintype V] : Prop :=
  Function.Surjective π ∧ (∀ x, π (G.rev x) = J.rev (π x)) ∧
  (∀ u v, J.adj u v → ∃ x y, π x = u ∧ π y = v ∧ G.adj x y) ∧
    (∀ x y, π x = π y → J.rev (π x) ≠ π x →
      ∃ n, G.Walk (univ.filter fun z ↦ π z = π x) n x y)

def survives [Fintype V] (J : Mirror U) (π : V → U) : Finset V :=
  univ.filter fun x ↦ J.rev (π x) ≠ π x

end Mirror

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Pulling back a packing through connected fibers

Ignore fibers over fixed points. A walk starting at a nonfixed point
can be lifted with prescribed endpoints by connecting each incoming
edge to the next outgoing edge within the fiber. Thus every bad set
has a nonempty bad lift, and disjoint sets have disjoint lifts.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset
open scoped Classical

namespace Mirror.Contraction

variable {V U : Type} [Fintype V] {G : Mirror V} {J : Mirror U} {π : V → U}
  {S T : Finset U}

private def pull (J : Mirror U) (π : V → U) (S : Finset U) : Finset V :=
  (J.survives π).filter fun x ↦ π x ∈ S

private theorem mem_pull {x : V} :
    x ∈ pull J π S ↔ J.rev (π x) ≠ π x ∧ π x ∈ S := by
  simp [pull, survives]

private theorem within (h : G.Contraction J π) {u : U} (hu : u ∈ S) (ne : J.rev u ≠ u)
    {x y : V} (hx : π x = u) (hy : π y = u) : ∃ n, G.Walk (pull J π S) n x y := by
  obtain ⟨n, path⟩ := h.2.2.2 x y (hx.trans hy.symm) (hx.symm ▸ ne)
  refine ⟨n, path.mono ?_⟩
  intro z hz
  rw [mem_pull, (mem_filter.mp hz).2, hx]
  exact ⟨ne, hu⟩

private theorem lift_walk (h : G.Contraction J π) {n : ℕ} {u v : U}
    (path : J.Walk S n u v) (ne : J.rev u ≠ u)
    {x y : V} (hx : π x = u) (hy : π y = v) : ∃ k, G.Walk (pull J π S) k x y := by
  induction path generalizing x with
  | here hu => exact within h hu ne hx hy
  | step hu edge _ ih =>
    obtain ⟨a, b, ha, hb, ab⟩ := h.2.2.1 _ _ edge
    obtain ⟨_, first⟩ := within h hu ne hx ha
    obtain ⟨_, last⟩ := ih (J.free (J.symm edge)) hb hy
    exact ⟨_, first.trans (.step first.right ab last)⟩

private theorem pull_bad (h : G.Contraction J π) (bad : J.Bad S) : G.Bad (pull J π S) := by
  obtain ⟨_, v, ne, _, _, path⟩ := bad
  obtain ⟨x, rfl⟩ := h.1 v
  obtain ⟨k, lifted⟩ := lift_walk h path ne rfl (h.2.1 x)
  have free : G.rev x ≠ x := fun eq ↦ ne ((h.2.1 x).symm.trans (congrArg π eq))
  exact ⟨k, x, free, k, le_rfl, lifted⟩

private theorem pull_stable (h : G.Contraction J π) (stable : J.Stable S) :
    G.Stable (pull J π S) := by
  intro x hx
  obtain ⟨ne, mem⟩ := mem_pull.mp hx
  rw [mem_pull, h.2.1, J.rev_rev]
  exact ⟨Ne.symm ne, stable _ mem⟩

private theorem pull_disjoint (J : Mirror U) (π : V → U) (dis : Disjoint S T) :
    Disjoint (pull J π S) (pull J π T) :=
  disjoint_left.mpr fun _ x y ↦ disjoint_left.mp dis (mem_pull.mp x).2 (mem_pull.mp y).2

end Mirror.Contraction

open Mirror.Contraction

theorem packingContraction :
    ∀ {V U : Type} [Fintype V] [Fintype U] (G : Mirror V) (J : Mirror U)
      (π : V → U), G.Contraction J π → ∀ q, G.Pack (J.survives π) q → J.Pack univ q := by
  intro V U _ _ G J π h q pack A valid apart
  have inj : Set.InjOn (pull J π) (A : Set (Finset U)) := by
    intro X hx Y hy eq
    by_contra ne
    obtain ⟨x, mem⟩ := (pull_bad h (valid X hx).2.2).nonempty
    exact disjoint_left.mp (pull_disjoint J π (apart X hx Y hy ne)) mem (eq ▸ mem)
  rw [← card_image_of_injOn inj]
  apply pack
  · intro X hx
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hx
    obtain ⟨_, stable, bad⟩ := valid S hs
    exact ⟨filter_subset _ _, pull_stable h stable, pull_bad h bad⟩
  intro X hx Y hy ne
  obtain ⟨S, hs, rfl⟩ := mem_image.mp hx
  obtain ⟨T, ht, rfl⟩ := mem_image.mp hy
  exact pull_disjoint J π (apart S hs T ht (fun eq ↦ ne (congrArg _ eq)))

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# Contracting the measurements pinned to zero

The new vertices are the connected classes of the pinned edges in
the literal graph. A class meeting its reverse becomes a ground point.
Several such ground points are permitted.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix
open scoped Classical

namespace Wiring

variable {V U : Type} {N : ℕ} (F : Finset (Fin N))

def keep (B : Finset (Fin N)) : Finset (Fin F.card) :=
  univ.filter fun i ↦ F.orderEmbOfFin rfl i ∈ B

end Wiring

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# Splitting and small lifts for signed potential spaces

The regular summand is specified on an arbitrary subset of coordinates.
The other summand consists of all odd potential readings on a grounded
literal graph. The distance parameter counts the last step to ground.
In particular a unary at every vertex gives distance one.
-/


/-! # Binary optimization on an encoded equation space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

/-- Auxiliary information for a particular equation space. For example,
the value can contain the signed displays of its summands. The machine
also receives an independent integral presentation of that space. -/
abbrev Encoding := (N : ℕ) → Submodule ℚ (Fin N → ℚ) → Value → Prop

def Represents (E : Encoding) (F : Family) : Prop :=
  ∀ N X z, E N X z → F N X

structure Base where
  n : ℕ
  h : ℕ
  T : Matrix (Fin h) (Fin n) ℤ
  f : Fin h → ℤ
  L : Labelling.{0} n
  extra : Value

namespace Base

variable (J : Base)

def input (I : Box J.n) (c : Fin J.n → ℤ) : Value :=
  .pair (.pair (.idx 1) (.rat 1))
    (.pair (.pair (.integerMatrix J.T) (.integerVector J.f))
      (.pair J.extra (.pair J.L.input (.pair I.input (.integerVector c)))))

structure Ready (E : Encoding) (D g : ℕ) : Prop where
  full : LinearIndependent ℚ (overQ J.T).row
  cap : rho (rowSpace J.T) ≤ D
  order : J.L.m ≤ g
  display : E J.n (rowSpace J.T) J.extra

def feasible (I : Box J.n) (x : Fin J.n → ℤ) : Prop :=
  I.Contains x ∧ J.T *ᵥ x = J.f ∧ label J.L.γ x = J.L.r

def optimal (I : Box J.n) (c : Fin J.n → ℤ) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, J.feasible I x) ∨
  ∃ x, out = withResult (.integerVector x) ∧ J.feasible I x ∧
    ∀ y, J.feasible I y → c ⬝ᵥ x ≤ c ⬝ᵥ y

end Base

def BasePricingAt (E : Encoding) (D g : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ J : Base, J.Ready E D g →
    ∀ (I : Box J.n) (c : Fin J.n → ℤ),
    let x := J.input I c
    Runs q d e (cost x) x (J.optimal I c)

def BasePricing (E : Encoding) (D : ℕ) : Prop := ∀ g : ℕ, BasePricingAt E D g

structure Displayed (E : Encoding) (D g : ℕ) (J : Task) : Prop where
  full : LinearIndependent ℚ (overQ J.T).row
  cap : rho (rowSpace J.T) ≤ D
  order : J.L.m ≤ g
  display : E J.n (rowSpace J.T) J.extra

structure SplitData (E : Encoding) (D R M g B d : ℕ) (J : Task)
    : Prop extends Displayed E D g J where
  rank : J.r ≤ R
  entry : ∀ i j, |J.W i j| ≤ (M : ℤ)
  target : ∀ i, |J.t i| ≤ ((J.n * M : ℕ) : ℤ)
  split : Splits J.T J.W B
  lattice : FullGains J.T J.W d

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Signed copies via renaming, signing and one extra coordinate -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix

def SignedClosed (P : Family) : Prop :=
  ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits P T →
    ∀ s : Fin N → ℤ, (∀ i, |s i| = 1) → Fits P (signedCols T s)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Closure under arbitrary signed copies

Remove one repeated coordinate at a time. The remaining map still
hits every original column. Duplicate the chosen surviving copy at
the front and move that new copy back to the deleted position.
-/


/-! # Transferring an encoded pricing algorithm to all nearby equations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

/-- Columns forming an identity up to an overall scale. -/
def Scaled {q N : ℕ} (K : Matrix (Fin q) (Fin N) ℤ) (a : ℕ) : Prop :=
  ∃ I : Fin q → Fin N, K.submatrix id I = (a : ℤ) • 1

namespace Comparison

variable (F : Comparison)

def encoded (z : Value) (I : Box F.n) (c : Fin F.n → ℤ) : Value :=
  .pair (F.input I c) z

structure Close (E : Encoding) (D g k : ℕ) (z : Value) : Prop where
  full : LinearIndependent ℚ (overQ F.H).row
  cap : rho (rowSpace F.H) ≤ D
  order : F.L.m ≤ g
  basis : LinearIndependent ℚ (overQ F.T).row
  small : rho (rowSpace F.T) ≤ D
  near : Binary.distance (rowSpace F.H) (rowSpace F.T) ≤ k
  display : E F.n (rowSpace F.T) z

end Comparison

def DisplayPricingAt (E : Encoding) (D g k : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ (F : Comparison) (z : Value), F.Close E D g k z →
    ∀ (I : Box F.n) (c : Fin F.n → ℤ),
    let x := F.encoded z I c
    Runs q d e (cost x) x (F.optimal I c)

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# Positive circuits with nonzero value modulo a prime

The marking functional may be chosen after seeing the matrix. A bound
on the packing of circuits with nonzero value forces bounded integer
width, provided the marking row on the gain space stays nonzero modulo p.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix

variable {N h r : ℕ}

def Marked (T : Matrix (Fin h) (Fin N) ℤ) (c : Fin N → ℤ) (p : ℕ)
    (x : Fin N → ℤ) : Prop :=
  PositiveCircuit T univ x ∧ ¬ ((p : ℤ) ∣ c ⬝ᵥ x)

def NullValue (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (c : Fin N → ℤ) (M : ℕ) : Prop :=
  ∀ x : Fin N → ℤ, (∀ i, x i = 0 ∨ x i = 1) → T *ᵥ x = 0 →
    (∀ i, (M : ℤ) ∣ (W *ᵥ x) i) → c ⬝ᵥ x = 0

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# A TU lift with auxiliary trace coordinates

We need only the projection of the coupled kernel, plus the packing
conclusion when an interior point has a bounded lift relative to a word.
All tree-specific data can be supplied behind this interface.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix

variable {N h n e r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
  (E : Matrix (Fin e) (Fin n) ℤ) (π : Fin N → Fin n)

/-- Projection is an isomorphism on the real kernels. -/
structure Coupled : Prop where
  tu : E.IsTotallyUnimodular
  full : LinearIndependent ℚ (overQ E).row
  embedding : Function.Injective π
  down : ∀ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 → realMatrix T *ᵥ (x ∘ π) = 0
  up : ∀ y : Fin N → ℝ, realMatrix T *ᵥ y = 0 →
    ∃ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 ∧ x ∘ π = y
  faithful : ∀ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 → x ∘ π = 0 → x = 0

/-- The difference to the centre is in the original orientation.
Changing signs at its ones leaves the auxiliary traces unchanged. -/
def Near (z : Fin N → ℤ) (d B : ℕ) : Prop :=
  ∃ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 ∧
    InFace T univ d (x ∘ π + realGain z) ∧ ∀ j, |x j| ≤ 1 + (B : ℝ)

/-- The joint consequence of proper sum trees, TU of the coupled
system and the packing bound. Labels are residues in (ℤ/M)^r. -/
def CenteredPacking : Prop :=
  ∀ r d M p : ℕ, 0 < d → 0 < M → M < p → p.Prime →
    ∃ b : ℕ, ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ),
      0 < N → T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
      ∃ (n e : ℕ) (E : Matrix (Fin e) (Fin n) ℤ) (π : Fin N → Fin n),
        Coupled T E π ∧ ∀ z : Fin N → ℤ, (∀ i, z i = 0 ∨ z i = 1) →
          T *ᵥ z = 0 → Near T E π z d (M^r) →
          let U := Matrix.of fun i j ↦ T i j * (1 - 2 * z j)
          ∀ (W : Matrix (Fin r) (Fin N) ℤ) (c : Fin N → ℤ), NullValue U W c M →
            Packed (Marked U c p) b

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# Integral atoms of a totally unimodular kernel

An atom is a nonzero ternary kernel vector with no nonempty proper
restriction in the kernel. A conformal sum preserves each absolute
coordinate sum as well as each signed sum.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

structure Atom {n e : ℕ} (E : Matrix (Fin e) (Fin n) ℤ) (f : Fin n → ℤ) : Prop where
  ker : E *ᵥ f = 0
  nz : f ≠ 0
  unit : ∀ a, |f a| ≤ 1
  indiv : ∀ v : Fin n → ℤ, E *ᵥ v = 0 → (∀ a, v a = 0 ∨ v a = f a) → v = 0 ∨ v = f

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Interpolation of integral lifts on an arm

The original coordinates in F are binary and the pins J are fixed at
zero. Other coordinates may have arbitrary integer values. The readout
can repeat positions and may overlap either of the two sets.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

/-- An integral kernel lift with prescribed binary coordinates and pins. -/
structure ArmLift {n h : ℕ} (T : Matrix (Fin h) (Fin n) ℤ) (F J : Finset (Fin n))
    (u : Fin n → ℤ) : Prop where
  ker : T *ᵥ u = 0
  bits : ∀ i ∈ F, u i = 0 ∨ u i = 1
  pins : ∀ i ∈ J, u i = 0

/-- The point a fraction t of the way from u to v. -/
def armMix {n : ℕ} (u v : Fin n → ℤ) (t : ℝ) : Fin n → ℝ :=
  (1 - t) • realGain u + t • realGain v

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Scaling an integral right side into the unit box

After an integer dilation, every positive coordinate of the point
returned by BasicBox is at least the reciprocal of the factorial.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

/-- Dilate a small lift and extract the gap between zero and the first
positive coordinate, retaining the sum bound on the chosen set. -/
theorem BasicBox.scaled (box : (
    ∀ {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
      (A : Matrix J (Fin N) ℤ), MaxMinors A d →
      ∀ (F S : Finset (Fin N)) (x : Fin N → ℝ) (b : J → ℤ),
        On F x → (∀ i, 0 ≤ x i ∧ x i ≤ 1) → realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)) →
        ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
          realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ)) ∧ (∑ i ∈ S, y i) ≤ (∑ i ∈ S, x i) ∧
          ∀ i, ∃ t : ℤ, (d.factorial : ℝ) * y i = t)) {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
    {A : Matrix J (Fin N) ℤ} (h : MaxMinors A d)
    (F S : Finset (Fin N)) (x : Fin N → ℝ) (b : J → ℤ) (q : ℕ)
    (hx : On F x) (hb : ∀ i, 0 ≤ x i ∧ (q : ℝ) * x i ≤ 1)
    (he : realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ))) :
    ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      realMatrix A *ᵥ y = (q : ℝ) • (fun j ↦ (b j : ℝ)) ∧
      (∑ i ∈ S, y i) ≤ ∑ i ∈ S, (q : ℝ) * x i ∧
      ∀ i, y i ≠ 0 → 1 / (d.factorial : ℝ) ≤ y i := by
  have hs : On F ((q : ℝ) • x) := fun i hi ↦ by simp [hx i hi]
  have bounds (i) : 0 ≤ ((q : ℝ) • x) i ∧ ((q : ℝ) • x) i ≤ 1 :=
    ⟨mul_nonneg (Nat.cast_nonneg _) (hb i).1,(hb i).2⟩
  have cast : (fun j ↦ (((q : ℤ) • b) j : ℝ)) = (q : ℝ) • (fun j ↦ (b j : ℝ)) := by
    funext j
    simp
  obtain ⟨y,hy,hc,ha,hu,hd⟩ := box A h F S _ ((q : ℤ) • b) hs bounds
    (by rw [mulVec_smul,he,cast])
  refine ⟨y,hy,hc,ha.trans cast,hu,fun i hi ↦ ?_⟩
  have pos : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  obtain ⟨t,ht⟩ := hd i
  have hp : 0 < t := by
    exact_mod_cast (mul_pos pos (lt_of_le_of_ne (hc i).1 hi.symm)).trans_eq ht
  rw [div_le_iff₀ pos,mul_comm,ht]
  exact_mod_cast (show 1 ≤ t by omega)

/-- Halving a dilated box point gives a uniformly interior lift on its
positive support, with target multiplied by k. -/
theorem interior_of_box (box : (
    ∀ {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
      (A : Matrix J (Fin N) ℤ), MaxMinors A d →
      ∀ (F S : Finset (Fin N)) (x : Fin N → ℝ) (b : J → ℤ),
        On F x → (∀ i, 0 ≤ x i ∧ x i ≤ 1) → realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)) →
        ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
          realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ)) ∧ (∑ i ∈ S, y i) ≤ (∑ i ∈ S, x i) ∧
          ∀ i, ∃ t : ℤ, (d.factorial : ℝ) * y i = t)) {J : Type} [Fintype J] [DecidableEq J] {N d k : ℕ}
    {A : Matrix J (Fin N) ℤ} (h : MaxMinors A d)
    (F : Finset (Fin N)) (x : Fin N → ℝ) (b : J → ℤ)
    (hx : On F x) (hk : 0 < k) (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / (2 * (k : ℝ)))
    (he : realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ))) :
    ∃ (S : Finset (Fin N)) (y : Fin N → ℝ), S ⊆ F ∧ On S y ∧
      (∀ i ∈ S, 1 / (2 * (d.factorial : ℝ)) ≤ y i ∧ y i ≤ 1 / 2) ∧
      realMatrix A *ᵥ y = (k : ℝ) • (fun j ↦ (b j : ℝ)) := by
  have bounds (i) : 0 ≤ x i ∧ (↑(2*k) : ℝ) * x i ≤ 1 := by
    refine ⟨(hb i).1,?_⟩
    push_cast
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hb i).2
  obtain ⟨y,hy,hc,ha,_,gap⟩ := BasicBox.scaled box h F ∅ x b (2*k) hx bounds he
  let S := F.filter fun i ↦ y i ≠ 0
  refine ⟨S,(1/2 : ℝ) • y,filter_subset _ _,?_,?_,?_⟩
  · intro i hi
    have hz : y i = 0 := by
      by_contra hn
      exact hi (mem_filter.mpr ⟨by_contra fun h ↦ hn (hy i h),hn⟩)
    simp [hz]
  · intro i hi
    have hl := gap i (mem_filter.mp hi).2
    rw [Pi.smul_apply,smul_eq_mul]
    rw [show 1 / (2 * (d.factorial : ℝ)) = 1 / 2 * (1 / (d.factorial : ℝ)) by ring]
    constructor <;> linarith [(hc i).2]
  rw [mulVec_smul,ha,smul_smul]
  push_cast
  rw [show (1 / 2 : ℝ) * (2 * k) = k by ring]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Deleting a bounded set from a sufficiently small lift

Choose an integer dilation k so that rescaling a unit box point gives
the requested upper bound. The initial lift is small enough that even
after dilation the entire deletion set has mass strictly below 1/d!.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

private theorem restricted_sum {N c d : ℕ} {S : Finset (Fin N)}
    (hs : S.card ≤ c) {v : Fin N → ℝ}
    (hv : ∀ i, v i ≤ 1 / (((c : ℝ) + 1) * d.factorial)) :
    ∑ i ∈ S, v i < 1 / (d.factorial : ℝ) := by
  have hd : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hc : (S.card : ℝ) < (c : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hs
  calc
    _ ≤ ∑ _i ∈ S, 1 / (((c : ℝ) + 1) * d.factorial) := sum_le_sum fun i _ ↦ hv i
    _ = (S.card : ℝ) * (1 / (((c : ℝ) + 1) * d.factorial)) := by rw [sum_const,nsmul_eq_mul]
    _ < ((c : ℝ) + 1) * (1 / (((c : ℝ) + 1) * d.factorial)) :=
      mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := by field_simp

theorem smallDeletion_of_box (box : (
    ∀ {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
      (A : Matrix J (Fin N) ℤ), MaxMinors A d →
      ∀ (F S : Finset (Fin N)) (x : Fin N → ℝ) (b : J → ℤ),
        On F x → (∀ i, 0 ≤ x i ∧ x i ≤ 1) → realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)) →
        ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
          realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ)) ∧ (∑ i ∈ S, y i) ≤ (∑ i ∈ S, x i) ∧
          ∀ i, ∃ t : ℤ, (d.factorial : ℝ) * y i = t)) :
    ∀ d c : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] {N : ℕ}
        (A : Matrix J (Fin N) ℤ), MaxMinors A d →
        ∀ (F S : Finset (Fin N)), S.card ≤ c → ∀ (x : Fin N → ℝ) (b : J → ℤ),
          On F x → (∀ i, 0 ≤ x i ∧ x i ≤ δ) → realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)) →
          ∃ y : Fin N → ℝ, On (F \ S) y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ ε) ∧
            realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ)) := by
  intro d c ε hε
  obtain ⟨k,large⟩ := exists_nat_gt (1 / ε)
  have hk := (one_div_pos.mpr hε).trans large
  have small : 1 / (k : ℝ) ≤ ε :=
    (div_le_iff₀ hk).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp large).le)
  let r := 1 / (((c : ℝ) + 1) * d.factorial)
  have hd : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    refine (one_div_le_one_div_of_le zero_lt_one ?_).trans_eq one_div_one
    exact one_le_mul_of_one_le_of_one_le (by simp) hd
  refine ⟨r / k, div_pos hr hk,?_⟩
  intro J _ _ N A h F S hs x b hx hb he
  have upper (i) : (k : ℝ) * x i ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp (hb i).2
  obtain ⟨y,hy,hc,ha,hu,gap⟩ :=
    BasicBox.scaled box h F S x b k hx (fun i ↦ ⟨(hb i).1,(upper i).trans hr'⟩) he
  have total := hu.trans_lt (restricted_sum (d := d) hs upper)
  have deleted (i) (hi : i ∈ S) : y i = 0 := by
    by_contra hn
    exact total.not_ge ((gap i hn).trans (single_le_sum (fun j _ ↦ (hc j).1) hi))
  refine ⟨(1 / (k : ℝ)) • y,?_,?_,?_⟩
  · intro i hi
    have hz : y i = 0 := by
      by_cases hF : i ∈ F
      · exact deleted i (by_contra fun hs ↦ hi (mem_sdiff.mpr ⟨hF,hs⟩))
      exact hy i hF
    simp [hz]
  · intro i
    have pos := one_div_pos.mpr hk
    exact ⟨mul_nonneg pos.le (hc i).1,(mul_le_of_le_one_right pos.le (hc i).2).trans small⟩
  rw [mulVec_smul,ha,one_div,inv_smul_smul₀ hk.ne']

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # The equation instance for relaxed gain pricing

The augmented table enforces the gain congruence. Both sides of the
original box stay finite, including coordinates pinned to one.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain.RegularFactor

open Matrix IP GroupSFM GroupSFM.Machine GroupConstrainedIP

variable (J : Task) (I : Box J.n) (b : Fin J.n → ℤ) (L : Labelling.{0} J.n)

def equations : Center.Data :=
  ⟨J.h, J.n, L, ⟨J.T, J.f, fun j ↦ some (I.lower j), fun j ↦ some (I.upper j)⟩,
    PriceLP.rhs b⟩

theorem feasible (h : J.Extends L) (x : Fin J.n → ℤ) :
    (equations J I b L).problem.Feasible x ↔ J.fiber.Relaxed I J.S x := by
  change (J.T *ᵥ x = J.f ∧ Within (fun j ↦ some (I.lower j)) (fun j ↦ some (I.upper j)) x) ∧
    label L.γ x = L.r ↔ _
  rw [h.2]
  constructor
  · rintro ⟨⟨he,hl,hu⟩,ht⟩
    exact ⟨fun j ↦ ⟨hl j _ rfl,hu j _ rfl⟩,he,ht⟩
  rintro ⟨hx,he,ht⟩
  refine ⟨⟨he,?_,?_⟩,ht⟩
  · exact fun j _ e ↦ (Option.some.inj e) ▸ (hx j).1
  exact fun j _ e ↦ (Option.some.inj e) ▸ (hx j).2

private theorem objective (x : Fin J.n → ℤ) :
    evaluate (equations J I b L).problem.c x = ((b ⬝ᵥ x : ℤ) : ℚ) := by
  change evaluate (PriceLP.rhs b).val x = _
  simp [evaluate, PriceLP.rhs, Fractions.val, dotProduct, zsmul_eq_mul, mul_comm]

private theorem bounded {d : Fin J.n → ℤ}
    (h : (equations J I b L).problem.Recession d) : d = 0 := by
  funext j
  exact le_antisymm (h.2.2 j _ rfl) (h.2.1 j _ rfl)

/-- A feasible answer carries one extra flag from the equation solver.
The flag is necessarily false because each recession direction is zero. -/
theorem decode (h : J.Extends L) {out : Value}
    (ok : ∃ z, out = Value.ipAnswer z ∧ (equations J I b L).problem.Correct z) :
    ∃ (tag : Bool) (v : Value),
      out = .pair (.bit tag) (if tag then .pair (.bit false) v else v) ∧
      J.relaxed I b (.pair (.bit tag) v) := by
  obtain ⟨z,rfl,hz⟩ := ok
  cases z with
  | infeasible =>
    exact ⟨false,.bit false,rfl,Or.inl ⟨rfl, fun ⟨x,hx⟩ ↦
      hz x ((feasible J I b L h x).mpr hx)⟩⟩
  | optimal x =>
    refine ⟨true,.integerVector x,rfl,Or.inr ⟨x,rfl,(feasible J I b L h x).mp hz.1,?_⟩⟩
    intro y hy
    have le := hz.2 y ((feasible J I b L h y).mpr hy)
    have hc := (objective J I b L x).symm.trans_le (le.trans_eq (objective J I b L y))
    exact_mod_cast hc
  | unbounded x d =>
    have hd := bounded J I b L hz.2.1.1
    have hc := (objective J I b L d).symm.trans_lt hz.2.2
    rw [hd, dotProduct_zero, Int.cast_zero] at hc
    exact (lt_irrefl _ hc).elim

end GroupOptimization.DeltaModularIP.Shared.Gain.RegularFactor

end

/-! # Calling the uniform equation solver with an encoded extension

The solver's dimension bound uses only array lengths and the fixed bound
on the extended group order. All objective entries retain their full width.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain.RegularFactor

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value}

private theorem ends {E : Env Ω} {n : Ω → ℕ} {v : ∀ i, Fin (n i) → ℤ}
    (hv : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .ends (fun j ↦ some (v i j))) := by
  refine hv.len.vec fun D l j ↦ ?_
  exact (Run.yes D).both ((hv.pull l).entry j)

/-- Remove the direction flag only on the branch carrying a minimizer. -/
private theorem strip {tag : Ω → Bool} {v : Ω → Value}
    (h : Binary src (fun i ↦ .pair (.bit (tag i))
      (if tag i then .pair (.bit false) (v i) else v i))) :
    Binary src (fun i ↦ .pair (.bit (tag i)) (v i)) := by
  refine h.fst.pair ?_
  let C := fun i ↦ tag i = true
  refine Binary.split (C := C) (h.fst.congr fun i ↦ by simp [C]) ?_ ?_
  · have yes : Binary (fun i : {i // C i} ↦ src i.val)
        (fun i ↦ .pair (.bit false) (v i.val)) :=
      (h.snd.pull Subtype.val).congr fun i ↦ ite_eq_left i.property
    exact yes.snd
  exact (h.snd.pull Subtype.val).congr fun i ↦ ite_eq_right i.property

variable {J : Ω → Task} {I : ∀ i, Box (J i).n} {b : ∀ i, Fin (J i).n → ℤ}
  {L : ∀ i, Labelling.{0} (J i).n}

private theorem encode (arg : Binary src (fun i ↦ (J i).query (I i) (b i)))
    (table : Binary src (fun i ↦ (L i).input)) :
    Binary src (fun i ↦ (equations (J i) (I i) (b i) (L i)).input) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst
  have sys := arg.fst.snd.snd.snd.snd
  have hl := Binary.map seed arg.snd.fst.fst fun _ g ↦ ends g
  have hu := Binary.map seed arg.snd.fst.snd fun _ g ↦ ends g
  have obj := PriceLP.rhsAct (b := b) seed arg.snd.snd
  exact table.pair (sys.fst.pair (sys.snd.fst.pair (hl.pair (hu.pair obj))))

theorem call (arg : Binary src (fun i ↦ (J i).query (I i) (b i)))
    (table : Binary src (fun i ↦ (L i).input)) (ext : ∀ i, (J i).Extends (L i))
    {g : ℕ} (order : ∀ i, (L i).m ≤ g)
    (full : ∀ i, LinearIndependent ℚ (overQ (J i).T).row)
    (cap : ∀ i, Cap.AtMost (Cap.rowSpace (J i).T) 1) :
    Procedure src (fun i ↦ (J i).relaxed (I i) (b i)) := by
  let A := fun i ↦ equations (J i) (I i) (b i) (L i)
  have data : Act (binaryEnv src) (fun i ↦ (A i).input) :=
    encode (J := J) (I := I) (b := b) (L := L) arg table
  have rows := indexBound data.snd.fst.len
  have cols := indexBound data.snd.snd.snd.fst.len
  have dim : Time (binaryEnv src).N (fun i ↦ (A i).size) :=
    (rows.add cols).add ((Small.const g).mono order)
  obtain ⟨q,d,e,run⟩ := Pricing.uniformEquations g
  obtain ⟨out,ho,ok⟩ := subroutine data dim fun i ↦ run (A i) (full i) (cap i) (order i)
  choose tag v he hv using fun i ↦ decode (J i) (I i) (b i) (L i) (ext i) (ok i)
  exact (strip (tag := tag) (v := v) (actCongr ho he)).result hv

end GroupOptimization.DeltaModularIP.Shared.Gain.RegularFactor

end

/-! # Relaxed pricing on a regular factor

One table program and one equation program suffice for every request in
the family. The boxes and integer costs can vary independently of the table.
-/


/-! # Binary pricing with a bounded number of rows over a TU system -/

