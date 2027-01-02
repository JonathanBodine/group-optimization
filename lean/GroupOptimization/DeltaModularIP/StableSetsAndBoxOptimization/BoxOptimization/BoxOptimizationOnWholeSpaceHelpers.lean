import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ThreeTerminalsAndTheMinorSetHelpers
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open ProgramBounds (Fast Solves)

namespace boxOptimizationOnWholeSpace_aux_program

open GroupConstrainedIP.Certificates
open scoped Classical

variable {Ω Δ : Type 1} {E : Env Ω} {x y z : Ω → Value}

theorem tagged {P : Ω → Value → Prop} {A B : Ω → Value → Prop}
    (h : Fast E x)
    (shape : ∀ i, (∃ y, x i = .pair (.bit true) y ∧ A i y) ∨
      ∃ y, x i = .pair (.bit false) y ∧ B i y)
    (yes : ∀ (C : Ω → Prop) (v : Subtype C → Value), Fast (E.on C) v →
      (∀ i, A i.val (v i)) → Solves (E.on C) (fun i ↦ P i.val))
    (no : ∀ (C : Ω → Prop) (v : Subtype C → Value), Fast (E.on C) v →
      (∀ i, B i.val (v i)) → Solves (E.on C) (fun i ↦ P i.val)) : Solves E P := by
  let C := fun i ↦ ∃ y, x i = .pair (.bit true) y ∧ A i y
  have cases' (i) : ∃ y, x i = .pair (.bit (decide (C i))) y ∧
      (C i → A i y) ∧ (¬ C i → B i y) := by
    by_cases hc : C i
    · obtain ⟨y,e,a⟩ := hc
      exact ⟨y, by simpa [show C i from ⟨_,e,a⟩] using e, fun _ ↦ a, fun hn ↦ (hn ⟨_,e,a⟩).elim⟩
    · obtain ⟨y,e,b⟩ := (shape i).resolve_left hc
      exact ⟨y,by simpa [hc] using e,fun hp ↦ (hc hp).elim, fun _ ↦ b⟩
  choose y eq a b using cases'
  have out := h.congr eq
  exact Solves.branch out.fst
    (yes C _ (out.snd.on C) (fun i ↦ a _ i.2))
    (no _ _ (out.snd.on _) (fun i ↦ b _ i.2))

end boxOptimizationOnWholeSpace_aux_program

namespace boxOptimizationOnWholeSpace_aux_parts

open Shared Finset minorBoundOfSystem_aux_Proof

variable {S : TUBlocks n}

/-- A selection of blocks closed under sharing a terminal. No change of
column order is needed. Unselected parts will be fixed to zero. -/
structure Part (S : TUBlocks n) where
  block : Fin S.t → Prop
  site : Fin S.v → Prop
  agree : ∀ i u a, (S.Λ i).sign u = some a → (block i ↔ site u)

namespace Part

variable (a : Part S)

def keep (j : Fin n) := ∃ i, a.block i ∧ j ∈ S.part i

def reach (S : TUBlocks n) (u v : Fin S.v) :=
  Relation.ReflTransGen (fun x y ↦ ∃ e, S.linkGraph.Joins e x y) u v

private def cluster (S : TUBlocks n) (v : Fin S.v) := univ.filter fun u ↦ reach S u v

private theorem self (v : Fin S.v) : v ∈ cluster S v :=
  mem_filter.mpr ⟨mem_univ _,.refl⟩

def root (S : TUBlocks n) (v : Fin S.v) :=
  (cluster S v).max' ⟨v,self v⟩

theorem root_mem (v : Fin S.v) : reach S (root S v) v :=
  (mem_filter.mp (max'_mem _ _ : root S v ∈ cluster S v)).2

theorem reverse {u v : Fin S.v} (h : reach S u v) : reach S v u := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨k,hk⟩ := e
    exact Relation.ReflTransGen.head ⟨k,hk.symm⟩ ih

theorem sameRoot {u v : Fin S.v} (h : reach S u v) : root S u = root S v := by
  have sub {x y : Fin S.v} (g : reach S x y) : root S x ≤ root S y := by
    apply le_max'
    exact mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.trans (root_mem x) g⟩
  exact le_antisymm (sub h) (sub (reverse h))

def key (S : TUBlocks n) (i : Fin S.t) :=
  if h : ∃ u, ((S.Λ i).sign u).isSome then some (root S h.choose) else none

theorem key_eq {i : Fin S.t} {u : Fin S.v} {ε : ℤˣ} (hu : (S.Λ i).sign u = some ε) :
    key S i = some (root S u) := by
  have h : ∃ w, ((S.Λ i).sign w).isSome := ⟨u,by simp [hu]⟩
  rw [key,dite_eq_left h]
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp h.choose_spec
  by_cases ne : h.choose = u
  · rw [ne]
  obtain ⟨e,joins,_⟩ := minorBoundOfSystem_aux_pair hb hu ne
  exact congrArg some (sameRoot (S := S) (.single ⟨e,joins⟩))

def component (S : TUBlocks n) (k : Option (Fin S.v)) : Part S where
  block i := key S i = k
  site u := some (root S u) = k
  agree _ _ _ h := by rw [key_eq h]

open Shared.Stable

section

variable {Ω : Type 1} {E : Env Ω} {v : Ω → ℕ}
  {S : ∀ i, TUBlocks (v i)} {s : ∀ i, Fin (S i).v}

def slot (S : TUBlocks n) (k : Fin (S.v+1)) :=
  component S (finSuccEquiv _ k)

end
end Part
end boxOptimizationOnWholeSpace_aux_parts

namespace boxOptimizationOnWholeSpace_aux_reduction

open Shared GroupConstrainedIP.Certificates boxOptimizationOnWholeSpace_aux_program
  boxOptimizationOnWholeSpace_aux_parts Finset

variable {Ω : Type 1} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, TUBlocks (n i)}
  {b : Ω → Bool} {B : ∀ i, Box (n i)}

open SignedCycles

def finiteBox {n : ℕ} (B : Box n) (l u : Fin n → ℤ) : Box n :=
  {B with lower := some ∘ l, upper := some ∘ u}

end boxOptimizationOnWholeSpace_aux_reduction

namespace boxOptimizationOnWholeSpace_aux_range

open boxOptimizationOnWholeSpace_aux_program GroupConstrainedIP.Certificates

variable {Ω : Type 1} {E : Env Ω} {n k : Ω → ℕ}

def level {k : ℕ} (a : Fin k → ℤ) (p : ℕ) (i : Fin ((2*p+1)^k)) : Fin k → ℤ :=
  fun j ↦ a j - p + (finFunctionFinEquiv.symm i j).val

theorem unique {k : ℕ} (a : Fin k → ℤ) (p : ℕ) : Function.Injective (level a p) := by
  intro i j e
  apply finFunctionFinEquiv.symm.injective
  ext l
  have h := congrFun e l
  unfold level at h
  omega

theorem scalar (h : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .rat (n i)) :=
  (h.sumQ (x := fun _ _ ↦ 1) fun D _ _ ↦ Run.oneQ D).congr fun _ ↦ by simp

private theorem pow (h : SP E (fun i ↦ .idx (n i))) (g : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .rat ((n i ^ k i : ℕ) : ℚ)) :=
  (g.prodQ (x := fun i _ ↦ n i) fun _ r _ ↦ (scalar h).pull r).congr fun _ ↦ by simp

private theorem digit {a m j : Ω → ℕ} (hs : ∀ i, E.oracle i = silent)
    (ha : SP E (fun i ↦ .idx (a i))) (hm : SP E (fun i ↦ .idx (m i)))
    (hj : SP E (fun i ↦ .idx (j i))) (pos : ∀ i, 0 < m i) :
    ISP E (fun i ↦ .rat ((((a i / (m i)^j i) % m i : ℕ) : ℤ) : ℚ)) := by
  have den : SP E (fun i ↦ .rat ((m i ^ j i : ℕ) : ℤ)) :=
    (pow hm hj).congr fun _ ↦ by simp
  have num : SP E (fun i ↦ .rat (a i : ℤ)) := (scalar ha).congr fun _ ↦ by simp
  have base : SP E (fun i ↦ .rat (m i : ℤ)) := (scalar hm).congr fun _ ↦ by simp
  refine (ISP.quotientZ hs num den).share hs fun D r u ↦ ?_
  have div := ((u.both (base.pull r)).integer (r.silent hs)).divMod
    (show ∀ i, 0 < (m i : ℤ) from fun i ↦ by exact_mod_cast pos i)
  refine div.share (r.silent hs) fun F t y ↦ ?_
  exact (y.snd.congr fun i ↦ by simp [Int.natCast_emod,Int.natCast_ediv]).integer (t.silent (r.silent hs))

theorem levels {a : ∀ i, Fin (k i) → ℤ} {p : Ω → ℕ}
    (d : ℕ) (small : ∀ i, k i ≤ d) (unit : Fast E (fun _ ↦ Seed.seed true))
    (table : Fast E (fun i ↦ .integerVector (a i))) (size : Fast E (fun i ↦ .idx (p i))) :
    Fast E (fun i ↦ .vec ((2*p i+1)^k i) fun j ↦ .integerVector (level (a i) (p i) j)) := by
  refine Fast.isp unit (table.pair size) fun D hs arg ↦ ?_
  have b := ((Run.const D 2).mul arg.snd).add (Run.one D)
  have length := (pow b arg.fst.len).boundedIndex (b.powIdx d) fun i ↦
    Nat.pow_le_pow_right (Nat.succ_pos _) (small i)
  refine (length.integer hs).vec fun G r j ↦ ?_
  refine (arg.fst.len.integer hs |>.pull r (r.silent hs)).vec fun F t l ↦ ?_
  have fixed := ((arg.fst.pull (t.trans r)).entry l).subQ ((scalar arg.snd).pull (t.trans r))
  have silent := t.silent (r.silent hs)
  have value := digit silent (j.pull t) (b.pull (t.trans r)) l fun _ ↦ Nat.succ_pos _
  refine value.share silent fun _ g y ↦ ?_
  refine (((fixed.pull g).addQ y).congr fun i ↦ ?_).integer (g.silent silent)
  simp only [level,Int.cast_add,Int.cast_sub,Int.cast_natCast]
  rfl

end boxOptimizationOnWholeSpace_aux_range

namespace boxOptimizationOnWholeSpace_aux_tables

open boxOptimizationOnWholeSpace_aux_program
open private GroupConstrainedIP.rankOrderMinorsRestriction_aux_tables
  from GroupOptimization.GroupConstrainedIP.RankOrderMinorsRestriction

variable {Ω : Type 1} {E : Env Ω}

open boxOptimizationOnWholeSpace_aux_range SignedCycles Finset

/-- Physical rows and three trace rows in coordinates given by a
nonsingular physical minor. The coordinates on that minor are the
parameters themselves. -/
structure Gauge (n : ℕ) where
  r : ℕ
  M : Matrix (Fin n) (Fin r) ℤ
  F : Matrix (Fin 3) (Fin r) ℤ
  b : Fin r → Fin n
  basic : M.submatrix b id = 1
  tu : TU (M.fromRows F)
  plane : ∀ y, F *ᵥ y ∈ W

namespace Gauge

variable (U : Gauge n) (v : Fin n → ℚ) (l u : Fin n → ℤ)

def carrier (x : Fin n → ℚ) (q : Fin 3 → ℚ) :=
  ∃ y, overQ U.M *ᵥ y = x ∧ overQ U.F *ᵥ y = q

theorem cast {p r : ℕ} (M : Matrix (Fin p) (Fin r) ℤ) (z : Fin r → ℤ) :
    overQ M *ᵥ intVec ℚ z = intVec ℚ (M *ᵥ z) := by
  funext j
  exact ((Int.castRingHom ℚ).map_mulVec M z j).symm

end Gauge

/-- A three-coordinate presentation before pivoting. The columns are
physical coordinates followed by the three coordinates of the trace. -/
structure Form (n : ℕ) where
  r : ℕ
  A : Matrix (Fin r) (Fin (n+3)) ℤ
  tu : TU A
  determined : ∀ x, ((overQ A)ᵀ *ᵥ x) ∘ Fin.castAdd 3 = (0 : Fin n → ℚ) →
    (overQ A)ᵀ *ᵥ x = 0
  zeroSum : ∀ x ∈ row A, x (Fin.natAdd n 0) + x (Fin.natAdd n 1) + x (Fin.natAdd n 2) = 0

namespace Form

open GroupConstrainedIP findingSeparation_aux_search

variable (V : Form n)

def physical := V.A.submatrix id (Fin.castAdd 3)

private theorem rank : (overQ V.A).rank = (overQ V.physical).rank := by
  have ker : LinearMap.ker (overQ V.A)ᵀ.mulVecLin =
      LinearMap.ker (overQ V.physical)ᵀ.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker,mulVecLin_apply]
    exact ⟨fun h ↦ funext fun i ↦ congrFun h (Fin.castAdd 3 i),V.determined x⟩
  rw [← rank_transpose,← rank_transpose (overQ V.physical), Matrix.rank,Matrix.rank]
  have h := (overQ V.A)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [ker] at h
  exact Nat.add_right_cancel (h.trans (overQ V.physical)ᵀ.mulVecLin.finrank_range_add_finrank_ker.symm)

def pivot := Resign.indices V.physical

def chart : findingSeparation_aux_search.Chart V.A (overQ V.physical).rank :=
  ⟨Fin.castAdd 3 ∘ V.pivot,Resign.indices_basis V.physical,V.rank⟩

def R := Pivots.normalized V.chart

theorem rows : row V.R = row V.A := by
  have ker : kernel V.R = kernel V.A := by
    ext x
    exact (Pivots.representingSeparation_aux_kernel V.chart ℚ V.tu x).symm
  have eq {k : ℕ} (A : Matrix (Fin k) (Fin (n+3)) ℤ) : row A = dual (kernel A) :=
    (Shared.Binary.dual_dual (row A)).symm.trans
      (congrArg dual (Shared.Cap.dual_rowSpace A))
  rw [eq,eq V.A,ker]

def gauge : Gauge n where
  r := (overQ V.physical).rank
  M := V.Rᵀ.submatrix (Fin.castAdd 3) id
  F := V.Rᵀ.submatrix (Fin.natAdd n) id
  b := V.pivot
  basic := by
    have e : V.R.submatrix id (Fin.castAdd 3 ∘ V.pivot) = 1 :=
      Pivots.representingSeparation_aux_picked V.chart V.tu
    exact (congrArg Matrix.transpose e).trans transpose_one
  tu := by
    have e : (V.Rᵀ.submatrix (Fin.castAdd 3) id).fromRows
        (V.Rᵀ.submatrix (Fin.natAdd n) id) =
        V.Rᵀ.submatrix (Sum.elim (Fin.castAdd 3) (Fin.natAdd n)) id := by
      ext (i|i) j <;> rfl
    rw [e]
    exact (Pivots.representingSeparation_aux_tu V.chart V.tu).transpose.submatrix _ _
  plane := by
    intro y
    have e : intVec ℚ (V.Rᵀ *ᵥ y) ∈ row V.A := by
      rw [← V.rows,row,← range_vecMulLinear,← mulVecLin_transpose,← Gauge.cast]
      exact ⟨intVec ℚ y,rfl⟩
    have z := V.zeroSum _ e
    change (V.Rᵀ *ᵥ y) (Fin.natAdd n 0) + (V.Rᵀ *ᵥ y) (Fin.natAdd n 1) +
      (V.Rᵀ *ᵥ y) (Fin.natAdd n 2) = 0
    unfold intVec at z
    exact_mod_cast z

end Form

namespace Padding

/-- A scalar trace is extended by its opposite and zero. The single
placeholder of an empty kernel list already vanishes. -/
def triple {R : Type} [Zero R] [Neg R] (x : Fin k → R) (i : Fin 3) : R :=
  if h : i.val < k then x ⟨i.val,h⟩
  else if h : k = 1 ∧ i.val = 1 then -x ⟨0,by omega⟩ else 0

private theorem triple_zero (k : ℕ) : triple (0 : Fin k → ℚ) = 0 := by
  ext i
  simp [triple]

variable {E : Type} (e : Fin n ≃ E) (B : PairBasis E k)

def mat : Matrix (Fin B.rows) (Fin (n+3)) ℤ :=
  Matrix.of fun i ↦ Fin.append (fun j ↦ B.matrix i (.inl (e j)))
    (triple fun j ↦ B.matrix i (.inr j))

private theorem tu (h : TU B.matrix) : TU (mat e B) := by
  let C := B.matrix.fromCols (0 : Matrix (Fin B.rows) Unit ℤ)
  have ht : TU C := (fromCols_replicateCol0_isTotallyUnimodular_iff B.matrix).mpr h
  have get (j : Fin (n+3)) : ∃ (v : (E ⊕ Fin k) ⊕ Unit) (s : ℤˣ), ∀ i,
      mat e B i j = C i v * (s : ℤ) := by
    induction j using Fin.addCases with
    | left j => exact ⟨.inl (.inl (e j)),1,fun i ↦ by simp [mat,C]⟩
    | right j =>
      by_cases hj : j.val < k
      · exact ⟨.inl (.inr ⟨j.val,hj⟩),1,fun i ↦ by simp [mat,C,triple,hj]⟩
      by_cases h1 : k = 1 ∧ j.val = 1
      · exact ⟨.inl (.inr ⟨0,by omega⟩),-1,fun i ↦ by simp [mat,C,triple,h1]⟩
      exact ⟨.inr (),1,fun i ↦ by simp [mat,C,triple,hj,h1]⟩
  choose f s eq using get
  have e' : mat e B = Matrix.of fun i j ↦ ((1 : ℤˣ) : ℤ) * C i (f j) * (s j : ℤ) := by
    ext i j
    simpa using eq j i
  rw [e']
  exact Polyhedra.tu_signs (ht.submatrix id f) (fun _ ↦ 1) s

private def expand (x : E ⊕ Fin k → ℚ) : Fin (n+3) → ℚ :=
  Fin.append (x ∘ Sum.inl ∘ e) (triple (x ∘ Sum.inr))

private theorem mul (y : Fin B.rows → ℚ) :
    (overQ (mat e B))ᵀ *ᵥ y = expand e ((overQ B.matrix)ᵀ *ᵥ y) := by
  funext j
  induction j using Fin.addCases with
  | left j => simp [expand,mat,mulVec,overQ]
  | right j =>
    by_cases hj : j.val < k
    · simp [expand,mat,mulVec,overQ,triple,hj]
    by_cases h1 : k = 1 ∧ j.val = 1
    · simp [expand,mat,mulVec,overQ,triple,h1,dotProduct,neg_mul,sum_neg_distrib]
    simp [expand,mat,mulVec,overQ,triple,hj,h1,dotProduct]

theorem pairs {P : (E → ℚ) → (Fin k → ℚ) → Prop} (h : B.Describes P)
    (v : Fin (n+3) → ℚ) :
    v ∈ row (mat e B) ↔ ∃ x t, P x t ∧ v = Fin.append (x ∘ e) (triple t) := by
  rw [threeTerminalsAndTheMinorSet_aux_charts.row_exists]
  constructor
  · rintro ⟨y,rfl⟩
    let w := (overQ B.matrix)ᵀ *ᵥ y
    refine ⟨w ∘ Sum.inl,w ∘ Sum.inr,(h.2.2 _ _).mp ?_,mul e B y⟩
    rw [threeTerminalsAndTheMinorSet_aux_charts.row_exists]
    exact ⟨y,by ext (i|i) <;> rfl⟩
  rintro ⟨x,t,good,rfl⟩
  obtain ⟨y,eq⟩ := (threeTerminalsAndTheMinorSet_aux_charts.row_exists _ _).mp ((h.2.2 x t).mpr good)
  exact ⟨y,by rw [mul,← eq]; rfl⟩

def form {P : (E → ℚ) → (Fin k → ℚ) → Prop} (h : B.Describes P)
    (det : ∀ t, P 0 t → t = 0)
    (plane : ∀ x t, P x t → triple t 0 + triple t 1 + triple t 2 = 0) : Form n where
  r := B.rows
  A := mat e B
  tu := tu e B h.1
  determined y zero := by
    obtain ⟨x,t,ok,eq⟩ := (pairs e B h _).mp
      ((threeTerminalsAndTheMinorSet_aux_charts.row_exists _ _).mpr ⟨y,rfl⟩)
    have ex : x = 0 := by
      funext j
      obtain ⟨j,rfl⟩ := e.surjective j
      rw [eq] at zero
      simpa using congrFun zero j
    subst x
    rw [eq,det t ok,triple_zero]
    funext i
    induction i using Fin.addCases <;> simp
  zeroSum x hx := by
    obtain ⟨v,t,ok,rfl⟩ := (pairs e B h _).mp hx
    simpa only [Fin.append_right] using plane v t ok

private theorem kernelPlane {r : ℕ} (z : Fin r → ℚ) (h : r ≤ 2) :
    let t := (Fin.snoc z 0 - Fin.cons 0 z : Fin (r+1) → ℚ)
    triple t 0 + triple t 1 + triple t 2 = 0 := by
  interval_cases r
  · change (0 - 0 : ℚ) + -(0 - 0) + 0 = 0
    ring
  · change (z 0 - 0) + (0 - z 0) + 0 = 0
    ring
  · change (z 0 - 0) + (z 1 - z 0) + (0 - z 1) = 0
    ring

private theorem rowPlane {v : ℕ} (B : BlockChart v E) (z : Fin B.r → ℚ) (h : B.r ≤ 2) :
    triple (B.rowTrace z) 0 + triple (B.rowTrace z) 1 + triple (B.rowTrace z) 2 = 0 := by
  obtain ⟨_,_,_,r,_,_⟩ := B
  dsimp at h z ⊢
  interval_cases r <;> simp [triple,BlockChart.rowTrace,Fin.sum_univ_two]

private theorem rowZero {v : ℕ} (B : BlockChart v E) [Fintype E]
    (ind : LinearIndependent ℚ (overQ (B.T.fromRows B.A)).row)
    (z : Fin B.r → ℚ) (hz : B.RowAt 0 z) : B.rowTrace z = 0 := by
  obtain ⟨a,ea⟩ := hz
  have inj := mulVec_injective_iff.mpr
    (show LinearIndependent ℚ ((overQ (B.T.fromRows B.A))ᵀ).col from ind)
  have e : Sum.elim a z = (0 : Fin B.p ⊕ Fin B.r → ℚ) := by
    apply inj
    rw [mulVec_zero]
    have eq : (overQ (B.T.fromRows B.A))ᵀ = (overQ B.T)ᵀ.fromCols (overQ B.A)ᵀ := by
      ext i (j|j) <;> rfl
    rw [eq,fromCols_mulVec_sumElim,← ea]
  have ez : z = 0 := funext fun i ↦ congrFun e (.inr i)
  subst z
  ext i
  simp [BlockChart.rowTrace]

variable {S : TUBlocks n} {j : Fin S.t} {D : Description S j}

def numbering (S : TUBlocks n) (j : Fin S.t) :=
  ((S.part j).orderIsoOfFin rfl).toEquiv

def block (hd : D.Valid) (b : Bool) : Form (S.part j).card :=
  if b then
    form (numbering S j) D.K hd.2.2.1
      (by
        rintro t ⟨_,rfl⟩
        simp only [BlockChart.kernelTrace,mulVec_zero]
        funext i
        induction i using Fin.cases with
        | zero => by_cases h : 0 < D.B.r <;> simp [Fin.snoc,h]
        | succ i => simp [Fin.snoc,Fin.cons])
      (fun x t h ↦ by rw [h.2]; exact kernelPlane _ hd.1.1)
  else
    form (numbering S j) D.R hd.2.2.2
      (by
        rintro t ⟨z,eq,rfl⟩
        exact rowZero D.B hd.1.2.2.2.2.2 z eq)
      (by
        rintro x t ⟨z,_,rfl⟩
        exact rowPlane D.B z hd.1.1)

end Padding

def Scaled (d : ℕ) (x : Fin n → ℚ) :=
  ∃ a, intVec ℚ a = (d : ℚ) • x

structure Offers (L : GroupSFM.Labelling.{0} n) where
  α : Fin 3 → ℚ
  radius : ℕ
  C : TraceTable L.G
  x : Fin C.size → Fin n → ℤ

namespace Offers

variable {L : GroupSFM.Labelling.{0} n} (O : Offers L)

def matchesBlock (U : Gauge n) (d : ℕ) (v : Fin n → ℚ) (l u p : Fin n → ℤ) : Prop :=
  Scaled d O.α ∧ IntegralCosts O.C ∧ O.C.Exchange ∧
    (∀ i j, |(O.C.entry i).q j| ≤ (O.radius : ℤ)) ∧
    (∀ i, let x := O.x i
          let e := O.C.entry i
          x ∈ Set.Icc l u ∧ label L x = e.h ∧ e.c = -((p ⬝ᵥ x : ℤ) : ℚ) ∧
            U.carrier (intVec ℚ x - v) (O.α + intVec ℚ e.q)) ∧
    ∀ x q, x ∈ Set.Icc l u → U.carrier (intVec ℚ x - v) q →
      ∃ i, let e := O.C.entry i
           q = O.α + intVec ℚ e.q ∧ label L x = e.h ∧ e.c ≤ -((p ⬝ᵥ x : ℤ) : ℚ)

end Offers
open boxOptimizationOnWholeSpace_aux_parts boxOptimizationOnWholeSpace_aux_reduction
open GroupConstrainedIP.Certificates

/-- The coordinates of a block in the order used for its two local bases. -/
def coord (S : TUBlocks n) (j : Fin S.t) : Fin (S.part j).card → Fin n :=
  fun a ↦ (Padding.numbering S j a).val

/-- Adding the ground for the purpose of computing components preserves
both the links and the two spaces. No ground is inserted in the charts. -/
def grounded (S : TUBlocks n) : TUBlocks n :=
  {S with Λ := fun j ↦ {S.Λ j with grounded := true}}

/-- A finite box with the inactive blocks fixed at the origin. -/
structure Region where
  n : ℕ
  S : TUBlocks n
  D : ∀ j, Description S j
  sys : System S
  charts : Charts S D
  slot : Fin (S.v+1)
  b : Bool
  B : Box n
  l : Fin n → ℤ
  u : Fin n → ℤ
  w : ℕ
  small : ∀ j, u j - l j ≤ (w : ℤ)
  frozen : ∀ k, ¬(Part.slot (grounded S) slot).keep k →
    B.y₀.val k = 0 ∧ l k = 0 ∧ u k = 0

namespace Region

variable (R : Region)

def part := Part.slot (grounded R.S) R.slot

abbrev idx := Fin R.S.t

abbrev len (j : R.idx) := (R.S.part j).card

def U (j : R.idx) := (Padding.block (R.charts.2.1 j) R.b).gauge

def here (j : R.idx) {A : Type} (x : Fin R.n → A) := x ∘ coord R.S j

def L (j : R.idx) : GroupSFM.Labelling.{0} (R.len j) :=
  ⟨R.B.labels.m,R.B.labels.G,R.B.labels.add,R.B.labels.e,R.here j R.B.labels.γ,R.B.labels.r⟩

def good (j : R.idx) (O : Offers (R.L j)) :=
  O.matchesBlock (R.U j) (factor R.B.y₀) (R.here j R.B.y₀.val)
    (R.here j R.l) (R.here j R.u) (R.here j R.B.profit)

end Region

structure Catalog where
  R : Region
  O : ∀ j, Offers (R.L j)
  valid : ∀ j, R.good j (O j)

/-- A finite box cannot have an improving direction. -/
theorem bounded (B : Box n) (L : RationalSpace (Fin n))
    (l u : Fin n → ℤ) (sub : ∀ y, B.Feasible L y → y ∈ Set.Icc l u)
    (x w : Fin n → ℤ) (hw : B.Improving L x w) : False := by
  let points : ℕ → Set.Icc l u := fun j ↦ ⟨x + j • w, sub _ (hw.2.2.2 j)⟩
  apply not_injective_infinite_finite points
  intro i j h
  have eq := congrArg (fun y : Set.Icc l u ↦ B.profit ⬝ᵥ y.val) h
  change B.profit ⬝ᵥ (x + i • w) = B.profit ⬝ᵥ (x + j • w) at eq
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, add_right_inj,
    nsmul_eq_mul, nsmul_eq_mul] at eq
  exact Int.ofNat_injective (mul_right_cancel₀ hw.2.1.ne' eq)

theorem finiteAnswer {n : Ω → ℕ} {l u : ∀ i, Fin (n i) → ℤ}
    {B : ∀ i, Box (n i)} {L : ∀ i, RationalSpace (Fin (n i))}
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (h : Solves E (fun i ↦ Returns ((finiteBox (B i) (l i) (u i)).Correct (L i)))) :
    Solves E (fun i ↦ MaxReply {x | (finiteBox (B i) (l i) (u i)).Feasible (L i) x} (B i).profit) := by
  obtain ⟨out,ho,ok⟩ := h
  let box := fun i ↦ finiteBox (B i) (l i) (u i)
  let Y := fun i ↦ {x | (box i).Feasible (L i) x}
  refine tagged (A := fun i v ↦ ∃ x ∈ Y i, v = .pair (.bit false) (.integerVector x) ∧
      ∀ y ∈ Y i, (B i).profit ⬝ᵥ y ≤ (B i).profit ⬝ᵥ x)
    (B := fun i v ↦ Y i = ∅ ∧ v = .bit false) ho ?_ ?_ ?_
  · intro i
    obtain ⟨a,eq,corr⟩ := ok i
    cases a with
    | infeasible => exact .inr ⟨_,eq,Set.eq_empty_of_forall_notMem corr,rfl⟩
    | optimal x => exact .inl ⟨_,eq,x,corr.1,rfl,corr.2⟩
    | unbounded x w =>
      exact (bounded (box i) _ (l i) (u i)
        (fun y hy ↦ ⟨fun j ↦ hy.2.1.1 j _ rfl,fun j ↦ hy.2.1.2 j _ rfl⟩) x w corr.2).elim
  · intro C v hv hv'
    choose x hx eq best using hv'
    have yes := Fast.sp (unit.on C) hv fun D _ ↦ Run.yes D
    exact ⟨_,yes.pair (hv.congr eq).snd,fun i ↦ .inr ⟨_,hx i,rfl,best i⟩⟩
  · intro C v hv hv'
    have no := hv.congr (fun i ↦ (hv' i).2)
    exact ⟨_,no.pair no,fun i ↦ .inl ⟨(hv' i).1,rfl⟩⟩

namespace Terminal

abbrev End (v : ℕ) := Option (Fin v × ℤˣ)

def vec : End n → Fin n → ℤ
  | none => 0
  | some (u,ε) => signedUnit u ε

def read (z : Fin n → ℤ) : End n :=
  if h : ∃ e : End n, vec e = z then h.choose else none

variable (R : Region) (j : R.idx)

/-- Kernel order with a zero in each unused slot. -/
def raw (i : Fin 3) :=
  if h : i.val < (R.D j).B.r+1 then (R.D j).B.a ⟨i.val,h⟩ else 0

def col (i : Fin 3) : Fin R.S.v → ℤ :=
  if R.part.block j then raw R j i else 0

def y : Placement R.S.v := fun i ↦ read (col R j i)

end Terminal

namespace Potential

open Terminal

def pos (r : ℕ) : Fin 3 → Fin 3 :=
  if r = 2 then ![1,2,0] else ![if r = 0 then 0 else 1,0,0]

def ports (R : Region) (j : R.idx) : Placement R.S.v :=
  y R j ∘ pos (R.D j).B.r

def readQ (e : End n) (φ : Fin n → ℚ) := intVec ℚ (Terminal.vec e) ⬝ᵥ φ

def unary (n : ℕ) := Matrix.of (Fin.append
  (1 : Matrix (Fin n) (Fin n) ℤ).row (-(1 : Matrix (Fin n) (Fin n) ℤ)).row)

theorem unit_row (i : Fin (n+n)) :
    ∃ k : Fin n, ∀ j, |unary n i j| = if k = j then 1 else 0 := by
  induction i using Fin.addCases with
  | left i => exact ⟨i, fun j ↦ by simp [unary,Matrix.one_apply,apply_ite abs]⟩
  | right i =>
    refine ⟨i,fun j ↦ ?_⟩
    rw [unary,Matrix.of_apply,Fin.append_right]
    simp [Matrix.one_apply,apply_ite abs]

def bounds (n : ℕ) (b : ℤ) : Readings n (n+n) where
  A := unary n
  isReading i := by
    obtain ⟨k,h⟩ := unit_row i
    refine ⟨fun j ↦ ?_,?_⟩
    · rw [h]; split <;> simp
    have eq : Function.support (unary n i) = {k} := by
      ext j
      rw [Function.mem_support,Set.mem_singleton_iff,← abs_ne_zero,h]
      by_cases e : k = j <;> simp [e,eq_comm]
    simp [eq]
  upper _ := b
  lower _ := none

variable (A : Catalog) (b : ℤ) {d : A.R.idx → Triple} (hd : ∀ j, d j ∈ W)

namespace Tree

open Shared.Stable RationalTape
open private height height_add from GroupOptimization.Computation.RationalSize

/-- A potential is represented along a tree by its root coefficient and offset.
Zero as first coordinate marks a vertex not yet reached. -/
abbrev Pair := ℤ × ℚ

abbrev State (n : ℕ) := Fin n → Pair

def take (f : Fin n → Pair) : Pair :=
  if h : ∃ i, (f i).1 ≠ 0 then f (pick h) else 0

def sigma (s : State n) : Fin n → ℤ := fun v ↦ (s v).1

def offset (s : State n) : Fin n → ℚ := fun v ↦ (s v).2

def signed (p : End n) (x : Fin n → ℤ) :=
  match p with
  | none => (0 : ℤ)
  | some (v,a) => (a : ℤ) * x v

def base (x : Fin 3 → ℚ) : Fin 3 → ℚ := ![x 1,0,-x 2]

variable (A : Catalog)

abbrev V (A : Catalog) := Fin A.R.S.v

def proposal (s : State A.R.S.v) (v : V A) (j : A.R.idx) (i k : Fin 3) : Pair :=
  let p := ports A.R j
  let a := Terminal.vec (p i) v
  (a * signed (p k) (sigma s),
    (a : ℚ) * (readQ (p k) (offset s) + (base (A.O j).α i - base (A.O j).α k)))

def step (s : State A.R.S.v) (v : V A) : Pair :=
  if (s v).1 ≠ 0 then s v else take fun j ↦ take fun i ↦ take (proposal A s v j i)

def startAt (v : V A) : Pair :=
  if Part.root (grounded A.R.S) v = v then (1,0) else 0

def grow : ℕ → State A.R.S.v
  | 0 => startAt A
  | l+1 => step A (grow l)

end Tree
end Potential
end boxOptimizationOnWholeSpace_aux_tables
end GroupOptimization.DeltaModularIP.StableBox
end
