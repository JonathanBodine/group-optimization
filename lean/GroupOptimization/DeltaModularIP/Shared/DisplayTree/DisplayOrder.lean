import Challenges.GroupConstrainedIP.TreeEncoding
import GroupOptimization.DeltaModularIP.Shared.Packing.MarkedTypes
import GroupOptimization.DeltaModularIP.Shared.Pivot.Encoding
import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularRelation

/-! # A decreasing budget for cuts in a rational space and its binary comparison -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

variable {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ))
    (W : Submodule (ZMod 2) (ι → ZMod 2))

def score := 2 * rho L + codimSum (modTwo L) W

def exactSide (L : Submodule ℚ (ι → ℚ)) (W : Submodule (ZMod 2) (ι → ZMod 2)) :=
  rho L = 1 ∧ modTwo L = W

def clean (X : Set ι) :=
  exactSide (project L X) (project W X) ∧ exactSide (sectionSpace L X) (sectionSpace W X)

def slice {K : Type} [Field K] (U : Submodule K (ι → K)) (X : Set ι) (pin : Bool) :=
  if pin then sectionSpace U X else project U X

def fallback (X : Set ι) (pin : Bool) :=
  if pin then ¬ exactSide (project L Xᶜ) (project W Xᶜ)
  else ¬ exactSide (sectionSpace L Xᶜ) (sectionSpace W Xᶜ)

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Paying for saturation at a cut from the normalized cap -/

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Module Binary Saturation Cap
open scoped Classical

private theorem cost_zero {ι : Type} [Fintype ι] {U V : Submodule (ZMod 2) (ι → ZMod 2)}
    (h : codimSum U V = 0) : U = V :=
  (distance_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero ((distance_le_codimSum _ _).trans_eq h))

private theorem decrease {ι κ : Type} [Fintype ι] [Fintype κ]
    {A : Submodule ℚ (ι → ℚ)} {B : Submodule ℚ (κ → ℚ)}
    {U V : Submodule (ZMod 2) (ι → ZMod 2)} {W Z : Submodule (ZMod 2) (κ → ZMod 2)}
    {d r c : ℕ} (cap : 2 ^ d * rho B * rho A ≤ r)
    (cut : codimSum U V + codimSum W Z ≤ c)
    (left : codimSum (modTwo A) U = d) (right : codimSum (modTwo B) W = d)
    (bad : ¬ exactSide B Z) : score A V < 2*r + c := by
  have pay : d + rho B ≤ 2 ^ d * rho B := by
    have mul := Nat.mul_le_mul_right (rho B) (show d + 1 ≤ 2 ^ d from Nat.lt_two_pow_self)
    rw [Nat.succ_mul] at mul
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right d (rho_pos B)) _).trans mul
  have budget : d + (rho B - 1) + rho A ≤ r := by
    have := rho_pos B
    have add : d + (rho B - 1) + 1 ≤ 2 ^ d * rho B := by omega
    have mul := (Nat.mul_le_mul_right (rho A) add).trans cap
    rw [Nat.succ_mul] at mul
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (rho_pos A)) _).trans mul
  have near := codimSum_triangle (modTwo A) U V
  unfold score
  by_contra! h
  have := rho_pos B
  exact bad ⟨by omega,(cost_zero (show codimSum (modTwo B) W = 0 by omega)).trans
    (cost_zero (show codimSum W Z = 0 by omega))⟩

private theorem both {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ))
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) :
    (¬ exactSide (project L Xᶜ) (project W Xᶜ) →
      score (sectionSpace L X) (sectionSpace W X) < score L W) ∧
    (¬ exactSide (sectionSpace L X) (sectionSpace W X) →
      score (project L Xᶜ) (project W Xᶜ) < score L W) := by
  have cap := rank_loss_pow_mul_rho_project_mul_section_le L X
  have cut := codimSum_section_project_le (modTwo L) W X
  have sec : codimSum (modTwo (sectionSpace L X)) (sectionSpace (modTwo L) X) =
      finrank ℚ (project L Xᶜ) - finrank (ZMod 2) (project (modTwo L) Xᶜ) := by
    rw [codimSum_of_le (modTwo_sectionSpace_le L X),finrank_modTwo,
      sectionSpace_gain_eq_project_loss]
  have proj : codimSum (modTwo (project L Xᶜ)) (project (modTwo L) Xᶜ) =
      finrank ℚ (project L Xᶜ) - finrank (ZMod 2) (project (modTwo L) Xᶜ) := by
    rw [codimSum_comm,codimSum_of_le (project_modTwo_le L Xᶜ),finrank_modTwo]
  constructor
  · exact decrease cap cut sec proj
  rw [mul_right_comm] at cap
  rw [add_comm] at cut
  exact decrease cap cut proj sec

private theorem project_score {ι : Type} (L : Submodule ℚ (ι → ℚ))
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (X Y : Set ι) [h : Fintype X] {k : Fintype Y}
    (e : X = Y) : score (project L X) (project W X) = @score Y k (project L Y) (project W Y) := by
  subst Y
  rw [Subsingleton.elim h k]

private theorem exact_change {ι : Type} {h k : Fintype ι}
    {L : Submodule ℚ (ι → ℚ)} {W : Submodule (ZMod 2) (ι → ZMod 2)} :
    @exactSide ι h L W → @exactSide ι k L W := by
  rw [Subsingleton.elim h k]
  exact id

theorem drop :
    open Finset Matrix Function in
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ))
      (W : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) (pin : Bool),
      fallback L W X pin → score (slice L X pin) (slice W X pin) < score L W := by
  intro ι _ L W X pin
  cases pin
  · intro bad
    simp only [fallback,Bool.false_eq_true,ite_false] at bad
    have h := (both L W Xᶜ).2 (fun h ↦ bad (exact_change h))
    refine Eq.trans_lt ?_ h
    exact project_score L W X Xᶜᶜ (compl_compl X).symm
  exact (both L W X).1

theorem widthBound :
    open Finset Matrix Function in
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ))
      (W : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι),
      cutOrder L X ≤ cutOrder W X + 2 * score L W := by
  intro ι _ L W X
  have left := rank_loss_le_log_rho L X
  have right := rank_loss_le_log_rho L Xᶜ
  have log := Nat.log_le_self 2 (rho L)
  have rat := cutOrder_add_finrank L X
  have bin := cutOrder_add_finrank (modTwo L) X
  rw [finrank_modTwo] at bin
  have near := cutOrder_le_add_two_mul_distance (modTwo L) W X
  have := distance_le_codimSum (modTwo L) W
  unfold score
  omega

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

/-! # A signed display of a binary kernel -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Matrix GroupSFM.Machine GroupConstrainedIP

def Model {r n b k : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) (S : SignedTree n b k) : Prop :=
  S.Valid ∧ BinaryTree S ∧
    ∀ z, BinaryProjection S z ↔ A.map (Int.castRingHom (ZMod 2)) *ᵥ z = 0

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Retaining binary marker surjectivity in the signed decomposition -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open private signedDecomposition_aux_run signedDecomposition_aux_call
  signedDecomposition_aux_classifyProof signedDecomposition_aux_simpleTestProof
  signedDecomposition_aux_criteriaProof signedDecomposition_aux_structureProof
  signedDecomposition_aux_spliceProof signedDecomposition_aux_realize
  signedDecomposition_aux_order signedDecomposition_aux_orderedTree
  signedDecomposition_aux_orderProgram signedDecomposition_aux_compute
  from GroupOptimization.GroupConstrainedIP.SignedDecomposition

private structure Task where
  r : ℕ
  n : ℕ
  A : Matrix (Fin r) (Fin n) ℤ
  pos : 1 ≤ n
  tu : A.IsTotallyUnimodular

private def dim (i : Task) := i.r + i.n
private def data (i : Task) := Value.pair (.idx i.n) (.integerMatrix i.A)
private def src (i : Task) := Value.pair (Seed.seed true) (data i)

private theorem fits : Seed.Integral.Fits dim (fun _ _ ↦ True) src := by
  have hr : Time dim Task.r := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time dim Task.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have mat := ((hr.mul ((hn.add hn).add (.const 1))).add hr).add (.const 1)
  constructor
  · change Time dim (fun i ↦ (Value.pair (Seed.seed true)
      (.pair (.idx i.n) (.mat (overQ i.A)))).words)
    simp only [Value.words, Value.mat_words]
    exact ((Small.const (Seed.seed true).words).add
      (((hn.add (.const 1)).add mat).add (.const 1))).add (.const 1)
  refine (Small.const (Seed.seed true).width).max ((Small.const 4).mono fun i ↦
    max_le (Nat.zero_le _) (Value.mat_width (A := overQ i.A) fun u v ↦ ?_))
  obtain ⟨a,e⟩ := i.tu.apply u v
  change RationalTape.ratSize (i.A u v : ℚ) ≤ 4
  rw [← e]
  cases a <;> decide

/-- Stop after ordering the displays, before the final signing of the original labels. -/
theorem build :
    ∃ (q : ICode) (d e C : ℕ), ∀ (r n : ℕ) (A : Matrix (Fin r) (Fin n) ℤ),
      1 ≤ n → A.IsTotallyUnimodular →
      Runs q d e (r+n) (.pair (.pair (.idx 1) (.rat 1)) (.pair (.idx n) (.integerMatrix A)))
        fun v ↦ ∃ (b k : ℕ) (S : SignedTree n b k),
          b ≤ C*n ∧ (∑ u, S.cols u) ≤ C*n ∧ Model A S ∧ v = S.encode := by
  have seed : signedDecomposition_aux_run dim src (fun _ ↦ Seed.seed true) := ⟨_,fits.first⟩
  have arg : signedDecomposition_aux_run dim src data := ⟨_,fits.second⟩
  have cols : signedDecomposition_aux_run dim src (fun i ↦ .idx i.n) :=
    ⟨_,fits.second.comp fits.second.out.first⟩
  obtain ⟨q,d,e,C,h⟩ := binaryDecomposition
  obtain ⟨out,hr,spec⟩ := signedDecomposition_aux_call arg (Small.base (N := dim))
    (fun i ↦ h _ _ i.A i.pos i.tu)
  choose b k S eq hb hs _ bin pieces hp using spec
  rw [funext eq] at hr
  obtain ⟨L,realize⟩ := signedDecomposition_aux_realize
    ⟨signedDecomposition_aux_classifyProof (signedDecomposition_aux_simpleTestProof
      (signedDecomposition_aux_criteriaProof signedDecomposition_aux_structureProof)),
      signedDecomposition_aux_spliceProof⟩
  obtain ⟨c,l,T,ht,hT⟩ := realize S seed cols hr bin pieces
  have ord := fun i ↦ signedDecomposition_aux_orderedTree (hT i).2.2.2.1 (hT i).2.2.1
  have run : signedDecomposition_aux_run dim src
      (fun i ↦ (signedDecomposition_aux_order (T i)).encode) :=
    signedDecomposition_aux_compute seed ht fun _ a ↦ signedDecomposition_aux_orderProgram a
  obtain ⟨prog,t,exec,time,bits⟩ := run
  obtain ⟨a,ha⟩ := time.bound
  obtain ⟨w,hw⟩ := Time.bound bits
  refine ⟨prog,a,w,L*C,?_⟩
  intro r n A pos tu
  let i : Task := ⟨r,n,A,pos,tu⟩
  refine ⟨t i,_,exec i,(Seed.Integral.noCalls (exec i)).1,?_,?_,
    c i,l i,signedDecomposition_aux_order (T i),?_,?_,?_,rfl⟩
  · rw [one_mul]
    exact ha i
  · rw [one_mul]
    exact (hw i).trans (Nat.pow_le_pow_left (by unfold dim; dsimp [i]; omega) w)
  · rw [Nat.mul_assoc]
    exact (hT i).1.trans (Nat.mul_le_mul_left L (hb i))
  · rw [Nat.mul_assoc]
    exact (hT i).2.1.trans (Nat.mul_le_mul_left L (hs i))
  exact ⟨(ord i).1,(ord i).2.1,fun z ↦
    ((ord i).2.2 z).trans (((hT i).2.2.2.2 z).trans (hp i z))⟩

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # The order of each branch of a signed display -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open GroupConstrainedIP

def branch {n b k : ℕ} (S : SignedTree n b k) (home : Fin n → Fin b) (j : Fin k) :=
  Finset.univ.filter fun i ↦ home i ∈ S.tree.branch j

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Constant binary readings on a marker triple -/

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Assembly GroupConstrainedIP StarRefinement Matrix
open scoped Classical

variable {n b k e : ℕ} {S : SignedTree n b k}

private theorem reduce_rows {r : ℕ} (A : Matrix (Fin r) (Fin e) ℤ) {x : Fin e → ℤ}
    (h : A.map (Int.castRingHom ℤ) *ᵥ x = 0) :
    A.map (Int.castRingHom (ZMod 2)) *ᵥ (fun i ↦ (x i : ZMod 2)) = 0 := by
  have hz : A *ᵥ x = 0 := by simpa using h
  funext i
  exact ((Int.castRingHom (ZMod 2)).map_mulVec A x i).symm.trans (by simp [hz])

theorem reduceKernel (D : Display e) {x : Fin e → ℤ} (h : Kernel D x) :
    Kernel D (fun i ↦ (x i : ZMod 2)) := by
  cases D with
  | graphic _ G => exact reduce_rows G.incidence h
  | matrix _ A => exact reduce_rows A h
  | cographic _ G =>
    obtain ⟨p,hp⟩ := h
    exact ⟨fun i ↦ (p i : ZMod 2),fun i ↦ by simp [hp i]⟩

theorem tripleKernel (valid : S.Valid) (u : Fin b) (j : Fin k)
    (long : ¬ (S.slot u j).short) (a : ZMod 2) :
    Kernel (S.display u) ((S.slot u j).uses.indicator (fun _ ↦ a)) := by
  let X := (S.slot u j).uses
  let x := X.indicator (fun _ ↦ (a.val : ℤ))
  have h : Kernel (S.display u) x := by
    apply ((valid.line u j long).1 x (fun _ hi ↦ Set.indicator_of_notMem hi _)).mpr
    intro i hi l hl
    exact (Set.indicator_of_mem hi _).trans (Set.indicator_of_mem hl (fun _ ↦ (a.val : ℤ))).symm
  have eq : (fun i ↦ (x i : ZMod 2)) = X.indicator (fun _ ↦ a) := by
    funext i
    by_cases hi : i ∈ X <;> simp [x,hi]
  exact eq ▸ reduceKernel _ h

theorem zeroKernel (D : Display e) : Kernel D (0 : Fin e → ZMod 2) := by
  cases D with
  | graphic _ G => exact mulVec_zero _
  | matrix _ A => exact mulVec_zero _
  | cographic _ G => exact ⟨0,fun i ↦ by simp⟩

theorem subKernel (D : Display e) {x y : Fin e → ZMod 2} (hx : Kernel D x) (hy : Kernel D y) :
    Kernel D (x - y) := by
  cases D with
  | graphic _ G | matrix _ G =>
    simp only [Kernel] at *
    rw [mulVec_sub,hx,hy,sub_self]
  | cographic _ G =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    refine ⟨p-q,fun i ↦ ?_⟩
    simp only [Pi.sub_apply,hp,hq]
    abel

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

/-! # Restricting a binary dependence to a branch

The cut marker only needs to be constant. At every node outside the
branch we use a word supported on that marker with the same constant.
For a short marker the padding forces the constant to be zero.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Assembly GroupConstrainedIP
open scoped Classical

variable {n b k e : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}
    {x y : Fin n → ZMod 2} {t s : Fin k → Fin 3 → ZMod 2}

def Traces (S : SignedTree n b k) (x : Fin n → ZMod 2) (t : Fin k → Fin 3 → ZMod 2) :=
  ∀ u, ∃ w, Kernel (S.display u) w ∧
    (∀ a i, S.pos u a = some i → w i = x a) ∧
    ∀ j, S.incident u j → marker w (S.slot u j) = t j

private theorem marker_sub (a : Slot e) (v w : Fin e → ZMod 2) :
    marker (v-w) a = marker v a - marker w a := by
  funext i
  cases a <;> fin_cases i <;> simp [marker]

theorem Traces.sub (hx : Traces S x t) (hy : Traces S y s) : Traces S (x-y) (t-s) := by
  intro u
  obtain ⟨v,hv,pv,mv⟩ := hx u
  obtain ⟨w,hw,pw,mw⟩ := hy u
  refine ⟨v-w,subKernel _ hv hw,fun a i h ↦ ?_,fun j h ↦ ?_⟩
  · rw [Pi.sub_apply,pv a i h,pw a i h,Pi.sub_apply]
  rw [marker_sub,mv j h,mw j h,Pi.sub_apply]

private theorem outside (valid : S.Valid) (h : Traces S x t) (j : Fin k)
    (flat : ∀ i, t j i = t j 2) (u : Fin b) :
    ∃ w, Kernel (S.display u) w ∧ (∀ i ∉ (S.slot u j).uses, w i = 0) ∧
      (S.incident u j → marker w (S.slot u j) = t j) := by
  by_cases short : (S.slot u j).short
  · refine ⟨0,zeroKernel _,fun _ _ ↦ rfl,fun inc ↦ ?_⟩
    obtain ⟨v,_,_,mv⟩ := h u
    have eq := mv j inc
    have zero : t j 2 = 0 := by
      rw [← eq]
      cases slot : S.slot u j with
      | empty => rfl
      | single _ => rfl
      | triple _ => simp [slot,Slot.short] at short
    funext i
    rw [flat,zero]
    cases S.slot u j <;> fin_cases i <;> rfl
  refine ⟨_,tripleKernel valid u j short (t j 2),fun _ hi ↦ Set.indicator_of_notMem hi _,?_⟩
  intro _
  cases slot : S.slot u j with
  | empty | single => simp [slot,Slot.short] at short
  | triple f =>
    funext i
    exact (Set.indicator_of_mem (Set.mem_range_self (f := f) i)
      (fun _ ↦ t j 2)).trans (flat i).symm

private theorem marker_zero (a : Slot e) (w : Fin e → ZMod 2)
    (zero : ∀ i ∈ a.uses, w i = 0) : marker w a = 0 := by
  cases a with
  | empty => rfl
  | single i =>
    funext j
    fin_cases j <;> simp [marker,zero i (Set.mem_singleton i)]
  | triple f => exact funext fun i ↦ zero _ (Set.mem_range_self i)

theorem Traces.restrict (h : Traces S x t) (valid : S.Valid) (own : Packing.Owns S home)
    (j : Fin k) (flat : ∀ i, t j i = t j 2) :
    BinaryProjection S ((↑(branch S home j) : Set (Fin n)).indicator x) := by
  let D := S.tree.branch j
  let q := fun l ↦ if S.tree.child l ∈ D then t l else 0
  have label (a : Fin n) (u i) (pos : S.pos u a = some i) :
      a ∈ (↑(branch S home j) : Set (Fin n)) ↔ u ∈ D := by
    have eq := (own a u).mp (by simp [pos])
    simp [branch,eq,D]
  have aligned (u) (l : Fin k) (ne : l ≠ j) (inc : S.incident u l) :
      S.tree.child l ∈ D ↔ u ∈ D := by
    rcases inc with rfl | rfl
    · exact (S.tree.cut j l ne.symm).symm
    exact Iff.rfl
  refine ⟨q,fun u ↦ ?_⟩
  by_cases hu : u ∈ D
  · obtain ⟨w,hw,pos,mk⟩ := h u
    refine ⟨w,hw,fun a i ha ↦ ?_,fun l hl ↦ ?_⟩
    · rw [Set.indicator_of_mem ((label a u i ha).mpr hu),pos a i ha]
    have yes : S.tree.child l ∈ D := by
      by_cases eq : l = j
      · exact eq.symm ▸ S.tree.inside j
      exact (aligned u l eq hl).mpr hu
    exact (mk l hl).trans (ite_eq_left yes).symm
  obtain ⟨w,hw,off,mk⟩ := outside valid h j flat u
  refine ⟨w,hw,fun a i ha ↦ ?_,fun l hl ↦ ?_⟩
  · rw [Set.indicator_of_notMem (mt (label a u i ha).mp hu)]
    have named := (valid.inverse u i a).mpr ha
    exact off i ((valid.partition u i).mp (by simp [named]) j)
  by_cases eq : l = j
  · subst l
    exact (mk hl).trans (ite_eq_left (show S.tree.child j ∈ D from S.tree.inside j)).symm
  have no := mt (aligned u l eq hl).mp hu
  exact (marker_zero _ _ (fun i hi ↦ off i (valid.apart u l j eq i hi))).trans (ite_eq_right no).symm

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Two independent bits suffice at every branch

Choose a lift of each projected word and record the two differences
between the first two marker coordinates and the third. Equal records
put two words in the same coset of the supported section.
-/

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open GroupConstrainedIP Binary Function
open scoped Classical

variable {n r b k : ℕ} {S : SignedTree n b k} {A : Matrix (Fin r) (Fin n) ℤ}

private theorem count (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (D : Set (Fin n))
    (color : project U D → Fin 2 → ZMod 2)
    (same : ∀ x y, color x = color y → x.val - y.val ∈ sectionSpace U D) :
    cutOrder U D ≤ 2 := by
  let base := invFun color
  have matchColor (x) : color x = color (base (color x)) :=
    (invFun_eq ⟨x,rfl⟩).symm
  let pack : project U D → (Fin 2 → ZMod 2) × ↥(sectionSpace U D) := fun x ↦
    (color x,⟨x.val - (base (color x)).val,same _ _ (matchColor x)⟩)
  have injective : Injective pack := by
    intro x y eq
    have col : color x = color y := congrArg Prod.fst eq
    have val : x.val - (base (color x)).val = y.val - (base (color y)).val :=
      congrArg Subtype.val (congrArg Prod.snd eq)
    rw [col] at val
    exact Subtype.ext (sub_left_inj.mp val)
  have card := Fintype.card_le_of_injective pack injective
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(sectionSpace U D)),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(project U D)),
    ZMod.card,← pow_add,Nat.pow_le_pow_iff_right (by decide : 1 < 2),
    ← cutOrder_add_finrank_sectionSpace] at card
  omega

private def bits (v : Fin 3 → ZMod 2) : Fin 2 → ZMod 2 :=
  fun i ↦ v i.castSucc - v 2

private theorem flat {u v : Fin 3 → ZMod 2} (eq : bits u = bits v) (i : Fin 3) :
    (u-v) i = (u-v) 2 := by
  have left : u 0 - u 2 = v 0 - v 2 := congrFun eq 0
  have right : u 1 - u 2 = v 1 - v 2 := congrFun eq 1
  simp only [Pi.sub_apply]
  fin_cases i
  · exact sub_eq_sub_iff_sub_eq_sub.mp left
  · exact sub_eq_sub_iff_sub_eq_sub.mp right
  · rfl

theorem width :
    ∀ {r n b k : ℕ} {A : Matrix (Fin r) (Fin n) ℤ} {S : SignedTree n b k}
      {home : Fin n → Fin b}, Model A S → Packing.Owns S home →
      ∀ j, Binary.cutOrder (Binary.rowSpace A) (↑(branch S home j)) ≤ 2 := by
  intro r n b k A S home model own j
  let U := dual (rowSpace A)
  let D : Set (Fin n) := ↑(branch S home j)
  have represented (x) : x ∈ U ↔ BinaryProjection S x :=
    Triangular.cycle_iff.trans (model.2.2 x).symm
  choose x mem eq using fun w : project U D ↦ mem_project.mp w.property
  choose t traced using fun w ↦ (represented _).mp (mem w)
  rw [← cutOrder_dual]
  apply count U D (fun w ↦ bits (t w j))
  intro a b same
  have tr := Traces.sub (show Traces S (x a) (t a) from traced a) (traced b)
  have inside : D.indicator (x a - x b) ∈ U :=
    (represented _).mpr (tr.restrict model.1 own j (flat same))
  refine mem_sectionSpace.mpr ⟨_,inside,?_,?_⟩
  · exact funext fun i ↦ Set.indicator_of_notMem i.property _
  rw [← eq a,← eq b,← map_sub]
  exact funext fun i ↦ Set.indicator_of_mem i.property _

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

/-! # Recovering the two shores of each tree edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

def arcs (T : Rooted b k) (j : Fin k) : Finset (Fin b × Fin b) :=
  univ.filter fun e ↦ ∃ l, l ≠ j ∧
    ((T.parent l = e.1 ∧ T.child l = e.2) ∨ (T.child l = e.1 ∧ T.parent l = e.2))

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # A branch is a component after cutting its edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

theorem reachBranch :
    ∀ {b k : ℕ} (T : Rooted b k) (j : Fin k) (u : Fin b),
      u ∈ T.branch j ↔ CanReach (arcs T j) (T.child j) u := by
  intro b k T j
  have sound (u) (h : CanReach (arcs T j) (T.child j) u) : u ∈ T.branch j := by
    induction h with
    | refl => exact T.inside j
    | @tail x y _ step prev =>
      obtain ⟨l,ne,left|right⟩ := (mem_filter.mp step).2
      · change T.parent l = x ∧ T.child l = y at left
        rw [← left.2]
        exact (T.cut j l ne.symm).mp (left.1.symm ▸ prev)
      change T.child l = x ∧ T.parent l = y at right
      rw [← right.2]
      exact (T.cut j l ne.symm).mpr (right.1.symm ▸ prev)
  apply T.connected
  · exact iff_of_false (T.start j) (mt (sound _) (T.start j))
  intro l
  by_cases he : l = j
  · subst l
    exact iff_of_true (iff_of_false (T.outside j) (mt (sound _) (T.outside j)))
      (iff_of_true (T.inside j) .refl)
  have transport : CanReach (arcs T j) (T.child j) (T.parent l) ↔
      CanReach (arcs T j) (T.child j) (T.child l) :=
    ⟨fun h ↦ .tail h (mem_filter.mpr ⟨mem_univ _,l,he,.inl ⟨rfl,rfl⟩⟩),
      fun h ↦ .tail h (mem_filter.mpr ⟨mem_univ _,l,he,.inr ⟨rfl,rfl⟩⟩)⟩
  rw [T.cut j l (Ne.symm he),transport]

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Reading a branch mask from the endpoint and occurrence tables -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

variable {Ω : Type} {E : Env Ω} {n b k : Ω → ℕ}
    {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)}

private theorem arcCode {j : ∀ i, Fin (k i)}
    (tree : SP E (fun i ↦ (S i).encode)) (edge : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ (Numbering.fin (b i)).edges (arcs (S i).tree (j i))) := by
  have dim := tree.snd.len
  have links := tree.fst.snd
  unfold Numbering.edges Numbering.table Numbering.fin
  refine dim.vec fun _ l x ↦ ?_
  refine (dim.pull l).vec fun _ m y ↦ ?_
  refine ((links.len.pull (m.trans l)).any
    (R := fun (i : Steps (fun u : Steps b ↦ b u.1)) a ↦ a ≠ j i.1.1 ∧
      (((S i.1.1).tree.parent a = i.1.2 ∧ (S i.1.1).tree.child a = i.2) ∨
       ((S i.1.1).tree.child a = i.1.2 ∧ (S i.1.1).tree.parent a = i.2))) ?_).congr
    fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr (by simp [arcs]))
  intro _ t a
  have u := x.pull (t.trans m)
  have v := y.pull t
  have pair := (links.pull (t.trans (m.trans l))).get (i := fun i ↦ i.2) a
  have diff := (a.eq (edge.pull (t.trans (m.trans l)))).neg
  have left := (pair.fst.eq u).conj (pair.snd.eq v)
  have right := (pair.snd.eq u).conj (pair.fst.eq v)
  exact (diff.conj (left.disj right)).iff fun _ ↦ by simp [Fin.ext_iff]

theorem branchCode :
    ∀ {Ω : Type} {E : Env Ω} {n b k : Ω → ℕ} {S : ∀ i, SignedTree (n i) (b i) (k i)}
      {home : ∀ i, Fin (n i) → Fin (b i)} {j : ∀ i, Fin (k i)},
      (∀ i, Owns (S i) (home i)) →
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ (S i).encode) →
      SP E (fun i ↦ .idx (j i).val) →
      SP E (fun i ↦ .mask (branch (S i) (home i) (j i))) := by
  intro Ω E n b k S home j own dim tree edge
  have adj := arcCode (S := S) (j := j) tree edge
  have start := (tree.fst.snd.get (i := j) edge).snd
  refine dim.mask fun _ l a ↦ ?_
  refine ((tree.snd.len.pull l).any (R := fun (i : Steps n) u ↦
    ((S i.1).pos u i.2).isSome ∧ CanReach (arcs (S i.1).tree (j i.1))
      ((S i.1).tree.child (j i.1)) u) ?_).iff fun i ↦ ?_
  · intro F m u
    have p := (tree.snd.pull (m.trans l)).get (i := fun i ↦ i.2) u
    have hit := (p.snd.snd.fst.get (i := fun i ↦ i.1.2) (a.pull m)).fst
    have reached := Numbering.canReachCode (E := F) (L := fun i ↦ Numbering.fin (b i.1.1))
      (D := fun i ↦ arcs (S i.1.1).tree (j i.1.1))
      (s := fun i ↦ (S i.1.1).tree.child (j i.1.1)) (t := fun i ↦ i.2)
      (adj.pull (m.trans l)) (start.pull (m.trans l)) u
    exact ((hit.congr (fun _ ↦ by simp)).conj reached)
  simp only [branch,mem_filter,mem_univ,true_and]
  rw [reachBranch]
  constructor
  · rintro ⟨u,hu,h⟩
    rwa [(own i.1 i.2 u).mp hu]
  exact fun h ↦ ⟨_,(own i.1 _ _).mpr rfl,h⟩

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Selecting a center or two strictly simpler subproblems -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

abbrev Rational (n : ℕ) := Submodule ℚ (Fin n → ℚ)
abbrev Space (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)

def shore (S : SignedTree n b k) (home : Fin n → Fin b) (u : Fin b) (j : Fin k) :=
  univ.filter fun i ↦ home i ∈ wing S u j

def ready (L : Rational n) (W : Space n) (S : SignedTree n b k) (home : Fin n → Fin b) (u : Fin b) :=
  ∀ j, S.incident u j → clean L W (↑(shore S home u j))

def fork (L : Rational n) (W : Space n) (X : Finset (Fin n)) :=
  ¬ clean L W (↑X) ∧ ¬ clean L W (↑X : Set (Fin n))ᶜ

def smaller (L : Rational n) (W : Space n) (X : Set (Fin n)) (pin : Bool) :=
  score (slice L X pin) (slice W X pin) < score L W

def split (L : Rational n) (W : Space n) (X : Finset (Fin n)) (left right : Bool) :=
  cutOrder L (↑X) ≤ 2 + 2*score L W ∧ smaller L W (↑X) left ∧
    smaller L W (↑X : Set (Fin n))ᶜ right

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # A sink unless two shores both admit a smaller budget -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

theorem shore_parent (S : SignedTree n b k) (home : Fin n → Fin b) (j : Fin k) :
    shore S home (S.tree.parent j) j = branch S home j := by
  have h : S.tree.child j ≠ S.tree.parent j := S.tree.distinct j
  simp [shore,wing,h,branch]

theorem shore_child (S : SignedTree n b k) (home : Fin n → Fin b) (j : Fin k) :
    shore S home (S.tree.child j) j = (branch S home j)ᶜ := by
  ext i
  simp [shore,wing,branch]

theorem forkOrCenter :
    ∀ {n b k : ℕ} (L : Rational n) (W : Space n) (S : SignedTree n b k)
      (home : Fin n → Fin b),
      (∃ j, fork L W (branch S home j)) ∨ ∃ u, ready L W S home u := by
  intro n b k L W S home
  by_cases forked : ∃ j, fork L W (branch S home j)
  · exact .inl forked
  right
  by_contra missing
  unfold ready at missing
  push Not at missing
  choose e inc bad using missing
  have single (j : Fin k) (x y : Fin b) (u : S.incident x j) (v : S.incident y j)
      (a : ¬ clean L W (↑(shore S home x j))) (c : ¬ clean L W (↑(shore S home y j))) :
      x = y := by
    rcases u with rfl|rfl <;> rcases v with rfl|rfl
    · rfl
    · rw [shore_parent] at a
      rw [shore_child,coe_compl] at c
      exact (forked ⟨_,a,c⟩).elim
    · rw [shore_child,coe_compl] at a
      rw [shore_parent] at c
      exact (forked ⟨_,c,a⟩).elim
    · rfl
  have unique : Injective e := by
    intro x y same
    have h₁ := inc x
    have h₂ := bad x
    rw [same] at h₁ h₂
    exact single (e y) x y h₁ (inc y) h₂ (bad y)
  have hsurj := Finite.surjective_of_injective (S.tree.injective.comp unique)
  obtain ⟨x,hx⟩ := hsurj S.tree.root
  exact S.tree.not_root (e x) hx

theorem forkStep :
    ∀ {n : ℕ} {L : Rational n} {W : Space n} {X : Finset (Fin n)} {p q : Bool},
      cutOrder W (↑X) ≤ 2 → fallback L W (↑X) p → fallback L W (↑X : Set (Fin n))ᶜ q →
      split L W X p q := by
  intro n L W X p q low left right
  exact ⟨(widthBound L W _).trans (Nat.add_le_add_right low _),
    drop _ _ _ _ left,drop _ _ _ _ right⟩

theorem forkCost :
    ∀ {n : ℕ} (L : Rational n) (X : Set (Fin n)) (p q : Bool),
      codimSum L (cutSum X (slice L X p) (slice L Xᶜ q)) ≤ 2*cutOrder L X := by
  intro n L X p q
  cases p <;> cases q <;> simp only [slice, Bool.false_eq_true,ite_false,ite_true]
  · rw [codimSum_cutSum_project]
    omega
  · exact codimSum_cutSum_project_section_le _ _
  · apply (codimSum_triangle _ (cutSum X (project L X) (project L Xᶜ)) _).trans
    rw [codimSum_cutSum_project,codimSum_cutSum,codimSum_self,codimSum_comm,
      codimSum_section_project]
    omega
  rw [codimSum_cutSum_section]
  omega

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Explicit presentations of the two smaller spaces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

def segment {K : Type} [Field K] (U : Submodule K (Fin n → K))
    (X : Finset (Fin n)) (p : Bool) :=
  Replication.copies (slice U (↑X) p) (X.orderIsoOfFin rfl)

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Testing the two restrictions of each branch -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

def flags (L : Rational n) (W : Space n) (X : Finset (Fin n)) :=
  let Y : Set (Fin n) := ↑X
  let a := exactSide (project L Y) (project W Y)
  let d := exactSide (sectionSpace L Y) (sectionSpace W Y)
  Value.pair (.bit (decide a)) (.bit (decide d))

def report (L : Rational n) (W : Space n) (S : SignedTree n b k) (home : Fin n → Fin b) :=
  Value.vec k fun j ↦
    let X := branch S home j
    .pair (flags L W X) (flags L W Xᶜ)

def pivot (L : Rational n) (W : Space n) (S : SignedTree n b k) (home : Fin n → Fin b) (v : Value) :=
  (∃ u : Fin b, ready L W S home u ∧ v = .pair (.bit false) (.idx u.val)) ∨
  ∃ (X : Finset (Fin n)) (p q : Bool), split L W X p q ∧
    v = .pair (.bit true) (.pair (.mask X) (.pair (.bit p) (.bit q)))

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Integral presentations for both kinds of segment

Select an independent family before taking equations. This allows a section
to be computed as a projection between two dualizations, with no input rank
condition. The pivot determinant stays in the arithmetic registers.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Matrix Module Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open Binary Replication
open scoped Classical

variable {r n : ℕ}

private def independent (H : Matrix (Fin r) (Fin n) ℤ) :=
  H.submatrix (Greedy.order (overQ H) ∅ rfl) id

private theorem sameRows (H : Matrix (Fin r) (Fin n) ℤ) :
    Cap.Presents (independent H) (Cap.rowSpace H) := by
  have li : LinearIndependent ℚ (overQ (independent H)).row :=
    (Greedy.order_spec (overQ H) ∅ rfl).2
  refine ⟨li,Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨Greedy.order (overQ H) ∅ rfl i,rfl⟩
  change finrank ℚ (Submodule.span ℚ (Set.range (overQ H).row)) ≤
    finrank ℚ (Submodule.span ℚ (Set.range (overQ (independent H)).row))
  rw [finrank_span_eq_card li,Fintype.card_fin,← rank_eq_finrank_span_row]

private def dualTask (H : Matrix (Fin r) (Fin n) ℤ) : Instance :=
  ⟨n,(overQ H).rank,(independent H)ᵀ,0,0⟩

private theorem full (H : Matrix (Fin r) (Fin n) ℤ) : ∃ D, (dualTask H).Promised D := by
  let I := dualTask H
  refine ⟨Finset.univ.sup (fun j : Fin I.n → Fin I.m ↦ (I.A.submatrix j id).det.natAbs),
    ?_,fun j ↦ Finset.le_sup (f := fun j ↦ (I.A.submatrix j id).det.natAbs)
      (Finset.mem_univ j)⟩
  change (overQ (independent H))ᵀ.rank = (overQ H).rank
  have li : LinearIndependent ℚ (overQ (independent H)).row := (sameRows H).1
  rw [rank_eq_finrank_span_cols,col_transpose,finrank_span_eq_card li,
    Fintype.card_fin]

private theorem kernel_eq (H : Matrix (Fin r) (Fin n) ℤ) :
    (dualTask H).kernel = dual (Cap.rowSpace H) := by
  rw [← (sameRows H).2,Cap.dual_rowSpace]
  rfl

section Code

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}

private theorem residual {I : Ω → Instance} {D : Ω → ℕ}
    (valid : ∀ i, (I i).Promised (D i))
    (data : SP E (fun i ↦ .mat (overQ (I i).A))) :
    SP E (fun i ↦ .mat (overQ (Pivot.K (valid i)))) := by
  have ids := data.greedyOrder data.len.empty (fun i ↦ (valid i).1)
  have block := data.pickRows ids
  have sel : SP E (fun i ↦ .mat (overQ (Pivot.selector (valid i)))) := by
    refine (data.len.identityMatrix.pickRows ids).congr fun i ↦ ?_
    apply congrArg Value.mat
    ext j k
    simp [Pivot.selector,Pivot.rows,overQ,Matrix.one_apply]
  have inv := block.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (Pivot.nonsingular (valid i)))
  have diag := data.len.identityMatrix.matrixScale inv.fst
  have prod := (data.matrixMul inv.snd block.len).matrixMul sel data.len
  refine Run.congr (x := fun i ↦ Value.mat
    (((Pivot.block (valid i)).det.natAbs : ℚ) • (1 : Mat ℚ (I i).m (I i).m) -
      overQ (I i).A * overQ (IP.Lattice.numerator (Pivot.block (valid i))) *
        overQ (Pivot.selector (valid i)))) ?_ fun i ↦ congrArg Value.mat (Pivot.cast_K (valid i)).symm
  refine data.len.vec fun _ l hi ↦ (data.len.pull l).vector fun _ t hj ↦ ?_
  exact ((((diag.pull l).line hi).pull t).entry hj).subQ
    ((((prod.pull l).line hi).pull t).entry hj)

private theorem dualInput (data : SP E (fun i ↦ OddPivot.input (H i))) :
    ∃ K : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ,
      SP E (fun i ↦ OddPivot.input (K i)) ∧
      ∀ i, Cap.rowSpace (K i) = dual (Cap.rowSpace (H i)) := by
  choose D valid using fun i ↦ full (H i)
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data.snd
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  have block := (mat.pickRows ids).transposed data.fst
  exact ⟨fun i ↦ Pivot.K (valid i),data.fst.both (residual valid block),
    fun i ↦ (Pivot.rowSpace_K (valid i)).trans (kernel_eq (H i))⟩

private theorem projectInput {X : ∀ i, Finset (Fin (n i))}
    (data : SP E (fun i ↦ OddPivot.input (H i))) (mask : SP E (fun i ↦ .mask (X i))) :
    ∃ B : ∀ i, Matrix (Fin (r i)) (Fin (X i).card) ℤ,
      SP E (fun i ↦ OddPivot.input (B i)) ∧
      ∀ i, Cap.rowSpace (B i) = segment (Cap.rowSpace (H i)) (X i) false := by
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data.snd
  have ids := mask.orderedIndices (r := fun i ↦ (X i).card) fun _ ↦ rfl
  refine ⟨fun i ↦ (H i).submatrix id ((X i).orderEmbOfFin rfl),
    mask.card.both (mat.pickColumns ids),fun i ↦ ?_⟩
  change _ = copies (project (Cap.rowSpace (H i)) (↑(X i))) ((X i).orderIsoOfFin rfl)
  rw [copies,project,Cap.rowSpace,Cap.rowSpace,Submodule.map_span,← Set.range_comp,
    Submodule.map_span,← Set.range_comp]
  rfl

end Code

private theorem dual_copies {E F : Type} [Fintype E] [Fintype F]
    (U : Submodule ℚ (F → ℚ)) (e : E ≃ F) :
    dual (copies U e) = copies (dual U) e := by
  have dot (x y : F → ℚ) : read ℚ e x ⬝ᵥ read ℚ e y = x ⬝ᵥ y :=
    e.sum_comp (fun i ↦ x i * y i)
  ext z
  constructor
  · intro hz
    have eq : read ℚ e (z ∘ e.symm) = z := funext fun i ↦ congrArg z (e.symm_apply_apply i)
    refine ⟨_,mem_dual.mpr ?_,eq⟩
    intro x hx
    rw [← dot,eq]
    exact mem_dual.mp hz _ ⟨x,hx,rfl⟩
  rintro ⟨y,hy,rfl⟩
  apply mem_dual.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (dot x y).trans (mem_dual.mp hy x hx)

private theorem section_eq (U : Submodule ℚ (Fin n → ℚ)) (X : Finset (Fin n)) :
    dual (segment (dual U) X false) = segment U X true := by
  change dual (copies (project (dual U) (↑X)) (X.orderIsoOfFin rfl).toEquiv) = _
  rw [dual_copies,dual_project,dual_dual]
  rfl

theorem rationalSegment :
    open Finset Function in
    open Saturation Cap in
    open Assembly Packing Stable in
    ∀ (p : Bool) {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {X : ∀ i, Finset (Fin (n i))},
      SP E (fun i ↦ OddPivot.input (H i)) → SP E (fun i ↦ .mask (X i)) →
      ∃ (d : Ω → ℕ) (B : ∀ i, Matrix (Fin (d i)) (Fin (X i).card) ℤ),
        SP E (fun i ↦ OddPivot.input (B i)) ∧
        ∀ i, Cap.rowSpace (B i) = segment (Cap.rowSpace (H i)) (X i) p := by
  intro p Ω E n r H X data mask
  cases p
  · exact ⟨r,projectInput (H := H) data mask⟩
  obtain ⟨K,k,ke⟩ := dualInput (H := H) data
  obtain ⟨T,t,te⟩ := projectInput (H := K) k mask
  obtain ⟨B,b,be⟩ := dualInput (H := T) t
  exact ⟨_,B,b,fun i ↦ by rw [be,te,ke,section_eq]⟩

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # Choosing a fork or a center from the branch reports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Finset Binary GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing
open scoped Classical

variable {n b k : ℕ} {L : Rational n} {W : Space n}

private def pinFrom (L : Rational n) (W : Space n) (Y : Set (Fin n)) :=
  decide (¬ exactSide (project L Y) (project W Y))

private theorem changeInst {ι : Type} {h k : Fintype ι}
    {A : Submodule ℚ (ι → ℚ)} {B : Submodule (ZMod 2) (ι → ZMod 2)} :
    @exactSide ι h A B ↔ @exactSide ι k A B := by
  rw [Subsingleton.elim h k]

private theorem choosePin {X Y : Set (Fin n)} (eq : Y = Xᶜ) (bad : ¬ clean L W Y) :
    fallback L W X (pinFrom L W Y) := by
  subst Y
  unfold pinFrom fallback
  split
  · rename_i h
    exact fun h' ↦ (of_decide_eq_true h) (changeInst.mp h')
  rename_i h
  exact fun h' ↦ bad ⟨not_not.mp (fun no ↦ h (decide_eq_true no)),changeInst.mp h'⟩

private def answer (L : Rational n) (W : Space n) (X : Finset (Fin n)) :=
  Value.pair (.bit true) (.pair (.mask X)
    (.pair (.bit (pinFrom L W (↑Xᶜ))) (.bit (pinFrom L W (↑X)))))

private theorem answer_ok {S : SignedTree n b k} {home : Fin n → Fin b}
    {X : Finset (Fin n)} (low : cutOrder W (↑X) ≤ 2) (bad : fork L W X) :
    pivot L W S home (answer L W X) := by
  have right : ¬ clean L W (↑Xᶜ) := by rw [coe_compl]; exact bad.2
  exact .inr ⟨X,_,_,forkStep low (choosePin (coe_compl X) right)
    (choosePin (compl_compl _).symm bad.1),rfl⟩

private theorem incident_ok (L : Rational n) (W : Space n)
    (S : SignedTree n b k) (home : Fin n → Fin b) (u : Fin b) (j : Fin k) :
    ((¬ S.tree.parent j = u ∨ clean L W (↑(branch S home j))) ∧
     (¬ S.tree.child j = u ∨ clean L W (↑(branch S home j)ᶜ))) ↔
    (S.incident u j → clean L W (↑(shore S home u j))) := by
  constructor
  · rintro ⟨a,d⟩ (rfl|rfl)
    · rw [shore_parent]
      exact a.resolve_left (not_not.mpr rfl)
    rw [shore_child]
    exact d.resolve_left (not_not.mpr rfl)
  intro ok
  refine ⟨or_iff_not_imp_left.mpr fun h ↦ ?_,or_iff_not_imp_left.mpr fun h ↦ ?_⟩
  · rw [← not_not.mp h] at ok
    rw [← shore_parent]
    exact ok (.inl rfl)
  rw [← not_not.mp h] at ok
  rw [← shore_child]
  exact ok (.inr rfl)

section Code

variable {Ω : Type} {E : Env Ω} {n b k : Ω → ℕ}
    {L : ∀ i, Rational (n i)} {W : ∀ i, Space (n i)}
    {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)}

private theorem cleanCode {X : ∀ i, Finset (Fin (n i))}
    (data : SP E (fun i ↦ flags (L i) (W i) (X i))) :
    SP E (fun i ↦ .bit (decide (clean (L i) (W i) (↑(X i))))) :=
  (data.fst.conj data.snd).iff fun _ ↦ and_congr changeInst changeInst

private theorem pinCode {X : ∀ i, Finset (Fin (n i))}
    (data : SP E (fun i ↦ flags (L i) (W i) (X i))) :
    SP E (fun i ↦ .bit (pinFrom (L i) (W i) (↑(X i)))) :=
  data.fst.neg.iff fun _ ↦ not_congr changeInst

private theorem forkCode {X : ∀ i, Finset (Fin (n i))}
    (data : SP E (fun i ↦ .pair (flags (L i) (W i) (X i)) (flags (L i) (W i) (X i)ᶜ))) :
    SP E (fun i ↦ .bit (decide (fork (L i) (W i) (X i)))) := by
  have left := cleanCode (L := L) (W := W) (X := X) data.fst
  have right := cleanCode (L := L) (W := W) (X := fun i ↦ (X i)ᶜ) data.snd
  exact (left.neg.conj right.neg).iff fun i ↦ by rw [coe_compl]; exact Iff.rfl

private theorem centerCode {u : ∀ i, Fin (b i)}
    (tree : SP E (fun i ↦ (S i).encode))
    (data : SP E (fun i ↦ report (L i) (W i) (S i) (home i)))
    (idx : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .bit (decide (ready (L i) (W i) (S i) (home i) (u i)))) := by
  refine (data.len.all (R := fun i j ↦ (S i).incident (u i) j →
    clean (L i) (W i) (↑(shore (S i) (home i) (u i) j))) ?_).iff fun _ ↦ Iff.rfl
  intro _ t j
  have ends := (tree.fst.snd.pull t).get (i := fun i ↦ i.2) j
  have entry := (data.pull t).get (i := fun i ↦ i.2) j
  let X := fun i : Steps k ↦ branch (S i.1) (home i.1) i.2
  have a := cleanCode (Ω := Steps k) (L := fun i ↦ L i.1) (W := fun i ↦ W i.1) (X := X) entry.fst
  have d := cleanCode (Ω := Steps k) (L := fun i ↦ L i.1) (W := fun i ↦ W i.1)
    (X := fun i ↦ (X i)ᶜ) entry.snd
  have p := (ends.fst.eq (idx.pull t)).neg.disj a
  have q := (ends.snd.eq (idx.pull t)).neg.disj d
  refine (p.conj q).iff fun i ↦ ?_
  rw [← incident_ok]
  simp only [Fin.ext_iff,X]

private theorem forkAt {j : ∀ i, Fin (k i)}
    (data : SP E (fun i ↦ report (L i) (W i) (S i) (home i)))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (fork (L i) (W i) (branch (S i) (home i) (j i))))) :=
  forkCode (L := L) (W := W) (X := fun i ↦ branch (S i) (home i) (j i))
    (data.get (i := j) idx)

private theorem chooseFork (dim : SP E (fun i ↦ .idx (n i)))
    (tree : SP E (fun i ↦ (S i).encode))
    (data : SP E (fun i ↦ report (L i) (W i) (S i) (home i)))
    (own : ∀ i, Owns (S i) (home i))
    (ex : ∀ i, ∃ j, fork (L i) (W i) (branch (S i) (home i) j)) :
    SP E (fun i ↦ answer (L i) (W i) (branch (S i) (home i) (Machine.pick (ex i)))) := by
  let j := fun i ↦ Machine.pick (ex i)
  let X := fun i ↦ branch (S i) (home i) (j i)
  have idx := data.len.selectIndex
    (R := fun i j ↦ fork (L i) (W i) (branch (S i) (home i) j)) ex
    (fun _ t a ↦ forkAt (Ω := Steps k) (L := fun i ↦ L i.1) (W := fun i ↦ W i.1)
      (S := fun i ↦ S i.1) (home := fun i ↦ home i.1) (j := fun i ↦ i.2) (data.pull t) a)
  have mask := branchCode (j := j) own dim tree idx
  have entry := data.get (i := j) idx
  have left := pinCode (L := L) (W := W) (X := fun i ↦ (X i)ᶜ) entry.snd
  have right := pinCode (L := L) (W := W) (X := X) entry.fst
  exact (Run.yes E).both (mask.both (left.both right))

private theorem chooseCenter (tree : SP E (fun i ↦ (S i).encode))
    (data : SP E (fun i ↦ report (L i) (W i) (S i) (home i)))
    (ex : ∀ i, ∃ u, ready (L i) (W i) (S i) (home i) u) :
    SP E (fun i ↦ .pair (.bit false) (.idx (Machine.pick (ex i)).val)) := by
  refine (Run.no E).both <| tree.snd.len.selectIndex
    (R := fun i ↦ ready (L i) (W i) (S i) (home i)) ex ?_
  intro _ l idx
  exact centerCode (Ω := Steps b) (L := fun i ↦ L i.1) (W := fun i ↦ W i.1)
    (S := fun i ↦ S i.1) (home := fun i ↦ home i.1) (u := fun i ↦ i.2)
    (tree.pull l) (data.pull l) idx

end Code

theorem pivotCode :
    open Matrix Module Function in
    open Saturation Cap in
    open Stable in
    ∀ {Ω : Type} {E : Env Ω} {n b k : Ω → ℕ}
      {L : ∀ i, Rational (n i)} {W : ∀ i, Space (n i)}
      {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ (S i).encode) →
      SP E (fun i ↦ report (L i) (W i) (S i) (home i)) →
      (∀ i, Owns (S i) (home i)) → (∀ i j, cutOrder (W i) (↑(branch (S i) (home i) j)) ≤ 2) →
      ∃ y, SP E y ∧ ∀ i, pivot (L i) (W i) (S i) (home i) (y i) := by
  intro Ω E n b k L W S home dim tree data own low
  let test := fun i j ↦ fork (L i) (W i) (branch (S i) (home i) j)
  let C := fun i ↦ ∃ j, test i j
  have center (i) (h : ¬ C i) : ∃ u, ready (L i) (W i) (S i) (home i) u :=
    (forkOrCenter (L i) (W i) (S i) (home i)).resolve_left h
  let y := fun i ↦ if h : C i then
      answer (L i) (W i) (branch (S i) (home i) (Machine.pick h))
    else Value.pair (.bit false) (.idx (Machine.pick (center i h)).val)
  have check : SP E (fun i ↦ .bit (decide (C i))) := by
    refine (data.len.any (R := test) ?_).iff fun _ ↦ Iff.rfl
    intro _ l j
    exact forkAt (Ω := Steps k) (L := fun i ↦ L i.1) (W := fun i ↦ W i.1)
      (S := fun i ↦ S i.1) (home := fun i ↦ home i.1) (j := fun i ↦ i.2) (data.pull l) j
  refine ⟨y,check.branchOn ?_ ?_,fun i ↦ ?_⟩
  · intro F l
    have selected := chooseFork (Ω := {i // C i}) (E := F)
      (L := fun i ↦ L i.val) (W := fun i ↦ W i.val)
      (S := fun i ↦ S i.val) (home := fun i ↦ home i.val)
      (dim.pull l) (tree.pull l) (data.pull l) (fun i ↦ own i.val) (fun i ↦ i.property)
    exact selected.congr fun i ↦ (show y i.val = _ from dite_eq_left i.property).symm
  · intro F l
    have selected := chooseCenter (Ω := {i // ¬ C i}) (E := F)
      (L := fun i ↦ L i.val) (W := fun i ↦ W i.val)
      (S := fun i ↦ S i.val) (home := fun i ↦ home i.val)
      (tree.pull l) (data.pull l) (fun i ↦ center i.val i.property)
    exact selected.congr fun i ↦ (show y i.val = _ from dite_eq_right i.property).symm
  unfold y
  split
  · rename_i h
    exact answer_ok (low i _) (Machine.pick_spec h)
  rename_i h
  exact .inl ⟨_,Machine.pick_spec (center i h),rfl⟩

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end
