import GroupOptimization.DeltaModularIP.BoxProblemsAlongTree.TreeAlgorithm.Inputs

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module Shared
open scoped Classical

variable {n v r : ℕ}

open GroupSFM.Machine
local notation "RunT" => boxProblemsAlongTree_aux_Run
local notation "leftT" => boxProblemsAlongTree_aux_fst
local notation "rightT" => boxProblemsAlongTree_aux_snd
local notation "pairT" => boxProblemsAlongTree_aux_pair
local notation "sizeT" => boxProblemsAlongTree_aux_size
local notation "pullT" => boxProblemsAlongTree_aux_pull
local notation "DoesT" => boxProblemsAlongTree_aux_Computes
local notation "lenT" => boxProblemsAlongTree_aux_len
local notation "compT" => boxProblemsAlongTree_aux_comp

/-! ### Iterating a table update -/

section Iterate

variable {Ω : Type*} {N R m : Ω → ℕ} {s : Ω → Value}

private def boxProblemsAlongTree_aux_storage (N : Ω → ℕ) (x : Ω → Value) :=
  Time N (fun i ↦ (x i).words)

private theorem boxProblemsAlongTree_aux_enter {X : Ω → Type*} (code : ∀ i, X i → Value)
    (sized : Time N (fun i ↦ (s i).words)) (bits : Time R (fun i ↦ (s i).width))
    (width : Time (fun i : Sigma X ↦ R i.1) (fun i ↦ (code i.1 i.2).width))
    (size : boxProblemsAlongTree_aux_storage (fun i : Sigma X ↦ N i.1)
      (fun i ↦ code i.1 i.2)) :
    RunT (fun i : Sigma X ↦ N i.1) (fun i ↦ R i.1) (fun i ↦ .pair (s i.1) (code i.1 i.2))
      (fun i ↦ .pair (s i.1) (code i.1 i.2)) := by
  unfold boxProblemsAlongTree_aux_storage at size
  exact boxProblemsAlongTree_aux_arg (WordCost.pair (sized.pull Sigma.fst) size)
    ((bits.pull Sigma.fst).max width)

/-- Iterate a single transition on structured states. The encoding can forget
the certificates of the states. Its word bound must hold independently of the
number of rounds already run. -/
private theorem boxProblemsAlongTree_aux_iterate {X : Ω → Type*}
    (code : ∀ i, X i → Value) (init : ∀ i, X i) (next : ∀ i, X i → X i)
    (count : RunT N R s (fun i ↦ .idx (m i)))
    (first : RunT N R s (fun i ↦ code i (init i)))
    (size : boxProblemsAlongTree_aux_storage (fun i : Sigma X ↦ N i.1)
      (fun i ↦ code i.1 i.2))
    (update : RunT (fun i : Sigma X ↦ N i.1) (fun i ↦ R i.1) (fun i ↦ .pair (s i.1) (code i.1 i.2))
      (fun i ↦ code i.1 (next i.1 i.2))) :
    RunT N R s (fun i ↦ code i ((next i)^[m i] (init i))) := by
  unfold boxProblemsAlongTree_aux_storage at size
  let f := fun i d ↦ code i ((next i)^[d] (init i))
  let lift := fun i : Steps m ↦ (⟨i.1,(next i.1)^[i.2.val] (init i.1)⟩ : Sigma X)
  refine boxProblemsAlongTree_aux_loop (f := f) count first ?_
  have src := (boxProblemsAlongTree_aux_source count).pull (@Sigma.fst _ (fun i ↦ Fin (m i)))
  have wi : Time (fun i : Steps m ↦ N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    WordCost.index ((boxProblemsAlongTree_aux_idx count).pull Sigma.fst)
  have prev := boxProblemsAlongTree_aux_inputWidth update
  have arg := boxProblemsAlongTree_aux_arg (WordCost.pair src
    (WordCost.pair wi (size.pull lift))) ((prev.pull lift).mono fun i ↦ by
      simp [Value.width,lift])
  have step := compT (pairT (leftT arg) (rightT (rightT arg))) (pullT update lift)
  simpa only [f, lift, Function.iterate_succ_apply'] using step

private theorem boxProblemsAlongTree_aux_constBits
    (h : RunT N R s (fun i ↦ .idx (m i))) :
    RunT N R s (fun _ ↦ .bit true) ∧ RunT N R s (fun _ ↦ .bit false) :=
  ⟨boxProblemsAlongTree_aux_bit .eq (pairT h h) (fun _ ↦ by simp [Prim.eval]),
    boxProblemsAlongTree_aux_bit .lt (pairT h h) (fun _ ↦ by simp [Prim.eval])⟩

/-- Select the last available result, using a true flag for a missing result.
This scan also works with a zero length input. -/
private theorem boxProblemsAlongTree_aux_select
    {a : ∀ i, Fin (m i) → Value} {P : ∀ i, Fin (m i) → Value → Prop}
    (data : RunT N R s (fun i ↦ .vec (m i) (a i)))
    (spec : ∀ i j, a i j = boxProblemsAlongTree_aux_again ∨
      ∃ y, a i j = .pair (.bit false) y ∧ P i j y) :
    DoesT N R s (fun i out ↦
      (out = boxProblemsAlongTree_aux_again ∧ ∀ j, a i j = boxProblemsAlongTree_aux_again) ∨
      ∃ j y, out = .pair (.bit false) y ∧ P i j y) := by
  let b := boxProblemsAlongTree_aux_again
  let f (i : Ω) : ℕ → Value := Nat.rec b fun j prev ↦
    if h : j < m i then if a i ⟨j,h⟩ = b then prev else a i ⟨j,h⟩ else prev
  have step (i : Ω) (j : Fin (m i)) :
      f i (j.val+1) = if a i j = b then f i j.val else a i j := by
    simp only [f, j.isLt, ↓reduceDIte]
  have good (i : Ω) (d : ℕ) (hd : d ≤ m i) :
      (f i d = b ∧ ∀ j : Fin (m i), j.val < d → a i j = b) ∨
      ∃ j, f i d = a i j ∧ ∃ y, a i j = .pair (.bit false) y ∧ P i j y := by
    induction d with
    | zero => exact .inl ⟨rfl,fun j h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ d ih =>
      let j : Fin (m i) := ⟨d,hd⟩
      rw [step i j]
      by_cases h : a i j = b
      · rw [ite_eq_left h]
        rcases ih (by omega) with ⟨he,hp⟩ | ok
        · refine .inl ⟨he,fun t ht ↦ ?_⟩
          rcases (Nat.le_of_lt_succ ht).eq_or_lt with e | lt
          · exact (show t = j from Fin.ext e) ▸ h
          · exact hp _ lt
        · exact .inr ok
      · rw [ite_eq_right h]
        exact .inr ⟨j,rfl,(spec i j).resolve_left h⟩
  have count := lenT data
  have words : Time (fun i : Steps m ↦ N i.1) (fun i ↦ (f i.1 i.2.val).words) := by
    refine (((sizeT data).pull Sigma.fst).add (.const 3)).mono ?_
    intro i
    rcases good i.1 i.2.val i.2.isLt.le with ⟨e,_⟩ | ⟨j,e,_⟩
    · rw [e]; exact Nat.le_add_left _ _
    · rw [e,Value.words]
      exact le_trans (Finset.single_le_sum (f := fun j ↦ (a i.1 j).words)
        (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ j)) (by omega)
  have result : RunT N R s (fun i ↦ f i (m i)) := by
    obtain ⟨yes,no⟩ := boxProblemsAlongTree_aux_constBits count
    refine boxProblemsAlongTree_aux_loop (f := f) count (pairT yes no) ?_
    have wi : Time (fun i : Steps m ↦ N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
      WordCost.index ((boxProblemsAlongTree_aux_idx count).pull Sigma.fst)
    have bits : Time (fun i : Steps m ↦ R i.1) (fun i ↦ (f i.1 i.2.val).width) := by
      refine ((boxProblemsAlongTree_aux_width data).pull Sigma.fst).mono ?_
      intro i
      rcases good i.1 i.2.val i.2.isLt.le with ⟨e,_⟩ | ⟨j,e,_⟩
      · rw [e]; exact Nat.zero_le _
      · rw [e]
        exact Finset.le_sup (f := fun j ↦ (a i.1 j).width) (Finset.mem_univ j)
    have arg := boxProblemsAlongTree_aux_arg (WordCost.pair
      ((boxProblemsAlongTree_aux_source data).pull Sigma.fst) (WordCost.pair wi words))
      (((boxProblemsAlongTree_aux_inputWidth data).pull Sigma.fst).max
        ((Small.const 0).max bits))
    have row := boxProblemsAlongTree_aux_get (j := fun i : Steps m ↦ i.2)
      (compT (leftT arg) (pullT data Sigma.fst)) (leftT (rightT arg))
    let empty := fun i : Steps m ↦ a i.1 i.2 = b
    have test : RunT (fun i : Steps m ↦ N i.1) (fun i ↦ R i.1)
        (fun i ↦ .pair (s i.1) (.pair (.idx i.2.val) (f i.1 i.2.val)))
        (fun i ↦ .bit (decide (empty i))) := by
      refine boxProblemsAlongTree_aux_bit .fst row ?_
      intro i
      rcases spec i.1 i.2 with e | ⟨y,e,_⟩ <;>
        simp [empty,e,b,boxProblemsAlongTree_aux_again,Prim.eval]
    refine boxProblemsAlongTree_aux_branch test ?_ ?_
    · convert pullT (rightT (rightT arg)) (@Subtype.val _ empty) using 2
      rename_i i
      exact (step _ _).trans (ite_eq_left i.property)
    · convert pullT row (@Subtype.val _ (fun i ↦ ¬ empty i)) using 2
      rename_i i
      exact (step _ _).trans (ite_eq_right i.property)
  refine ⟨_,result,fun i ↦ ?_⟩
  rcases good i (m i) le_rfl with ⟨e,h⟩ | ⟨j,e,y,he,hp⟩
  · exact .inl ⟨e,fun j ↦ h j j.isLt⟩
  · exact .inr ⟨j,y,e.trans he,hp⟩

end Iterate

section Messages

local notation "TableT" => boxProblemsAlongTree_aux_Table

/-- An array of distinct points accompanied by their labels. The order can
depend on the order in which the candidates were generated. -/
private def boxProblemsAlongTree_aux_array (B : Box n) (t : TableT n)
    (e : Fin t.card ≃ ↥t) : Value :=
  .vec t.card fun j ↦ .pair (.groupIndex B.labels.e (label B.labels (e j).val))
    (.integerVector (e j).val)

/-- Messages include the coordinate mask of a completed shore. The root
retains only the answer. -/
private structure boxProblemsAlongTree_aux_Cell (B : Box n) (S : Set (Fin n))
    (limit : ℕ) (root : Prop) where
  table : Option (TableT n)
  data : Value
  spec : (table = none ∧ data = boxProblemsAlongTree_aux_again) ∨
    ∃ t y, table = some t ∧ data = .pair (.bit false) y ∧
      (if root then boxProblemsAlongTree_aux_lookup B t y else
        t.card ≤ limit ∧ ∃ e, y = .pair (.mask S.toFinset) (boxProblemsAlongTree_aux_array B t e))

private abbrev boxProblemsAlongTree_aux_Frame (B : Box n) (T : SpaceTree n v) (limit : ℕ) :=
  ∀ u w, boxProblemsAlongTree_aux_Cell B (T.shore u w) limit (u = w)

local notation "FrameT" => boxProblemsAlongTree_aux_Frame

private def boxProblemsAlongTree_aux_init (B : Box n) (T : SpaceTree n v) (limit : ℕ) :
    FrameT B T limit :=
  fun _ _ ↦ ⟨none,boxProblemsAlongTree_aux_again,.inl ⟨rfl,rfl⟩⟩

private def boxProblemsAlongTree_aux_encode {B : Box n} {T : SpaceTree n v} {limit : ℕ}
    (F : FrameT B T limit) : Value :=
  .vec v fun u ↦ .vec v fun w ↦ (F u w).data

private theorem boxProblemsAlongTree_aux_cellSize {B : Box n} {S : Set (Fin n)}
    {limit : ℕ} {root : Prop} (c : boxProblemsAlongTree_aux_Cell B S limit root) :
    c.data.words ≤ (limit * (B.labels.m + 2*n + 4) + limit + 2*n + 10) := by
  rcases c.spec with ⟨_,e⟩ | ⟨t,y,_,e,ok⟩
  · rw [e]
    simp only [boxProblemsAlongTree_aux_again,Value.words]
    omega
  rw [e]
  split at ok
  · rcases ok with ⟨he,_⟩ | ⟨z,_,_,he⟩ <;>
      simp only [he,Value.ipAnswer,Value.words,Value.integerVector,Value.rats,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] <;> omega
  obtain ⟨hsize,f,rfl⟩ := ok
  have bound : (∑ j, (Value.pair
      (.groupIndex B.labels.e (label B.labels (f j).val)) (.integerVector (f j).val)).words)
      ≤ limit * (B.labels.m + 2*n + 4) := by
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ B.labels.m + 2*n + 4) ?_) ?_
    · intro j _
      have := (B.labels.e.symm (label B.labels (f j).val)).isLt
      simp only [Value.groupIndex,Value.words,Value.integerVector,Value.rats,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      omega
    · simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
        using Nat.mul_le_mul_right (B.labels.m + 2*n + 4) hsize
  simp only [Value.words,Value.mask,boxProblemsAlongTree_aux_array,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at bound ⊢
  omega

variable {Ω : Type*} {N R m l j : Ω → ℕ} {s : Ω → Value} {B : ∀ i, Box (m i)}
  {T : ∀ i, SpaceTree (m i) (l i)}

private theorem boxProblemsAlongTree_aux_frameSize
    (hm : Time N m) (hl : Time N l) (hj : Time N j)
    (hg : Time N (fun i ↦ (B i).labels.m)) (F : ∀ i, FrameT (B i) (T i) (j i)) :
    boxProblemsAlongTree_aux_storage N (fun i ↦ boxProblemsAlongTree_aux_encode (F i)) := by
  unfold boxProblemsAlongTree_aux_storage
  have twice := (Small.const 2).mul hm
  have cell := (((hj.mul ((hg.add twice).add (.const 4))).add hj).add twice).add (.const 10)
  refine WordCost.vec hl (WordCost.vec (hl.pull Sigma.fst) ?_)
  exact ((cell.pull Sigma.fst).pull Sigma.fst).mono
    fun i ↦ boxProblemsAlongTree_aux_cellSize (F i.1.1 i.1.2 i.2)

private theorem boxProblemsAlongTree_aux_initialize
    (count : RunT N R s (fun i ↦ .idx (l i))) :
    RunT N R s (fun i ↦ boxProblemsAlongTree_aux_encode
      (boxProblemsAlongTree_aux_init (B i) (T i) (j i))) := by
  refine boxProblemsAlongTree_aux_tab count ?_
  have arg := boxProblemsAlongTree_aux_indexArg count
  have ct := compT (leftT arg) (pullT count Sigma.fst)
  refine boxProblemsAlongTree_aux_tab ct ?_
  obtain ⟨yes,no⟩ := boxProblemsAlongTree_aux_constBits
    (rightT (boxProblemsAlongTree_aux_indexArg ct))
  exact pairT yes no

private theorem boxProblemsAlongTree_aux_finish
    {F : ∀ i, FrameT (B i) (T i) (j i)}
    (result : RunT N R s (fun i ↦ boxProblemsAlongTree_aux_encode (F i))) :
    DoesT N R s (fun i out ↦
      (out = boxProblemsAlongTree_aux_again ∧ ∀ u, (F i u u).table = none) ∨
      ∃ u t ans, (F i u u).table = some t ∧ out = .pair (.bit false) ans ∧
        boxProblemsAlongTree_aux_lookup (B i) t ans) := by
  let a := fun i u ↦ (F i u u).data
  let P := fun i u ans ↦ ∃ t, (F i u u).table = some t ∧
    boxProblemsAlongTree_aux_lookup (B i) t ans
  have diagonal : RunT N R s (fun i ↦ .vec (l i) (a i)) := by
    have count := lenT result
    have arg := boxProblemsAlongTree_aux_indexArg count
    have row := boxProblemsAlongTree_aux_get (j := fun i : Steps l ↦ i.2)
      (compT (leftT arg) (pullT result Sigma.fst)) (rightT arg)
    have item := boxProblemsAlongTree_aux_get (j := fun i : Steps l ↦ i.2) row (rightT arg)
    exact boxProblemsAlongTree_aux_tab count item
  have spec (i u) : a i u = boxProblemsAlongTree_aux_again ∨
      ∃ ans, a i u = .pair (.bit false) ans ∧ P i u ans := by
    rcases (F i u u).spec with ⟨_,e⟩ | ⟨t,ans,he,e,h⟩
    · exact .inl e
    · exact .inr ⟨ans,e,t,he,by simpa only [↓reduceIte] using h⟩
  obtain ⟨out,run,h⟩ := boxProblemsAlongTree_aux_select diagonal spec
  refine ⟨out,run,fun i ↦ ?_⟩
  rcases h i with ⟨e,missing⟩ | ⟨u,ans,e,t,ht,good⟩
  · refine .inl ⟨e,fun u ↦ ?_⟩
    rcases (F i u u).spec with ⟨ht,_⟩ | ⟨t,ans,_,he,_⟩
    · exact ht
    · have eq := he.symm.trans (missing u)
      simp [boxProblemsAlongTree_aux_again] at eq
  · exact .inr ⟨u,t,ans,ht,e,good⟩

end Messages

section Trial

private structure boxProblemsAlongTree_aux_Finite (D g k : ℕ) where
  n : ℕ
  v : ℕ
  p : ℕ
  L : RationalSpace (Fin n)
  A : Presentation n p
  B : Box n
  T : SpaceTree n v
  a : Fin n → ℤ
  b : Fin n → ℤ
  W : ℕ
  guess : ℕ
  desc : A.Describes L
  group : B.labels.m ≤ g
  leaves : T.LeafBounds L D k
  lo : B.lower = some ∘ a
  hi : B.upper = some ∘ b
  valid : a ≤ b
  width : ∀ i, b i - a i ≤ (W : ℤ)

local notation "FiniteT" => boxProblemsAlongTree_aux_Finite
local notation "FrameT" => boxProblemsAlongTree_aux_Frame
local notation "encodeT" => boxProblemsAlongTree_aux_encode

variable {D g k : ℕ}

private def boxProblemsAlongTree_aux_cost (x : FiniteT D g k) :=
  x.n + x.W + x.guess + x.v + x.p

private def boxProblemsAlongTree_aux_sourceData (x : FiniteT D g k) : Value :=
  start (.pair (boxProblemsAlongTree_aux_trialData x.A x.B x.T x.a x.b) (.idx x.guess))

private def boxProblemsAlongTree_aux_registers (x : FiniteT D g k) :=
  x.n + x.v + x.p + (boxProblemsAlongTree_aux_sourceData x).width

private def boxProblemsAlongTree_aux_limit (x : FiniteT D g k) := x.B.labels.m * x.guess

local notation "costT" => boxProblemsAlongTree_aux_cost
local notation "srcT" => boxProblemsAlongTree_aux_sourceData
local notation "regT" => boxProblemsAlongTree_aux_registers
local notation "limitT" => boxProblemsAlongTree_aux_limit

private theorem boxProblemsAlongTree_aux_sourceSize :
    Time (fun x : FiniteT D g k ↦ costT x) (fun x ↦ (srcT x).words) := by
  let Ω := FiniteT D g k
  let N := fun x : Ω ↦ costT x
  have hn : Time N (fun x ↦ x.n) := Small.base.mono fun i ↦ by unfold N boxProblemsAlongTree_aux_cost; omega
  have hv : Time N (fun x ↦ x.v) := Small.base.mono fun i ↦ by unfold N boxProblemsAlongTree_aux_cost; omega
  have hp : Time N (fun x ↦ x.p) := Small.base.mono fun i ↦ by unfold N boxProblemsAlongTree_aux_cost; omega
  have hj : Time N (fun x ↦ x.guess) := Small.base.mono fun i ↦ by unfold N boxProblemsAlongTree_aux_cost; omega
  have hg : Time N (fun x ↦ x.B.labels.m) := (Small.const g).mono fun i ↦ i.group
  have old := boxProblemsAlongTree_aux_inputWords (Ω := Ω) (A := fun x ↦ x.A)
    (B := fun x ↦ x.B) (T := fun x ↦ x.T) (c := fun _ ↦ 0) hn hv hp hg
  have mat : Time N (fun x ↦ x.A.input.words) := old.mono fun i ↦ by
    simp only [start,SpaceTree.problemInput,Value.words]
    omega
  have tree : Time N (fun x ↦ x.T.input.words) := old.mono fun i ↦ by
    simp only [start,SpaceTree.problemInput,Value.words]
    omega
  have labels : Time N (fun x ↦ x.B.labels.input.words) := old.mono fun i ↦ by
    simp only [start,SpaceTree.problemInput,Box.input,Value.words]
    omega
  exact WordCost.pair (.const 4) (WordCost.pair
    (WordCost.pair (WordCost.pair mat tree) (WordCost.pair (WordCost.fractions hn)
      (WordCost.pair (WordCost.pair (WordCost.vec hn (.const 1)) (WordCost.vec hn (.const 1)))
        (WordCost.pair (WordCost.vec hn (.const 1)) labels)))) (hj.add (.const 1)))

/-- All cells, including those computed before a trial succeeds, store only
points of their respective boxes. This invariant bounds the register width
uniformly in the round number. -/
private def boxProblemsAlongTree_aux_validFrame (x : FiniteT D g k)
    {r : ℕ} (Q : Matrix (Fin r) (Fin x.n) ℤ) (F : FrameT x.B x.T (limitT x)) :=
  ∀ u w t, (F u w).table = some t →
    Interface.Best Q x.B (Interface.Points x.B x.L (x.T.shore u w)) t

/-- Local computation for a specified oriented edge, or a final root if the
two indices coincide. All inputs, including the previous messages, are read
from the same source. -/
private def boxProblemsAlongTree_aux_Transition (D g k : ℕ) : Prop :=
  ∀ {Ω : Type 1} (x : Ω → FiniteT D g k) {s : Ω → Value} {r : Ω → ℕ}
    (Q : ∀ i, Matrix (Fin (r i)) (Fin (x i).n) ℤ)
    (F : ∀ i, FrameT (x i).B (x i).T (limitT (x i))) (u w : ∀ i, Fin (x i).v),
    (∀ i, kernel (Q i) = (x i).L) → (∀ i, r i ≤ (x i).n) →
    (∀ i, boxProblemsAlongTree_aux_validFrame (x i) (Q i) (F i)) →
    RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ srcT (x i)) →
    RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .integerMatrix (Q i)) →
    RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ encodeT (F i)) →
    RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .idx (u i).val) →
    RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .idx (w i).val) →
    DoesT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i y ↦
      ∃ c : boxProblemsAlongTree_aux_Cell (x i).B ((x i).T.shore (u i) (w i))
          (limitT (x i)) (u i = w i), y = c.data ∧
        boxProblemsAlongTree_aux_step (Q i) (x i).B (x i).L (x i).T (limitT (x i))
          (fun a b ↦ (F i a b).table) (u i) (w i) c.table)

private theorem boxProblemsAlongTree_aux_advance
    (trans : boxProblemsAlongTree_aux_Transition D g k)
    {Ω : Type 1} (x : Ω → FiniteT D g k) {s : Ω → Value} {r : Ω → ℕ}
    (Q : ∀ i, Matrix (Fin (r i)) (Fin (x i).n) ℤ)
    (F : ∀ i, FrameT (x i).B (x i).T (limitT (x i)))
    (hQ : ∀ i, kernel (Q i) = (x i).L) (hr : ∀ i, r i ≤ (x i).n)
    (valid : ∀ i, boxProblemsAlongTree_aux_validFrame (x i) (Q i) (F i))
    (data : RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ srcT (x i)))
    (eqs : RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .integerMatrix (Q i)))
    (prev : RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ encodeT (F i))) :
    ∃ G : ∀ i, FrameT (x i).B (x i).T (limitT (x i)),
      RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ encodeT (G i)) ∧
      ∀ i u w, boxProblemsAlongTree_aux_step (Q i) (x i).B (x i).L (x i).T (limitT (x i))
        (fun a b ↦ (F i a b).table) u w (G i u w).table := by
  let m := fun i ↦ (x i).v
  let U := Steps m
  let W := Steps (fun i : U ↦ m i.1)
  let π := fun i : W ↦ i.1.1
  have count := lenT prev
  have row := boxProblemsAlongTree_aux_indexArg count
  have second := compT (leftT row) (pullT count Sigma.fst)
  have col := boxProblemsAlongTree_aux_indexArg second
  have arg := leftT (leftT col)
  obtain ⟨y,run,spec⟩ := trans (fun i : W ↦ x (π i)) (fun i ↦ Q (π i))
    (fun i ↦ F (π i)) (fun i ↦ i.1.2) (fun i ↦ i.2)
    (fun i ↦ hQ _) (fun i ↦ hr _) (fun i ↦ valid _) (compT arg (pullT data π)) (compT arg (pullT eqs π))
    (compT arg (pullT prev π)) (rightT (leftT col)) (rightT col)
  choose c he ok using spec
  rw [funext he] at run
  exact ⟨fun i u w ↦ c ⟨⟨i,u⟩,w⟩,boxProblemsAlongTree_aux_tab count
    (boxProblemsAlongTree_aux_tab second run),fun i u w ↦ ok ⟨⟨i,u⟩,w⟩⟩

private theorem boxProblemsAlongTree_aux_preserve {x : FiniteT D g k}
    {Q : Matrix (Fin r) (Fin x.n) ℤ} {F G : FrameT x.B x.T (limitT x)}
    (hQ : kernel Q = x.L) (hr : r ≤ x.n)
    (prev : boxProblemsAlongTree_aux_validFrame x Q F)
    (step : ∀ u w, boxProblemsAlongTree_aux_step Q x.B x.L x.T (limitT x)
      (fun a b ↦ (F a b).table) u w (G u w).table) :
    boxProblemsAlongTree_aux_validFrame x Q G := by
  intro u w t ht
  obtain ⟨m,P,U,hm,hdj,hcov,parts,h⟩ := step u w
  rcases h with ⟨he,_⟩ | ⟨ts,t',hs,best,he⟩
  · rw [he] at ht; contradiction
  rw [he] at ht
  split at ht
  · cases ht
    obtain ⟨_,_,_,rule⟩ := interfaceTableRule
    refine (rule x.L x.B Q _ P ts hQ hr hm hdj hcov ?_).2.1 _ best
    intro i
    rcases parts i with ⟨_,_,a,ha,hbest⟩ | ⟨z,_,_,hp,ha⟩
    · rwa [Option.some.inj ((hs i).symm.trans ha)]
    · rw [hp]
      exact prev z u _ (ha.symm.trans (hs i))
  · contradiction

private theorem boxProblemsAlongTree_aux_frameWidth {x : FiniteT D g k}
    {Q : Matrix (Fin r) (Fin x.n) ℤ} {F : FrameT x.B x.T (limitT x)}
    (h : boxProblemsAlongTree_aux_validFrame x Q F) :
    (encodeT F).width ≤ (srcT x).width := by
  have ends : max (Value.integerVector x.a).width (Value.integerVector x.b).width ≤
      (srcT x).width := by
    simp only [boxProblemsAlongTree_aux_sourceData, start, boxProblemsAlongTree_aux_trialData,
      Value.width]
    omega
  refine Finset.sup_le fun u _ ↦ Finset.sup_le fun w _ ↦ ?_
  change (F u w).data.width ≤ (srcT x).width
  rcases (F u w).spec with ⟨_,he⟩ | ⟨t,y,ht,he,hy⟩
  · rw [he]; exact Nat.zero_le _
  have point (z) (hz : z ∈ t) : (Value.integerVector z).width ≤ (srcT x).width := by
    have mem := (h u w t ht).1 hz
    apply le_trans _ ends
    refine Finset.sup_le fun j _ ↦ ?_
    have bound : (z j).natAbs ≤ max (x.a j).natAbs (x.b j).natAbs := by
      by_cases hj : j ∈ x.T.shore u w
      · have lo := mem.2.2.1 j hj _ (by rw [x.lo]; rfl)
        have hi := mem.2.2.2 j hj _ (by rw [x.hi]; rfl)
        omega
      · rw [mem.1 j hj]; exact Nat.zero_le _
    have lo := Finset.le_sup (f := fun i ↦ (Value.rat (x.a i)).width) (Finset.mem_univ j)
    have hi := Finset.le_sup (f := fun i ↦ (Value.rat (x.b i)).width) (Finset.mem_univ j)
    have size := Nat.size_le_size bound
    simp only [Value.width,Value.integerVector,Value.rats,RationalTape.ratSize,
      Rat.num_intCast,Rat.den_intCast] at lo hi ⊢
    rw [max_def] at size
    split at size <;> omega
  rw [he]
  refine max_le (Nat.zero_le _) ?_
  split at hy
  · rcases hy with ⟨e,_⟩ | ⟨z,hz,_,e⟩
    · rw [e]; exact Nat.zero_le _
    · rw [e]
      exact max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (point z hz))
  · obtain ⟨_,e,rfl⟩ := hy
    exact max_le (Finset.sup_le fun _ _ ↦ Nat.zero_le _)
      (Finset.sup_le fun j _ ↦ max_le (Nat.zero_le _) (point _ (e j).property))

attribute [local irreducible] boxProblemsAlongTree_aux_encode
  boxProblemsAlongTree_aux_storage

set_option maxHeartbeats 900000 in
private theorem boxProblemsAlongTree_aux_trial
    (trans : boxProblemsAlongTree_aux_Transition D g k) :
    ∃ q d e, boxProblemsAlongTree_aux_TrialProgram D g k q d e := by
  let Ω := FiniteT D g k
  let N := fun i : Ω ↦ costT i
  let R := fun i : Ω ↦ regT i
  let s := fun i : Ω ↦ srcT i
  have size : Time N (fun i ↦ (s i).words) := boxProblemsAlongTree_aux_sourceSize
  have arg : RunT N R s s := boxProblemsAlongTree_aux_arg size
    (Small.base.mono fun i ↦ Nat.le_add_left _ _)
  have given := leftT (leftT (leftT (rightT arg)))
  obtain ⟨M,mat,desc⟩ := boxProblemsAlongTree_aux_equationRun
    (L := fun i : Ω ↦ i.L) (A := fun i ↦ i.A)
    (Small.base.mono fun i ↦ by unfold R boxProblemsAlongTree_aux_registers; omega)
    (Small.base.mono fun i ↦ by unfold R boxProblemsAlongTree_aux_registers; omega)
    (fun i ↦ i.desc) (leftT arg) given
  choose r Q he hk hr using desc
  rw [funext he] at mat
  let X := fun i : Ω ↦ {f // boxProblemsAlongTree_aux_validFrame i (Q i) f}
  let initial := fun i : Ω ↦ (⟨boxProblemsAlongTree_aux_init i.B i.T (limitT i),
    fun _ _ _ h ↦ nomatch h⟩ : X i)
  let code := fun (i : Ω) (f : X i) ↦ encodeT f.val
  have count := lenT (leftT (rightT (leftT (leftT (rightT arg)))))
  have hn : Time N (fun i ↦ i.n) :=
    Small.base.mono fun i ↦ by unfold N boxProblemsAlongTree_aux_cost; omega
  have hv : Time N (fun i ↦ i.v) := boxProblemsAlongTree_aux_idx count
  have hg : Time N (fun i ↦ i.B.labels.m) := (Small.const g).mono fun i ↦ i.group
  have hl : Time N (fun i ↦ limitT i) :=
    hg.mul (boxProblemsAlongTree_aux_idx (rightT (rightT arg)))
  have frameSize : boxProblemsAlongTree_aux_storage (fun i : Sigma X ↦ N i.1)
      (fun i ↦ code i.1 i.2) :=
    boxProblemsAlongTree_aux_frameSize (T := fun i : Sigma X ↦ i.1.T)
      (B := fun i ↦ i.1.B) (hn.pull Sigma.fst) (hv.pull Sigma.fst) (hl.pull Sigma.fst)
      (hg.pull Sigma.fst) (fun i ↦ i.2.val)
  have initialBits := boxProblemsAlongTree_aux_inputWidth arg
  have input := boxProblemsAlongTree_aux_enter (s := s) code size initialBits
    ((initialBits.pull Sigma.fst).mono fun i ↦ boxProblemsAlongTree_aux_frameWidth i.2.property)
    frameSize
  obtain ⟨G,update,good⟩ := boxProblemsAlongTree_aux_advance trans
    (fun i : Sigma X ↦ i.1) (fun i ↦ Q i.1) (fun i ↦ i.2.val)
    (fun i ↦ hk _) (fun i ↦ hr _) (fun i ↦ i.2.property) (leftT input)
    (compT (leftT input) (pullT mat Sigma.fst)) (rightT input)
  let next := fun (i : Ω) (f : X i) ↦ (⟨G ⟨i,f⟩,
    boxProblemsAlongTree_aux_preserve (hk i) (hr i) f.property (good ⟨i,f⟩)⟩ : X i)
  let F := fun (i : Ω) d ↦ (next i)^[d] (initial i)
  have first : RunT N R s (fun i ↦ code i (initial i)) :=
    boxProblemsAlongTree_aux_initialize (B := fun i ↦ i.B) (T := fun i ↦ i.T)
      (j := fun i ↦ limitT i) count
  have last := boxProblemsAlongTree_aux_iterate code initial next count first frameSize update
  obtain ⟨out,⟨prog,c,exec,no,time,bits⟩,ok⟩ := boxProblemsAlongTree_aux_finish
    (F := fun i : Ω ↦ (F i i.v).val) last
  have valid (i : Ω) : boxProblemsAlongTree_aux_trialOutput i.B i.L i.T i.guess (out i) := by
    let R := fun (d : ℕ) u w ↦ ((F i d).val u w).table
    have zero : ∀ u w, R 0 u w = none := fun _ _ ↦ rfl
    have step (d : ℕ) (_ : d < i.v) (u w) :
        boxProblemsAlongTree_aux_step (Q i) i.B i.L i.T (limitT i)
          (R d) u w (R (d+1) u w) := by
      have eq : F i (d+1) = next i (F i d) := Function.iterate_succ_apply' _ _ _
      unfold R
      rw [eq]
      exact good ⟨i,F i d⟩ u w
    exact ⟨r i,Q i,R,hk i,hr i,⟨zero,step⟩,ok i⟩
  obtain ⟨d,bd⟩ := time.bound
  obtain ⟨e,be⟩ := bits.bound
  refine ⟨prog,d,e,?_⟩
  intro n v p L A B T a b W j hA hm ht hab hw
  let C := {B with lower := some ∘ a, upper := some ∘ b}
  let i : Ω := ⟨n,v,p,L,A,C,T,a,b,W,j,hA,hm,ht,rfl,rfl,hab,hw⟩
  exact ⟨c i,out i,exec i,no i,bd i,be i,valid i⟩

end Trial

section LocalTables

open GroupSFM GroupConstrainedIP.Certificates
local notation "FiniteT" => boxProblemsAlongTree_aux_Finite
local notation "FrameT" => boxProblemsAlongTree_aux_Frame
local notation "encodeT" => boxProblemsAlongTree_aux_encode
local notation "costT" => boxProblemsAlongTree_aux_cost
local notation "srcT" => boxProblemsAlongTree_aux_sourceData
local notation "regT" => boxProblemsAlongTree_aux_registers
local notation "limitT" => boxProblemsAlongTree_aux_limit
local notation "inputsT" => boxProblemsAlongTree_aux_inputs
local notation "partT" => boxProblemsAlongTree_aux_part
local notation "orderT" => boxProblemsAlongTree_aux_order
local notation "arrayT" => boxProblemsAlongTree_aux_array
local notation "TableT" => boxProblemsAlongTree_aux_Table

variable {D g k : ℕ} {Ω : Type*} {s : Ω → Value} {m l N R : Ω → ℕ}

private theorem boxProblemsAlongTree_aux_enumerate
    (hm : Time R m) (hl : Time R l)
    {T : ∀ i, SpaceTree (m i) (l i)} {u w : ∀ i, Fin (l i)}
    (unit : RunT N R s (fun _ ↦ Seed.seed true))
    (tree : RunT N R s (fun i ↦ (T i).input))
    (hu : RunT N R s (fun i ↦ .idx (u i).val)) (hw : RunT N R s (fun i ↦ .idx (w i).val)) :
    RunT N R s (fun i ↦ .indices fun j ↦ ((orderT (inputsT (T i) (u i) (w i)) j).val).val) := by
  let C := fun i ↦ inputsT (T i) (u i) (w i)
  have data := pairT tree (pairT hu hw)
  let E := boxProblemsAlongTree_aux_localEnv
    (fun i ↦ (T i).input.pair (.pair (.idx (u i).val) (.idx (w i).val)))
  have a := Run.arg E
  have adj : SP E (fun i ↦ .vec (l i) fun x ↦ .vec (l i) fun y ↦
      .bit (decide ((T i).graph.Adj x y))) := a.fst.fst
  have leaves : SP E (fun i ↦ .vec (m i) fun x ↦ .idx ((T i).leaf x).val) := a.fst.snd
  have left : SP E (fun i ↦ .idx (u i).val) := a.snd.fst
  have right : SP E (fun i ↦ .idx (w i).val) := a.snd.snd
  have present : SP E (fun i ↦ .bit (decide (∃ j, (T i).leaf j = u i))) := by
    refine leaves.len.any fun _ r j ↦ ?_
    exact ((leaves.pull r).get (i := Sigma.snd) j).eqFin (left.pull r)
  have mask : SP E (fun i ↦ .mask (C i).toFinset) := by
    refine adj.len.mask fun _ r j ↦ ?_
    have edge := ((adj.pull r).get (i := Sigma.snd) j).get
      (i := fun i ↦ u i.1) (left.pull r)
    refine (((j.eqFin (left.pull r)).conj (present.pull r)).disj
      (edge.conj (j.eqFin (right.pull r)).neg)).iff fun i ↦ ?_
    rw [Set.mem_toFinset]
    rfl
  exact boxProblemsAlongTree_aux_local unit data
    (WordCost.pair (WordCost.pair (WordCost.vec hl (WordCost.vec (hl.pull _) (.const 1)))
      (WordCost.vec hm (WordCost.index (hl.pull _))))
      (WordCost.pair (WordCost.index hl) (WordCost.index hl)))
    (mask.orderedIndices (r := fun i ↦ (C i).toFinset.card) fun _ ↦ rfl)

/-- The payload of a completed input to the merge. -/
private def boxProblemsAlongTree_aux_payload (B : Box n) (S : Set (Fin n))
    (t : TableT n) (e : Fin t.card ≃ ↥t) : Value :=
  .pair (.mask S.toFinset) (arrayT B t e)

private def boxProblemsAlongTree_aux_optional (B : Box n) (S : Set (Fin n))
    (U : Option (TableT n)) (data : Value) :=
  (U = none ∧ data = boxProblemsAlongTree_aux_again) ∨
    ∃ t e, U = some t ∧ data = .pair (.bit false) (boxProblemsAlongTree_aux_payload B S t e)

private def boxProblemsAlongTree_aux_Leaf (D g k : ℕ) : Prop :=
  ∀ {Ω : Type 1} (x : Ω → FiniteT D g k) {s : Ω → Value} {r : Ω → ℕ}
    (Q : ∀ i, Matrix (Fin (r i)) (Fin (x i).n) ℤ) (u : ∀ i, Fin (x i).v),
    (∀ i, kernel (Q i) = (x i).L) → (∀ i, r i ≤ (x i).n) →
    (∀ i, ((x i).T.part (u i)).Nonempty) →
    RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ srcT (x i)) →
    RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .integerMatrix (Q i)) →
    RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .idx (u i).val) →
    DoesT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i out ↦
      ∃ t e, out = boxProblemsAlongTree_aux_payload (x i).B ((x i).T.part (u i)) t e ∧
        Interface.Best (Q i) (x i).B
          (Interface.Points (x i).B (x i).L ((x i).T.part (u i))) t)

private def boxProblemsAlongTree_aux_Merge (D g k : ℕ) : Prop :=
  ∀ {Ω : Type 1} (x : Ω → FiniteT D g k) {s : Ω → Value} {r m : Ω → ℕ}
    (Q : ∀ i, Matrix (Fin (r i)) (Fin (x i).n) ℤ)
    (P : ∀ i, Fin (m i) → Set (Fin (x i).n)) (S : ∀ i, Set (Fin (x i).n))
    (ts : ∀ i, Fin (m i) → TableT (x i).n) (e : ∀ i j, Fin (ts i j).card ≃ ↥(ts i j)),
    (∀ i, kernel (Q i) = (x i).L) → (∀ i, r i ≤ (x i).n) → (∀ i, m i ≤ 3) →
    (∀ i, Pairwise fun a b ↦ Disjoint (P i a) (P i b)) → (∀ i, (⋃ j, P i j) = S i) →
    (∀ i j, Interface.Best (Q i) (x i).B (Interface.Points (x i).B (x i).L (P i j)) (ts i j)) →
    RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ srcT (x i)) →
    RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .integerMatrix (Q i)) →
    RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .vec (m i) fun j ↦
      .pair (.bit false) (boxProblemsAlongTree_aux_payload (x i).B (P i j) (ts i j) (e i j))) →
    DoesT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i out ↦
      ∃ t f, out = boxProblemsAlongTree_aux_payload (x i).B (S i) t f ∧
        Interface.Best (Q i) (x i).B (Interface.Kept (Q i) (x i).B (S i) (ts i)) t)

private theorem boxProblemsAlongTree_aux_lookupRun
    {B : ∀ i, Box (m i)} {t : ∀ i, TableT (m i)} {e : ∀ i, Fin (t i).card ≃ ↥(t i)}
    (arr : RunT N R s (fun i ↦ arrayT (B i) (t i) (e i)))
    (target : RunT N R s (fun i ↦ .groupIndex (B i).labels.e (B i).labels.r)) :
    DoesT N R s (fun i ↦ boxProblemsAlongTree_aux_lookup (B i) (t i)) := by
  let size := fun i ↦ (t i).card
  let z := fun i j ↦ (e i j).val
  let P := fun i j ↦ label (B i).labels (z i j) = (B i).labels.r
  let y := fun i j ↦ Value.ipAnswer (.optimal (z i j))
  let a := fun i j ↦ if P i j then Value.pair (.bit false) (y i j)
    else boxProblemsAlongTree_aux_again
  have ct := lenT arr
  have flags : RunT N R s (fun i ↦ .vec (size i) (a i)) := by
    have arg := boxProblemsAlongTree_aux_indexArg ct
    have row := boxProblemsAlongTree_aux_get (j := fun i : Steps size ↦ i.2)
      (compT (leftT arg) (pullT arr Sigma.fst)) (rightT arg)
    have r := compT (leftT arg) (pullT target Sigma.fst)
    have test : RunT (fun i : Steps size ↦ N i.1) (fun i ↦ R i.1)
        (fun i ↦ .pair (s i.1) (.idx i.2.val)) (fun i ↦ .bit (decide (P i.1 i.2))) := by
      refine boxProblemsAlongTree_aux_bit .eq (pairT (leftT row) r) ?_
      intro i
      simp [Value.groupIndex,Prim.eval,Fin.val_inj,P,z]
    obtain ⟨yes,no⟩ := boxProblemsAlongTree_aux_constBits (rightT arg)
    refine boxProblemsAlongTree_aux_tab ct (boxProblemsAlongTree_aux_branch test ?_ ?_)
    · convert pullT (pairT no (pairT yes (pairT no (rightT row))))
        (@Subtype.val _ (fun i : Steps size ↦ P i.1 i.2)) using 2
      rename_i i
      exact ite_eq_left i.property
    · convert pullT (pairT yes no)
        (@Subtype.val _ (fun i : Steps size ↦ ¬ P i.1 i.2)) using 2
      rename_i i
      exact ite_eq_right i.property
  have spec (i j) : a i j = boxProblemsAlongTree_aux_again ∨
      ∃ out, a i j = .pair (.bit false) out ∧ P i j ∧ out = y i j := by
    by_cases h : P i j
    · exact .inr ⟨_,ite_eq_left h,h,rfl⟩
    · exact .inl (ite_eq_right h)
  obtain ⟨out,run,good⟩ := boxProblemsAlongTree_aux_select
    (P := fun i j out ↦ P i j ∧ out = y i j) flags spec
  let empty := fun i ↦ out i = boxProblemsAlongTree_aux_again
  have miss : RunT N R s (fun i ↦ .bit (decide (empty i))) := by
    refine boxProblemsAlongTree_aux_bit .fst run ?_
    intro i
    rcases good i with ⟨h,_⟩ | ⟨_,_,h,_⟩ <;> simp [empty,h,boxProblemsAlongTree_aux_again,Prim.eval]
  refine boxProblemsAlongTree_aux_split miss ?_ ?_
  · have no := (boxProblemsAlongTree_aux_constBits ct).2
    refine ⟨_,pullT (pairT no no) Subtype.val,fun i ↦ .inl ⟨rfl,?_⟩⟩
    intro x hx he
    rcases good i.val with ⟨_,all⟩ | ⟨_,_,h,_⟩
    · obtain ⟨j,hj⟩ := (e i.val).surjective ⟨x,hx⟩
      have hit : P i.val j := by simpa only [P,z,hj] using he
      have := all j
      simp [a,hit,boxProblemsAlongTree_aux_again] at this
    · have := h.symm.trans i.property
      simp [boxProblemsAlongTree_aux_again] at this
  · let F := {i // ¬ empty i}
    have existsHit (i : F) : ∃ j, out i.val = .pair (.bit false) (y i.val j) ∧ P i.val j := by
      obtain ⟨j,_,h,hp,rfl⟩ := (good i.val).resolve_left fun h ↦ i.property h.1
      exact ⟨j,h,hp⟩
    choose j h hp using existsHit
    have raw := pullT run (@Subtype.val _ (fun i ↦ ¬ empty i))
    rw [show (fun i : F ↦ out i.val) = _ from funext h] at raw
    exact ⟨_,rightT raw,fun i ↦ .inr ⟨_,(e i.val (j i)).property,hp i,rfl⟩⟩

private theorem boxProblemsAlongTree_aux_pack
    {B : ∀ i, Box (m i)} {S : ∀ i, Set (Fin (m i))} {u w : ∀ i, Fin (l i)}
    {t : ∀ i, TableT (m i)} {e : ∀ i, Fin (t i).card ≃ ↥(t i)}
    {cap : Ω → ℕ}
    (data : RunT N R s (fun i ↦ boxProblemsAlongTree_aux_payload (B i) (S i) (t i) (e i)))
    (target : RunT N R s (fun i ↦ .groupIndex (B i).labels.e (B i).labels.r))
    (hu : RunT N R s (fun i ↦ .idx (u i).val)) (hw : RunT N R s (fun i ↦ .idx (w i).val))
    (hc : RunT N R s (fun i ↦ .idx (cap i))) :
    DoesT N R s (fun i out ↦
      ∃ c : boxProblemsAlongTree_aux_Cell (B i) (S i) (cap i) (u i = w i),
        out = c.data ∧ c.table = if u i = w i ∨ (t i).card ≤ cap i then some (t i) else none) := by
  have root : RunT N R s (fun i ↦ .bit (decide (u i = w i))) :=
    boxProblemsAlongTree_aux_bit .eq (pairT hu hw) fun _ ↦ by simp [Prim.eval,Fin.val_inj]
  obtain ⟨yes,no⟩ := boxProblemsAlongTree_aux_constBits hc
  refine boxProblemsAlongTree_aux_split root ?_ ?_
  · have lookup := boxProblemsAlongTree_aux_lookupRun (B := B) (t := t) (e := e)
      (rightT data) target
    obtain ⟨ans,prog,spec⟩ := lookup
    refine ⟨_,pullT (pairT no prog) Subtype.val,fun i ↦ ?_⟩
    exact ⟨⟨some (t i.val),_,.inr ⟨_,_,rfl,rfl,by rw [ite_eq_left i.property]; exact spec _⟩⟩,
      rfl,(ite_eq_left (Or.inl i.property)).symm⟩
  · let E := {i // ¬u i = w i}
    have fits : RunT N R s (fun i ↦ .bit (decide ((t i).card ≤ cap i))) := by
      have test : RunT N R s (fun i ↦ .bit (decide (cap i < (t i).card))) :=
        boxProblemsAlongTree_aux_bit .lt (pairT hc (lenT (rightT data))) fun _ ↦ rfl
      refine boxProblemsAlongTree_aux_bit .not test fun i ↦ ?_
      rcases lt_or_ge (cap i) (t i).card with h | h
      · simp [Prim.eval,h,not_le.mpr h]
      · simp [Prim.eval,h,not_lt.mpr h]
    refine boxProblemsAlongTree_aux_split (pullT fits (fun i : E ↦ i.val)) ?_ ?_
    · refine ⟨_,pullT (pairT no data) (fun i : {i : E // (t i.val).card ≤ cap i.val} ↦
        i.val.val),fun i ↦ ?_⟩
      exact ⟨⟨some (t i.val.val),_,.inr ⟨_,_,rfl,rfl,by rw [ite_eq_right i.val.property]; exact ⟨i.property,e _,rfl⟩⟩⟩,
        rfl,(ite_eq_left (Or.inr i.property)).symm⟩
    · refine ⟨_,pullT (pairT yes no) (fun i : {i : E // ¬ (t i.val).card ≤ cap i.val} ↦
        i.val.val),fun i ↦ ?_⟩
      exact ⟨⟨none,_,.inl ⟨rfl,rfl⟩⟩,rfl,(ite_eq_right (not_or.mpr
        ⟨i.val.property,i.property⟩)).symm⟩

private def boxProblemsAlongTree_aux_piece (x : FiniteT D g k)
    (Q : Matrix (Fin r) (Fin x.n) ℤ) (F : FrameT x.B x.T (limitT x))
    (u w z : Fin x.v) (P : Set (Fin x.n)) (U : Option (TableT x.n)) :=
  (P = x.T.part u ∧ (x.T.part u).Nonempty ∧
    ∃ t, U = some t ∧ Interface.Best Q x.B (Interface.Points x.B x.L P) t) ∨
  (x.T.graph.Adj z u ∧ z ≠ w ∧ P = x.T.shore z u ∧ U = (F z u).table)

private theorem boxProblemsAlongTree_aux_pieceRun
    (leaf : boxProblemsAlongTree_aux_Leaf D g k)
    {Δ : Type 1} (x : Δ → FiniteT D g k) {s : Δ → Value} {r : Δ → ℕ}
    (Q : ∀ i, Matrix (Fin (r i)) (Fin (x i).n) ℤ)
    (F : ∀ i, FrameT (x i).B (x i).T (limitT (x i))) (u w z : ∀ i, Fin (x i).v)
    (hQ : ∀ i, kernel (Q i) = (x i).L) (hr : ∀ i, r i ≤ (x i).n)
    (mem : ∀ i, z i ∈ inputsT (x i).T (u i) (w i))
    (data : RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ srcT (x i)))
    (eqs : RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .integerMatrix (Q i)))
    (prev : RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ encodeT (F i)))
    (hu : RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .idx (u i).val))
    (hz : RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .idx (z i).val)) :
    DoesT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i y ↦
      let P := partT (x i).T (u i) (z i)
      ∃ U, boxProblemsAlongTree_aux_optional (x i).B P U y ∧
        boxProblemsAlongTree_aux_piece (x i) (Q i) (F i) (u i) (w i) (z i) P U) := by
  let N := fun i ↦ costT (x i)
  let R := fun i ↦ regT (x i)
  have test : RunT N R s (fun i ↦ .bit (decide (z i = u i))) :=
    boxProblemsAlongTree_aux_bit .eq (pairT hz hu) fun _ ↦ by simp [Prim.eval,Fin.val_inj]
  refine boxProblemsAlongTree_aux_split test ?_ ?_
  · let E := {i // z i = u i}
    have nonempty (i : E) : ((x i.val).T.part (u i.val)).Nonempty :=
      ((mem i.val).resolve_right fun h ↦ h.1.ne i.property).2
    obtain ⟨out,run,ok⟩ := leaf (fun i : E ↦ x i.val) (fun i ↦ Q i.val) (fun i ↦ u i.val)
      (fun _ ↦ hQ _) (fun _ ↦ hr _) nonempty (pullT data Subtype.val)
      (pullT eqs Subtype.val) (pullT hu Subtype.val)
    have no := (boxProblemsAlongTree_aux_constBits hu).2
    refine ⟨_,pairT (pullT no Subtype.val) run,fun i ↦ ?_⟩
    obtain ⟨t,e,he,ht⟩ := ok i
    dsimp only [boxProblemsAlongTree_aux_part]
    rw [ite_eq_left i.property]
    exact ⟨some t,.inr ⟨t,e,rfl,congrArg (Value.pair _) he⟩,
      .inl ⟨rfl,nonempty i,t,rfl,ht⟩⟩
  · have row := boxProblemsAlongTree_aux_get (j := z) prev hz
    have item := boxProblemsAlongTree_aux_get (j := u) row hu
    refine ⟨_,pullT item Subtype.val,fun i ↦ ?_⟩
    obtain ⟨ha,hn⟩ := (mem i.val).resolve_left fun h ↦ i.property h.1
    dsimp only [boxProblemsAlongTree_aux_part]
    rw [ite_eq_right i.property]
    refine ⟨_,?_,.inr ⟨ha,hn,rfl,rfl⟩⟩
    rcases (F i.val (z i.val) (u i.val)).spec with h | ⟨t,y,he,hd,hs⟩
    · exact .inl h
    rw [ite_eq_right i.property] at hs
    obtain ⟨_,e,rfl⟩ := hs
    exact .inr ⟨t,e,he,hd⟩

private theorem boxProblemsAlongTree_aux_ready
    {B : ∀ i, Box (m i)} {P : ∀ i, Fin (l i) → Set (Fin (m i))}
    {U : ∀ i, Fin (l i) → Option (TableT (m i))}
    {a : ∀ i, Fin (l i) → Value}
    (data : RunT N R s (fun i ↦ .vec (l i) (a i)))
    (ok : ∀ i j, boxProblemsAlongTree_aux_optional (B i) (P i j) (U i j) (a i j)) :
    RunT N R s (fun i ↦ .bit (decide (∀ j, U i j ≠ none))) := by
  have count := lenT data
  have arg := boxProblemsAlongTree_aux_indexArg count
  have row := boxProblemsAlongTree_aux_get (j := fun i : Steps l ↦ i.2)
    (compT (leftT arg) (pullT data Sigma.fst)) (rightT arg)
  have test : RunT (fun i : Steps l ↦ N i.1) (fun i ↦ R i.1) (fun i ↦ .pair (s i.1) (.idx i.2.val))
      (fun i ↦ .bit (decide (U i.1 i.2 = none))) := by
    refine boxProblemsAlongTree_aux_bit .fst row ?_
    intro i
    rcases ok i.1 i.2 with ⟨ht,he⟩ | ⟨t,e,ht,he⟩ <;>
      simp [ht,he,boxProblemsAlongTree_aux_again,Prim.eval]
  exact boxProblemsAlongTree_aux_all count
    (boxProblemsAlongTree_aux_bit .not test fun i ↦ by simp [Prim.eval])

private theorem boxProblemsAlongTree_aux_capRun
    {x : Ω → FiniteT D g k}
    (data : RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ srcT (x i))) :
    RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .idx (limitT (x i))) := by
  have labels := rightT (rightT (rightT (rightT (leftT (rightT data)))))
  have group := lenT (leftT labels)
  have guess := rightT (rightT data)
  have prod := pairT group guess
  exact compT prod
    (boxProblemsAlongTree_aux_prim .mul (boxProblemsAlongTree_aux_width prod) (sizeT prod)
    (((boxProblemsAlongTree_aux_idx group).mul (boxProblemsAlongTree_aux_idx guess)).add
      (.const 1)) fun _ ↦ rfl)

private theorem boxProblemsAlongTree_aux_transition
    (leaf : boxProblemsAlongTree_aux_Leaf D g k)
    (merge : boxProblemsAlongTree_aux_Merge D g k) :
    boxProblemsAlongTree_aux_Transition D g k := by
  intro Δ x s r Q F u w hk hr valid data eqs prev hu hw
  let N := fun i ↦ costT (x i)
  let R := fun i ↦ regT (x i)
  let C := fun i ↦ inputsT (x i).T (u i) (w i)
  let m := fun i ↦ (C i).toFinset.card
  let z := fun i j ↦ (orderT (C i) j).val
  let P := fun i j ↦ partT (x i).T (u i) (z i j)
  have partition := fun i ↦ boxProblemsAlongTree_aux_partition (x i).T (u i) (w i)
  have ids := boxProblemsAlongTree_aux_enumerate (T := fun i ↦ (x i).T) (u := u) (w := w)
    (Small.base.mono fun i ↦ by unfold boxProblemsAlongTree_aux_registers; omega)
    (Small.base.mono fun i ↦ by unfold boxProblemsAlongTree_aux_registers; omega)
    (leftT data) (rightT (leftT (leftT (rightT data)))) hu hw
  have count : RunT N R s (fun i ↦ .idx (m i)) := lenT ids
  have arg := boxProblemsAlongTree_aux_indexArg count
  have child := boxProblemsAlongTree_aux_get (j := fun i : Steps m ↦ i.2)
    (compT (leftT arg) (pullT ids Sigma.fst)) (rightT arg)
  obtain ⟨out,compute,good⟩ := boxProblemsAlongTree_aux_pieceRun leaf
    (fun i : Steps m ↦ x i.1) (fun i ↦ Q i.1) (fun i ↦ F i.1)
    (fun i ↦ u i.1) (fun i ↦ w i.1) (fun i ↦ z i.1 i.2)
    (fun i ↦ hk _) (fun i ↦ hr _) (fun i ↦ (orderT (C i.1) i.2).property)
    (compT (leftT arg) (pullT data Sigma.fst)) (compT (leftT arg) (pullT eqs Sigma.fst))
    (compT (leftT arg) (pullT prev Sigma.fst)) (compT (leftT arg) (pullT hu Sigma.fst)) child
  choose table ok piece using good
  let U := fun i j ↦ table ⟨i,j⟩
  let a := fun i j ↦ out ⟨i,j⟩
  have vec : RunT N R s (fun i ↦ .vec (m i) (a i)) := boxProblemsAlongTree_aux_tab count compute
  have ready := boxProblemsAlongTree_aux_ready (B := fun i ↦ (x i).B) (P := P) (U := U)
    vec (fun i j ↦ ok ⟨i,j⟩)
  have parts (i) (j : Fin (m i)) :
      (P i j = (x i).T.part (u i) ∧ ((x i).T.part (u i)).Nonempty ∧
        ∃ t, U i j = some t ∧ Interface.Best (Q i) (x i).B
          (Interface.Points (x i).B (x i).L (P i j)) t) ∨
        ∃ b, (x i).T.graph.Adj b (u i) ∧ b ≠ w i ∧ P i j = (x i).T.shore b (u i) ∧
          U i j = (F i b (u i)).table := by
    exact (piece ⟨i,j⟩).imp_right (fun h ↦ ⟨z i j,h⟩)
  refine boxProblemsAlongTree_aux_split ready ?_ ?_
  · let E := {i // ∀ j, U i j ≠ none}
    have extract (i : E) (j : Fin (m i.val)) :=
      (ok ⟨i.val,j⟩).resolve_left fun h ↦ i.property j h.1
    choose ts e hit eq using extract
    have packed := pullT vec (fun i : E ↦ i.val)
    have he (i : E) : a i.val = _ := funext (eq i)
    simp only [he] at packed
    have incoming (i : E) (j : Fin (m i.val)) :
        Interface.Best (Q i.val) (x i.val).B
          (Interface.Points (x i.val).B (x i.val).L (P i.val j)) (ts i j) := by
      rcases parts i.val j with ⟨_,_,t,ht,hbest⟩ | ⟨a,_,_,hp,ha⟩
      · rwa [Option.some.inj ((hit i j).symm.trans ht)]
      · rw [hp]
        exact valid i.val a (u i.val) _ (ha.symm.trans (hit i j))
    obtain ⟨y,run,best⟩ := merge (fun i : E ↦ x i.val) (fun i ↦ Q i.val)
      (fun i ↦ P i.val) (fun i ↦ (x i.val).T.shore (u i.val) (w i.val)) ts e
      (fun i ↦ hk i.val) (fun i ↦ hr i.val) (fun i ↦ (partition i.val).1)
      (fun i ↦ (partition i.val).2.1) (fun i ↦ (partition i.val).2.2) incoming
      (pullT data Subtype.val) (pullT eqs Subtype.val) packed
    choose t f ht hbest using best
    rw [funext ht] at run
    have labels := rightT (rightT (rightT (rightT (leftT (rightT data)))))
    have target := rightT (rightT labels)
    obtain ⟨ans,program,spec⟩ := boxProblemsAlongTree_aux_pack (B := fun i : E ↦ (x i.val).B)
      (S := fun i ↦ (x i.val).T.shore (u i.val) (w i.val))
      (u := fun i ↦ u i.val) (w := fun i ↦ w i.val) (t := t) (e := f)
      run (pullT target Subtype.val) (pullT hu Subtype.val) (pullT hw Subtype.val)
      (pullT (boxProblemsAlongTree_aux_capRun (x := x) data) Subtype.val)
    refine ⟨ans,program,fun i ↦ ?_⟩
    obtain ⟨c,he,hc⟩ := spec i
    exact ⟨c,he,⟨_,P i.val,U i.val,(partition i.val).1,(partition i.val).2.1,
      (partition i.val).2.2,parts i.val,.inr ⟨ts i,t i,hit i,hbest i,hc⟩⟩⟩
  · obtain ⟨yes,no⟩ := boxProblemsAlongTree_aux_constBits hu
    refine ⟨_,pullT (pairT yes no) Subtype.val,fun i ↦ ?_⟩
    have h : ∃ j, U i.val j = none := not_forall_not.mp i.property
    exact ⟨⟨none,_,.inl ⟨rfl,rfl⟩⟩,rfl,⟨_,P i.val,U i.val,(partition i.val).1,
      (partition i.val).2.1,(partition i.val).2.2,parts i.val,.inl ⟨rfl,h⟩⟩⟩

/-! ### Scans with a separate bound on register widths

Indices of records may depend on the trial cap. During list manipulations
we copy rational entries and do all address arithmetic on indices. -/

section Scans

variable {v : ∀ i, Fin (m i) → Value} {x y : Ω → Value}
  {A B : Ω → Type} {xs ys : ∀ i, List (A i)} {e : ∀ i, A i → Value}

private theorem boxProblemsAlongTree_aux_congr (h : RunT N R s x) (eq : ∀ i, x i = y i) :
    RunT N R s y := funext eq ▸ h

local notation "congrT" => boxProblemsAlongTree_aux_congr

private theorem boxProblemsAlongTree_aux_sub
    (a : RunT N R s (fun i ↦ .idx (m i))) (b : RunT N R s (fun i ↦ .idx (l i))) :
    RunT N R s (fun i ↦ .idx (m i - l i)) := by
  let c := pairT a b
  exact compT c (boxProblemsAlongTree_aux_prim .sub (boxProblemsAlongTree_aux_width c)
    (sizeT c) ((sizeT a).mono fun i ↦ Nat.succ_le_succ (Nat.sub_le _ _)) fun _ ↦ rfl)

private theorem boxProblemsAlongTree_aux_vec
    (ct : RunT N R s (fun i ↦ .idx (m i)))
    (body : ∀ t : Steps m → Value,
      RunT (fun i ↦ N i.1) (fun i ↦ R i.1) t (fun i ↦ s i.1) →
      RunT (fun i ↦ N i.1) (fun i ↦ R i.1) t (fun i ↦ .idx i.2.val) →
      RunT (fun i ↦ N i.1) (fun i ↦ R i.1) t (fun i ↦ v i.1 i.2)) :
    RunT N R s (fun i ↦ .vec (m i) (v i)) := by
  have a := boxProblemsAlongTree_aux_indexArg ct
  exact boxProblemsAlongTree_aux_tab ct (body _ (leftT a) (rightT a))

private theorem boxProblemsAlongTree_aux_fold {f : Ω → ℕ → Value}
    (ct : RunT N R s (fun i ↦ .idx (m i))) (init : RunT N R s (fun i ↦ f i 0))
    (w : Time (fun i : Steps m ↦ N i.1) (fun i ↦ (f i.1 i.2.val).words))
    (b : Time (fun i : Steps m ↦ R i.1) (fun i ↦ (f i.1 i.2.val).width))
    (body : ∀ t : Steps m → Value,
      RunT (fun i ↦ N i.1) (fun i ↦ R i.1) t (fun i ↦ s i.1) →
      RunT (fun i ↦ N i.1) (fun i ↦ R i.1) t (fun i ↦ .idx i.2.val) →
      RunT (fun i ↦ N i.1) (fun i ↦ R i.1) t (fun i ↦ f i.1 i.2.val) →
      RunT (fun i ↦ N i.1) (fun i ↦ R i.1) t (fun i ↦ f i.1 (i.2.val+1))) :
    RunT N R s (fun i ↦ f i (m i)) := by
  have wi : Time (fun i : Steps m ↦ N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    WordCost.index ((boxProblemsAlongTree_aux_idx ct).pull Sigma.fst)
  have arg := boxProblemsAlongTree_aux_arg (WordCost.pair
    ((boxProblemsAlongTree_aux_source ct).pull Sigma.fst) (WordCost.pair wi w))
    (((boxProblemsAlongTree_aux_inputWidth ct).pull Sigma.fst).max ((Small.const 0).max b))
  exact boxProblemsAlongTree_aux_loop ct init
    (body _ (leftT arg) (leftT (rightT arg)) (rightT (rightT arg)))

private theorem boxProblemsAlongTree_aux_nil (one : RunT N R s (fun _ ↦ .idx 1))
    (e : ∀ i, A i → Value) : RunT N R s (fun i ↦ .list (e i) []) := by
  refine boxProblemsAlongTree_aux_vec (boxProblemsAlongTree_aux_zero one) fun _ _ hi ↦ ?_
  exact congrT hi fun i ↦ Fin.elim0 i.2

private theorem boxProblemsAlongTree_aux_single {a : ∀ i, A i}
    (one : RunT N R s (fun _ ↦ .idx 1)) (h : RunT N R s (fun i ↦ e i (a i))) :
    RunT N R s (fun i ↦ .list (e i) [a i]) := by
  refine boxProblemsAlongTree_aux_vec one fun _ l _ ↦ ?_
  exact congrT (compT l (pullT h Sigma.fst)) fun i ↦ by rw [Fin.eq_zero i.2]; rfl

private theorem boxProblemsAlongTree_aux_finRange (ct : RunT N R s (fun i ↦ .idx (m i))) :
    RunT N R s (fun i ↦ .list (fun j : Fin (m i) ↦ .idx j.val) (List.finRange (m i))) := by
  refine congrT (boxProblemsAlongTree_aux_vec (v := fun _ j ↦ .idx j.val) ct
    fun _ _ hi ↦ hi) fun i ↦ ?_
  exact Value.vec_eq List.length_finRange.symm fun a b h ↦ by simp [h]

private theorem boxProblemsAlongTree_aux_map {d : ∀ i, B i → Value}
    {f : ∀ i, A i → B i}
    (h : RunT N R s (fun i ↦ .list (e i) (xs i)))
    (body : ∀ t : Scan xs → Value,
      RunT (fun i ↦ N i.1) (fun i ↦ R i.1) t (fun i ↦ s i.1) →
      RunT (fun i ↦ N i.1) (fun i ↦ R i.1) t (fun i ↦ e i.1 ((xs i.1).get i.2)) →
      RunT (fun i ↦ N i.1) (fun i ↦ R i.1) t (fun i ↦ d i.1 (f i.1 ((xs i.1).get i.2)))) :
    RunT N R s (fun i ↦ .list (d i) ((xs i).map (f i))) := by
  refine congrT (boxProblemsAlongTree_aux_vec (v := fun i j ↦ d i (f i ((xs i).get j)))
    (lenT h) ?_) fun i ↦ (Value.list_map _ _ _).symm
  exact fun _ l j ↦ body _ l (boxProblemsAlongTree_aux_get (j := fun i : Scan xs ↦ i.2) (compT l (pullT h Sigma.fst)) j)

private theorem boxProblemsAlongTree_aux_append
    (h : RunT N R s (fun i ↦ .list (e i) (xs i)))
    (k : RunT N R s (fun i ↦ .list (e i) (ys i))) :
    RunT N R s (fun i ↦ .list (e i) (xs i ++ ys i)) := by
  let n := fun i ↦ (xs i ++ ys i).length
  have hn : RunT N R s (fun i ↦ .idx (n i)) :=
    congrT (boxProblemsAlongTree_aux_add (lenT h) (lenT k)) fun i ↦ by simp [n]
  refine boxProblemsAlongTree_aux_vec hn fun t l hi ↦ ?_
  let C := fun i : Steps n ↦ i.2.val < (xs i.1).length
  have x := compT l (pullT h Sigma.fst)
  have y := compT l (pullT k Sigma.fst)
  have test : RunT (fun i ↦ N i.1) (fun i ↦ R i.1) t (fun i ↦ .bit (decide (C i))) :=
    boxProblemsAlongTree_aux_bit .lt (pairT hi (lenT x)) fun _ ↦ rfl
  refine boxProblemsAlongTree_aux_branch test ?_ ?_
  · let j := fun i : Subtype C ↦ (⟨i.1.2.val,i.2⟩ : Fin (xs i.1.1).length)
    exact congrT (boxProblemsAlongTree_aux_get (j := j) (pullT x Subtype.val) (pullT hi Subtype.val)) fun i ↦ by
      simp only [List.get_eq_getElem,List.getElem_append_left i.2,j]
  · let j := fun i : {i // ¬ C i} ↦
      (⟨i.1.2.val - (xs i.1.1).length, by
        have ht := i.1.2.isLt
        simp only [n,List.length_append] at ht
        have : ¬ i.1.2.val < (xs i.1.1).length := i.2
        omega⟩ : Fin (ys i.1.1).length)
    have hj := boxProblemsAlongTree_aux_sub hi (lenT x)
    exact congrT (boxProblemsAlongTree_aux_get (j := j) (pullT y Subtype.val) (pullT hj Subtype.val)) fun i ↦ by
      simp only [List.get_eq_getElem,List.getElem_append_right (Nat.le_of_not_gt i.2),j]

end Scans
local notation "congrT" => boxProblemsAlongTree_aux_congr
local notation "vecT" => boxProblemsAlongTree_aux_vec

private def boxProblemsAlongTree_aux_selected {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :=
  ((List.finRange n).take k).filter fun i ↦ decide (i ∈ S)

private theorem boxProblemsAlongTree_aux_selectedStep (S : Finset (Fin n)) (i : Fin n) :
    boxProblemsAlongTree_aux_selected S (i.val + 1) =
      if i ∈ S then boxProblemsAlongTree_aux_selected S i.val ++ [i]
      else boxProblemsAlongTree_aux_selected S i.val := by
  have hi : i.val < (List.finRange n).length := by simp
  have he : (List.finRange n)[i.val] = i := by simp
  simp only [boxProblemsAlongTree_aux_selected,List.take_succ_eq_append_getElem hi,
    List.filter_append,he]
  by_cases h : i ∈ S <;> simp [h]

private theorem boxProblemsAlongTree_aux_indices {X : ∀ i, Finset (Fin (m i))}
    (one : RunT N R s (fun _ ↦ .idx 1)) (mask : RunT N R s (fun i ↦ .mask (X i)))
    (hr : ∀ i, (X i).card = l i) :
    RunT N R s (fun i ↦ .indices fun j ↦ ((X i).orderEmbOfFin (hr i) j).val) := by
  let f := fun i k ↦ Value.list (fun j ↦ .idx j.val) (boxProblemsAlongTree_aux_selected (X i) k)
  have ht := boxProblemsAlongTree_aux_idx (lenT mask)
  have hp : RunT N R s (fun i ↦ f i (m i)) := by
    refine boxProblemsAlongTree_aux_fold (lenT mask) ?_ ?_ ?_ ?_
    · exact congrT (boxProblemsAlongTree_aux_nil one (fun i (j : Fin (m i)) ↦ .idx j.val))
        fun i ↦ by simp [f,boxProblemsAlongTree_aux_selected]
    · refine ((((ht.mul (ht.add (.const 1))).add ht).add (.const 1)).pull Sigma.fst).mono
        fun i ↦ ?_
      have hb : (boxProblemsAlongTree_aux_selected (X i.1) i.2.val).length ≤ m i.1 :=
        (List.length_filter_le ..).trans ((List.length_take_le ..).trans i.2.isLt.le)
      apply (Value.list_words (w := m i.1 + 1) ?_).trans
      · gcongr
      · intro j _
        simp only [Value.words]
        omega
    · exact (Small.const 0).mono fun i ↦ Value.list_width fun _ _ ↦ le_rfl
    · intro t src j prev
      have test := boxProblemsAlongTree_aux_get (j := fun i : Steps m ↦ i.2) (compT src (pullT mask Sigma.fst)) j
      have single := boxProblemsAlongTree_aux_single (e := fun (i : Steps m) (a : Fin (m i.1)) ↦
        .idx a.val) (a := Sigma.snd) (compT src (pullT one Sigma.fst)) j
      refine boxProblemsAlongTree_aux_branch (P := fun i : Steps m ↦ i.2 ∈ X i.1) test ?_ ?_
      · exact congrT (pullT (boxProblemsAlongTree_aux_append prev single) Subtype.val) fun i ↦ by
          simp only [f,boxProblemsAlongTree_aux_selectedStep,ite_eq_left i.property]
      · exact congrT (pullT prev Subtype.val) fun i ↦ by
          simp only [f,boxProblemsAlongTree_aux_selectedStep,ite_eq_right i.property]
  refine congrT hp fun i ↦ ?_
  have h : boxProblemsAlongTree_aux_selected (X i) (m i) = (X i).sort := by
    rw [boxProblemsAlongTree_aux_selected,List.take_of_length_le (by simp)]
    apply List.SortedLT.eq_of_mem_iff _ (X i).sortedLT_sort (by simp)
    exact ((List.sortedLT_finRange _).pairwise.filter _).sortedLT
  unfold f
  rw [h, ← Finset.listMap_orderEmbOfFin_finRange (X i) (hr i),
    Value.list_map]
  exact Value.vec_eq List.length_finRange fun a b he ↦ by simp [he]

/-! ### Selecting one row per key -/

private def boxProblemsAlongTree_aux_winners {p : ℕ}
    (Q : Matrix (Fin r) (Fin n) ℤ) (B : Box n) (z : Fin p → Fin n → ℤ) : Finset (Fin p) :=
  Finset.univ.filter fun j ↦ ∀ i, Interface.key Q B (z i) = Interface.key Q B (z j) →
    B.profit ⬝ᵥ z i ≤ B.profit ⬝ᵥ z j ∧ (B.profit ⬝ᵥ z j ≤ B.profit ⬝ᵥ z i → j ≤ i)

private theorem boxProblemsAlongTree_aux_winnerSpec {p : ℕ}
    (Q : Matrix (Fin r) (Fin n) ℤ) (B : Box n) (z : Fin p → Fin n → ℤ) :
    let J := boxProblemsAlongTree_aux_winners Q B z
    ∃ (t : TableT n) (e : Fin t.card ≃ ↥t) (h : J.card = t.card),
      Interface.Best Q B (Set.range z) t ∧ ∀ j, (e j).val = z (J.orderEmbOfFin h j) := by
  let J := boxProblemsAlongTree_aux_winners Q B z
  let key := fun i ↦ Interface.key Q B (z i)
  let val := fun i ↦ B.profit ⬝ᵥ z i
  have unique (i j) (hi : i ∈ J) (hj : j ∈ J) (eq : key i = key j) : i = j := by
    have a := (Finset.mem_filter.mp hi).2 _ eq.symm
    have b := (Finset.mem_filter.mp hj).2 _ eq
    exact le_antisymm (a.2 b.1) (b.2 a.1)
  let t := J.image z
  have inj : Set.InjOn z ↑J := fun i hi j hj eq ↦
    unique i j hi hj (congrArg (Interface.key Q B) eq)
  have card : J.card = t.card := (Finset.card_image_of_injOn inj).symm
  let f : ↥J → ↥t := fun i ↦ ⟨z i,Finset.mem_image_of_mem _ i.property⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun i j h ↦ Subtype.ext (inj i.property j.property (congrArg Subtype.val h))
    · rintro ⟨y,hy⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨⟨i,hi⟩,rfl⟩
  let e := (J.orderIsoOfFin card).toEquiv.trans (Equiv.ofBijective f bij)
  refine ⟨t,e,card,⟨?_,?_,?_⟩,fun _ ↦ rfl⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact Set.mem_range_self i
  · intro y hy x hx hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact congrArg z (unique i j hi hj hk)
  · rintro _ ⟨i,rfl⟩
    let K := Finset.univ.filter fun j ↦ key j = key i
    have hi : i ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image K val ⟨i,hi⟩
    let H := K.filter fun j ↦ val j = val b
    have ne : H.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,rfl⟩⟩
    let j := H.min' ne
    obtain ⟨hj,eq⟩ := Finset.mem_filter.mp (H.min'_mem ne)
    have hk : key j = key i := (Finset.mem_filter.mp hj).2
    have win : j ∈ J := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a ha ↦ ?_⟩
      have hin : a ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.trans hk⟩
      have le : val a ≤ val j := (hmax a hin).trans_eq eq.symm
      exact ⟨le,fun h ↦ H.min'_le _ (Finset.mem_filter.mpr ⟨hin,(le.antisymm h).trans eq⟩)⟩
    exact ⟨z j,Finset.mem_image_of_mem _ win,hk,(hmax i hi).trans_eq eq.symm⟩

private def boxProblemsAlongTree_aux_entry (B : Box n) (y : Fin n → ℤ) :=
  Value.pair (.groupIndex B.labels.e (label B.labels y)) (.integerVector y)

local notation "entryT" => boxProblemsAlongTree_aux_entry

private theorem boxProblemsAlongTree_aux_keyTest
    {E : Env Ω} {r : Ω → ℕ} {B : ∀ i, Box (m i)}
    {Q : ∀ i, Matrix (Fin (r i)) (Fin (m i)) ℤ}
    {a b : ∀ i, Fin (m i) → ℤ}
    (hQ : SP E (fun i ↦ .integerMatrix (Q i)))
    (ha : SP E (fun i ↦ .integerVector (a i))) (hb : SP E (fun i ↦ .integerVector (b i)))
    (same : SP E (fun i ↦ .bit (decide (label (B i).labels (a i) = label (B i).labels (b i))))) :
    SP E (fun i ↦ .bit (decide (Interface.key (Q i) (B i) (a i) =
      Interface.key (Q i) (B i) (b i)))) := by
  have mat : SP E (fun i ↦ .mat (overQ (Q i))) := hQ
  have left : SP E (fun i ↦ .rats fun j ↦ (a i j : ℚ)) := ha
  have right : SP E (fun i ↦ .rats fun j ↦ (b i j : ℚ)) := hb
  have eq := (mat.mulVec left).vectorEq (mat.mulVec right)
  refine (eq.conj same).iff ?_
  intro i
  have mul (x : Fin (m i) → ℤ) : overQ (Q i) *ᵥ (fun j ↦ (x j : ℚ)) =
      fun j ↦ ((Q i *ᵥ x) j : ℚ) :=
    (funext ((Int.castRingHom ℚ).map_mulVec (Q i) x)).symm
  rw [mul,mul]
  simp [Interface.key,funext_iff]

private theorem boxProblemsAlongTree_aux_leTest
    {E : Env Ω} {p a b : ∀ i, Fin (m i) → ℤ}
    (hp : SP E (fun i ↦ .integerVector (p i)))
    (ha : SP E (fun i ↦ .integerVector (a i))) (hb : SP E (fun i ↦ .integerVector (b i))) :
    SP E (fun i ↦ .bit (decide (p i ⬝ᵥ a i ≤ p i ⬝ᵥ b i))) := by
  have pr : SP E (fun i ↦ .rats fun j ↦ (p i j : ℚ)) := hp
  have left : SP E (fun i ↦ .rats fun j ↦ (a i j : ℚ)) := ha
  have right : SP E (fun i ↦ .rats fun j ↦ (b i j : ℚ)) := hb
  refine ((pr.dot left).leQ (pr.dot right)).iff fun i ↦ ?_
  simpa [dotProduct] using (Int.cast_le (R := ℚ) (m := p i ⬝ᵥ a i) (n := p i ⬝ᵥ b i))

/-- Compare two candidates for a single key. Compare the positions as
indices before handing the tie-breaking bit and the two points to the
arithmetic subroutine. Its dimensions are independent of the list length. -/
private theorem boxProblemsAlongTree_aux_compare
    {r : Ω → ℕ} {B : ∀ i, Box (m i)} {Q : ∀ i, Matrix (Fin (r i)) (Fin (m i)) ℤ}
    {a b : ∀ i, Fin (m i) → ℤ} {j k : Ω → ℕ}
    (hm : Time R m) (hr : Time R r)
    (unit : RunT N R s (fun _ ↦ Seed.seed true))
    (hQ : RunT N R s (fun i ↦ .integerMatrix (Q i)))
    (hp : RunT N R s (fun i ↦ .integerVector (B i).profit))
    (ha : RunT N R s (fun i ↦ entryT (B i) (a i))) (hb : RunT N R s (fun i ↦ entryT (B i) (b i)))
    (hj : RunT N R s (fun i ↦ .idx (j i))) (hk : RunT N R s (fun i ↦ .idx (k i))) :
    RunT N R s (fun i ↦ .bit (decide (Interface.key (Q i) (B i) (a i) =
        Interface.key (Q i) (B i) (b i) → (B i).profit ⬝ᵥ a i ≤ (B i).profit ⬝ᵥ b i ∧
        ((B i).profit ⬝ᵥ b i ≤ (B i).profit ⬝ᵥ a i → j i ≤ k i)))) := by
  have same : RunT N R s (fun i ↦ .bit (decide
      (label (B i).labels (a i) = label (B i).labels (b i)))) :=
    boxProblemsAlongTree_aux_bit .eq (pairT (leftT ha) (leftT hb)) fun _ ↦ by
      simp [Value.groupIndex,Prim.eval,Fin.val_inj]
  have lt : RunT N R s (fun i ↦ .bit (decide (k i < j i))) :=
    boxProblemsAlongTree_aux_bit .lt (pairT hk hj) fun _ ↦ rfl
  have tie : RunT N R s (fun i ↦ .bit (decide (j i ≤ k i))) :=
    boxProblemsAlongTree_aux_bit .not lt fun i ↦ by
      rcases lt_or_ge (k i) (j i) with h | h
      · simp [Prim.eval,h,not_le.mpr h]
      · simp [Prim.eval,h,not_lt.mpr h]
  have src := pairT (pairT hQ hp) (pairT (pairT (rightT ha) (rightT hb)) (pairT same tie))
  let E := boxProblemsAlongTree_aux_envOf src
  have arg := Run.arg E
  have key := boxProblemsAlongTree_aux_keyTest (B := B) (Q := Q) (a := a) (b := b)
    arg.fst.fst arg.snd.fst.fst arg.snd.fst.snd arg.snd.snd.fst
  have le := boxProblemsAlongTree_aux_leTest (p := fun i ↦ (B i).profit) (a := a) (b := b)
    arg.fst.snd arg.snd.fst.fst arg.snd.fst.snd
  have ge := boxProblemsAlongTree_aux_leTest (p := fun i ↦ (B i).profit) (a := b) (b := a)
    arg.fst.snd arg.snd.fst.snd arg.snd.fst.fst
  exact boxProblemsAlongTree_aux_local unit src
    (WordCost.pair (WordCost.pair
      (WordCost.vec hr (WordCost.vec (hm.pull _) (.const 1))) (WordCost.vec hm (.const 1)))
      (WordCost.pair (WordCost.pair (WordCost.vec hm (.const 1)) (WordCost.vec hm (.const 1))) (.const 3)))
    (key.imp (le.conj (ge.imp arg.snd.snd.snd)))

private theorem boxProblemsAlongTree_aux_winRun
    {r : Ω → ℕ} {B : ∀ i, Box (m i)} {Q : ∀ i, Matrix (Fin (r i)) (Fin (m i)) ℤ}
    (hm : Time R m) (hr : Time R r)
    {z : ∀ i, Fin (l i) → Fin (m i) → ℤ}
    (unit : RunT N R s (fun _ ↦ Seed.seed true))
    (hQ : RunT N R s (fun i ↦ .integerMatrix (Q i)))
    (hp : RunT N R s (fun i ↦ .integerVector (B i).profit))
    (rows : RunT N R s (fun i ↦ .vec (l i) fun j ↦ entryT (B i) (z i j))) :
    RunT N R s (fun i ↦ .mask (boxProblemsAlongTree_aux_winners (Q i) (B i) (z i))) := by
  let P := fun i j a ↦ Interface.key (Q i) (B i) (z i a) = Interface.key (Q i) (B i) (z i j) →
    (B i).profit ⬝ᵥ z i a ≤ (B i).profit ⬝ᵥ z i j ∧
    ((B i).profit ⬝ᵥ z i j ≤ (B i).profit ⬝ᵥ z i a → j ≤ a)
  refine vecT (lenT rows) fun t f j ↦ ?_
  have tab := compT f (pullT rows Sigma.fst)
  have first := boxProblemsAlongTree_aux_get (j := fun i : Steps l ↦ i.2) tab j
  have test : RunT (fun i ↦ N i.1) (fun i ↦ R i.1) t
      (fun i ↦ .bit (decide (∀ a, P i.1 i.2 a))) := by
    refine boxProblemsAlongTree_aux_all (P := fun i : Steps l ↦ P i.1 i.2) (lenT tab) ?_
    let Δ := Steps (fun i : Steps l ↦ l i.1)
    let π := fun i : Δ ↦ i.1.1
    have arg := boxProblemsAlongTree_aux_indexArg (lenT tab)
    have g := leftT arg
    have src := compT g (pullT f Sigma.fst)
    have second := boxProblemsAlongTree_aux_get (j := fun i : Δ ↦ i.2) (compT g (pullT tab Sigma.fst)) (rightT arg)
    exact boxProblemsAlongTree_aux_compare (B := fun i : Δ ↦ B (π i)) (Q := fun i ↦ Q (π i))
      (a := fun i ↦ z (π i) i.2) (b := fun i ↦ z (π i) i.1.2)
      (hm.pull π) (hr.pull π) (compT src (pullT unit π)) (compT src (pullT hQ π))
      (compT src (pullT hp π)) second (compT g (pullT first Sigma.fst))
      (compT g (pullT j Sigma.fst)) (rightT arg)
  exact congrT test fun _ ↦ by simp only [boxProblemsAlongTree_aux_winners,Finset.mem_filter,
    Finset.mem_univ,true_and,P]

set_option maxHeartbeats 700000 in
private theorem boxProblemsAlongTree_aux_bestRun
    {r : Ω → ℕ} {B : ∀ i, Box (m i)} {Q : ∀ i, Matrix (Fin (r i)) (Fin (m i)) ℤ}
    (hm : Time R m) (hr : Time R r)
    {z : ∀ i, Fin (l i) → Fin (m i) → ℤ}
    (unit : RunT N R s (fun _ ↦ Seed.seed true))
    (hQ : RunT N R s (fun i ↦ .integerMatrix (Q i)))
    (hp : RunT N R s (fun i ↦ .integerVector (B i).profit))
    (rows : RunT N R s (fun i ↦ .vec (l i) fun j ↦ entryT (B i) (z i j))) :
    DoesT N R s (fun i out ↦ ∃ t e, out = arrayT (B i) t e ∧
      Interface.Best (Q i) (B i) (Set.range (z i)) t) := by
  choose t e h best he using fun i ↦ boxProblemsAlongTree_aux_winnerSpec (Q i) (B i) (z i)
  have win := boxProblemsAlongTree_aux_winRun (Q := Q) (B := B) (z := z)
    hm hr unit hQ hp rows
  have ids := boxProblemsAlongTree_aux_indices (leftT unit) win h
  refine ⟨fun i ↦ arrayT (B i) (t i) (e i),?_,fun i ↦ ⟨_,_,rfl,best i⟩⟩
  refine vecT (lenT ids) fun _ f j ↦ ?_
  have ix := boxProblemsAlongTree_aux_get (j := fun i : Steps (fun i ↦ (t i).card) ↦ i.2) (compT f (pullT ids Sigma.fst)) j
  have row := boxProblemsAlongTree_aux_get (j := fun i : Steps (fun i ↦ (t i).card) ↦
    ((boxProblemsAlongTree_aux_winners (Q i.1) (B i.1) (z i.1)).orderEmbOfFin (h i.1) i.2))
    (compT f (pullT rows Sigma.fst)) ix
  exact congrT row fun i ↦ congrArg (entryT (B i.1)) (he i.1 i.2).symm

private def boxProblemsAlongTree_aux_candidate (B : Box n) :
    Option (Fin n → ℤ) → Value
  | none => .pair (.bit false) (.bit false)
  | some y => .pair (.bit true) (entryT B y)

private def boxProblemsAlongTree_aux_hits {p : ℕ} (z : Fin p → Option (Fin n → ℤ)) :=
  {y | ∃ j, z j = some y}

/-- Discard unsuccessful trials before comparing any pair of successful
records. Neither their label nor their coordinate registers are read. -/
private theorem boxProblemsAlongTree_aux_collect
    {r : Ω → ℕ} {B : ∀ i, Box (m i)} {Q : ∀ i, Matrix (Fin (r i)) (Fin (m i)) ℤ}
    (hm : Time R m) (hr : Time R r)
    {z : ∀ i, Fin (l i) → Option (Fin (m i) → ℤ)}
    (unit : RunT N R s (fun _ ↦ Seed.seed true))
    (hQ : RunT N R s (fun i ↦ .integerMatrix (Q i)))
    (hp : RunT N R s (fun i ↦ .integerVector (B i).profit))
    (rows : RunT N R s (fun i ↦ .vec (l i) fun j ↦
      boxProblemsAlongTree_aux_candidate (B i) (z i j))) :
    DoesT N R s (fun i out ↦ ∃ t e, out = arrayT (B i) t e ∧
      Interface.Best (Q i) (B i) (boxProblemsAlongTree_aux_hits (z i)) t) := by
  let J := fun i ↦ Finset.univ.filter fun j ↦ (z i j).isSome
  let idx := fun i ↦ (J i).orderEmbOfFin rfl
  have ex (i) (j : Fin (J i).card) : ∃ y, z i (idx i j) = some y :=
    Option.isSome_iff_exists.mp (Finset.mem_filter.mp ((J i).orderEmbOfFin_mem rfl j)).2
  choose y he using ex
  have hit (i) : Set.range (y i) = boxProblemsAlongTree_aux_hits (z i) := by
    ext a
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,he i j⟩
    · rintro ⟨j,hj⟩
      have hj' : j ∈ J i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [hj]⟩
      obtain ⟨k,hk⟩ := (J i).orderIsoOfFin rfl |>.surjective ⟨j,hj'⟩
      have e : idx i k = j := congrArg Subtype.val hk
      exact ⟨k,Option.some.inj ((he i k).symm.trans (by rw [e];exact hj))⟩
  have compact : RunT N R s (fun i ↦ .vec (J i).card fun j ↦ entryT (B i) (y i j)) := by
    have mask : RunT N R s (fun i ↦ .mask (J i)) := by
      refine vecT (lenT rows) fun _ f j ↦ ?_
      have eq (i : Steps l) : boxProblemsAlongTree_aux_candidate (B i.1) (z i.1 i.2) =
          .pair (.bit (decide (i.2 ∈ J i.1)))
            (match z i.1 i.2 with | none => .bit false | some y => entryT (B i.1) y) := by
        cases h : z i.1 i.2 <;> simp [J,h,boxProblemsAlongTree_aux_candidate]
      have h := boxProblemsAlongTree_aux_get (j := fun i : Steps l ↦ i.2) (compT f (pullT rows Sigma.fst)) j
      exact leftT (congrT h eq)
    have ids := boxProblemsAlongTree_aux_indices (l := fun i ↦ (J i).card)
      (leftT unit) mask fun _ ↦ rfl
    refine vecT (lenT ids) fun _ f j ↦ ?_
    have ix := boxProblemsAlongTree_aux_get (j := fun i : Steps (fun i ↦ (J i).card) ↦ i.2) (compT f (pullT ids Sigma.fst)) j
    have h := boxProblemsAlongTree_aux_get (j := fun i ↦ idx i.1 i.2) (compT f (pullT rows Sigma.fst)) ix
    have eq (i : Steps (fun i ↦ (J i).card)) :
        boxProblemsAlongTree_aux_candidate (B i.1) (z i.1 (idx i.1 i.2)) =
          .pair (.bit true) (entryT (B i.1) (y i.1 i.2)) := by rw [he];rfl
    exact rightT (congrT h eq)
  obtain ⟨out,run,spec⟩ := boxProblemsAlongTree_aux_bestRun (B := B) (z := y)
    hm hr unit hQ hp compact
  refine ⟨out,run,fun i ↦ ?_⟩
  dsimp only
  rw [← hit]
  exact spec i

/-! ### Joining the incoming tables -/

/-- Recover the loop execution of Lemma 4.1 with precisely the costs of
its preparation, membership and storage operations. -/
private theorem boxProblemsAlongTree_aux_tableLoop
    {p : Interface.TableProgram} {d e : ℕ} {B : Box n} {Q : Matrix (Fin r) (Fin n) ℤ}
    {S : Set (Fin n)} {P : Fin k → Set (Fin n)} {ts : Fin k → TableT n}
    {order : ∀ j, Fin (ts j).card ≃ ↥(ts j)}
    (h : Interface.TableRun Q B p d e S P ts order) :
    OperationRun (.loop p.count p.init (.comp p.prepare (.comp p.check p.store))) d e
      (n + r + k + B.labels.m + ∑ j, (ts j).card) (n + r + k + B.labels.m)
      (.pair (.integerMatrix Q) (.pair (.fractions B.y₀) (.pair (.integerVector B.profit)
        (.pair (.fixedTable B.labels.e) (.vec k fun j ↦ .pair (.mask (P j).toFinset)
          (Interface.tableData Q B (ts j) (order j)))))))
      (fun out ↦ ∃ t f, out = Interface.tableData Q B t f ∧
        Interface.Best Q B (Interface.Kept Q B S ts) t) := by
  obtain ⟨_,U,rows,a,b,c,ct,init,_,steps,no,time,bits,best⟩ := h
  let y := fun i ↦ Interface.tableData Q B (U i) (rows i)
  refine ⟨_,_,Program.Exec.loop (y := y) (c := c) ct init ?_,no,time,bits,_,_,rfl,best⟩
  intro i
  obtain ⟨_,_,_,_,prepare,check,_,save,eq,_⟩ := steps i
  rw [eq]
  exact .comp prepare (.comp check save)

/-- Child arrays store only points and group labels. Supply the matrix
part of each key before entering the loop. -/
private theorem boxProblemsAlongTree_aux_tableData
    {r : Ω → ℕ} {B : ∀ i, Box (m i)} {Q : ∀ i, Matrix (Fin (r i)) (Fin (m i)) ℤ}
    {t : ∀ i, TableT (m i)} {e : ∀ i, Fin (t i).card ≃ ↥(t i)}
    (hm : Time R m) (hr : Time R r)
    (unit : RunT N R s (fun _ ↦ Seed.seed true))
    (mat : RunT N R s (fun i ↦ .integerMatrix (Q i)))
    (arr : RunT N R s (fun i ↦ arrayT (B i) (t i) (e i))) :
    RunT N R s (fun i ↦ Interface.tableData (Q i) (B i) (t i) (e i)) := by
  refine vecT (lenT arr) fun _ l j ↦ ?_
  let Δ := Steps fun i ↦ (t i).card
  let z := fun i : Δ ↦ (e i.1 i.2).val
  have row := boxProblemsAlongTree_aux_get (j := fun i : Δ ↦ i.2) (compT l (pullT arr Sigma.fst)) j
  have src := pairT (compT l (pullT mat Sigma.fst)) (rightT row)
  let E := boxProblemsAlongTree_aux_envOf src
  have M : SP E (fun i ↦ .mat (overQ (Q i.1))) := (Run.arg E).fst
  have v : SP E (fun i ↦ .rats fun a ↦ (z i a : ℚ)) := (Run.arg E).snd
  have product : SP E (fun i ↦ .integerVector (Q i.1 *ᵥ z i)) := by
    refine (M.mulVec v).congr fun i ↦ congrArg Value.rats ?_
    exact (funext ((Int.castRingHom ℚ).map_mulVec (Q i.1) (z i))).symm
  have key := boxProblemsAlongTree_aux_local (compT l (pullT unit Sigma.fst)) src
    (WordCost.pair (WordCost.vec (hr.pull Sigma.fst)
      (WordCost.vec ((hm.pull Sigma.fst).pull Sigma.fst) (.const 1)))
      (WordCost.vec (hm.pull Sigma.fst) (.const 1))) product
  exact pairT (pairT key (leftT row)) (rightT row)

private theorem boxProblemsAlongTree_aux_unite
    {E : Env Ω} {P : ∀ i, Fin (l i) → Set (Fin (m i))}
    {S : ∀ i, Set (Fin (m i))}
    (cover : ∀ i, (⋃ j, P i j) = S i)
    (hn : SP E (fun i ↦ .idx (m i)))
    (parts : SP E (fun i ↦ .vec (l i) fun j ↦ .mask (P i j).toFinset)) :
    SP E (fun i ↦ .mask (S i).toFinset) := by
  refine hn.mask fun D f j ↦ ?_
  have test : SP D (fun i ↦ .bit (decide (∃ a, i.2 ∈ (P i.1 a).toFinset))) := by
    refine (parts.len.pull f).any fun _ g a ↦ ?_
    exact (((parts.pull f).pull g).get (i := Sigma.snd) a).mem (j.pull g)
  exact test.iff fun i ↦ by simp [← cover]

set_option maxHeartbeats 800000 in
private theorem boxProblemsAlongTree_aux_merge : boxProblemsAlongTree_aux_Merge D g k := by
  intro Δ x s r p Q P S ts e hQ hr hp hd hS good source mat fields
  let N := fun i ↦ costT (x i)
  let R := fun i ↦ regT (x i)
  let B := fun i ↦ (x i).B
  have box := rightT (leftT (rightT source))
  have labels := rightT (rightT (rightT box))
  have profit := leftT (rightT (rightT box))
  have seed := leftT source
  have dim : Time R (fun i ↦ (x i).n) :=
    Small.base.mono fun i ↦ by unfold R boxProblemsAlongTree_aux_registers; omega
  have small : Time R p := (Small.const 3).mono hp
  have ct := lenT fields
  have a := boxProblemsAlongTree_aux_indexArg ct
  have item := boxProblemsAlongTree_aux_get (j := fun i : Steps p ↦ i.2)
    (compT (leftT a) (pullT fields Sigma.fst)) (rightT a)
  have payload := rightT item
  have arr := rightT payload
  have keys := boxProblemsAlongTree_aux_tableData
    (B := fun i : Steps p ↦ B i.1) (Q := fun i ↦ Q i.1)
    (t := fun i ↦ ts i.1 i.2) (e := fun i ↦ e i.1 i.2) (dim.pull Sigma.fst)
    ((dim.mono hr).pull Sigma.fst) (compT (leftT a) (pullT seed Sigma.fst))
    (compT (leftT a) (pullT mat Sigma.fst)) arr
  have children : RunT N R s (fun i ↦ .vec (p i) fun j ↦ .pair (.mask (P i j).toFinset)
      (Interface.tableData (Q i) (B i) (ts i j) (e i j))) :=
    boxProblemsAlongTree_aux_tab ct (pairT (leftT payload) keys)
  have masks : RunT N R s (fun i ↦ .vec (p i) fun j ↦ .mask (P i j).toFinset) :=
    boxProblemsAlongTree_aux_tab ct (leftT payload)
  have size := lenT profit
  have src := pairT size masks
  let E := boxProblemsAlongTree_aux_envOf src
  have mask := boxProblemsAlongTree_aux_local seed src
    (WordCost.pair (dim.add (.const 1))
      (WordCost.vec small (WordCost.vec (dim.pull _) (.const 1))))
    (boxProblemsAlongTree_aux_unite (P := P) hS (Run.arg E).fst (Run.arg E).snd)
  have input := pairT seed (pairT mat (pairT (leftT box)
    (pairT profit (pairT (leftT labels) children))))
  obtain ⟨program,d,b,rule⟩ := interfaceTableRule
  have calls := fun i ↦ boxProblemsAlongTree_aux_tableLoop
    ((rule (x i).L (B i) (Q i) (S i) (P i) (ts i) (hQ i) (hr i) (hp i) (hd i)
      (hS i) (good i)).2.2 (e i))
  have hn := boxProblemsAlongTree_aux_idx size
  have count := boxProblemsAlongTree_aux_idx ct
  have hsum := Small.sum (f := fun i j ↦ (ts i j).card)
    (boxProblemsAlongTree_aux_idx (lenT arr)) count
  obtain ⟨result,run,ok⟩ := boxProblemsAlongTree_aux_call input
    ((((hn.add (hn.mono hr)).add count).add ((Small.const g).mono fun i ↦ (x i).group)).add hsum)
    (((dim.add (dim.mono hr)).add small).add ((Small.const g).mono fun i ↦ (x i).group)) calls
  choose t f eq best using ok
  rw [funext eq] at run
  have out : RunT N R s (fun i ↦ arrayT (B i) (t i) (f i)) := by
    refine vecT (lenT run) fun _ l j ↦ ?_
    have row := boxProblemsAlongTree_aux_get (j := fun i : Steps (fun i ↦ (t i).card) ↦ i.2) (compT l (pullT run Sigma.fst)) j
    exact pairT (rightT (leftT row)) (rightT row)
  exact ⟨_,pairT mask out,fun i ↦ ⟨_,_,rfl,best i⟩⟩

/-! ### Listing the fibers at a leaf -/

/-- Pair the replies of Lemma 4.2 with all the group labels. The number of
pairs contributes to the work bound. Every numerical entry in the running
list is copied from one of the two inputs. -/
private theorem boxProblemsAlongTree_aux_cross {A B : Ω → Type} {e : ∀ i, A i → Value}
    {d : ∀ i, B i → Value} {xs : ∀ i, List (A i)} {ys : ∀ i, List (B i)}
    (one : RunT N R s (fun _ ↦ .idx 1))
    (hx : RunT N R s (fun i ↦ .list (e i) (xs i)))
    (hy : RunT N R s (fun i ↦ .list (d i) (ys i))) :
    RunT N R s (fun i ↦ .list (fun p ↦ .pair (e i p.1) (d i p.2)) (xs i ×ˢ ys i)) := by
  let f := fun i (p : A i × B i) ↦ Value.pair (e i p.1) (d i p.2)
  let g := fun i j ↦ Value.list (f i) ((xs i).drop ((xs i).length - j) ×ˢ ys i)
  let z := fun i ↦ Value.pair (.list (e i) (xs i)) (.list (d i) (ys i))
  let l := fun i ↦ (xs i).length * (ys i).length
  have bound (i : Scan xs) :
      (g i.1 i.2.val).words ≤ l i.1 * (z i.1).words + l i.1 + 1 ∧
        (g i.1 i.2.val).width ≤ (z i.1).width := by
    let v := (xs i.1).drop ((xs i.1).length - i.2.val)
    have sub : v.Sublist (xs i.1) := List.drop_sublist _ _
    have h : ∀ p ∈ v ×ˢ ys i.1, (f i.1 p).words ≤ (z i.1).words ∧
        (f i.1 p).width ≤ (z i.1).width := by
      rintro ⟨a,b⟩ hp
      obtain ⟨ha,hb⟩ := List.mem_product.mp hp
      have := Value.list_mem (enc := e i.1) (sub.subset ha)
      have := Value.list_mem (enc := d i.1) hb
      simp only [f,z,Value.words,Value.width]
      omega
    refine ⟨(Value.list_words (xs := v ×ˢ ys i.1) (enc := f i.1)
      fun p hp ↦ (h p hp).1).trans ?_,Value.list_width fun p hp ↦ (h p hp).2⟩
    rw [List.length_product]
    unfold l
    have := sub.length_le
    gcongr
  have len := (boxProblemsAlongTree_aux_idx (lenT hx)).mul (boxProblemsAlongTree_aux_idx (lenT hy))
  have pair := pairT hx hy
  have final : RunT N R s (fun i ↦ g i (xs i).length) := by
    refine boxProblemsAlongTree_aux_fold (lenT hx) ?_ ?_ ?_ ?_
    · exact congrT (boxProblemsAlongTree_aux_nil one f) fun i ↦ by simp [g]
    · exact ((((len.mul (sizeT pair)).add len).add (.const 1)).pull Sigma.fst).mono
        fun i ↦ (bound i).1
    · exact ((boxProblemsAlongTree_aux_width pair).pull Sigma.fst).mono fun i ↦ (bound i).2
    · intro t src hi old
      let j := fun i : Scan xs ↦
        (⟨(xs i.1).length - (i.2.val+1),by
          have : i.2.val < (xs i.1).length := i.2.isLt
          omega⟩ : Fin (xs i.1).length)
      let a := fun i : Scan xs ↦ (xs i.1).get (j i)
      have x := compT src (pullT hx Sigma.fst)
      have hj := boxProblemsAlongTree_aux_sub (lenT x)
        (boxProblemsAlongTree_aux_add hi (compT src (pullT one Sigma.fst)))
      have ha := boxProblemsAlongTree_aux_get (j := j) x hj
      have row := boxProblemsAlongTree_aux_map (B := fun i : Scan xs ↦ A i.1 × B i.1)
        (f := fun i b ↦ (a i,b)) (d := fun i ↦ f i.1)
        (compT src (pullT hy Sigma.fst)) fun _ u b ↦ pairT (compT u (pullT ha Sigma.fst)) b
      refine congrT (boxProblemsAlongTree_aux_append row old) fun i ↦ ?_
      have ht := List.drop_eq_getElem_cons (l := xs i.1) (j i).isLt
      rw [show (j i).val + 1 = (xs i.1).length - i.2.val from by dsimp [j]; omega] at ht
      unfold g
      rw [show (xs i.1).length - (i.2.val + 1) = (j i).val from rfl,ht,List.product_cons]
      rfl
  exact congrT final fun i ↦ by simp [g,f]

private def boxProblemsAlongTree_aux_expand (S : Set (Fin n))
    (y : IP.Fractions S.toFinset.card) : IP.Fractions n where
  num j := if h : j ∈ S then y.num ((orderT S).symm ⟨j,h⟩) else 0
  den j := if h : j ∈ S then y.den ((orderT S).symm ⟨j,h⟩) else 1
  pos j := by split; exact y.pos _; exact Nat.one_pos

private theorem boxProblemsAlongTree_aux_scatter {E : Env Ω}
    {S : ∀ i, Set (Fin (m i))} {z : ∀ i, Fin (S i).toFinset.card → ℚ} {a : ℚ}
    (mask : SP E (fun i ↦ .mask (S i).toFinset))
    (v : SP E (fun i ↦ .rats (z i))) (off : SP E (fun _ ↦ .rat a)) :
    SP E (fun i ↦ .rats fun j ↦
      if h : j ∈ S i then z i ((orderT (S i)).symm ⟨j,h⟩) else a) := by
  have ids : SP E (fun i ↦ .indices fun j ↦ (orderT (S i) j).val.val) :=
    mask.orderedIndices (r := fun i ↦ (S i).toFinset.card) fun _ ↦ rfl
  refine mask.len.vector fun D f j ↦ ?_
  let row := fun (i : Steps m) (t : Fin (S i.1).toFinset.card) ↦
    if (orderT (S i.1) t).val = i.2 then z i.1 t else 0
  have sum : SP D (fun i ↦ .rat (∑ t, row i t)) := by
    refine (v.len.pull f).sumQ fun H g t ↦ ?_
    have index := ((ids.pull f).pull g).indexAt t
    exact (index.eqFin (j.pull g)).iteQ (((v.pull f).pull g).entry t) (Run.zeroQ H)
  refine (((mask.pull f).mem j).iteQ sum (off.pull f)).congr fun i ↦ ?_
  by_cases h : i.2 ∈ S i.1
  · let b : S i.1 := ⟨i.2,h⟩
    have eq (t) : (orderT (S i.1) t).val = i.2 ↔ t = (orderT (S i.1)).symm b := by
      rw [(orderT (S i.1)).eq_symm_apply]
      exact ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩
    simp [row,eq,h,b]
  · simp [h]

private theorem boxProblemsAlongTree_aux_expandRun
    {S : ∀ i, Set (Fin (m i))} {y : ∀ i, IP.Fractions (S i).toFinset.card}
    (dim : Time R m) (unit : RunT N R s (fun _ ↦ Seed.seed true))
    (mask : RunT N R s (fun i ↦ .mask (S i).toFinset))
    (val : RunT N R s (fun i ↦ .fractions (y i))) :
    RunT N R s (fun i ↦ .fractions (boxProblemsAlongTree_aux_expand (S i) (y i))) := by
  have src := pairT mask val
  let E := boxProblemsAlongTree_aux_envOf src
  have args := Run.arg E
  have num := boxProblemsAlongTree_aux_scatter (S := S)
    (z := fun i j ↦ ((y i).num j : ℚ)) args.fst args.snd.fst (Run.zeroQ E)
  have den := boxProblemsAlongTree_aux_scatter (S := S)
    (z := fun i j ↦ ((y i).den j : ℚ)) args.fst args.snd.snd (Run.oneQ E)
  have card : Time R (fun i ↦ (S i).toFinset.card) :=
    dim.mono fun i ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  refine boxProblemsAlongTree_aux_local unit src (WordCost.pair
    (WordCost.vec dim (.const 1)) (WordCost.fractions card)) ((num.both den).congr ?_)
  intro i
  simp only [Value.fractions,Value.integerVector,boxProblemsAlongTree_aux_expand]
  congr 2 <;> funext j <;> split <;> simp

private def boxProblemsAlongTree_aux_listingInput {h : ℕ}
    (Q : Matrix (Fin r) (Fin n) ℤ) (M : Matrix (Fin h) (Fin n) ℤ)
    (S : Set (Fin n)) (B : Box n) (a b : Fin n → ℤ) : Value :=
  let eqs := Interface.equationInput Q (M.submatrix id (Subtype.val : S → Fin n))
    (Equiv.refl _) (orderT S)
  let ends := Value.pair (.integerVector fun i ↦ a (orderT S i))
    (.integerVector fun i ↦ b (orderT S i))
  .pair (.rat 1) (.vec 1 fun _ ↦ .pair eqs (.pair (.fractions B.y₀) ends))

private theorem boxProblemsAlongTree_aux_restrictRun
    {S : ∀ i, Set (Fin (m i))} {a : ∀ i, Fin (m i) → ℤ}
    (ids : RunT N R s (fun i ↦ .indices fun j ↦ (orderT (S i) j).val.val))
    (v : RunT N R s (fun i ↦ .integerVector (a i))) :
    RunT N R s (fun i ↦ .integerVector fun j ↦ a i (orderT (S i) j)) := by
  refine vecT (lenT ids) fun _ f j ↦ ?_
  let Δ := Steps fun i ↦ (S i).toFinset.card
  have ix := boxProblemsAlongTree_aux_get (j := fun i : Δ ↦ i.2)
    (compT f (pullT ids Sigma.fst)) j
  exact boxProblemsAlongTree_aux_get (j := fun i : Δ ↦ (orderT (S i.1) i.2).val)
    (compT f (pullT v Sigma.fst)) ix

private theorem boxProblemsAlongTree_aux_listingInputRun
    {x : Ω → FiniteT D g k} {r h : Ω → ℕ}
    {Q : ∀ i, Matrix (Fin (r i)) (Fin (x i).n) ℤ}
    {M : ∀ i, Matrix (Fin (h i)) (Fin (x i).n) ℤ} {S : ∀ i, Set (Fin (x i).n)}
    (data : RunT N R s (fun i ↦ srcT (x i)))
    (mat : RunT N R s (fun i ↦ .integerMatrix (Q i)))
    (mask : RunT N R s (fun i ↦ .mask (S i).toFinset))
    (chart : RunT N R s (fun i ↦ .integerMatrix (M i))) :
    RunT N R s (fun i ↦ boxProblemsAlongTree_aux_listingInput (Q i) (M i) (S i)
      (x i).B (x i).a (x i).b) := by
  have unit := leftT data
  have one := leftT unit
  have box := rightT (leftT (rightT data))
  have ends := leftT (rightT box)
  have ids : RunT N R s (fun i ↦ .indices fun j ↦ (orderT (S i) j).val.val) :=
    boxProblemsAlongTree_aux_indices (l := fun i ↦ (S i).toFinset.card) one mask fun _ ↦ rfl
  have low := boxProblemsAlongTree_aux_restrictRun (S := S) (a := fun i ↦ (x i).a) ids (leftT ends)
  have high := boxProblemsAlongTree_aux_restrictRun (S := S) (a := fun i ↦ (x i).b) ids (rightT ends)
  have small : RunT N R s (fun i ↦ .vec (h i) fun j ↦
      .integerVector fun t ↦ M i j (orderT (S i) t)) := by
    refine vecT (lenT chart) fun _ f j ↦ ?_
    exact boxProblemsAlongTree_aux_restrictRun (S := fun i : Steps h ↦ S i.1)
      (a := fun i ↦ M i.1 i.2) (compT f (pullT ids Sigma.fst))
      (boxProblemsAlongTree_aux_get (j := fun i : Steps h ↦ i.2)
        (compT f (pullT chart Sigma.fst)) j)
  have input := pairT (pairT (pairT (lenT mask) mat) (pairT ids small))
    (pairT (leftT box) (pairT low high))
  exact pairT (rightT unit) (vecT one fun _ l _ ↦ compT l (pullT input Sigma.fst))

private def boxProblemsAlongTree_aux_listingProgram (pick enumerate solve : Program) : Program :=
  let len := Code.comp (.prim .snd) (.prim .len)
  let zero := Code.comp (.pair len len) (.prim .sub)
  let entry := Code.comp (.pair (.prim .snd) zero) (.prim .get)
  let unpack := Program.code (.rational (.pair (.pair len (.prim .fst)) entry))
  let batch := Program.tab (.code (.rational (.prim .len)))
    (.comp (.code (.rational (.prim .get))) solve)
  .comp unpack (.comp (Interface.selectRows pick) (.comp enumerate batch))

private def boxProblemsAlongTree_aux_reply : Option (IP.Fractions n) → Value
  | none => .pair (.bit false) (.bit false)
  | some y => .pair (.bit true) (.fractions y)

local notation "replyT" => boxProblemsAlongTree_aux_reply
local notation "expandT" => boxProblemsAlongTree_aux_expand

private def boxProblemsAlongTree_aux_replies (L : RationalSpace (Fin n)) (S : Set (Fin n))
    (B : Box n) {p : ℕ} (z : Fin p → Option (IP.Fractions S.toFinset.card)) :=
  (∀ j y, z j = some y → (fun t : S ↦ y.val ((orderT S).symm t) - B.y₀.val t) ∈ proj L S) ∧
  ∀ v ∈ Interface.Points B L S, ∃ j y, z j = some y ∧
    (fun t : S ↦ (v t : ℚ) - y.val ((orderT S).symm t)) ∈ sect L S

/-- Reassemble the execution of Lemma 4.2. Each attainable value has a
nonempty system, so a failure reply cannot remove its fiber. -/
private theorem boxProblemsAlongTree_aux_listingTrace
    {x : FiniteT D g k} {h : ℕ} {Q : Matrix (Fin r) (Fin x.n) ℤ}
    {M : Matrix (Fin h) (Fin x.n) ℤ} {S : Set (Fin x.n)}
    {pick enumerate solve : Program} {d e : ℕ}
    {I : Fin (conn x.L S) ↪ Fin h}
    (ts : Finset (Fin (conn x.L S) → ℤ))
    (systems : (Fin (conn x.L S) → ℤ) → Set (S → ℚ))
    (projmem : ∀ τ y, y ∈ systems τ → (fun j : S ↦ y j - x.B.y₀.val j) ∈ proj x.L S)
    (cosets : ∀ τ ∈ ts, (systems τ).Nonempty →
      ∃ a : S → ℚ, systems τ = {y | y - a ∈ sect x.L S} ∧
        ∃ ξ, systems τ ⊆ Interface.fiber x.L x.B.y₀.val S Q ξ)
    (fibers : ∀ ξ ∈ Interface.values x.L x.B.y₀.val S Q (fun i ↦ x.a i) (fun i ↦ x.b i),
      ∃ τ ∈ ts, systems τ = Interface.fiber x.L x.B.y₀.val S Q (fun j ↦ (ξ j : ℚ)))
    (listing : Interface.ListingRun pick enumerate solve d e Q
      (M.submatrix id (Subtype.val : S → Fin x.n)) (Equiv.refl _) (orderT S) I x.B.y₀
      (fun i ↦ x.a i) (fun i ↦ x.b i) ts systems) :
    let input := boxProblemsAlongTree_aux_listingInput Q M S x.B x.a x.b
    ∃ (c : Cost) (z : Fin ts.card → Option (IP.Fractions S.toFinset.card)),
      (boxProblemsAlongTree_aux_listingProgram pick enumerate solve).Exec input c
        (.vec ts.card fun j ↦ replyT (z j)) ∧
      c.calls = 0 ∧ c.time ≤ (x.n + r + h + ts.card + 2)^d ∧
      c.bits ≤ (x.n + r + h + input.width + 2)^e ∧ boxProblemsAlongTree_aux_replies x.L S x.B z := by
  obtain ⟨order,reply,setup,a,b,c,unpack,sel,requests,batch,no,time,bits,ok⟩ := listing
  have rep (i) : ∃ y : Option (IP.Fractions S.toFinset.card), reply i = replyT y ∧
      (y = none → systems (order i).val = ∅) ∧
      ∀ w, y = some w → w.val ∘ (orderT S).symm ∈ systems (order i).val := by
    rcases ok i with ⟨hr,he⟩ | ⟨w,hr,hw⟩
    · exact ⟨none,hr,fun _ ↦ he,fun _ h ↦ nomatch h⟩
    · exact ⟨some w,hr,(fun h ↦ nomatch h),fun t ht ↦ Option.some.inj ht ▸ hw⟩
  choose z eq empty mem using rep
  rw [funext eq] at batch
  refine ⟨_,z,Program.Exec.comp unpack (.comp sel (.comp requests batch)),no,time,bits,
    fun i y hy ↦ projmem _ _ (mem i y hy),?_⟩
  intro v hv
  let u := fun i : S ↦ v i
  let ξ := Q.submatrix id (Subtype.val : S → Fin x.n) *ᵥ u
  have hξ : ξ ∈ Interface.values x.L x.B.y₀.val S Q (fun i ↦ x.a i) (fun i ↦ x.b i) :=
    ⟨u,hv.2.1,fun i ↦ hv.2.2.1 i i.property _ (by rw [x.lo];rfl),
      fun i ↦ hv.2.2.2 i i.property _ (by rw [x.hi];rfl),rfl⟩
  obtain ⟨τ,hτ,hfiber⟩ := fibers _ hξ
  have hmem : (fun i : S ↦ (v i : ℚ)) ∈ systems τ := by
    rw [hfiber]
    exact ⟨hv.2.1,funext fun i ↦ ((Int.castRingHom ℚ).map_mulVec
      (Q.submatrix id Subtype.val) u i).symm⟩
  obtain ⟨j,hj⟩ := order.surjective ⟨τ,hτ⟩
  have hit : (order j).val = τ := congrArg Subtype.val hj
  cases hy : z j with
  | none =>
    have he := empty j hy
    rw [hit] at he
    rw [he] at hmem
    exact hmem.elim
  | some y =>
    have good := mem j y hy
    obtain ⟨a,ha,_⟩ := cosets τ hτ ⟨_,hmem⟩
    rw [hit,ha] at good
    rw [ha] at hmem
    refine ⟨j,y,hy,?_⟩
    change (fun i : S ↦ (v i : ℚ)) - y.val ∘ (orderT S).symm ∈ sect x.L S
    simpa only [sub_sub_sub_cancel_right] using (sect x.L S).sub_mem hmem good

set_option maxHeartbeats 800000 in
private theorem boxProblemsAlongTree_aux_listing
    {x : Ω → FiniteT D g k} {r h : Ω → ℕ}
    {Q : ∀ i, Matrix (Fin (r i)) (Fin (x i).n) ℤ}
    {M : ∀ i, Matrix (Fin (h i)) (Fin (x i).n) ℤ} {S : ∀ i, Set (Fin (x i).n)}
    (hQ : ∀ i, kernel (Q i) = (x i).L) (hr : ∀ i, r i ≤ (x i).n)
    (hk : ∀ i, conn (x i).L (S i) ≤ k)
    (hm : ∀ i, kernel ((M i).submatrix id (Subtype.val : S i → Fin (x i).n)) =
      sect (x i).L (S i))
    (small : ∀ i, EntriesAtMost ((M i).submatrix id (Subtype.val : S i → Fin (x i).n)) D)
    (hn : Time N (fun i ↦ (x i).n)) (hw : Time N (fun i ↦ (x i).W))
    (rows : Time N h) (dim : Time R (fun i ↦ (x i).n)) (reg : Time R h)
    (src : RunT N R s (fun i ↦ boxProblemsAlongTree_aux_listingInput (Q i) (M i) (S i)
      (x i).B (x i).a (x i).b)) :
    ∃ (p : Ω → ℕ) (z : ∀ i, Fin (p i) → Option (IP.Fractions (S i).toFinset.card)),
      RunT N R s (fun i ↦ .vec (p i) fun j ↦ replyT (z i j)) ∧
      ∀ i, boxProblemsAlongTree_aux_replies (x i).L (S i) (x i).B (z i) := by
  obtain ⟨pick,enumerate,solve,d,e,rule⟩ := countingInterfaceValues
  let inp := fun i ↦ boxProblemsAlongTree_aux_listingInput (Q i) (M i) (S i) (x i).B
    (x i).a (x i).b
  let prog := boxProblemsAlongTree_aux_listingProgram pick enumerate solve
  have one (i) :
      ∃ (p : ℕ) (c : Cost) (z : Fin p → Option (IP.Fractions (S i).toFinset.card)),
        prog.Exec (inp i) c (.vec p fun j ↦ replyT (z j)) ∧ c.calls = 0 ∧
        c.time ≤ ((x i).n + r i + h i + p + 2)^d ∧
        c.bits ≤ ((x i).n + r i + h i + (inp i).width + 2)^e ∧
        p ≤ (1 + (x i).n * D * (x i).W)^k ∧
        boxProblemsAlongTree_aux_replies (x i).L (S i) (x i).B z := by
    let A := (M i).submatrix id (Subtype.val : S i → Fin (x i).n)
    have he : kernel A ⊓ proj (x i).L (S i) = sect (x i).L (S i) := by
      rw [show kernel A = _ from hm i]
      exact inf_eq_left.mpr (Binary.sectionSpace_le_project _ _)
    have hd (a j) : |(A a j : ℝ)| ≤ D := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast small i a j
    obtain ⟨I,_,list⟩ := rule (x i).L (Q i) (S i) A (Equiv.refl _) (orderT (S i))
      (hQ i) (by simpa using hr i) he
    obtain ⟨_,_,bound,cosets,fibers,run⟩ := list (x i).B.y₀.val D (by positivity) hd
      (fun j ↦ (x i).a j) (fun j ↦ (x i).b j) (x i).W
      (fun j ↦ (x i).valid j) (fun j ↦ (x i).width j)
    obtain ⟨c,z,exec,no,time,bits,ok⟩ := boxProblemsAlongTree_aux_listingTrace
      (x := x i) (M := M i) (S := S i) _
      (Interface.solutions (x i).L (x i).B.y₀.val (S i) (A.submatrix I id))
      (fun _ _ h ↦ h.1) cosets fibers
      (run (x i).B.y₀ rfl)
    refine ⟨_,c,z,exec,no,time,bits,?_,ok⟩
    rw [Fintype.card_fin] at bound
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (hk i))
    exact_mod_cast bound
  choose p c z run no time bits hp ok using one
  have count : Time N p :=
    (((Small.const 1).add ((hn.mul (.const D)).mul hw)).pow k).mono hp
  have work := (((hn.add (hn.mono hr)).add rows).add count).add (.const 2)
  have size := (((dim.add (dim.mono hr)).add reg).add
    (boxProblemsAlongTree_aux_width src)).add (.const 2)
  exact ⟨p,z,compT src ⟨prog,c,run,no,(work.pow d).mono time,(size.pow e).mono bits⟩,ok⟩

private theorem boxProblemsAlongTree_aux_presentSP
    {E : Env Ω} {r : Ω → ℕ} {Q : ∀ i, Matrix (Fin (r i)) (Fin (m i)) ℤ}
    {S : ∀ i, Set (Fin (m i))}
    (mat : SP E (fun i ↦ .integerMatrix (Q i))) (mask : SP E (fun i ↦ .mask (S i).toFinset)) :
    SP E (fun i ↦ (boxProblemsAlongTree_aux_presentation (Q i) (S i)).input) := by
  let d := fun i j ↦ if j ∈ S i then (0 : ℤ) else 1
  have diag : SP E (fun i ↦ .integerMatrix (diagonal (d i))) := by
    refine mask.len.vec fun _ f a ↦ (mask.len.pull f).vector fun D l b ↦ ?_
    have on := ((a.pull l).eqFin b).conj (((mask.pull f).pull l).mem b).neg
    refine (on.ite (Run.oneQ D) (Run.zeroQ D)).congr fun i ↦ ?_
    by_cases h : i.1.2 = i.2 <;> by_cases h' : i.2 ∈ S i.1.1 <;>
      simp [d,h,h']
  have stack_eq (i : Ω) :
      stack (Q i) (diagonal (d i)) =
        ((Q i).fromRows (diagonal (d i))).submatrix finSumFinEquiv.symm id := by
    ext a b
    induction a using Fin.addCases <;> simp
  exact ((Run.no E).both ((mat.len.add mask.len).both (stackProgram mat diag))).congr
    fun i ↦ by rw [stack_eq];rfl

private theorem boxProblemsAlongTree_aux_prepare
    {x : Ω → FiniteT D g k} {r : Ω → ℕ}
    {Q : ∀ i, Matrix (Fin (r i)) (Fin (x i).n) ℤ} {u : ∀ i, Fin (x i).v}
    (hr : ∀ i, r i ≤ (x i).n)
    (data : RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ srcT (x i)))
    (mat : RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .integerMatrix (Q i)))
    (idx : RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦ .idx (u i).val)) :
    RunT (fun i ↦ costT (x i)) (fun i ↦ regT (x i)) s (fun i ↦
      let S := (x i).T.part (u i)
      .pair (.mask S.toFinset) (boxProblemsAlongTree_aux_presentation (Q i) S).input) := by
  let S := fun i ↦ (x i).T.part (u i)
  have leaves := rightT (rightT (leftT (leftT (rightT data))))
  have full := pairT mat (pairT leaves idx)
  let E := boxProblemsAlongTree_aux_envOf full
  let R := fun i ↦ regT (x i)
  have dim : Time R (fun i ↦ (x i).n) :=
    Small.base.mono fun i ↦ by unfold R boxProblemsAlongTree_aux_registers; omega
  have verts : Time R (fun i ↦ (x i).v) :=
    Small.base.mono fun i ↦ by unfold R boxProblemsAlongTree_aux_registers; omega
  have args := Run.arg E
  have xs : SP E (fun i ↦ .vec (x i).n fun j ↦ .idx ((x i).T.leaf j).val) := args.snd.fst
  have ids : SP E (fun i ↦ .idx (u i).val) := args.snd.snd
  have mask : SP E (fun i ↦ .mask (S i).toFinset) := by
    refine xs.len.mask fun _ f j ↦ ?_
    exact (((xs.pull f).get (i := Sigma.snd) j).eqFin (ids.pull f)).iff
      fun _ ↦ by rw [Set.mem_toFinset];rfl
  exact boxProblemsAlongTree_aux_local (leftT data) full
    (WordCost.pair (WordCost.vec (dim.mono hr) (WordCost.vec (dim.pull _) (.const 1)))
      (WordCost.pair (WordCost.vec dim (WordCost.index (verts.pull _))) (WordCost.index verts)))
    (mask.both (boxProblemsAlongTree_aux_presentSP (S := S) (Q := Q) args.fst mask))

private theorem boxProblemsAlongTree_aux_endpointSP
    {E : Env Ω} {a : ∀ i, Fin (m i) → ℤ} {S : ∀ i, Set (Fin (m i))}
    (ha : SP E (fun i ↦ .integerVector (a i))) (mask : SP E (fun i ↦ .mask (S i).toFinset)) :
    SP E (fun i ↦ .vec (m i) fun j ↦ Box.endpoint
      (if j ∈ S i then some (a i j) else some 0)) := by
  refine mask.len.vec fun D f j ↦ ?_
  have value := ((mask.pull f).mem j).ite ((ha.pull f).entry j) (Run.zeroQ D)
  refine ((Run.yes D).both value).congr fun i ↦ ?_
  by_cases h : i.2 ∈ S i.1 <;> simp [h,Box.endpoint]

private theorem boxProblemsAlongTree_aux_queryInput
    {x : Ω → FiniteT D g k} {r : Ω → ℕ}
    {Q : ∀ i, Matrix (Fin (r i)) (Fin (x i).n) ℤ}
    {S : ∀ i, Set (Fin (x i).n)}
    {y : ∀ i, IP.Fractions (x i).n} {γ : ∀ i, (x i).B.labels.G}
    (dim : Time R (fun i ↦ (x i).n))
    (data : RunT N R s (fun i ↦ srcT (x i)))
    (pre : RunT N R s (fun i ↦ .pair (.mask (S i).toFinset)
      (boxProblemsAlongTree_aux_presentation (Q i) (S i)).input))
    (hy : RunT N R s (fun i ↦ .fractions (y i)))
    (hg : RunT N R s (fun i ↦ .groupIndex (x i).B.labels.e (γ i))) :
    RunT N R s (fun i ↦ start
      ((boxProblemsAlongTree_aux_query (x i).B (S i) (y i) (γ i)).problemInput
      (boxProblemsAlongTree_aux_presentation (Q i) (S i)))) := by
  have box := rightT (leftT (rightT data))
  have bounds := leftT (rightT box)
  have other := rightT (rightT box)
  have full := pairT (leftT pre) bounds
  let E := boxProblemsAlongTree_aux_envOf full
  have mask : SP E (fun i ↦ .mask (S i).toFinset) := (Run.arg E).fst
  have low := boxProblemsAlongTree_aux_endpointSP (S := S) (a := fun i ↦ (x i).a)
    (Run.arg E).snd.fst mask
  have high := boxProblemsAlongTree_aux_endpointSP (S := S) (a := fun i ↦ (x i).b)
    (Run.arg E).snd.snd mask
  have bits : SP E (fun i ↦ .vec (x i).n fun _ ↦ .pair (.bit true) (.bit true)) :=
    mask.len.vec fun D _ _ ↦ (Run.yes D).both (Run.yes D)
  have reg := boxProblemsAlongTree_aux_local (leftT data) full
    (WordCost.pair (WordCost.vec dim (.const 1))
      (WordCost.pair (WordCost.vec dim (.const 1)) (WordCost.vec dim (.const 1))))
    (bits.both (low.both high))
  have labels := rightT other
  have changeTarget := pairT (leftT labels) (pairT (leftT (rightT labels)) hg)
  have input := pairT hy (pairT (leftT (rightT reg))
    (pairT (rightT (rightT reg)) (pairT (leftT other) changeTarget)))
  have result := pairT (leftT data) (pairT (rightT pre) (pairT (leftT reg) input))
  convert result using 2
  rename_i i
  have lo := (x i).lo
  have hi := (x i).hi
  simp only [start,Box.problemInput,Box.input,Box.boundMask,boxProblemsAlongTree_aux_query,
    lo,hi,Function.comp_apply]
  congr 3
  apply congrArg (Value.vec _)
  funext j
  split <;> rfl

private def boxProblemsAlongTree_aux_checked
    (B : Box n) (L : RationalSpace (Fin n)) (S : Set (Fin n))
    (z : Option (IP.Fractions S.toFinset.card)) (a : B.labels.G) (w : Option (Fin n → ℤ)) : Prop :=
  (∀ y, w = some y → y ∈ Interface.Points B L S) ∧
  ∀ t, z = some t →
    ∀ y ∈ Interface.Points B L S, label B.labels y = a →
      (fun j : S ↦ (y j : ℚ) - t.val ((orderT S).symm j)) ∈ sect L S →
      ∃ u, w = some u ∧ label B.labels u = a ∧
        (fun j : S ↦ (u j : ℚ) - t.val ((orderT S).symm j)) ∈ sect L S ∧
        B.profit ⬝ᵥ y ≤ B.profit ⬝ᵥ u

private theorem boxProblemsAlongTree_aux_tagPoint {B : ∀ i, Box (m i)}
    {γ : ∀ i, (B i).labels.G} {w : ∀ i, Option (Fin (m i) → ℤ)}
    {ans : Ω → Value}
    (target : RunT N R s (fun i ↦ .groupIndex (B i).labels.e (γ i)))
    (run : RunT N R s ans)
    (ok : ∀ i, (w i = none ∧ ans i = .ipAnswer (.infeasible (n := m i))) ∨
      ∃ y, w i = some y ∧ ans i = .ipAnswer (.optimal y) ∧ label (B i).labels y = γ i) :
    RunT N R s (fun i ↦ boxProblemsAlongTree_aux_candidate (B i) (w i)) := by
  let P := fun i ↦ (w i).isSome = true
  have test : RunT N R s (fun i ↦ .bit (decide (P i))) := by
    refine boxProblemsAlongTree_aux_bit .fst run ?_
    intro i
    rcases ok i with ⟨he,h⟩ | ⟨y,he,h,_⟩ <;> simp [P,he,h,Value.ipAnswer,Prim.eval]
  refine boxProblemsAlongTree_aux_branch test ?_ ?_
  · have solved (i : Subtype P) := (ok i.val).resolve_left fun h ↦ by
      have := i.property
      simp [P,h.1] at this
    choose y he ha hg using solved
    have res := pullT run (@Subtype.val _ P)
    rw [funext ha] at res
    have encoded := pairT (leftT res) (pairT (pullT target (@Subtype.val _ P))
      (rightT (rightT res)))
    convert encoded using 2
    rename_i i
    simp only [he,boxProblemsAlongTree_aux_candidate,boxProblemsAlongTree_aux_entry,hg]
  · convert pullT run (@Subtype.val _ (fun i ↦ ¬ P i)) using 2
    rename_i i
    rcases ok i.val with ⟨he,h⟩ | ⟨y,he,_⟩
    · rw [he,h];rfl
    · exact (i.property (by simp [P,he])).elim

set_option maxHeartbeats 700000 in
private theorem boxProblemsAlongTree_aux_one
    {chart solve : Program} {d e f j : ℕ}
    (leaf : boxProblemsAlongTree_aux_leafPrograms D g chart solve d e f j)
    {x : Ω → FiniteT D g k} {r : Ω → ℕ} {Q : ∀ i, Matrix (Fin (r i)) (Fin (x i).n) ℤ}
    {S : ∀ i, Set (Fin (x i).n)} {z : ∀ i, Option (IP.Fractions (S i).toFinset.card)}
    {γ : ∀ i, (x i).B.labels.G}
    (hQ : ∀ i, kernel (Q i) = (x i).L) (hμ : ∀ i, μ (sect (x i).L (S i)) ≤ D)
    (dim : Time R (fun i ↦ (x i).n)) (rows : Time R r)
    (data : RunT N R s (fun i ↦ srcT (x i)))
    (pre : RunT N R s (fun i ↦ .pair (.mask (S i).toFinset)
      (boxProblemsAlongTree_aux_presentation (Q i) (S i)).input))
    (mat : RunT N R s (fun i ↦ .integerMatrix (Q i)))
    (sol : ∀ i y, z i = some y →
      (fun t : S i ↦ y.val ((orderT (S i)).symm t) - (x i).B.y₀.val t) ∈ proj (x i).L (S i))
    (task : RunT N R s (fun i ↦ .pair (replyT (z i))
      (.groupIndex (x i).B.labels.e (γ i)))) :
    DoesT N R s (fun i out ↦ ∃ w, out = boxProblemsAlongTree_aux_candidate (x i).B w ∧
      boxProblemsAlongTree_aux_checked (x i).B (x i).L (S i) (z i) (γ i) w) := by
  let P := fun i ↦ (z i).isSome = true
  have test : RunT N R s (fun i ↦ .bit (decide (P i))) := by
    refine boxProblemsAlongTree_aux_bit .fst (leftT task) fun i ↦ ?_
    have tag (w : Option (IP.Fractions (S i).toFinset.card)) :
        Prim.fst.eval (replyT w) = some (.bit (decide (w.isSome = true))) := by
      cases w <;> rfl
    exact tag (z i)
  refine boxProblemsAlongTree_aux_split test ?_ ?_
  · let Δ := Subtype P
    let v := fun i : Δ ↦ (z i.val).get i.property
    have hv (i : Δ) : z i.val = some (v i) := (Option.some_get i.property).symm
    let y := fun i : Δ ↦ expandT (S i.val) (v i)
    have raw := pullT (leftT task) (fun i : Δ ↦ i.val)
    have eq (i : Δ) : replyT (z i.val) = .pair (.bit true) (.fractions (v i)) := by
      rw [hv]; rfl
    rw [funext eq] at raw
    have reg := boxProblemsAlongTree_aux_expandRun (S := fun i : Δ ↦ S i.val) (y := v)
      (dim.pull Subtype.val) (pullT (leftT data) Subtype.val) (pullT (leftT pre) Subtype.val)
      (rightT raw)
    have query := boxProblemsAlongTree_aux_queryInput (x := fun i : Δ ↦ x i.val)
      (Q := fun i ↦ Q i.val) (S := fun i ↦ S i.val) (y := y) (γ := fun i ↦ γ i.val)
      (dim.pull Subtype.val) (pullT data Subtype.val) (pullT pre Subtype.val) reg
      (pullT (rightT task) Subtype.val)
    have hn := boxProblemsAlongTree_aux_idx (lenT (leftT pre))
    have hr := boxProblemsAlongTree_aux_idx (lenT mat)
    have hb (i) : (x i).B.Bounded := by
      intro j
      rw [(x i).lo,(x i).hi]
      exact ⟨rfl,rfl⟩
    have off (i : Δ) : Binary.restrictCoords ℚ (S i.val)ᶜ (y i).val = 0 := by
      funext j
      have h : j.val ∉ S i.val := j.property
      simp [Binary.restrictCoords,y,boxProblemsAlongTree_aux_expand,IP.Fractions.val,h]
    have inside (i : Δ) (j : S i.val) :
        (y i).val j = (v i).val ((orderT (S i.val)).symm j) := by
      simp [y,boxProblemsAlongTree_aux_expand,IP.Fractions.val,j.property]
    have projmem (i : Δ) :
        (fun j : S i.val ↦ (y i).val j - (x i.val).B.y₀.val j) ∈ proj (x i.val).L (S i.val) := by
      simp only [inside]
      exact sol i.val _ (hv i)
    have calls := fun i : Δ ↦ (leaf _ _ _ (hQ i.val) (hμ i.val)).2 (x i.val).B
      (x i.val).group (hb i.val) (y i) (off i) (projmem i) (γ i.val)
    obtain ⟨ans,prog,ok⟩ := boxProblemsAlongTree_aux_call query
      ((hn.add (hr.add hn)).pull Subtype.val) ((dim.add (rows.add dim)).pull Subtype.val) calls
    have spec (i : Δ) :
        ∃ w, ((w = none ∧ ans i = .ipAnswer (.infeasible (n := (x i.val).n))) ∨
          ∃ a, w = some a ∧ ans i = .ipAnswer (.optimal a) ∧
            label (x i.val).B.labels a = γ i.val) ∧
          boxProblemsAlongTree_aux_checked (x i.val).B (x i.val).L
            (S i.val) (z i.val) (γ i.val) w := by
      rw [hv]
      have result := ok i
      simp only [inside] at result
      rcases result with ⟨h,empty⟩ | ⟨a,h,⟨ha,hg,hd⟩,best⟩
      · refine ⟨none,.inl ⟨rfl,h⟩,(fun _ h ↦ nomatch h),?_⟩
        rintro _ ⟨⟩ a ha hg hd
        exact (empty a ⟨ha,hg,hd⟩).elim
      · refine ⟨some a,.inr ⟨_,rfl,h,hg⟩,?_,?_⟩
        · exact fun b he ↦ Option.some.inj he ▸ ha
        · rintro _ ⟨⟩ b h₁ h₂ h₃
          exact ⟨a,rfl,hg,hd,best b ⟨h₁,h₂,h₃⟩⟩
    choose w code good using spec
    exact ⟨_,boxProblemsAlongTree_aux_tagPoint (B := fun i : Δ ↦ (x i.val).B)
      (γ := fun i ↦ γ i.val) (w := w) (pullT (rightT task) Subtype.val) prog code,
      fun i ↦ ⟨_,rfl,good i⟩⟩
  · have no := (boxProblemsAlongTree_aux_constBits (lenT mat)).2
    refine ⟨_,pullT (pairT no no) Subtype.val,fun i ↦ ⟨none,rfl,(fun _ h ↦ nomatch h),?_⟩⟩
    exact fun v h ↦ (i.property (by simp [P,h])).elim

private theorem boxProblemsAlongTree_aux_tasks
    {B : ∀ i, Box (m i)} {S : ∀ i, Set (Fin (m i))}
    {z : ∀ i, Fin (l i) → Option (IP.Fractions (S i).toFinset.card)}
    (one : RunT N R s (fun _ ↦ .idx 1))
    (replies : RunT N R s (fun i ↦ .vec (l i) fun j ↦ replyT (z i j)))
    (labels : RunT N R s (fun i ↦ (B i).labels.input)) :
    ∃ (p : Ω → ℕ) (ix : ∀ i, Fin (p i) → Fin (l i)) (γ : ∀ i, Fin (p i) → (B i).labels.G),
      RunT N R s (fun i ↦ .vec (p i) fun j ↦ .pair (replyT (z i (ix i j)))
        (.groupIndex (B i).labels.e (γ i j))) ∧
      ∀ i j a, ∃ t, ix i t = j ∧ γ i t = a := by
  let pairs := fun i ↦ List.finRange (l i) ×ˢ List.finRange (B i).labels.m
  let atRow := fun i j ↦ (pairs i).get j
  have rows : RunT N R s (fun i ↦ .list (fun j ↦ replyT (z i j)) (List.finRange (l i))) := by
    refine congrT replies fun i ↦ Value.vec_eq List.length_finRange.symm fun a b h ↦ ?_
    apply congrArg (fun t ↦ replyT (z i t))
    exact Fin.ext (by simpa using h)
  have targets := boxProblemsAlongTree_aux_finRange (lenT (leftT labels))
  refine ⟨fun i ↦ (pairs i).length,fun i j ↦ (atRow i j).1,
    fun i j ↦ (B i).labels.e (atRow i j).2,?_,?_⟩
  · refine congrT (boxProblemsAlongTree_aux_cross one rows targets) fun i ↦ ?_
    exact Value.vec_eq rfl fun a b h ↦ by
      rw [Fin.ext h]
      simp [atRow,pairs,Value.groupIndex]
  · intro i j a
    have h : (j,(B i).labels.e.symm a) ∈ pairs i :=
      List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
    obtain ⟨t,ht⟩ := List.mem_iff_get.mp h
    exact ⟨t,congrArg Prod.fst ht,(congrArg (B i).labels.e (congrArg Prod.snd ht)).trans
      ((B i).labels.e.apply_symm_apply _)⟩

private theorem boxProblemsAlongTree_aux_leafTable
    {p l : ℕ} {x : FiniteT D g k} {Q : Matrix (Fin r) (Fin x.n) ℤ}
    {S : Set (Fin x.n)} {z : Fin l → Option (IP.Fractions S.toFinset.card)}
    {ix : Fin p → Fin l} {γ : Fin p → x.B.labels.G} {w : Fin p → Option (Fin x.n → ℤ)}
    (hq : kernel Q = x.L) (reps : boxProblemsAlongTree_aux_replies x.L S x.B z)
    (all : ∀ i a, ∃ j, ix j = i ∧ γ j = a)
    (good : ∀ j, boxProblemsAlongTree_aux_checked x.B x.L S (z (ix j)) (γ j) (w j))
    {t : TableT x.n}
    (best : Interface.Best Q x.B (boxProblemsAlongTree_aux_hits w) t) :
    Interface.Best Q x.B (Interface.Points x.B x.L S) t := by
  let R := {y : S → ℚ | ∃ i v, z i = some v ∧ y = v.val ∘ (orderT S).symm}
  refine boxProblemsAlongTree_aux_leafBest hq x.B S (fun _ ↦ R) ?_ _ ?_ ?_ best
  · intro y hy
    obtain ⟨i,v,hv,hd⟩ := reps.2 y hy
    exact ⟨_,⟨i,v,hv,rfl⟩,hd⟩
  · rintro y ⟨j,hj⟩
    exact (good j).1 _ hj
  · rintro a _ ⟨i,v,hv,rfl⟩ b hb hl hd
    obtain ⟨j,hj,rfl⟩ := all i a
    obtain ⟨u,hu,ok⟩ := (good j).2 v (hj.symm ▸ hv) b hb hl hd
    exact ⟨u,⟨j,hu⟩,ok⟩

set_option maxHeartbeats 1000000 in
private theorem boxProblemsAlongTree_aux_leaf
    {chart solve : Program} {d e f j : ℕ}
    (leaf : boxProblemsAlongTree_aux_leafPrograms D g chart solve d e f j) :
    boxProblemsAlongTree_aux_Leaf D g k := by
  intro Δ x s r Q u hQ hr nonempty data mat idx
  let N := fun i ↦ costT (x i)
  let R := fun i ↦ regT (x i)
  let S := fun i ↦ (x i).T.part (u i)
  have bound := fun i ↦ (x i).leaves (u i) (nonempty i)
  have pre := boxProblemsAlongTree_aux_prepare (x := x) (Q := Q) (u := u) hr data mat idx
  have mask := leftT pre
  have count := lenT mask
  have seed := leftT data
  have chartInput := pairT seed (pairT count (rightT pre))
  have hn := boxProblemsAlongTree_aux_idx count
  have hrow := boxProblemsAlongTree_aux_idx (lenT mat)
  have calls := fun i ↦ (leaf _ _ _ (hQ i) (bound i).1).1
  have dim : Time R (fun i ↦ (x i).n) :=
    Small.base.mono fun i ↦ by unfold R boxProblemsAlongTree_aux_registers; omega
  have rows := dim.mono hr
  obtain ⟨result,prog,ok⟩ := boxProblemsAlongTree_aux_call chartInput
    (hn.add (hrow.add hn)) (dim.add (rows.add dim)) calls
  choose b h Φ M eq size hm small using ok
  rw [funext eq] at prog
  have box := rightT (leftT (rightT data))
  have profit := leftT (rightT (rightT box))
  have labels := rightT (rightT (rightT box))
  have fields := boxProblemsAlongTree_aux_listingInputRun (x := x) (S := S) (Q := Q)
    (M := M) data mat mask (rightT prog)
  have hw : Time N (fun i ↦ (x i).W) :=
    Small.base.mono fun i ↦ by unfold N boxProblemsAlongTree_aux_cost; omega
  have reg : Time R h := (((dim.add (rows.add dim)).add (.const 2)).pow d).mono size
  obtain ⟨l,z,answers,reps⟩ := boxProblemsAlongTree_aux_listing (x := x) (Q := Q) (M := M)
    (S := S) hQ hr (fun i ↦ (bound i).2) hm small hn hw
    (boxProblemsAlongTree_aux_idx (lenT (rightT prog))) dim reg fields
  obtain ⟨p,ix,γ,queries,all⟩ := boxProblemsAlongTree_aux_tasks (B := fun i ↦ (x i).B)
    (S := S) (z := z) (leftT seed) answers labels
  have ct := lenT queries
  have arg := boxProblemsAlongTree_aux_indexArg ct
  have item := boxProblemsAlongTree_aux_get (j := fun i : Steps p ↦ i.2)
    (compT (leftT arg) (pullT queries Sigma.fst)) (rightT arg)
  obtain ⟨out,run,good⟩ := boxProblemsAlongTree_aux_one leaf
    (x := fun i : Steps p ↦ x i.1) (Q := fun i ↦ Q i.1) (S := fun i ↦ S i.1)
    (z := fun i ↦ z i.1 (ix i.1 i.2)) (γ := fun i ↦ γ i.1 i.2)
    (fun i ↦ hQ _) (fun i ↦ (bound i.1).1)
    (dim.pull Sigma.fst) (rows.pull Sigma.fst)
    (compT (leftT arg) (pullT data Sigma.fst)) (compT (leftT arg) (pullT pre Sigma.fst))
    (compT (leftT arg) (pullT mat Sigma.fst)) (fun i ↦ (reps i.1).1 _) item
  choose w he hw using good
  rw [funext he] at run
  let points := fun i j ↦ w ⟨i,j⟩
  obtain ⟨ans,program,best⟩ := boxProblemsAlongTree_aux_collect (B := fun i ↦ (x i).B)
    (Q := Q) (z := points) dim rows
    seed mat profit (boxProblemsAlongTree_aux_tab ct run)
  refine ⟨_,pairT mask program,fun i ↦ ?_⟩
  obtain ⟨t,f,ha,ht⟩ := best i
  exact ⟨t,f,congrArg (Value.pair _) ha,boxProblemsAlongTree_aux_leafTable
    (x := x i) (Q := Q i) (S := S i) (z := z i) (ix := ix i) (γ := γ i)
    (w := points i) (hQ i) (reps i) (all i)
    (fun j ↦ hw ⟨i,j⟩) ht⟩

end LocalTables

/-- Theorem 1.3 (Spaces along a tree), proved in Section 4.2. Under the leaf
bounds and the standing group bound |G| ≤ g of Section 2, solve (1.3) with a
number of operations polynomial in N, W, B, the vertex count and presentation
size. Register lengths are polynomial in the input dimensions and the largest
input register width. Only the operation bound uses the values of W and B.
Neither B nor a minimizing root is given. Only infinite bounds require a
supplied circuit bound. B satisfies the stated estimate if each edge has order
at most k and one shore with small integral equations. -/
theorem boxProblemsAlongTree (D g k : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g) :
    ∃ (q : Program) (d e : ℕ), ∀ {n v p : ℕ} (L : RationalSpace (Fin n))
      (A : Presentation n p) (box : Box n) (T : SpaceTree n v) (cInf : ℕ),
      A.Describes L → box.labels.m ≤ g → T.LeafBounds L D k → box.CircuitBound L cInf →
      let W := box.width g cInf
      let B := T.B L box.y₀.val W
      let input : GroupSFM.Machine.Value := .pair box.boundMask (T.problemInput A box cInf)
      OperationRun q d e (n + W + B + v + p) (n + v + p) input (Returns (box.Correct L)) ∧
        ∀ cEq : ℝ, 0 ≤ cEq → T.EquationCriterion L k cEq →
          (B : ℝ) ≤ (1 + n * cEq * W)^k := by
  obtain ⟨_, _, _, _, _, _, solvers⟩ := boxProblemsAlongTree_aux_solvers hD hg
  have leaf : boxProblemsAlongTree_aux_Leaf D g k := boxProblemsAlongTree_aux_leaf solvers
  obtain ⟨_, _, _, trial⟩ := boxProblemsAlongTree_aux_trial
    (boxProblemsAlongTree_aux_transition leaf boxProblemsAlongTree_aux_merge)
  obtain ⟨q, d, e, run⟩ := boxProblemsAlongTree_aux_reduce hg trial
  refine ⟨q, d, e, ?_⟩
  intro n v p L A box T cInf hA hm hl hc
  exact ⟨run L A box T cInf hA hm hl hc,
    boxProblemsAlongTree_aux_bound T L box.y₀.val (box.width g cInf) k⟩

end GroupOptimization.DeltaModularIP
end
