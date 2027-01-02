import GroupOptimization.DeltaModularIP.Shared.SquareTest.Edit
import GroupOptimization.DeltaModularIP.Shared.Track.Cells

/-! # Opposite entries in three disjoint pairs of columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Pairs (I : Type) := Fin 3 → Bool → I

def witness (v : Bits I) (c : I → C) (p : Pairs I) :=
  Injective (uncurry p) ∧ ∀ a, c (p a false) = c (p a true) ∧ v (p a false) ≠ v (p a true)

end GroupOptimization.DeltaModularIP.Shared.Records

end

/-! # Sequencing independent pairs of gaps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

structure Entry (I J : Type) where
  row : J
  pair : Pairs I

def lower (f : J → Bits I) (N : I → Set I) (a b : Entry I J) :=
  (∀ i x j y, b.pair j y ∉ N (a.pair i x)) ∧ a.row ≠ b.row ∧
    ∀ j, f a.row (b.pair j false) = f a.row (b.pair j true)

def fresh (f : J → Bits I) (B : Set I) (A : Set J) (v : Entry I J) :=
  v.row ∉ A ∧ Injective (uncurry v.pair) ∧ ∀ i, v.pair i false ∉ B ∧ v.pair i true ∉ B ∧
    f v.row (v.pair i false) ≠ f v.row (v.pair i true)

def series (f : J → Bits I) (N : I → Set I) (B : Set I) (A : Set J) (u : Fin n → Entry I J) :=
  (∀ i, fresh f B A (u i)) ∧ ∀ i j, i < j → lower f N (u i) (u j)

end GroupOptimization.DeltaModularIP.Shared.Records

end

/-! # Appending a fresh row and three pairs beyond all earlier neighborhoods -/

namespace GroupOptimization.DeltaModularIP.Shared.Records

open PairRepair

theorem seriesOf (step : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block CyclicTest SquareTest in
    ∀ h : ℕ, ∃ k : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
      (B : Set I) (A : Set J), A.ncard ≤ h → B.ncard ≤ h → ¬editRows f Set.univ k →
      ∃ v, fresh f B A v ∧ ∀ j ∈ A, ∀ b, f j (v.pair b false) = f j (v.pair b true))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block CyclicTest SquareTest in
    ∀ n h : ℕ, ∃ k : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
      (N : I → Set I) (B : Set I) (A : Set J),
      (∀ i, (N i).ncard ≤ h) → A.ncard ≤ h → B.ncard ≤ h → ¬editRows f Set.univ k →
      ∃ u : Fin n → Entry I J, series f N B A u := by
  intro n h
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro I J _ _ f N B A _ _ _ _
    exact ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    let L := Fin n × Fin 3 × Bool
    let H := h + n + Nat.card L * h
    obtain ⟨k,build⟩ := ih
    obtain ⟨l,nextRow⟩ := step H
    refine ⟨max k l,?_⟩
    intro I J _ _ f N B A small rows cols fail
    have high (r : ℕ) (le : r ≤ max k l) : ¬editRows f Set.univ r := by
      rintro ⟨V,rank,fit⟩
      exact fail ⟨V,rank.trans le,fit⟩
    obtain ⟨u,freshU,order⟩ := build f N B A small rows cols (high k (le_max_left _ _))
    let sites (t : L) := N ((u t.1).pair t.2.1 t.2.2)
    let ban := ⋃ t ∈ (Set.univ : Set L), sites t
    let old := Set.range (fun i ↦ (u i).row)
    have fewRows : (A ∪ old).ncard ≤ H := by
      have few : old.ncard ≤ n := by
        unfold old
        rw [← Set.image_univ]
        refine le_trans Set.ncard_image_le ?_
        rw [Set.ncard_univ,Nat.card_fin]
      exact (Set.ncard_union_le _ _).trans ((Nat.add_le_add rows few).trans (Nat.le_add_right _ _))
    have fewCols : (B ∪ ban).ncard ≤ H := by
      have bound := Interpolation.unionBound Set.univ sites h (fun _ _ ↦ small _)
      rw [Set.ncard_univ] at bound
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (cols.trans (Nat.le_add_right h n)) bound)
    obtain ⟨v,⟨outside,inj,pairs⟩,equal⟩ := nextRow f (B ∪ ban) (A ∪ old)
      fewRows fewCols (high l (le_max_right _ _))
    have new : fresh f B A v := by
      refine ⟨fun ha ↦ outside (.inl ha),inj,?_⟩
      intro i
      obtain ⟨left,right,ne⟩ := pairs i
      exact ⟨fun hb ↦ left (.inl hb),fun hb ↦ right (.inl hb),ne⟩
    have follows (a : Fin n) : lower f N (u a) v := by
      have used : (u a).row ∈ A ∪ old := .inr ⟨a,rfl⟩
      refine ⟨?_,fun eq ↦ outside (eq ▸ used),equal _ used⟩
      intro i x j y near
      have hit : v.pair j y ∈ B ∪ ban :=
        .inr (Set.mem_iUnion₂.mpr ⟨(a,i,x),trivial,near⟩)
      cases y
      · exact (pairs j).1 hit
      · exact (pairs j).2.1 hit
    let w : Fin (n+1) → Entry I J := Fin.snoc u v
    have prev (i : Fin n) : w i.castSucc = u i := Fin.snoc_castSucc ..
    have last : w (Fin.last n) = v := Fin.snoc_last ..
    refine ⟨w,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rw [last]; exact new
      | cast i => rw [prev]; exact freshU i
    intro i j lt
    cases i using Fin.lastCases with
    | last => exact (lt.not_ge (Fin.le_last _)).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => rw [prev,last]; exact follows i
      | cast j => rw [prev,prev]; exact order i j lt

end GroupOptimization.DeltaModularIP.Shared.Records

/-! # Gaps away from the corners -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Gap (n : ℕ) := Fin 4 × Fin n

def tip (g : Gap n) (u : Bool) : Rim n :=
  slot g.1 (if u then g.2.succ else g.2.castSucc)

def side (i : Rim n) := (finProdFinEquiv.symm i : Fin 4 × Fin (n+1)).1
def pos (i : Rim n) := (finProdFinEquiv.symm i : Fin 4 × Fin (n+1)).2

def safe (h : ℕ) (i : Rim n) := h ≤ (pos i).val ∧ (pos i).val + h ≤ n

def corners (n h : ℕ) := {i : Rim n | ¬safe h i}

def meeting (B : Set (Rim n)) := {g : Gap n | ∃ u, tip g u ∈ B}

def neighbors (g : Gap n) := meeting (Set.range (tip g))

def diff (P : J → Bits (Rim n)) (j : J) : Bits (Gap n) :=
  fun g ↦ P j (tip g false) + P j (tip g true)

end GroupOptimization.DeltaModularIP.Shared.Records

end

/-! # Counting corner labels and gaps touching a set of labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Records

open SquareTest Function
open scoped Classical

theorem margins :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Block PairRepair CyclicTest in
    ∀ {n h : ℕ}, (corners n h).ncard ≤ 8*h := by
  intro n h
  let code (i : Rim n) : Fin 4 × Bool × ℕ :=
    (side i, decide ((pos i).val < h),
      if (pos i).val < h then (pos i).val else n - (pos i).val)
  have small (i : ↥(corners n h)) : (code i.val).2.2 < h := by
    have bad : ¬safe h i.val := i.property
    unfold safe at bad
    simp only [code]
    split <;> omega
  let f : ↥(corners n h) → Fin 4 × Bool × Fin h :=
    fun i ↦ ((code i.val).1, (code i.val).2.1, ⟨_, small i⟩)
  have inj : Injective f := by
    intro i j eq
    have sideEq : side i.val = side j.val := congrArg (fun z : Fin 4 × Bool × Fin h ↦ z.1) eq
    have low : (pos i.val).val < h ↔ (pos j.val).val < h := by
      simpa [f, code] using congrArg (fun z ↦ z.2.1) eq
    have dist := congrArg (fun z ↦ z.2.2.val) eq
    simp only [f, code] at dist
    have posEq : pos i.val = pos j.val := by
      apply Fin.ext
      split_ifs at dist <;> omega
    exact Subtype.ext (finProdFinEquiv.symm.injective (Prod.ext sideEq posEq))
  have bound := Fintype.card_le_of_injective f inj
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa [← Nat.mul_assoc] using bound

theorem meetings :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Block PairRepair CyclicTest in
    ∀ {n : ℕ} (B : Set (Rim n)), (meeting B).ncard ≤ 2*B.ncard := by
  intro n B
  have one (u : Bool) : ((fun g : Gap n ↦ tip g u) ⁻¹' B).ncard ≤ B.ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun g : Gap n ↦ tip g u) (fun _ h ↦ h)
    rintro ⟨i,j⟩ _ ⟨a,b⟩ _ eq
    cases u <;> simpa [tip, slot] using eq
  have eq : meeting B = ((fun g : Gap n ↦ tip g false) ⁻¹' B) ∪
      ((fun g : Gap n ↦ tip g true) ⁻¹' B) := by
    ext g
    simp [meeting]
  rw [eq, two_mul]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (one false) (one true))

theorem neighborsBound :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Block PairRepair CyclicTest in
    ∀ {n : ℕ} (g : Gap n), (neighbors g).ncard ≤ 4 := by
  intro n g
  have card : (Set.range (tip g)).ncard ≤ 2 := by
    rw [← Set.image_univ]
    refine le_trans (Set.ncard_image_le (s := Set.univ) (f := tip g)) ?_
    simp
  exact (meetings (Set.range (tip g))).trans (by omega)

end GroupOptimization.DeltaModularIP.Shared.Records

/-! # Thinning two lists with comparisons between them -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

def steady (c : Fin m → Fin m → C) (u : Fin k → Fin m) :=
  (∀ i j, c (u i) (u i) = c (u j) (u j)) ∧
  (∀ i j a b, i < j → a < b → c (u i) (u j) = c (u a) (u b))

end GroupOptimization.DeltaModularIP.Shared.Records

end

/-! # Simultaneous thinning of two ordered lists of records -/

namespace GroupOptimization.DeltaModularIP.Shared.Records

theorem thin :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ (C : Type) [Fintype C] (k : ℕ), ∃ m : ℕ, ∀ c : Fin m → Fin m → C,
      ∃ u : Fin k ↪o Fin m, steady c u := by
  intro C _ k
  obtain ⟨m,pick⟩ := Track.thin (k+1) (Fintype.card (C × C))
  refine ⟨m,?_⟩
  intro c
  obtain ⟨e,eq⟩ := pick (m := m) le_rfl (I := C × C) le_rfl (fun i j ↦ (c i i,c i j))
  let start : Fin k ↪o Fin (k+1) :=
    OrderEmbedding.ofStrictMono Fin.castSucc (fun _ _ lt ↦ Fin.castSucc_lt_castSucc_iff.mpr lt)
  refine ⟨start.trans e,?_,?_⟩
  · intro i j
    exact congrArg Prod.fst (eq _ _ _ _ (Fin.castSucc_lt_last i) (Fin.castSucc_lt_last j))
  · intro i j a b ij ab
    exact congrArg Prod.snd (eq _ _ _ _ (start.strictMono ij) (start.strictMono ab))

theorem thinBoth :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (k l : ℕ), 1 ≤ l →
      ∃ m n : ℕ, ∀ (a : Fin m → Fin m → A) (b : Fin n → Fin n → B)
        (c : Fin m → Fin n → C),
      ∃ (u : Fin k ↪o Fin m) (v : Fin l ↪o Fin n), steady a u ∧ steady b v ∧
        ∀ i j i' j', c (u i) (v j) = c (u i') (v j') := by
  intro A B C _ _ _ k l pos
  obtain ⟨m,left⟩ := thin (A × C) k
  obtain ⟨n,right⟩ := thin (B × (Fin m → C)) l
  refine ⟨m,n,?_⟩
  intro a b c
  obtain ⟨v,diagV,upperV⟩ := right (fun i j ↦ (b i j,fun x ↦ c x i))
  let z : Fin l := ⟨0,pos⟩
  obtain ⟨u,diagU,upperU⟩ := left (fun i j ↦ (a i j,c i (v z)))
  refine ⟨u,v,⟨fun i j ↦ congrArg Prod.fst (diagU i j),?_⟩,
    ⟨fun i j ↦ congrArg Prod.fst (diagV i j),?_⟩,?_⟩
  · exact fun i j x y ij xy ↦ congrArg Prod.fst (upperU i j x y ij xy)
  · exact fun i j x y ij xy ↦ congrArg Prod.fst (upperV i j x y ij xy)
  · intro i j i' j'
    have col (x : Fin m) (s t : Fin l) : c x (v s) = c x (v t) :=
      congrFun (congrArg Prod.snd (diagV s t)) x
    exact (col _ j z).trans ((congrArg Prod.snd (diagU i i')).trans (col _ z j'))

end GroupOptimization.DeltaModularIP.Shared.Records

/-! # Selecting the rows and positions before thinning -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

structure First (P : J → Bits (Rim n)) (h m : ℕ) where
  row : Fin m → Bool → J
  col : Fin m → Fin 3 → Rim n
  above : Bool → Bits (Fin 3)
  below : Bool → Bits (Fin 3)
  rows : Injective (uncurry row)
  cols : Injective (uncurry col)
  margin : ∀ i a, safe h (col i a)
  diag : ∀ i a b, P (row i a) (col i b) = above a b + Laminar.triple a b
  upper : ∀ i j, i < j → ∀ a b, P (row i a) (col j b) = above a b
  lower : ∀ i j, i < j → ∀ a b, P (row j a) (col i b) = below a b

abbrev Arm := Fin 3 × Bool
abbrev Endpoint := Arm × Bool

def endAt (u : Entry (Gap n) J) (a : Endpoint) := tip (u.pair a.1.1 a.1.2) a.2

structure Second (P : J → Bits (Rim n)) (f : First P h m) (l : ℕ) where
  item : Fin l → Entry (Gap n) J
  different : ∀ i, Injective (uncurry (item i).pair)
  margin : ∀ i a, safe h (endAt (item i) a)
  distinct : ∀ i j, i < j → ∀ a b, endAt (item i) a ≠ endAt (item j) b
  apart : ∀ i j a b, f.col i a ≠ endAt (item j) b
  rows : Injective (fun i ↦ (item i).row)
  away : ∀ i j a, f.row i a ≠ (item j).row
  opposite : ∀ i a, diff P (item i).row ((item i).pair a false) ≠
    diff P (item i).row ((item i).pair a true)
  equal : ∀ i j, i < j → ∀ a, diff P (item i).row ((item j).pair a false) =
    diff P (item i).row ((item j).pair a true)

end GroupOptimization.DeltaModularIP.Shared.Records

end

/-! # Ordered roles on the four sides of the square -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

structure Orderly (v : Fin m → I → Rim n) : Prop where
  sideEq : ∀ i j a, side (v i a) = side (v j a)
  atOne : ∀ i j a b, v i a < v i b ↔ v j a < v j b
  pair : ∀ i j u w, i < j → u < w → ∀ a b, v i a < v j b ↔ v u a < v w b
  apart : ∀ i j, i < j → ∀ a b, v i a ≠ v j b

def independent (v : Fin m → I → Rim n) (w : Fin l → K → Rim n) :=
  ∀ i j u d a b, (v i a ≠ w j b) ∧ (v i a < w j b ↔ v u a < w d b)

def block (P : J → Bits (Rim n)) (r : Fin m → I → J) (v : Fin l → K → Rim n)
    (i : Fin m) (j : Fin l) := fun a b ↦ P (r i a) (v j b)

def board (P : J → Bits (Rim n)) (r : Fin m → I → J) (v : Fin m → K → Rim n)
    (u d b : I → Bits K) :=
  (∀ i, block P r v i i = d) ∧
    ∀ i j, i < j → block P r v i j = u ∧ block P r v j i = b

def across (P : J → Bits (Rim n)) (r : Fin m → I → J) (v : Fin l → K → Rim n) :=
  ∀ i j a b, block P r v i j = block P r v a b

def orderCode (v : Fin m → I → Rim n) (i j : Fin m) :=
  (fun a ↦ side (v i a), fun a b ↦ decide (v i a < v j b))

def chartCode (P : J → Bits (Rim n)) (r : Fin m → I → J) (v : Fin m → K → Rim n)
    (i j : Fin m) :=
  (orderCode v i j,block P r v i j,block P r v j i)

def bothCode (P : J → Bits (Rim n)) (r : Fin m → I → J) (v : Fin m → K → Rim n)
    (s : Fin l → S → J) (w : Fin l → T → Rim n) (i : Fin m) (j : Fin l) :=
  ((fun a b ↦ decide (v i a < w j b)),block P r w i j,block P s v j i)

end GroupOptimization.DeltaModularIP.Shared.Records

end

/-! # Uniform positions and readings from the two thinned lists -/

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Relations
open scoped Classical

theorem decode :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair CyclicTest SquareTest in
    ∀ {I J K : Type} {n m k : ℕ} (P : J → Bits (Rim n)) (r : Fin m → I → J)
      (v : Fin m → K → Rim n), (∀ i j, i < j → ∀ a b, v i a ≠ v j b) →
      ∀ (e : Fin k ↪o Fin m), 2 ≤ k → steady (chartCode P r v) e →
      Orderly (v ∘ e) ∧ ∃ u d b, board P (r ∘ e) (v ∘ e) u d b := by
  rintro I J K n m k P r v apart e size ⟨diag,upper⟩
  constructor
  · constructor
    · intro i j a
      exact congrArg (fun x ↦ x.1.1 a) (diag i j)
    · intro i j a b
      exact decide_eq_decide.mp (congrArg (fun x ↦ x.1.2 a b) (diag i j))
    · intro i j u w ij uw a b
      exact decide_eq_decide.mp (congrArg (fun x ↦ x.1.2 a b) (upper i j u w ij uw))
    · exact fun _ _ lt ↦ apart _ _ (e.strictMono lt)
  · let a : Fin k := ⟨0,by omega⟩
    let b : Fin k := ⟨1,size⟩
    refine ⟨block P r v (e a) (e b),block P r v (e a) (e a),block P r v (e b) (e a),?_,?_⟩
    · exact fun i ↦ congrArg (fun x ↦ x.2.1) (diag i a)
    · intro i j ij
      have eq := upper i j a b ij (show 0 < 1 by decide)
      exact ⟨congrArg (fun x ↦ x.2.1) eq,congrArg (fun x ↦ x.2.2) eq⟩

theorem arrange :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair CyclicTest SquareTest in
    ∀ (I K S T : Type) [Fintype I] [Fintype K] [Fintype S] [Fintype T] (t : ℕ), 2 ≤ t →
      ∃ m l : ℕ, ∀ {J : Type} {n : ℕ} (P : J → Bits (Rim n))
        (r : Fin m → I → J) (v : Fin m → K → Rim n)
        (s : Fin l → S → J) (w : Fin l → T → Rim n),
      (∀ i j, i < j → ∀ a b, v i a ≠ v j b) →
      (∀ i j, i < j → ∀ a b, w i a ≠ w j b) →
      (∀ i j a b, v i a ≠ w j b) →
      ∃ (e : Fin t ↪o Fin m) (d : Fin t ↪o Fin l), Orderly (v ∘ e) ∧ Orderly (w ∘ d) ∧
        independent (v ∘ e) (w ∘ d) ∧ across P (r ∘ e) (w ∘ d) ∧ across P (s ∘ d) (v ∘ e) ∧
        ∃ a b c, board P (s ∘ d) (w ∘ d) a b c := by
  intro I K S T _ _ _ _ t size
  let chart (X Y : Type) :=
    ((Y → Fin 4) × (Y → Y → Bool)) × (X → Bits Y) × (X → Bits Y)
  let cross := (K → T → Bool) × (I → Bits T) × (S → Bits K)
  obtain ⟨m,l,pick⟩ := thinBoth (chart I K) (chart S T) cross t t (by omega)
  refine ⟨m,l,?_⟩
  intro J n P r v s w apartV apartW dis
  obtain ⟨e,d,left,right,uniform⟩ := pick (chartCode P r v) (chartCode P s w)
    (bothCode P r v s w)
  obtain ⟨ordered,blocks⟩ := decode P s w apartW d size right
  refine ⟨e,d,(decode P r v apartV e size left).1,ordered,?_,?_,?_,blocks⟩
  · intro i j u z a b
    exact ⟨dis _ _ a b,decide_eq_decide.mp
      (congrArg (fun x ↦ x.1 a b) (uniform i j u z))⟩
  · exact fun i j u z ↦ congrArg (fun x ↦ x.2.1) (uniform i j u z)
  · exact fun i j u z ↦ congrArg (fun x ↦ x.2.2) (uniform j i z u)

end GroupOptimization.DeltaModularIP.Shared.Records

/-! # Keeping one gap from each pair -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

def ends (v : Fin m → Fin 3 → Gap n) (i : Fin m) (a : Arm) :=
  tip (v i a.1) a.2

def single (r : Fin m → J) (i : Fin m) (_ : Unit) := r i

def derivativeAt (f : Bits Arm) (a : Fin 3) := f (a,false) + f (a,true)

structure Pattern (P : J → Bits (Rim n)) (h t : ℕ) where
  first : First P h t
  row : Fin t → J
  gaps : Fin t → Fin 3 → Gap n
  high : Bits Arm
  diag : Bits Arm
  low : Bits Arm
  firstOrdered : Orderly first.col
  ordered : Orderly (ends gaps)
  separate : independent first.col (ends gaps)
  outside : ∀ i j a, first.row i a ≠ row j
  rows : Injective row
  distinct : ∀ i, Injective (gaps i)
  margin : ∀ i a, safe h (ends gaps i a)
  vertical : across P first.row (ends gaps)
  horizontal : across P (single row) first.col
  constant : board P (single row) (ends gaps) (fun _ ↦ high) (fun _ ↦ diag) (fun _ ↦ low)
  change : ∀ a, derivativeAt diag a ≠ derivativeAt high a

def port (b : Fin 3 → Bool) (a : Arm) : Endpoint := ((a.1,b a.1),a.2)

def entries (w : Fin t → Entry (Gap n) J) := single (fun i ↦ (w i).row)

def filters (H D : Unit → Bits Endpoint) (b : Fin 3 → Bool) :=
  ∀ a, derivativeAt (D () ∘ port b) a ≠ derivativeAt (H () ∘ port b) a

end GroupOptimization.DeltaModularIP.Shared.Records

end

/-! # Selecting one gap in each pair and retaining the ordered records -/

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Function

theorem filterGaps :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ {J : Type} {n h t : ℕ} (P : J → Bits (Rim n)) (f : First P h t) (g : Second P f t)
      (H D L : Unit → Bits Endpoint), 2 ≤ t →
      board P (entries g.item) (endAt ∘ g.item) H D L → ∃ b, filters H D b := by
  intro J n h t P f g H D L large data
  let i : Fin t := ⟨0,by omega⟩
  let j : Fin t := ⟨1,by omega⟩
  have lt : i < j := Nat.zero_lt_one
  let read := fun (X : Unit → Relations.Bits Endpoint) (a : Fin 3) (u : Bool) ↦
    X () ((a,u),false) + X () ((a,u),true)
  have pick (a : Fin 3) : ∃ u, read D a u ≠ read H a u := by
    have hi : read H a false = read H a true := by
      rw [← (data.2 i j lt).1]
      exact g.equal i j lt a
    have diag : read D a false ≠ read D a true := by
      rw [← data.1 j]
      exact g.opposite j a
    by_cases first : read D a false = read H a false
    · exact ⟨true, fun second ↦ diag (first.trans (hi.trans second.symm))⟩
    exact ⟨false, first⟩
  choose b diff using pick
  exact ⟨b,diff⟩

theorem finish :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ {J : Type} {n h t : ℕ} (P : J → Bits (Rim n)) (f : First P h t) (g : Second P f t)
      (H D L : Unit → Bits Endpoint) (b : Fin 3 → Bool), filters H D b →
      Orderly f.col → Orderly (endAt ∘ g.item) → independent f.col (endAt ∘ g.item) →
      across P f.row (endAt ∘ g.item) → across P (entries g.item) f.col →
      board P (entries g.item) (endAt ∘ g.item) H D L → Nonempty (Pattern P h t) := by
  intro J n h t P f g H D L b test first order sep vert horiz data
  let gaps := fun (i : Fin t) (a : Fin 3) ↦ (g.item i).pair a (b a)
  let row := fun i ↦ (g.item i).row
  refine ⟨⟨f,row,gaps,H () ∘ port b,D () ∘ port b,L () ∘ port b,first,?_,?_,g.away,
    g.rows,?_,fun i a ↦ g.margin i (port b a),?_,horiz,?_,test⟩⟩
  · exact ⟨fun i j a ↦ order.sideEq i j (port b a),
      fun i j a c ↦ order.atOne i j (port b a) (port b c),
      fun i j u w ij uw a c ↦ order.pair i j u w ij uw (port b a) (port b c),
      fun i j ij a c ↦ order.apart i j ij (port b a) (port b c)⟩
  · exact fun i j u d a c ↦ sep i j u d a (port b c)
  · intro i a c eq
    exact congrArg Prod.fst (g.different i (a₁ := (a,b a)) (a₂ := (c,b c)) eq)
  · intro i j u d
    funext a c
    exact congrFun (congrFun (vert i j u d) a) (port b c)
  · let keep := fun (X : Unit → Relations.Bits Endpoint) (_ : Unit) ↦ X () ∘ port b
    exact ⟨fun i ↦ congrArg keep (data.1 i), fun i j lt ↦
      ⟨congrArg keep (data.2 i j lt).1, congrArg keep (data.2 i j lt).2⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Records

/-! # Choosing three fresh pairs invisible to the previous rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Relations PairRepair CyclicTest Module Function
open scoped Classical

theorem pickOf (maj : (
    open Finset Matrix Binary Cap Saturation in
    open Block SquareTest in
    ∀ {I C : Type} [Fintype I] (v : Bits I) (c : I → C),
      (∀ y : Bits C, 2 < wt (v - y ∘ c)) → ∃ p, witness v c p)) :
    open Finset Matrix Binary Cap Saturation in
    open Block SquareTest in
    ∀ {I J C : Type} [Fintype I] [Fintype J] [Fintype C]
      (f : J → Bits I) (c : I → C), ¬editRows f Set.univ (Fintype.card C) →
      ∃ j p, witness (f j) c p := by
  intro I J C _ _ _ f c hard
  by_contra missing
  apply hard
  refine ⟨LinearMap.range (readCols c),
    (LinearMap.finrank_range_le _).trans_eq (finrank_pi (R := ZMod 2)), ?_⟩
  intro j _
  by_contra! far
  obtain ⟨p, witness⟩ := maj (f j) c (fun y ↦ far _ ⟨y,rfl⟩)
  exact missing ⟨j,p,witness⟩

theorem nextOf (find : (
    open Finset Matrix Binary Cap Saturation in
    open Block SquareTest in
    ∀ {I J C : Type} [Fintype I] [Fintype J] [Fintype C]
      (f : J → Bits I) (c : I → C), ¬editRows f Set.univ (Fintype.card C) →
      ∃ j p, witness (f j) c p)) :
    open Finset Matrix Binary Cap Saturation in
    open Block SquareTest in
    ∀ h : ℕ, ∃ k : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
      (B : Set I) (A : Set J), A.ncard ≤ h → B.ncard ≤ h → ¬editRows f Set.univ k →
      ∃ v, fresh f B A v ∧ ∀ j ∈ A, ∀ b, f j (v.pair b false) = f j (v.pair b true) := by
  intro h
  refine ⟨h + 2^h, ?_⟩
  intro I J _ _ f B A ha hb hard
  let c : I → ↥B ⊕ Bits A := fun i ↦
    if hi : i ∈ B then .inl ⟨i,hi⟩ else .inr (fun j ↦ f j i)
  have bound : Fintype.card (↥B ⊕ Bits A) ≤ h + 2^h := by
    rw [Fintype.card_sum, Fintype.card_fun, ZMod.card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact Nat.add_le_add hb (Nat.pow_le_pow_right (by decide) ha)
  obtain ⟨r,p,inj,tests⟩ := find f c (by
    rintro ⟨V,rank,fits⟩
    exact hard ⟨V,rank.trans bound,fits⟩)
  have clean (a) : p a false ∉ B ∧ p a true ∉ B ∧
      ∀ j ∈ A, f j (p a false) = f j (p a true) := by
    have eq := (tests a).1
    have ne : p a false ≠ p a true := by
      intro same
      exact (tests a).2 (congrArg (f r) same)
    by_cases left : p a false ∈ B <;> by_cases right : p a true ∈ B <;>
      simp [c,left,right,ne] at eq
    exact ⟨left,right,fun j hj ↦ congrFun eq ⟨j,hj⟩⟩
  refine ⟨⟨r,p⟩, ⟨?_,inj,fun i ↦ ⟨(clean i).1,(clean i).2.1,(tests i).2⟩⟩,
    fun j hj b ↦ (clean b).2.2 j hj⟩
  exact fun hr ↦ (tests 0).2 ((clean 0).2.2 r hr)

end GroupOptimization.DeltaModularIP.Shared.Records

/-! # Pairing minority entries within each colour -/

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Relations Function
open scoped Classical

theorem majority :
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair CyclicTest SquareTest in
    ∀ {I C : Type} [Fintype I] (v : Bits I) (c : I → C),
      (∀ y : Bits C, 2 < wt (v - y ∘ c)) → ∃ p, witness v c p := by
  intro I C _ v c far
  let fiber (d : C) (b : ZMod 2) := {i | c i = d ∧ v i = b}
  have chooseBit (d : C) : ∃ b : ZMod 2, {i | c i = d ∧ v i ≠ b}.ncard ≤
      (fiber d b).ncard := by
    have binary : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases le_total (fiber d 0).ncard (fiber d 1).ncard with low | high
    · refine ⟨1, le_trans (Set.ncard_le_ncard ?_) low⟩
      exact fun i h ↦ ⟨h.1, (binary (v i)).resolve_right h.2⟩
    · refine ⟨0, le_trans (Set.ncard_le_ncard ?_) high⟩
      exact fun i h ↦ ⟨h.1, (binary (v i)).resolve_left h.2⟩
  choose y bound using chooseBit
  let miss (d : C) := {i | c i = d ∧ v i ≠ y d}
  have embed (d : C) : Nonempty (↥(miss d) ↪ ↥(fiber d (y d))) := by
    apply Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq]
    exact bound d
  let e (d : C) := (embed d).some
  let D := support (v - y ∘ c)
  have three : Nonempty (Fin 3 ↪ ↥D) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact far y
  obtain ⟨pick⟩ := three
  let a (i : Fin 3) : I := (pick i).val
  have err (i : Fin 3) : v (a i) ≠ y (c (a i)) :=
    sub_ne_zero.mp (pick i).property
  let b (i : Fin 3) : I := (e (c (a i)) ⟨a i, rfl, err i⟩).val
  have paired (i : Fin 3) : c (b i) = c (a i) ∧ v (b i) = y (c (a i)) :=
    (e (c (a i)) ⟨a i, rfl, err i⟩).property
  have dis (i j : Fin 3) : a i ≠ b j := by
    intro eq
    apply err i
    rw [eq, (paired j).1, (paired j).2]
  have ai : Injective a := Subtype.val_injective.comp pick.injective
  have bi : Injective b := by
    intro i j eq
    have same : c (a i) = c (a j) := (paired i).1.symm.trans ((congrArg c eq).trans (paired j).1)
    have move (k : Fin 3) (d : C) (hd : c (a k) = d) :
        b k = (e d ⟨a k, hd, hd ▸ err k⟩).val := by subst d; rfl
    rw [move i _ same, move j _ rfl] at eq
    exact ai (congrArg (fun x : miss (c (a j)) ↦ x.val) ((e _).injective (Subtype.ext eq)))
  refine ⟨fun i t ↦ if t then b i else a i, ?_, ?_⟩
  · rintro ⟨i,u⟩ ⟨j,w⟩ eq
    cases u <;> cases w
    · exact Prod.ext (ai eq) rfl
    · exact (dis i j eq).elim
    · exact (dis j i eq.symm).elim
    · exact Prod.ext (bi eq) rfl
  · exact fun i ↦ ⟨(paired i).1.symm, fun eq ↦ err i (eq.trans (paired i).2)⟩

end GroupOptimization.DeltaModularIP.Shared.Records

/-! # Passing to ordered subsequences of both lists -/

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Function

private theorem shrinkInj {I J : Type} {m t : ℕ} {p : Fin m → I → J}
    (h : Injective (uncurry p)) (e : Fin t ↪o Fin m) :
    Injective (uncurry (p ∘ e)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have both := h (a₁ := (e i,a)) (a₂ := (e j,b)) eq
  exact Prod.ext (e.injective (congrArg Prod.fst both)) (congrArg (@Prod.snd (Fin m) I) both)

theorem shrink :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ {J : Type} {n h m l t : ℕ} (P : J → Bits (Rim n)) (f : First P h m) (g : Second P f l)
      (e : Fin t ↪o Fin m) (d : Fin t ↪o Fin l),
      ∃ (a : First P h t) (b : Second P a t), a.row = f.row ∘ e ∧ a.col = f.col ∘ e ∧
        b.item = g.item ∘ d := by
  intro J n h m l t P f g e d
  let a : First P h t := {
    row := f.row ∘ e
    col := f.col ∘ e
    above := f.above
    below := f.below
    rows := shrinkInj f.rows e
    cols := shrinkInj f.cols e
    margin := fun i ↦ f.margin (e i)
    diag := fun i ↦ f.diag (e i)
    upper := fun _ _ lt ↦ f.upper _ _ (e.strictMono lt)
    lower := fun _ _ lt ↦ f.lower _ _ (e.strictMono lt) }
  let b : Second P a t := {
    item := g.item ∘ d
    different := fun i ↦ g.different (d i)
    margin := fun i ↦ g.margin (d i)
    distinct := fun _ _ lt ↦ g.distinct _ _ (d.strictMono lt)
    apart := fun i j ↦ g.apart (e i) (d j)
    rows := g.rows.comp d.injective
    away := fun i j ↦ g.away (e i) (d j)
    opposite := fun i ↦ g.opposite (d i)
    equal := fun _ _ lt ↦ g.equal _ _ (d.strictMono lt) }
  exact ⟨a,b,rfl,rfl,rfl⟩

theorem selectOf (raw : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ h m l : ℕ, ∃ k r : ℕ, 2 ≤ r ∧ ∀ {J : Type} [Fintype J] {n : ℕ}
      (P : J → Bits (Rim n)), Laminar.forbidden P r → ¬changesAt (n := 4*n+3) P k →
        ∃ f : First P h m, Nonempty (Second P f l))) (arrange : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ (I K S T : Type) [Fintype I] [Fintype K] [Fintype S] [Fintype T] (t : ℕ), 2 ≤ t →
      ∃ m l : ℕ, ∀ {J : Type} {n : ℕ} (P : J → Bits (Rim n))
        (r : Fin m → I → J) (v : Fin m → K → Rim n)
        (s : Fin l → S → J) (w : Fin l → T → Rim n),
      (∀ i j, i < j → ∀ a b, v i a ≠ v j b) →
      (∀ i j, i < j → ∀ a b, w i a ≠ w j b) →
      (∀ i j a b, v i a ≠ w j b) →
      ∃ (e : Fin t ↪o Fin m) (d : Fin t ↪o Fin l), Orderly (v ∘ e) ∧ Orderly (w ∘ d) ∧
        independent (v ∘ e) (w ∘ d) ∧ across P (r ∘ e) (w ∘ d) ∧ across P (s ∘ d) (v ∘ e) ∧
        ∃ a b c, board P (s ∘ d) (w ∘ d) a b c)) (choose : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ {J : Type} {n h t : ℕ} (P : J → Bits (Rim n)) (f : First P h t) (g : Second P f t)
      (H D L : Unit → Bits Endpoint), 2 ≤ t →
      board P (entries g.item) (endAt ∘ g.item) H D L → ∃ b, filters H D b)) (finish : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ {J : Type} {n h t : ℕ} (P : J → Bits (Rim n)) (f : First P h t) (g : Second P f t)
      (H D L : Unit → Bits Endpoint) (b : Fin 3 → Bool), filters H D b →
      Orderly f.col → Orderly (endAt ∘ g.item) → independent f.col (endAt ∘ g.item) →
      across P f.row (endAt ∘ g.item) → across P (entries g.item) f.col →
      board P (entries g.item) (endAt ∘ g.item) H D L → Nonempty (Pattern P h t))) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ h t : ℕ, 2 ≤ t → ∃ k r : ℕ, 2 ≤ r ∧ ∀ {J : Type} [Fintype J] {n : ℕ}
      (P : J → Bits (Rim n)), Laminar.forbidden P r → ¬changesAt (n := 4*n+3) P k →
        Nonempty (Pattern P h t) := by
  intro h t size
  obtain ⟨m,l,order⟩ := arrange Bool (Fin 3) Unit Endpoint t size
  obtain ⟨k,r,large,get⟩ := raw h m l
  refine ⟨k,r,large,?_⟩
  intro J _ n P bad fail
  obtain ⟨f,⟨g⟩⟩ := get P bad fail
  have apart (i j : Fin m) (lt : i < j) (a b : Fin 3) : f.col i a ≠ f.col j b := by
    intro eq
    have paired : (i,a) = (j,b) := f.cols eq
    exact lt.ne (congrArg Prod.fst paired)
  obtain ⟨e,d,first,second,ind,vert,horiz,H,D,L,bd⟩ :=
    order P f.row f.col (entries g.item) (endAt ∘ g.item) apart g.distinct g.apart
  obtain ⟨u,v,rows,cols,items⟩ := shrink P f g e d
  have blocks : board P (entries v.item) (endAt ∘ v.item) H D L := by
    rw [items]
    exact bd
  obtain ⟨b,filtered⟩ := choose P u v H D L size blocks
  apply finish P u v H D L b filtered _ _ _ _ _ blocks
  · rw [cols]; exact first
  · rw [items]; exact second
  · rw [cols,items]; exact ind
  · rw [rows,items]; exact vert
  · rw [items,cols]; exact horiz

end GroupOptimization.DeltaModularIP.Shared.Records

/-! # Independent records and separated samples -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

theorem pick :
    ∀ {I J C : Type} [Fintype I] [Fintype J] [Fintype C]
      (f : J → Bits I) (c : I → C), ¬editRows f Set.univ (Fintype.card C) →
      ∃ j p, witness (f j) c p := pickOf majority

theorem nextEntry :
    ∀ h : ℕ, ∃ k : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
      (B : Set I) (A : Set J), A.ncard ≤ h → B.ncard ≤ h → ¬editRows f Set.univ k →
      ∃ v, fresh f B A v ∧ ∀ j ∈ A, ∀ b, f j (v.pair b false) = f j (v.pair b true) := nextOf pick

theorem chooseSeries :
    ∀ n h : ℕ, ∃ k : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
      (N : I → Set I) (B : Set I) (A : Set J),
      (∀ i, (N i).ncard ≤ h) → A.ncard ≤ h → B.ncard ≤ h → ¬editRows f Set.univ k →
      ∃ u : Fin n → Entry I J, series f N B A u := seriesOf nextEntry

theorem rawOf (discard : (
    ∀ {J : Type} {n h m : ℕ} (P : J → Bits (Rim n)),
      Laminar.forbidden P (8*h + m) → Nonempty (First P h m))) (find : (
    ∀ h m l : ℕ, ∃ k : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ}
      (P : J → Bits (Rim n)) (f : First P h m), ¬changesAt (n := 4*n+3) P k →
        Nonempty (Second P f l))) :
    ∀ h m l : ℕ, ∃ k r : ℕ, 2 ≤ r ∧ ∀ {J : Type} [Fintype J] {n : ℕ}
      (P : J → Bits (Rim n)), Laminar.forbidden P r → ¬changesAt (n := 4*n+3) P k →
        ∃ f : First P h m, Nonempty (Second P f l) := by
  intro h m l
  obtain ⟨k,run⟩ := find h (m+2) l
  refine ⟨k,8*h+(m+2),by omega,?_⟩
  intro J _ n P hit bad
  obtain ⟨p⟩ := discard (m := m+2) (h := h) P hit
  let u : Fin m → Fin (m+2) := fun i ↦ i.castSucc.castSucc
  have inc : StrictMono u := fun _ _ ij ↦ ij
  let f : First P h m :=
    ⟨p.row ∘ u,p.col ∘ u,p.above,p.below,
      p.rows.comp (inc.injective.prodMap injective_id),
      p.cols.comp (inc.injective.prodMap injective_id),
      fun i ↦ p.margin _,fun i ↦ p.diag _,fun i j ij ↦ p.upper _ _ (inc ij),
      fun i j ij ↦ p.lower _ _ (inc ij)⟩
  obtain ⟨s⟩ := run _ p bad
  exact ⟨f,⟨s.item,s.different,s.margin,s.distinct,fun i ↦ s.apart (u i),s.rows,
    fun i ↦ s.away (u i),s.opposite,s.equal⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Records

end

/-! # Removing records near a corner while preserving the order -/

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Finset Function
open scoped Classical

theorem trim :
    open Matrix Module Binary Cap Saturation in
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ {J : Type} {n h m : ℕ} (P : J → Bits (Rim n)),
      Laminar.forbidden P (8*h + m) → Nonempty (First P h m) := by
  rintro J n h m P ⟨u,v,T,B,rows,cols,diag,upper,lower⟩
  let bad := {i | ∃ a, v i a ∈ corners n h}
  choose! a hit using (show ∀ i ∈ bad, ∃ a, v i a ∈ corners n h from fun _ hi ↦ hi)
  have bound : bad.ncard ≤ 8*h := by
    refine le_trans (Set.ncard_le_ncard_of_injOn (fun i ↦ v i (a i)) hit ?_) margins
    intro i _ j _ eq
    exact congrArg Prod.fst (cols (show uncurry v (i,a i) = uncurry v (j,a j) from eq))
  have total := Set.ncard_add_ncard_compl bad
  rw [Nat.card_fin] at total
  obtain ⟨D,sub,size⟩ := Set.exists_subset_card_eq (show m ≤ badᶜ.ncard by omega)
  have card : D.toFinset.card = m := by rwa [← Set.ncard_eq_toFinset_card']
  let e := D.toFinset.orderEmbOfFin card
  refine ⟨⟨u ∘ e, v ∘ e, T, B, ?_, ?_, ?_, fun i ↦ diag (e i),
    fun i j lt ↦ upper _ _ (e.strictMono lt), fun i j lt ↦ lower _ _ (e.strictMono lt)⟩⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ eq
    have same : (e i,b) = (e j,c) := rows eq
    exact Prod.ext (e.injective (congrArg Prod.fst same)) (Prod.mk.inj same).2
  · rintro ⟨i,b⟩ ⟨j,c⟩ eq
    have same : (e i,b) = (e j,c) := cols eq
    exact Prod.ext (e.injective (congrArg Prod.fst same)) (Prod.mk.inj same).2
  · intro i b
    have mem : e i ∈ D := Set.mem_toFinset.mp (D.toFinset.orderEmbOfFin_mem card i)
    by_contra near
    exact sub mem ⟨b,near⟩

end GroupOptimization.DeltaModularIP.Shared.Records
