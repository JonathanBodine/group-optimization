import GroupOptimization.DeltaModularIP.Shared.Border.Pivot
import GroupOptimization.DeltaModularIP.Shared.Piercing.Two

/-! # Ordered samples with common blocks and borders -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def recurring (A : Chart R C S T) (B : Band I J S T)
    (p : Fin n → I → R) (q : Fin n → J → C) :=
  pick A (uncurry p) (uncurry q) = tile B n

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # Uniform blocks in a subsequence of ordered samples -/

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Function Relations Border
open scoped Classical

private def first (t : ℕ) : Fin t ↪o Fin (t+1) :=
  OrderEmbedding.ofStrictMono Fin.castSucc (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h)

theorem thin :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ t k : ℕ, ∃ n : ℕ, ∀ {m : ℕ}, n ≤ m → ∀ {I : Type} [Fintype I],
      Fintype.card I ≤ k → ∀ col : Fin m → Fin m → I, ∃ e : Fin t ↪o Fin m,
      ∀ i j u v, i < j → u < v → col (e i) (e j) = col (e u) (e v) := by
  intro t k
  refine ⟨Elementary.pairs (Fintype.card (Fin (k+1))) (t+1),?_⟩
  intro m large I _ bound col
  let code (i : I) : Fin (k+1) :=
    ⟨(Fintype.equivFin I i).val,by have := (Fintype.equivFin I i).isLt; omega⟩
  have inj : Injective code := fun _ _ eq ↦
    (Fintype.equivFin I).injective (Fin.ext (congrArg (@Fin.val (k+1)) eq))
  obtain ⟨e,c,mono⟩ := Clique.Extraction.select (n := t) (fun i j ↦ code (col i j)) large
  refine ⟨(first t).trans e,fun i j u v ij uv ↦ inj ?_⟩
  exact (mono _ _ ((first t).strictMono ij)).trans (mono _ _ ((first t).strictMono uv)).symm

private theorem tableSize {I S : Type} [Fintype I] [Fintype S] {h : ℕ}
    (small : Fintype.card S ≤ h) : Fintype.card (I → Bits S) ≤ (2^h)^Fintype.card I := by
  simp only [Bits,Fintype.card_fun,ZMod.card]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) small) _

theorem uniform :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (h k t : ℕ), 2 ≤ t →
      ∃ n : ℕ, ∀ {R C S T L : Type} [Fintype S] [Fintype T] [Fintype L] {m : ℕ},
      Fintype.card S ≤ h → Fintype.card T ≤ h → Fintype.card L ≤ k → n ≤ m →
      ∀ (A : Chart R C S T) (p : Fin m → I → R) (q : Fin m → J → C) (col : Fin m → Fin m → L),
      ∃ (e : Fin t ↪o Fin m) (B : Band I J S T), recurring A B (p ∘ e) (q ∘ e) ∧
        (∀ i j u v, i < j → u < v → col (e i) (e j) = col (e u) (e v)) := by
  intro I J _ _ h k t _
  let M := I → Bits J
  let bound := k * ((2^h)^Fintype.card I * ((2^h)^Fintype.card J * Fintype.card (M × M × M)))
  obtain ⟨n,select⟩ := thin (t+1) bound
  refine ⟨n,?_⟩
  intro R C S T L _ _ _ m hs ht few large A p q col
  let Palette := L × (I → Bits S) × (J → Bits T) × M × M × M
  have count : Fintype.card Palette ≤ bound := by
    unfold Palette bound
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
    exact Nat.mul_le_mul few (Nat.mul_le_mul (tableSize hs)
      (Nat.mul_le_mul (tableSize ht) le_rfl))
  let block (i j : Fin m) : M := fun a b ↦ A.entry (p i a) (q j b)
  let color (i j : Fin m) : Palette :=
    (col i j,A.out ∘ p i,A.feed ∘ q i,block i i,block i j,block j i)
  obtain ⟨d,same⟩ := select large count color
  let e := (first t).trans d
  let ref := color (d 0) (d (Fin.last t))
  let B : Band I J S T :=
    ⟨⟨ref.2.2.2.1,ref.2.1,ref.2.2.1⟩,ref.2.2.2.2.1,ref.2.2.2.2.2⟩
  have pair (i j : Fin (t+1)) (lt : i < j) : color (d i) (d j) = ref :=
    same i j 0 (Fin.last t) lt (show 0 < t by omega)
  have diag (i : Fin t) : color (e i) (d (Fin.last t)) = ref :=
    pair _ _ (Fin.castSucc_lt_last i)
  have cross (i j : Fin t) (lt : i < j) : color (e i) (e j) = ref :=
    pair _ _ ((first t).strictMono lt)
  refine ⟨e,B,?_,fun i j u v ij uv ↦
    congrArg Prod.fst ((cross i j ij).trans (cross u v uv).symm)⟩
  unfold recurring pick tile
  congr 1
  · funext ⟨i,a⟩ ⟨j,b⟩
    change block (e i) (e j) a b = if i < j then B.upper a b else
      if j < i then B.lower a b else B.middle.entry a b
    rcases lt_trichotomy i j with lt | rfl | gt
    · rw [ite_eq_left lt]
      exact congrArg (fun c ↦ c.2.2.2.2.1 a b) (cross i j lt)
    · rw [ite_eq_right (lt_irrefl i),ite_eq_right (lt_irrefl i)]
      exact congrArg (fun c ↦ c.2.2.2.1 a b) (diag i)
    rw [ite_eq_right gt.not_gt,ite_eq_left gt]
    exact congrArg (fun c ↦ c.2.2.2.2.2 a b) (cross j i gt)
  · funext ⟨i,a⟩
    exact congrArg (fun c ↦ c.2.1 a) (diag i)
  funext ⟨i,b⟩
  exact congrArg (fun c ↦ c.2.2.1 b) (diag i)

theorem uniformValid :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ {R C S T I J : Type} {n : ℕ} (A : Chart R C S T) (B : Band I J S T)
      (p : Fin n → I → R) (q : Fin n → J → C), valid A → Injective (uncurry p) →
      Injective (uncurry q) → recurring A B p q → valid (tile B n) := by
  intro R C S T I J n A B p q good ip iq eq
  rw [← eq]
  intro K L _ _ u v iu iv
  exact pickValid A _ _ good ip iq u v iu iv

end GroupOptimization.DeltaModularIP.Shared.Track

/-! # Two orders with and without reversals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def together [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (D : Set I) :=
  ∀ i ∈ D, ∀ j ∈ D, x i < x j → y i ≤ y j

def apart [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (D : Set I) :=
  ∀ i ∈ D, ∀ j ∈ D, x i < x j → y j ≤ y i

def aligned [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (D : Set I) :=
  together x y D ∨ apart x y D

def box [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (t : (P × P) × Q × Q) :=
  {i | x i ∈ Set.Icc t.1.1 t.1.2 ∧ y i ∈ Set.Icc t.2.1 t.2.2}

abbrev conflict [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) :=
  {t : (P × P) × Q × Q // ¬aligned x y (box x y t)}

def region [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) :=
  Piercing.pair (fun t : conflict x y ↦ t.val.1.1) (fun t ↦ t.val.1.2)
    (fun t ↦ t.val.2.1) (fun t ↦ t.val.2.2)

def sameSide [LinearOrder P] (A : Set P) (u v : P) :=
  ∀ p ∈ A, (u ≤ p ↔ v ≤ p) ∧ (p ≤ u ↔ p ≤ v)

def Cuts [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (A : Set P) (B : Set Q) :=
  ∀ D : Set I, (∀ i ∈ D, ∀ j ∈ D, sameSide A (x i) (x j) ∧ sameSide B (y i) (y j)) →
    aligned x y D

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # Cutting both orders at points that pierce every conflicting box -/

namespace GroupOptimization.DeltaModularIP.Shared.Track

open scoped Classical

theorem findPair :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border in
    ∀ {I P Q : Type} [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (D : Set I),
      ¬aligned x y D → ∀ b : Bool, ∃ i ∈ D, ∃ j ∈ D, x i < x j ∧
        (if b then y j < y i else y i < y j) := by
  intro I P Q _ _ x y D bad b
  cases b
  · have miss : ¬apart x y D := fun h ↦ bad (.inr h)
    unfold apart at miss
    push Not at miss
    exact miss
  have miss : ¬together x y D := fun h ↦ bad (.inl h)
  unfold together at miss
  push Not at miss
  exact miss

private theorem no_hit {P : Type} [LinearOrder P] {A : Set P} {u v : P}
    (same : sameSide A u v) (lt : u < v) : ¬ (A ∩ Set.Icc u v).Nonempty := by
  rintro ⟨p, hp, left, right⟩
  obtain ⟨lo, hi⟩ := same p hp
  exact lt.not_ge ((lo.mp left).trans (hi.mpr right))

theorem fromBudget :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border in
    ∀ {I P Q : Type} [Fintype I] [LinearOrder P] [LinearOrder Q] [Fintype P] [Fintype Q]
      (x : I → P) (y : I → Q) (k : ℕ), Piercing.budget (region x y) univ k →
      ∃ A B, A.ncard + B.ncard ≤ 8*k ∧ Cuts x y A B := by
  intro I P Q _ _ _ _ _ x y k budget
  have endpoints (t : conflict x y) : t.val.1.1 ≤ t.val.1.2 ∧ t.val.2.1 ≤ t.val.2.2 := by
    obtain ⟨i, hi, _⟩ := findPair x y _ t.property false
    exact ⟨hi.1.1.trans hi.1.2, hi.2.1.trans hi.2.2⟩
  obtain ⟨A, B, size, hit⟩ := Piercing.twoOrders
    (fun t : conflict x y ↦ t.val.1.1) (fun t ↦ t.val.1.2)
    (fun t ↦ t.val.2.1) (fun t ↦ t.val.2.2) k
    (fun t ↦ (endpoints t).1) (fun t ↦ (endpoints t).2) budget
  refine ⟨A, B, size, ?_⟩
  intro D same
  by_contra bad
  obtain ⟨i, hi, j, hj, lt, up⟩ := findPair x y D bad false
  change y i < y j at up
  have live : D.Nonempty := ⟨i, hi⟩
  obtain ⟨a, ha, xmin⟩ := Set.exists_min_image D x D.toFinite live
  obtain ⟨b, hb, xmax⟩ := Set.exists_max_image D x D.toFinite live
  obtain ⟨c, hc, ymin⟩ := Set.exists_min_image D y D.toFinite live
  obtain ⟨d, hd, ymax⟩ := Set.exists_max_image D y D.toFinite live
  let t := ((x a, x b), y c, y d)
  have sub : D ⊆ box x y t := fun l hl ↦
    ⟨⟨xmin l hl, xmax l hl⟩, ymin l hl, ymax l hl⟩
  have conflictBox : ¬aligned x y (box x y t) := by
    rintro (pos | neg)
    · exact bad (.inl fun u hu v hv ↦ pos u (sub hu) v (sub hv))
    exact bad (.inr fun u hu v hv ↦ neg u (sub hu) v (sub hv))
  rcases hit ⟨t, conflictBox⟩ with left | right
  · exact no_hit (same a ha b hb).1 ((xmin i hi).trans_lt (lt.trans_le (xmax j hj))) left
  exact no_hit (same c hc d hd).2 ((ymin i hi).trans_lt (up.trans_le (ymax j hj))) right

end GroupOptimization.DeltaModularIP.Shared.Track

/-! # Threshold columns on a finite order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

/-- Between any two distinct positions there is a column switching between
them. Each row has its own initial bit on this order. -/
def Axis [LinearOrder P] (A : Chart R C S T) (p : I → R) (D : Set C)
    (x : I → P) (u : I → ZMod 2) :=
  ∀ i j, x i < x j → ∃ c ∈ D, (∀ r, x r ≤ x i → A.entry (p r) c = u r) ∧
    (∀ r, x j ≤ x r → A.entry (p r) c ≠ u r)

def Forward [LinearOrder P] (x : I → P) (v : Fin n → Bool → I) :=
  ∀ i j, i < j → ∀ a b, x (v i a) < x (v j b)

def reversal [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q)
    (v : Fin n → Bool → I) :=
  Forward x v ∧ Forward y v ∧ ∀ i, x (v i false) < x (v i true) ∧ y (v i true) < y (v i false)

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # A reversed pair creates alternating incidences -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def stairs (A : Chart R C S T) (p : Fin n → Bool → R) (q : Fin n → C)
    (u : Fin n → Bool → ZMod 2) (e : Bool) :=
  ∀ i j a, A.entry (p i a) (q j) = if i < j ∨ (i = j ∧ a = e) then u i a else u i a + 1

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # Simultaneous monotonicity of finitely many orders -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def signed (b : Bool) (x : I → ℤ) : I → ℤ := fun i ↦ if b then -x i else x i

def consistent (x : K → I → ℤ) (D : Set I) :=
  ∀ a b, aligned (x a) (x b) D

def oriented (x : K → I → ℤ) (D : Set I) :=
  ∃ s : K → Bool, ∀ a b, together (signed (s a) (x a)) (signed (s b) (x b)) D

def active (x : K → I → ℤ) (D : Set I) := {a | ∃ i ∈ D, ∃ j ∈ D, x a i ≠ x a j}

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # Grouping simultaneously by the cuts on each pair of coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def cell (p : I → L) (l : L) : Set I := {i | p i = l}

def pool (k d : ℕ) := (4^k)^(d*d) * 3^d

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # Simultaneous grouping of coordinates by their cuts -/

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Function
open scoped Classical

theorem separate :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border in
    ∀ {P Q : Type} [LinearOrder P] [LinearOrder Q] [Fintype P] [Fintype Q]
      (A : Set P) (B : Set Q) (k : ℕ), A.ncard + B.ncard ≤ k →
      ∃ c : P → Q → Fin (4^k), ∀ p q u v, c p q = c u v →
        sameSide A p u ∧ sameSide B q v := by
  intro P Q _ _ _ _ A B k small
  let L := (A ⊕ B) → Bool × Bool
  have count : Fintype.card L ≤ 4^k := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Nat.pow_le_pow_right (by decide) small
  let code (p : P) (q : Q) : L :=
    Sum.elim (fun a ↦ (decide (p ≤ a.val),decide (a.val ≤ p)))
      (fun b ↦ (decide (q ≤ b.val),decide (b.val ≤ q)))
  refine ⟨fun p q ↦ Fin.castLE count (Fintype.equivFin L (code p q)),?_⟩
  intro p q u v eq
  have same : code p q = code u v :=
    (Fintype.equivFin L).injective (Fin.ext (congrArg (@Fin.val (4^k)) eq))
  constructor
  · intro a ha
    simpa [code] using congrFun same (.inl ⟨a,ha⟩)
  intro b hb
  simpa [code] using congrFun same (.inr ⟨b,hb⟩)

theorem groupAll_of_subdivide (split : (
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border in
    ∀ {K I : Type} [Fintype K] (x : K → I → ℤ) (D : Set I), consistent x D →
      ∃ p : I → Fin (3^Fintype.card K), ∀ i, oriented x {u ∈ D | p u = i})) :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border in
    ∀ {K I : Type} [Fintype K] (x : K → I → ℤ) (k : ℕ),
      (∀ a b, ∃ c : I → Fin (4^k), ∀ j, aligned (x a) (x b) (cell c j)) →
      ∃ c : I → Fin (pool k (Fintype.card K)), ∀ j, oriented x (cell c j) := by
  intro K I _ x k pairs
  choose c alignedOn using pairs
  let L := K × K → Fin (4^k)
  let joint (i : I) : L := fun ab ↦ c ab.1 ab.2 i
  have good (l : L) : consistent x (cell joint l) := by
    intro a b
    have sub : cell joint l ⊆ cell (c a b) (l (a,b)) :=
      fun _ hi ↦ congrFun (show joint _ = l from hi) (a,b)
    rcases alignedOn a b (l (a,b)) with h|h
    · exact .inl (fun i hi j hj ↦ h i (sub hi) j (sub hj))
    exact .inr (fun i hi j hj ↦ h i (sub hi) j (sub hj))
  choose f orient using fun l ↦ split x (cell joint l) (good l)
  let M := L × Fin (3^Fintype.card K)
  have count : Fintype.card M = pool k (Fintype.card K) := by
    simp [M,L,pool]
  let e := Fintype.equivFinOfCardEq count
  refine ⟨fun i ↦ e (joint i,f (joint i) i),?_⟩
  intro j
  obtain ⟨⟨l,t⟩,rfl⟩ := e.surjective j
  have eq : cell (fun i ↦ e (joint i,f (joint i) i)) (e (l,t)) =
      {i ∈ cell joint l | f l i = t} := by
    ext i
    simp only [cell,Set.mem_ofPred_eq,e.injective.eq_iff]
    constructor
    · intro same
      have h : joint i = l := congrArg Prod.fst same
      exact ⟨h,h ▸ (show f (joint i) i = t from congrArg Prod.snd same)⟩
    rintro ⟨h,m⟩
    rw [h,m]
  rw [eq]
  exact orient l t

end GroupOptimization.DeltaModularIP.Shared.Track

/-! # Counting the support of a row on a column class -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def columnClass (A : Chart R C S T) (d : Bits T) := {j | A.feed j = d}

def score [Fintype C] (A : Chart R C S T) (d : Bits T) (i : R) :
    Fin (Fintype.card C+1) :=
  ⟨(supportAt A d i).ncard,Nat.lt_succ_of_le (by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _)⟩

def monotoneOn (A : Chart R C S T) (f : R → ℕ) (D : Set R) :=
  ∀ j, ∃ u : ZMod 2, ∀ i ∈ D, ∀ l ∈ D, f i ≤ f l → A.entry i j ≠ u → A.entry l j ≠ u

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # Thresholds witnessed by the columns in each input class -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

theorem heightOrder :
    ∀ {R C S T : Type} [Fintype C] (A : Chart R C S T) (d : Bits T) (i j : R),
      valid A → A.out i = A.out j →
      (score A d i ≤ score A d j ↔ supportAt A d i ⊆ supportAt A d j) := by
  intro R C S T _ A d i j good same
  change (supportAt A d i).ncard ≤ (supportAt A d j).ncard ↔ _
  refine ⟨fun le ↦ ?_,Set.ncard_le_ncard⟩
  rcases ferrers A d i j good same with inc|dec
  · exact inc
  exact (Set.eq_of_subset_of_ncard_le dec le).symm.subset

theorem scoreAxis :
    ∀ {I R C S T : Type} [Fintype C] (A : Chart R C S T) (d : Bits T) (p : I → R),
      valid A → (∀ i j, A.out (p i) = A.out (p j)) →
      Axis A p (columnClass A d) (score A d ∘ p) 0 := by
  intro I R C S T _ A d p good group i j lt
  have bad : ¬supportAt A d (p j) ⊆ supportAt A d (p i) :=
    mt (heightOrder A d _ _ good (group j i)).mpr (not_le.mpr lt)
  obtain ⟨c,⟨feed,hit⟩,miss⟩ := Set.not_subset.mp bad
  refine ⟨c,feed,?_,?_⟩
  · intro r low
    have sub := (heightOrder A d _ _ good (group r i)).mp low
    have ne : A.entry (p r) c ≠ 1 := fun h ↦ miss (sub ⟨feed,h⟩)
    exact (by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) _ ne
  intro r high
  have sub := (heightOrder A d _ _ good (group j r)).mp high
  have h : A.entry (p r) c = 1 := (show c ∈ supportAt A d (p r) from sub ⟨feed,hit⟩).2
  rw [h]
  exact one_ne_zero

theorem line :
    ∀ {R C S T : Type} [Fintype C] (A : Chart R C S T) (D : Set R) (f : R → ℕ),
      valid A → Injective f → (∀ i ∈ D, ∀ j ∈ D, A.out i = A.out j) →
      (∀ d, aligned f (fun i ↦ ((score A d i).val : ℤ)) D) → monotoneOn A f D := by
  intro R C S T _ A D f good one group order j
  have pass (i) (hi : i ∈ D) (l) (hl : l ∈ D)
      (le : ((score A (A.feed j) i).val : ℤ) ≤ (score A (A.feed j) l).val)
      (hit : A.entry i j = 1) : A.entry l j = 1 := by
    have h : score A (A.feed j) i ≤ score A (A.feed j) l := Int.ofNat_le.mp le
    have sub := (heightOrder A (A.feed j) i l good (group i hi l hl)).mp h
    exact (show j ∈ supportAt A (A.feed j) l from sub ⟨rfl,hit⟩).2
  rcases order (A.feed j) with inc|dec
  · refine ⟨0,?_⟩
    intro i hi l hl le nz
    rcases le.eq_or_lt with eq|lt
    · exact one eq ▸ nz
    have hit := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ nz
    rw [pass i hi l hl (inc i hi l hl lt) hit]
    exact one_ne_zero
  refine ⟨1,?_⟩
  intro i hi l hl le nz hit
  rcases le.eq_or_lt with eq|lt
  · exact nz ((congrArg (fun a ↦ A.entry a j) (one eq)).trans hit)
  exact nz (pass l hl i hi (dec i hi l hl lt) hit)

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # A bounded number of ordered row lists -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def curves (A : Chart R C S T) (p : R → K) (f : R → ℕ) :=
  ∀ k, Set.InjOn f (cell p k) ∧ monotoneOn A f (cell p k)

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # A position and a switch on each row list -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

structure Plan (A : Chart R C S T) (K : Type) (n : ℕ) where
  place : R → K
  pos : R → Fin (n+1)
  gap : K → C → Fin (n+1)
  base : K → C → ZMod 2
  distinct : ∀ i j, place i = place j → pos i = pos j → i = j
  read : ∀ a i j, place i = a → (A.entry i j = base a j ↔ pos i < gap a j)

def contacts (L : Plan A K n) (a : K) (j : C) :=
  (∃ i, L.place i = a ∧ L.pos i < L.gap a j) ∧
  ∃ i, L.place i = a ∧ L.gap a j ≤ L.pos i

def tight (L : Plan A K n) :=
  ∀ a j, contacts L a j → ∃ i, L.place i = a ∧ (L.pos i).val + 1 = (L.gap a j).val

def shared (L : Plan A K n) (a b : K) := {j | contacts L a j ∧ contacts L b j}

def compatible (L : Plan A K n) :=
  ∀ a b, aligned (L.gap a) (L.gap b) (shared L a b)

end GroupOptimization.DeltaModularIP.Shared.Track

end

namespace GroupOptimization.DeltaModularIP.Shared.Track

open scoped Classical

theorem cutAt :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border in
    ∀ {R : Type} [Fintype R] (D : Set R) (f : R → ℕ) (b : R → ZMod 2) (u : ZMod 2)
      (n : ℕ), (∀ i, f i < n) →
      (∀ i ∈ D, ∀ j ∈ D, f i ≤ f j → b i ≠ u → b j ≠ u) →
      ∃ g : Fin (n+1), (∀ i ∈ D, b i = u ↔ f i < g.val) ∧
        ((∃ i ∈ D, f i < g.val) → ∃ i ∈ D, f i + 1 = g.val) := by
  intro R _ D f b u n bound mono
  let H := {i ∈ D | b i = u}
  by_cases live : H.Nonempty
  · obtain ⟨j, ⟨hj, bj⟩, last⟩ := Set.exists_max_image H f H.toFinite live
    refine ⟨⟨f j + 1, Nat.succ_lt_succ (bound j)⟩, ?_, fun _ ↦ ⟨j, hj, rfl⟩⟩
    intro i hi
    exact ⟨fun eq ↦ Nat.lt_succ_of_le (last i ⟨hi, eq⟩),
      fun lt ↦ by_contra fun ne ↦ mono i hi j hj (Nat.le_of_lt_succ lt) ne bj⟩
  · refine ⟨0, ?_, ?_⟩
    · intro i hi
      exact iff_of_false (fun eq ↦ live ⟨i, hi, eq⟩) (Nat.not_lt_zero _)
    · rintro ⟨i, _, lt⟩
      exact (Nat.not_lt_zero _ lt).elim

theorem readPositions :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border in
    ∀ {R C S T K : Type} [Fintype R] (A : Chart R C S T) (c : R → K) (f : R → ℕ),
      curves A c f → ∃ n, ∃ L : Plan A K n, tight L ∧ L.place = c ∧ ∀ i, (L.pos i).val = f i := by
  intro R C S T K _ A c f curves
  let n := Finset.univ.sup f + 1
  have bound (i : R) : f i < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ i))
  choose base mono using fun a j ↦ (curves a).2 j
  choose gap read last using fun a j ↦
    cutAt (cell c a) f (fun i ↦ A.entry i j) (base a j) n bound (mono a j)
  let L : Plan A K n :=
    { place := c
      pos := fun i ↦ ⟨f i, Nat.lt_succ_of_lt (bound i)⟩
      gap := gap
      base := base
      distinct := fun i j eq same ↦
        (curves (c j)).1 (show i ∈ cell c (c j) from eq) (show j ∈ cell c (c j) from rfl)
          (congrArg Fin.val same)
      read := fun a i j hi ↦ read a j i hi }
  refine ⟨n, L, ?_, rfl, fun _ ↦ rfl⟩
  exact fun a j contact ↦ last a j contact.1

end GroupOptimization.DeltaModularIP.Shared.Track

/-! # Refining each row list at a set of gaps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

structure Refines (L : Plan A K n) (M : Plan A J n) (g : J → K)
    (H : K → Set (Fin (n+1))) : Prop where
  part : ∀ i, g (M.place i) = L.place i
  row : ∀ i, M.pos i = L.pos i
  gap : ∀ a c, M.gap a c = L.gap (g a) c
  same : ∀ i j, L.place i = L.place j →
    (M.place i = M.place j ↔ ∀ t ∈ H (L.place i), L.pos i < t ↔ L.pos j < t)

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # Orienting a homogeneous family of disjoint conflict boxes -/

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Function
open scoped Classical

variable {I P Q : Type} [LinearOrder P] [LinearOrder Q] {n : ℕ}

private theorem before {a b c d u v : P} (dis : Disjoint (Set.Icc a b) (Set.Icc c d))
    (order : a ≤ c) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc c d) : u < v := by
  by_contra! h
  exact Set.disjoint_left.mp dis (show c ∈ Set.Icc a b from ⟨order,hv.1.trans (h.trans hu.2)⟩)
    ⟨le_rfl,hv.1.trans hv.2⟩

private theorem trend (lo hi : Fin n → P)
    (dis : ∀ i j, i < j → Disjoint (Set.Icc (lo i) (hi i)) (Set.Icc (lo j) (hi j)))
    (same : ∀ i j u v, i < j → u < v →
      decide (lo i < lo j) = decide (lo u < lo v)) :
    (∀ i j, i < j → ∀ a ∈ Set.Icc (lo i) (hi i), ∀ b ∈ Set.Icc (lo j) (hi j), a < b) ∨
    (∀ i j, i < j → ∀ a ∈ Set.Icc (lo i) (hi i), ∀ b ∈ Set.Icc (lo j) (hi j), b < a) := by
  by_cases h : ∀ i j, i < j → lo i < lo j
  · exact .inl fun i j ij _ ha _ hb ↦ before (dis i j ij) (h i j ij).le ha hb
  push Not at h
  obtain ⟨u,v,uv,h⟩ := h
  right
  intro i j ij a ha b hb
  have le : lo j ≤ lo i := by
    by_contra! lt
    have eq := same i j u v ij uv
    simp [lt,not_lt.mpr h] at eq
  exact before (dis i j ij).symm le hb ha

private theorem ordered_pairs (pairs : (
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border in
    ∀ {I P Q : Type} [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (D : Set I),
      ¬aligned x y D → ∀ b : Bool, ∃ i ∈ D, ∃ j ∈ D, x i < x j ∧
        (if b then y j < y i else y i < y j))) (x : I → P) (y : I → Q)
    (f : Fin n → conflict x y)
    (up : ∀ i j, i < j → ∀ a ∈ box x y (f i).val, ∀ b ∈ box x y (f j).val, x a < x b)
    (order : (∀ i j, i < j → ∀ a ∈ box x y (f i).val, ∀ b ∈ box x y (f j).val, y a < y b) ∨
      (∀ i j, i < j → ∀ a ∈ box x y (f i).val, ∀ b ∈ box x y (f j).val, y b < y a)) :
    ∃ v : Fin n → Bool → I, reversal x y v ∨ reversal x (OrderDual.toDual ∘ y) v := by
  have pick (d : Bool) (i : Fin n) :
      ∃ p : Bool → I, (∀ a, p a ∈ box x y (f i).val) ∧ x (p false) < x (p true) ∧
        (if d then y (p true) < y (p false) else y (p false) < y (p true)) := by
    obtain ⟨a,ha,b,hb,hx,hy⟩ := pairs x y _ (f i).property d
    refine ⟨fun s ↦ if s then b else a, ?_, hx, hy⟩
    intro s
    cases s
    · exact ha
    · exact hb
  rcases order with inc | dec
  · choose v mem hx hy using pick true
    exact ⟨v,.inl ⟨fun i j ij a b ↦ up i j ij _ (mem i a) _ (mem j b),
      fun i j ij a b ↦ inc i j ij _ (mem i a) _ (mem j b),fun i ↦ ⟨hx i,hy i⟩⟩⟩
  choose v mem hx hy using pick false
  exact ⟨v,.inr ⟨fun i j ij a b ↦ up i j ij _ (mem i a) _ (mem j b),
    fun i j ij a b ↦ dec i j ij _ (mem i a) _ (mem j b),fun i ↦ ⟨hx i,hy i⟩⟩⟩

theorem orient_of_thin (thin : (
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border in
    ∀ t k : ℕ, ∃ n : ℕ, ∀ {m : ℕ}, n ≤ m → ∀ {I : Type} [Fintype I],
      Fintype.card I ≤ k → ∀ col : Fin m → Fin m → I, ∃ e : Fin t ↪o Fin m,
      ∀ i j u v, i < j → u < v → col (e i) (e j) = col (e u) (e v))) (pairs : (
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border in
    ∀ {I P Q : Type} [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (D : Set I),
      ¬aligned x y D → ∀ b : Bool, ∃ i ∈ D, ∃ j ∈ D, x i < x j ∧
        (if b then y j < y i else y i < y j))) :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border in
    ∀ n : ℕ, ∃ k : ℕ, ∀ {I P Q : Type} [LinearOrder P] [LinearOrder Q]
      (x : I → P) (y : I → Q) (D : Finset (conflict x y)), k ≤ D.card →
      (D : Set (conflict x y)).Pairwise (fun i j ↦ Disjoint (region x y i) (region x y j)) →
      ∃ v : Fin n → Bool → I, reversal x y v ∨ reversal x (OrderDual.toDual ∘ y) v := by
  intro n
  obtain ⟨k,limit⟩ := thin n (Fintype.card (Bool × Bool))
  refine ⟨k,?_⟩
  intro I P Q _ _ x y D big dis
  let g := D.equivFin.symm
  let col (i j : Fin D.card) :=
    (decide ((g i).val.val.1.1 < (g j).val.val.1.1),
      decide ((g i).val.val.2.1 < (g j).val.val.2.1))
  obtain ⟨e,same⟩ := limit big le_rfl col
  let f : Fin n → conflict x y := fun i ↦ (g (e i)).val
  have sep (i j : Fin n) (ij : i < j) : Disjoint (region x y (f i)) (region x y (f j)) :=
    dis (g (e i)).property (g (e j)).property
      (fun eq ↦ ij.ne (e.injective (g.injective (Subtype.ext eq))))
  have horiz := trend (fun i ↦ (f i).val.1.1) (fun i ↦ (f i).val.1.2)
    (fun i j ij ↦ Set.disjoint_left.mpr fun u hu hv ↦ Set.disjoint_left.mp (sep i j ij)
      (.inl ⟨u,hu,rfl⟩) (.inl ⟨u,hv,rfl⟩))
    (fun i j u v ij uv ↦ congrArg Prod.fst (same i j u v ij uv))
  have vert := trend (fun i ↦ (f i).val.2.1) (fun i ↦ (f i).val.2.2)
    (fun i j ij ↦ Set.disjoint_left.mpr fun u hu hv ↦ Set.disjoint_left.mp (sep i j ij)
      (.inr ⟨u,hu,rfl⟩) (.inr ⟨u,hv,rfl⟩))
    (fun i j u v ij uv ↦ congrArg Prod.snd (same i j u v ij uv))
  rcases horiz with right | left
  · apply ordered_pairs pairs x y f (fun i j ij _ a _ b ↦ right i j ij _ a.1 _ b.1)
    exact vert.imp (fun h i j ij _ a _ b ↦ h i j ij _ a.2 _ b.2)
      (fun h i j ij _ a _ b ↦ h i j ij _ a.2 _ b.2)
  apply ordered_pairs pairs x y (fun i ↦ f i.rev)
    (fun i j ij _ a _ b ↦ left j.rev i.rev (Fin.rev_lt_rev.mpr ij) _ b.1 _ a.1)
  exact vert.symm.imp (fun h i j ij _ a _ b ↦ h j.rev i.rev (Fin.rev_lt_rev.mpr ij) _ b.2 _ a.2)
    (fun h i j ij _ a _ b ↦ h j.rev i.rev (Fin.rev_lt_rev.mpr ij) _ b.2 _ a.2)

end GroupOptimization.DeltaModularIP.Shared.Track

/-! # Subdividing consistency classes and numbering each oriented class -/

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Function Finset

variable {I K : Type} {x : K → I → ℤ} {D E : Set I}

private theorem coherent_subset (h : consistent x D) (sub : E ⊆ D) : consistent x E := by
  intro a b
  exact (h a b).imp (fun t i hi j hj ↦ t i (sub hi) j (sub hj))
    (fun t i hi j hj ↦ t i (sub hi) j (sub hj))

private theorem oriented_subset (h : oriented x D) (sub : E ⊆ D) : oriented x E := by
  obtain ⟨s,h⟩ := h
  exact ⟨s,fun a b i hi j hj ↦ h a b i (sub hi) j (sub hj)⟩

private theorem by_active [Fintype K] (split : (
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {K I : Type} (x : K → I → ℤ) (D : Set I), consistent x D → ¬oriented x D →
      ∃ p : I → Fin 3, ∀ i, active x {u ∈ D | p u = i} ⊂ active x D)) (n : ℕ)
    (h : consistent x D) (bound : (active x D).ncard ≤ n) :
    ∃ p : I → Fin (3^n), ∀ i, oriented x {u ∈ D | p u = i} := by
  induction n generalizing D with
  | zero =>
    by_cases done : oriented x D
    · exact ⟨fun _ ↦ ⟨0,by simp⟩,fun _ ↦ oriented_subset done (fun _ hu ↦ hu.1)⟩
    obtain ⟨p,lt⟩ := split x D h done
    have := Set.ncard_lt_ncard (lt 0)
    omega
  | succ n ih =>
    by_cases done : oriented x D
    · exact ⟨fun _ ↦ ⟨0,by positivity⟩,fun _ ↦ oriented_subset done (fun _ hu ↦ hu.1)⟩
    obtain ⟨p,lt⟩ := split x D h done
    choose q good using fun i ↦ ih
      (coherent_subset h (show {u ∈ D | p u = i} ⊆ D from fun _ hu ↦ hu.1))
      (Nat.le_of_lt_succ ((Set.ncard_lt_ncard (lt i)).trans_le bound))
    rw [pow_succ]
    refine ⟨fun u ↦ finProdFinEquiv (q (p u) u,p u), ?_⟩
    intro j
    obtain ⟨⟨k,i⟩,rfl⟩ := finProdFinEquiv.surjective j
    apply oriented_subset (good i k)
    rintro u ⟨hu,eq⟩
    obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
    exact ⟨⟨hu,eq₂⟩,eq₂ ▸ eq₁⟩

theorem subdivide_of_split (split : (
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {K I : Type} (x : K → I → ℤ) (D : Set I), consistent x D → ¬oriented x D →
      ∃ p : I → Fin 3, ∀ i, active x {u ∈ D | p u = i} ⊂ active x D)) :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {K I : Type} [Fintype K] (x : K → I → ℤ) (D : Set I), consistent x D →
      ∃ p : I → Fin (3^Fintype.card K), ∀ i, oriented x {u ∈ D | p u = i} := by
  intro K I _ x D h
  apply by_active split _ h
  simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card (active x D)

/-- Count strict predecessors in the lexicographic order of score and label. -/
private theorem number [Fintype I] (score : I → ℤ) :
    ∃ f : I → ℕ, Injective f ∧ ∀ i j, score i < score j → f i < f j := by
  let label := Fintype.equivFin I
  let prev (j : I) := {i | score i < score j ∨ score i = score j ∧ label i < label j}
  let f (j : I) := (prev j).ncard
  have lt (i j : I) (h : i ∈ prev j) : f i < f j := by
    refine Set.ncard_lt_ncard ?_
    constructor
    · intro k hk
      simp only [prev, Set.mem_ofPred_eq] at h hk ⊢
      omega
    · intro sub
      have self := sub h
      simp [prev] at self
  refine ⟨f,?_,fun i j ij ↦ lt i j (.inl ij)⟩
  intro i j eq
  apply label.injective
  have l : i ∉ prev j := fun h ↦ (lt i j h).ne eq
  have r : j ∉ prev i := fun h ↦ (lt j i h).ne eq.symm
  simp only [prev,Set.mem_ofPred_eq] at l r
  omega

theorem arrange :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {K I : Type} [Fintype K] [Fintype I] (x : K → I → ℤ) (D : Set I),
      oriented x D →
      ∃ (f : I → ℕ), Injective f ∧ ∀ a, aligned f (x a) D := by
  rintro K I _ _ x D ⟨s,h⟩
  let y (a : K) := signed (s a) (x a)
  obtain ⟨f,inj,lt⟩ := number (fun i ↦ ∑ a, y a i)
  refine ⟨f,inj,?_⟩
  intro a
  have mono : together f (y a) D := by
    intro i hi j hj ij
    by_contra! rev
    exact ij.not_ge (lt j i (sum_lt_sum (fun b _ ↦ h a b j hj i hi rev)
      ⟨a, mem_univ _, rev⟩)).le
  cases eq : s a
  · left
    intro i hi j hj ij
    simpa [y,eq,signed] using mono i hi j hj ij
  right
  intro i hi j hj ij
  simpa [y,eq,signed] using mono i hi j hj ij

end GroupOptimization.DeltaModularIP.Shared.Track

/-! # Selecting threshold columns for a sequence of reversed pairs -/

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Border Function

private theorem toggle {a b : ZMod 2} (h : a ≠ b) : a = b + 1 :=
  (by decide : ∀ a b : ZMod 2, a ≠ b → a = b + 1) a b h

theorem reverseAxis :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {I P R C S T : Type} [LinearOrder P] (A : Chart R C S T) (p : I → R)
      (D : Set C) (x : I → P) (u : I → ZMod 2),
      Axis A p D x u → Axis A p D (OrderDual.toDual ∘ x) (fun i ↦ u i + 1) := by
  intro I P R C S T _ A p D x u axis i j lt
  obtain ⟨c, hc, first, last⟩ := axis j i lt
  refine ⟨c, hc, fun r hr ↦ toggle (last r hr), ?_⟩
  intro r hr
  rw [first r hr]
  exact (by decide : ∀ a : ZMod 2, a ≠ a + 1) _

theorem steps :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T I P : Type} [LinearOrder P] {n : ℕ} (A : Chart R C S T) (p : I → R)
      (D : Set C) (x : I → P) (u : I → ZMod 2) (v : Fin n → Bool → I) (e : Bool),
      Axis A p D x u → Forward x v → (∀ i, x (v i e) < x (v i (!e))) →
      ∃ q : Fin n → C, Injective q ∧ Set.range q ⊆ D ∧
        stairs A (fun i a ↦ p (v i a)) q (fun i a ↦ u (v i a)) e := by
  intro R C S T I P _ n A p D x u v e axis forward orient
  choose q mem first last using fun i ↦ axis _ _ (orient i)
  have distinct {i j} (lt : i < j) : q i ≠ q j := by
    intro eq
    apply last i (v i (!e)) le_rfl
    rw [eq]
    exact first j _ (forward i j lt _ _).le
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i j eq
    exact le_antisymm (le_of_not_gt fun lt ↦ distinct lt eq.symm)
      (le_of_not_gt fun lt ↦ distinct lt eq)
  · rintro _ ⟨i, rfl⟩
    exact mem i
  intro i j a
  split
  next h =>
    apply first
    rcases h with lt | ⟨rfl, rfl⟩
    · exact (forward _ _ lt _ _).le
    exact le_rfl
  next h =>
    apply toggle
    apply last
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (h (.inl lt)).elim
    · have ne : a ≠ e := fun eq ↦ h (.inr ⟨rfl, eq⟩)
      have eq := (by decide : ∀ a e : Bool, a ≠ e → a = !e) a e ne
      rw [eq]
    exact (forward _ _ gt _ _).le

theorem ladder :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T I P Q : Type} [LinearOrder P] [LinearOrder Q] {n : ℕ}
      (A : Chart R C S T) (p : I → R) (D E : Set C) (x : I → P) (y : I → Q)
      (u z : I → ZMod 2) (v : Fin n → Bool → I),
      Injective p → Disjoint D E → Axis A p D x u → Axis A p E y z → reversal x y v →
      ∃ (l : Fin n → Bool → R) (q : Fin n → Bool → C) (g : Bool → Fin n → Bool → ZMod 2),
        Injective (uncurry l) ∧ Injective (uncurry q) ∧ ∀ b, stairs A l (fun i ↦ q i b) (g b) b := by
  intro R C S T I P Q _ _ n A p D E x y u z v inj dis horiz vert rev
  obtain ⟨d, id, md, sd⟩ := steps A p D x u v false horiz rev.1 (fun i ↦ (rev.2.2 i).1)
  obtain ⟨e, ie, me, se⟩ := steps A p E y z v true vert rev.2.1 (fun i ↦ (rev.2.2 i).2)
  let q (i : Fin n) (b : Bool) := if b then e i else d i
  let g (b : Bool) (i : Fin n) (a : Bool) := if b then z (v i a) else u (v i a)
  refine ⟨fun i a ↦ p (v i a), q, g, ?_, ?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ eq
    have same : x (v i a) = x (v j b) := congrArg x (inj eq)
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact ((rev.1 i j lt a b).ne same).elim
    · have ne := (rev.2.2 i).1.ne
      cases a <;> cases b
      · rfl
      · exact (ne same).elim
      · exact (ne same.symm).elim
      rfl
    exact ((rev.1 j i gt b a).ne same.symm).elim
  · have diff (i j) : d i ≠ e j := by
      intro eq
      exact Set.disjoint_left.mp dis (md (Set.mem_range_self i)) (me ⟨j, eq.symm⟩)
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ eq
    · rw [id (show d i = d j from eq)]
    · exact (diff i j eq).elim
    · exact (diff j i eq.symm).elim
    rw [ie (show e i = e j from eq)]
  rintro (_ | _)
  · exact sd
  exact se

end GroupOptimization.DeltaModularIP.Shared.Track

namespace GroupOptimization.DeltaModularIP.Shared.Track

open scoped Classical

theorem splitSign :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border in
    ∀ {I : Type} (f g z : I → ℤ) (D : Set I),
      together z f D → together z g D → aligned f g D → ¬together f g D →
      ∃ c : ℤ, ∀ i ∈ D, ∀ j ∈ D, (z i < c ∧ z j < c) ∨ (c < z i ∧ c < z j) → f i = f j := by
  intro I f g z D fst snd ag no
  have opp := ag.resolve_left no
  unfold together at no
  push Not at no
  obtain ⟨i, hi, j, hj, fij, gji⟩ := no
  have same : z i = z j := by
    rcases lt_trichotomy (z i) (z j) with lt | eq | gt
    · exact (gji.not_ge (snd i hi j hj lt)).elim
    · exact eq
    · exact (fij.not_ge (fst j hj i hi gt)).elim
  have low (l) (hl : l ∈ D) (lt : z l < z i) : f l = f i := by
    apply le_antisymm (fst l hl i hi lt)
    exact le_of_not_gt fun less ↦
      gji.not_ge ((opp l hl i hi less).trans (snd l hl j hj (lt.trans_eq same)))
  have high (l) (hl : l ∈ D) (gt : z i < z l) : f l = f j := by
    apply le_antisymm _ (fst j hj l hl (same.symm.trans_lt gt))
    exact le_of_not_gt fun more ↦
      gji.not_ge ((snd i hi l hl gt).trans (opp j hj l hl more))
  refine ⟨z i, ?_⟩
  rintro l hl m hm (left | right)
  · exact (low l hl left.1).trans (low m hm left.2).symm
  · exact (high l hl right.1).trans (high m hm right.2).symm

private theorem flip_left {I : Type} {f g : I → ℤ} {D : Set I}
    (h : aligned f g D) (s : Bool) : aligned (signed s f) g D := by
  cases s
  · exact h
  rcases h with same | opp
  · exact .inr fun i hi j hj lt ↦ same j hj i hi (neg_lt_neg_iff.mp lt)
  · exact .inl fun i hi j hj lt ↦ opp j hj i hi (neg_lt_neg_iff.mp lt)

private theorem flip_right {I : Type} {f g : I → ℤ} {D : Set I}
    (h : aligned f g D) (s : Bool) : aligned f (signed s g) D := by
  cases s
  · exact h
  rcases h with same | opp
  · exact .inr fun i hi j hj lt ↦ neg_le_neg (same i hi j hj lt)
  · exact .inl fun i hi j hj lt ↦ neg_le_neg (opp i hi j hj lt)

private theorem sign_agree {I : Type} (s : Bool) (x : I → ℤ) (i j : I) :
    signed s x i = signed s x j ↔ x i = x j := by
  cases s <;> simp [signed]

theorem threePieces :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border in
    ∀ {K I : Type} (x : K → I → ℤ) (D : Set I), consistent x D → ¬oriented x D →
      ∃ p : I → Fin 3, ∀ i, active x {u ∈ D | p u = i} ⊂ active x D := by
  intro K I x D cons no
  have start : ∃ a, a ∈ active x D := by
    by_contra none
    apply no
    refine ⟨fun _ ↦ false, fun a b i hi j hj lt ↦ ?_⟩
    exact (none ⟨a, i, hi, j, hj, (show x a i < x a j from lt).ne⟩).elim
  obtain ⟨z, hz⟩ := start
  have pick (a : K) : ∃ s, together (x z) (signed s (x a)) D := by
    rcases cons z a with pos | neg
    · exact ⟨false, pos⟩
    · exact ⟨true, fun i hi j hj lt ↦ neg_le_neg (neg i hi j hj lt)⟩
  choose s hs using pick
  let f a := signed (s a) (x a)
  have bad : ¬ ∀ a b, together (f a) (f b) D := fun h ↦ no ⟨s, h⟩
  obtain ⟨a, notAll⟩ := not_forall.mp bad
  obtain ⟨b, fail⟩ := not_forall.mp notAll
  have live : a ∈ active x D := by
    by_contra silent
    apply fail
    intro i hi j hj lt
    exact (silent ⟨i, hi, j, hj, fun eq ↦ lt.ne ((sign_agree _ _ _ _).mpr eq)⟩).elim
  obtain ⟨c, flat⟩ := splitSign (f a) (f b) (x z) D (hs a) (hs b)
    (flip_right (flip_left (cons a b) (s a)) (s b)) fail
  let p (i : I) : Fin 3 := if x z i < c then 0 else if c < x z i then 2 else 1
  refine ⟨p, fun t ↦ ⟨?_, ?_⟩⟩
  · rintro u ⟨i, hi, j, hj, ne⟩
    exact ⟨i, hi.1, j, hj.1, ne⟩
  · intro rev
    by_cases mid : t = 1
    · obtain ⟨i, ⟨_, pi⟩, j, ⟨_, pj⟩, ne⟩ := rev hz
      unfold p at pi pj
      split_ifs at pi pj <;> omega
    · obtain ⟨i, ⟨hi, pi⟩, j, ⟨hj, pj⟩, ne⟩ := rev live
      apply ne
      apply (sign_agree (s a) (x a) i j).mp
      apply flat i hi j hj
      unfold p at pi pj
      split_ifs at pi pj <;> omega

end GroupOptimization.DeltaModularIP.Shared.Track

/-! # Simultaneous consistency on the cells of two orders -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

theorem align_of_ladders (chooseOrder : (
    ∀ n : ℕ, ∃ k : ℕ, ∀ {I P Q : Type} [LinearOrder P] [LinearOrder Q]
      (x : I → P) (y : I → Q) (D : Finset (conflict x y)), k ≤ D.card →
      (D : Set (conflict x y)).Pairwise (fun i j ↦ Disjoint (region x y i) (region x y j)) →
      ∃ v : Fin n → Bool → I, reversal x y v ∨ reversal x (OrderDual.toDual ∘ y) v)) (flip : (
    ∀ {I P R C S T : Type} [LinearOrder P] (A : Chart R C S T) (p : I → R)
      (D : Set C) (x : I → P) (u : I → ZMod 2),
      Axis A p D x u → Axis A p D (OrderDual.toDual ∘ x) (fun i ↦ u i + 1)))
    (step : (
    ∀ {R C S T I P Q : Type} [LinearOrder P] [LinearOrder Q] {n : ℕ}
      (A : Chart R C S T) (p : I → R) (D E : Set C) (x : I → P) (y : I → Q)
      (u z : I → ZMod 2) (v : Fin n → Bool → I),
      Injective p → Disjoint D E → Axis A p D x u → Axis A p E y z → reversal x y v →
      ∃ (l : Fin n → Bool → R) (q : Fin n → Bool → C) (g : Bool → Fin n → Bool → ZMod 2),
        Injective (uncurry l) ∧ Injective (uncurry q) ∧ ∀ b, stairs A l (fun i ↦ q i b) (g b) b)) (exclude : (
    ∀ h : ℕ, ∃ n : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T],
      Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T)
      (p : Fin n → Bool → R) (q : Fin n → Bool → C) (g : Bool → Fin n → Bool → ZMod 2),
      valid A → Injective (uncurry p) → Injective (uncurry q) →
      ¬ (∀ b, stairs A p (fun i ↦ q i b) (g b) b))) :
    ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T I P Q : Type} [Fintype S] [Fintype T] [Fintype I]
      [LinearOrder P] [LinearOrder Q] [Fintype P] [Fintype Q],
      Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T) (p : I → R)
      (D E : Set C) (x : I → P) (y : I → Q) (u z : I → ZMod 2),
      valid A → Injective p → Disjoint D E → Axis A p D x u → Axis A p E y z →
      ∃ H K, H.ncard + K.ncard ≤ k ∧ Cuts x y H K := by
  intro h
  obtain ⟨n,ban⟩ := exclude h
  obtain ⟨k,choose⟩ := chooseOrder n
  refine ⟨8*k,?_⟩
  intro R C S T I P Q _ _ _ _ _ _ _ left right A p D E x y u z good inj dis hD hE
  apply fromBudget x y k
  intro F _ apart
  by_contra! many
  have impossible {L : Type} [LinearOrder L] (w : I → L) (bits : I → ZMod 2)
      (axis : Axis A p E w bits) (v : Fin n → Bool → I) (rev : reversal x w v) : False := by
    obtain ⟨l,q,g,one,two,stairs⟩ := step A p D E x w u bits v inj dis hD axis rev
    exact ban left right A l q g good one two stairs
  obtain ⟨v,first|second⟩ := choose x y F many.le apart
  · exact impossible y z hE v first
  exact impossible _ _ (flip A p E y z hE) v second

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # A common refinement by monotone pieces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem subdivide :
    open Relations Border in
    ∀ {K I : Type} [Fintype K] (x : K → I → ℤ) (D : Set I), consistent x D →
      ∃ p : I → Fin (3^Fintype.card K), ∀ i, oriented x {u ∈ D | p u = i} := subdivide_of_split threePieces

theorem groupAll :
    open Relations Border in
    ∀ {K I : Type} [Fintype K] (x : K → I → ℤ) (k : ℕ),
      (∀ a b, ∃ c : I → Fin (4^k), ∀ j, aligned (x a) (x b) (cell c j)) →
      ∃ c : I → Fin (pool k (Fintype.card K)), ∀ j, oriented x (cell c j) := groupAll_of_subdivide subdivide

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # Grouping scores within each row output class -/

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Function Relations Border
open scoped Classical

private theorem bit_count {S : Type} [Fintype S] {h : ℕ} (size : Fintype.card S ≤ h) :
    Fintype.card (Bits S) ≤ 2^h := by
  simp only [Bits,Fintype.card_fun,ZMod.card]
  exact Nat.pow_le_pow_right (by decide) size

private theorem pool_mono {k a b : ℕ} (le : a ≤ b) : pool k a ≤ pool k b :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul le le))
    (Nat.pow_le_pow_right (by decide) le)

private theorem combine {R Y K : Type} [Fintype Y] (out : R → Y) (x : K → R → ℤ)
    {n m : ℕ} (cap : Fintype.card Y * n ≤ m)
    (group : ∀ y, ∃ f : ↥(cell out y) → Fin n,
      ∀ l, oriented (fun d i ↦ x d i.val) (cell f l)) :
    ∃ c : R → Fin m, ∀ j, (∀ i ∈ cell c j, ∀ l ∈ cell c j, out i = out l) ∧
      oriented x (cell c j) := by
  choose f orient using group
  let L := Y × Fin n
  have count : Fintype.card L ≤ m := by simpa [L]
  let code (l : L) := Fin.castLE count (Fintype.equivFin L l)
  have inj : Injective code := fun _ _ eq ↦ (Fintype.equivFin L).injective
    (Fin.ext (congrArg (@Fin.val m) eq))
  let index (i : R) := f (out i) ⟨i,rfl⟩
  have atRow (i : R) (y : Y) (hy : out i = y) :
      f y ⟨i,hy⟩ = index i := by subst y; rfl
  let c (i : R) := code (out i,index i)
  refine ⟨c,fun j ↦ ?_⟩
  have same (i : R) (hi : i ∈ cell c j) (l : R) (hl : l ∈ cell c j) :
      out i = out l ∧ index i = index l :=
    Prod.mk.inj (inj ((show c i = j from hi).trans (show c l = j from hl).symm))
  refine ⟨fun i hi l hl ↦ (same i hi l hl).1,?_⟩
  rcases (cell c j).eq_empty_or_nonempty with empty | ⟨l,hl⟩
  · exact ⟨fun _ ↦ false,fun _ _ i hi ↦ (Set.notMem_empty i (empty.subset hi)).elim⟩
  obtain ⟨s,order⟩ := orient (out l) (index l)
  have mem (i : R) (hi : i ∈ cell c j) :
      (⟨i,(same i hi l hl).1⟩ : cell out (out l)) ∈ cell (f (out l)) (index l) :=
    (atRow i _ (same i hi l hl).1).trans (same i hi l hl).2
  exact ⟨s,fun a b i hi u hu ↦ order a b _ (mem i hi) _ (mem u hu)⟩

theorem rowClasses_of_scores (sp : (
    open Finset Matrix Module Binary Cap Saturation in
    ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T I : Type} [Fintype S] [Fintype T] [Fintype I] [Fintype C],
      Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T) (p : I → R),
      valid A → Injective p → (∀ i j, A.out (p i) = A.out (p j)) →
      let x := fun d i ↦ ((score A d (p i)).val : ℤ)
      ∀ a b, ∃ c : I → Fin (4^k), ∀ j, aligned (x a) (x b) (cell c j))) :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T] [Fintype R] [Fintype C],
      Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T), valid A →
      ∃ c : R → Fin k, ∀ j, (∀ i ∈ cell c j, ∀ l ∈ cell c j, A.out i = A.out l) ∧
        oriented (fun d i ↦ ((score A d i).val : ℤ)) (cell c j) := by
  intro h
  obtain ⟨k,test⟩ := sp h
  refine ⟨2^h * pool k (2^h),?_⟩
  intro R C S T _ _ _ _ hs ht A good
  let x (d : Bits T) (i : R) := ((score A d i).val : ℤ)
  have bound := Nat.mul_le_mul (bit_count hs) (pool_mono (k := k) (bit_count ht))
  refine combine A.out x bound (fun y ↦ ?_)
  exact groupAll (fun d (i : cell A.out y) ↦ x d i.val) k
    (test hs ht A Subtype.val good Subtype.val_injective
      (fun i j ↦ (show A.out i.val = y from i.property).trans
        (show A.out j.val = y from j.property).symm))

end GroupOptimization.DeltaModularIP.Shared.Track

/-! # Active gaps on the refined pieces of a track -/

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Border

variable {R C S T K J : Type} {A : Chart R C S T} {n : ℕ} {L : Plan A K n}
    {M : Plan A J n} {g : J → K} {H : K → Set (Fin (n+1))}

/-- Since a contact has rows on both sides of its gap, the gap lies
strictly on the side of a cut occupied by the rows of its piece. -/
private theorem side (h : Refines L M g H) {a : J} {r : R} (hr : M.place r = a)
    {t : Fin (n+1)} (ht : t ∈ H (g a)) :
    (L.pos r < t → ∀ i, contacts M a i → M.gap a i < t) ∧
    (¬ L.pos r < t → ∀ i, contacts M a i → t < M.gap a i) := by
  have old (i : R) (hi : M.place i = a) : L.place i = g a :=
    (h.part i).symm.trans (congrArg g hi)
  have agree (i : R) (hi : M.place i = a) : L.pos r < t ↔ M.pos i < t := by
    rw [h.row]
    exact (h.same r i ((old r hr).trans (old i hi).symm)).mp (hr.trans hi.symm)
      t (by rw [old r hr]; exact ht)
  constructor
  · rintro left i ⟨_,j,hj,le⟩
    exact lt_of_le_of_lt le ((agree j hj).mp left)
  rintro right i ⟨⟨j,hj,lt⟩,_⟩
  exact lt_of_le_of_lt (le_of_not_gt (mt (agree j hj).mpr right)) lt

theorem oneSide :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T K J : Type} {A : Chart R C S T} {n : ℕ} (L : Plan A K n)
      (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
      ∀ a i j, contacts M a i → contacts M a j →
        sameSide (H (g a)) (M.gap a i) (M.gap a j) := by
  intro R C S T K J A n L M g H h a i j hi hj t ht
  obtain ⟨r,hr,_⟩ := hi.1
  obtain ⟨left,right⟩ := side h hr ht
  by_cases lt : L.pos r < t
  · have u := left lt i hi
    have v := left lt j hj
    exact ⟨iff_of_true u.le v.le,iff_of_false u.not_ge v.not_ge⟩
  have u := right lt i hi
  have v := right lt j hj
  exact ⟨iff_of_false u.not_ge v.not_ge,iff_of_true u.le v.le⟩

theorem distinctPieces :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T K J : Type} {A : Chart R C S T} {n : ℕ} (L : Plan A K n)
      (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
      ∀ a b, a ≠ b → g a = g b → (∃ i, M.place i = a) → (∃ i, M.place i = b) →
      ∃ t ∈ H (g a),
        ((∀ i, contacts M a i → M.gap a i < t) ∧ (∀ j, contacts M b j → t < M.gap b j)) ∨
        ((∀ i, contacts M a i → t < M.gap a i) ∧ (∀ j, contacts M b j → M.gap b j < t)) := by
  rintro R C S T K J A n L M g H h a b ne eq ⟨i,hi⟩ ⟨j,hj⟩
  have old : L.place i = g a := (h.part i).symm.trans (congrArg g hi)
  have same : L.place i = L.place j := by rw [old,eq,← h.part j,hj]
  have diff : ¬ ∀ t ∈ H (g a), L.pos i < t ↔ L.pos j < t := by
    intro agree
    have e := (h.same i j same).mpr (by rw [old]; exact agree)
    exact ne (hi.symm.trans (e.trans hj))
  push Not at diff
  obtain ⟨t,ht,opposite⟩ := diff
  refine ⟨t,ht,?_⟩
  have x := side h hi ht
  have y := side h hj (show t ∈ H (g b) from eq ▸ ht)
  rcases opposite with ⟨lt,le⟩ | ⟨le,lt⟩
  · exact .inl ⟨x.1 lt,y.2 le.not_gt⟩
  exact .inr ⟨x.2 le.not_gt,y.1 lt⟩

end GroupOptimization.DeltaModularIP.Shared.Track

namespace GroupOptimization.DeltaModularIP.Shared.Track

theorem retain :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T K J : Type} {A : Chart R C S T} {n : ℕ} (L : Plan A K n)
      (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
      (∀ a c, contacts M a c → contacts L (g a) c ∧ M.gap a c ∉ H (g a)) ∧
      (tight L → tight M) ∧ (compatible L → compatible M) := by
  intro R C S T K J A n L M g H ref
  have part {i : R} {a : J} (hi : M.place i = a) : L.place i = g a :=
    (ref.part i).symm.trans (congrArg g hi)
  have keep (a : J) (c : C) (h : contacts M a c) :
      contacts L (g a) c ∧ M.gap a c ∉ H (g a) := by
    obtain ⟨⟨i, hi, lo⟩, ⟨j, hj, up⟩⟩ := h
    rw [ref.row] at lo up
    refine ⟨?_, ?_⟩
    · rw [ref.gap] at lo up
      exact ⟨⟨i, part hi, lo⟩, ⟨j, part hj, up⟩⟩
    · intro cut
      have same := (ref.same i j ((part hi).trans (part hj).symm)).mp (hi.trans hj.symm)
      rw [part hi] at same
      exact up.not_gt ((same _ cut).mp lo)
  refine ⟨keep, ?_, ?_⟩
  · intro old a c h
    obtain ⟨u, hu, pred⟩ := old _ _ (keep a c h).1
    refine ⟨u, ?_, by rw [ref.row, ref.gap, pred]⟩
    obtain ⟨⟨i, hi, lo⟩, ⟨j, hj, up⟩⟩ := h
    rw [ref.row, ref.gap] at lo up
    have left : L.pos i ≤ L.pos u := by omega
    have right : L.pos u ≤ L.pos j := by omega
    have same := (ref.same i j ((part hi).trans (part hj).symm)).mp (hi.trans hj.symm)
    refine Eq.trans ?_ hi
    apply (ref.same u i (hu.trans (part hi).symm)).mpr
    intro t ht
    rw [hu, ← part hi] at ht
    exact ⟨fun lt ↦ left.trans_lt lt, fun lt ↦ right.trans_lt ((same t ht).mp lt)⟩
  · intro old a b
    have sub : shared M a b ⊆ shared L (g a) (g b) :=
      fun c hc ↦ ⟨(keep a c hc.1).1, (keep b c hc.2).1⟩
    rw [show M.gap a = L.gap (g a) from funext (ref.gap a),
        show M.gap b = L.gap (g b) from funext (ref.gap b)]
    exact (old (g a) (g b)).imp
      (fun pos i hi j hj ↦ pos i (sub hi) j (sub hj))
      (fun neg i hi j hj ↦ neg i (sub hi) j (sub hj))

end GroupOptimization.DeltaModularIP.Shared.Track

/-! # Refinement by gap comparisons -/

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset
open scoped Classical

private def code {K : Type} {n : ℕ} (H : K → Set (Fin (n+1))) (a : K) (i : Fin (n+1)) :
    Σ k : K, ↥(H k) → Bool :=
  ⟨a, fun t ↦ decide (i < t.val)⟩

private theorem code_eq {K : Type} {n : ℕ} (H : K → Set (Fin (n+1))) {a b : K}
    (eq : a = b) (i j : Fin (n+1)) :
    code H a i = code H b j ↔ ∀ t ∈ H a, i < t ↔ j < t := by
  subst b
  simp [code, funext_iff, Subtype.forall]

theorem refineLists :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Border in
    ∀ {R C S T K : Type} [Fintype K] {A : Chart R C S T} {n : ℕ} (L : Plan A K n)
      (H : K → Set (Fin (n+1))) (r : ℕ), (∀ a, (H a).ncard ≤ r) →
      ∃ (J : Type) (_ : Fintype J) (M : Plan A J n) (g : J → K),
        Fintype.card J ≤ Fintype.card K * 2^r ∧ Refines L M g H := by
  intro R C S T K _ A n L H r bound
  let J := Σ a : K, ↥(H a) → Bool
  let M : Plan A J n :=
    { place := fun i ↦ code H (L.place i) (L.pos i)
      pos := L.pos
      gap := fun a ↦ L.gap a.1
      base := fun a ↦ L.base a.1
      distinct := fun i j eq ↦ L.distinct i j (congrArg Sigma.fst eq)
      read := fun a i j eq ↦ L.read a.1 i j (congrArg Sigma.fst eq) }
  refine ⟨J, inferInstance, M, Sigma.fst, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
    fun i j eq ↦ code_eq H eq (L.pos i) (L.pos j)⟩
  unfold J
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : K, 2^r := by
      apply sum_le_sum
      intro a _
      rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact Nat.pow_le_pow_right (by decide) (bound a)
    _ = _ := by simp

end GroupOptimization.DeltaModularIP.Shared.Track
