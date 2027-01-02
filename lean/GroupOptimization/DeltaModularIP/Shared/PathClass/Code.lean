import GroupOptimization.DeltaModularIP.Shared.PathPlacement.PathTestsCode
import GroupOptimization.DeltaModularIP.Shared.PathTest.PathGraphic

/-! # Separating paths with a guessed correction or a small hitting set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

variable {r n s t h : ℕ} {F Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {R : Matrix (Fin s) (Fin n) (ZMod 2)} {B : Finset (Fin r)} {E : Finset (Fin n)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}

def height (t : ℕ) := 4 * 2^t

def pad (t : ℕ) {l : ℕ} (x : Bits l) : Bits t :=
  fun i ↦ if h : i.val < l then x ⟨i.val,h⟩ else 0

def view (t : ℕ) (B : Finset (Fin r)) (x : Bits r) : Bits (height t) :=
  pad (height t) (x ∘ B.orderEmbOfFin rfl)

def color (t : ℕ) (R : Matrix (Fin s) (Fin n) (ZMod 2)) (j : Fin n) :=
  pad t (R.col j)

def family (R : Matrix (Fin s) (Fin n) (ZMod 2)) (j : Fin n) : Finset (Fin n) :=
  {k | R.col k = R.col j}

def vote (F : Matrix (Fin r) (Fin n) (ZMod 2)) (W : Finset (Fin n)) : Bits r :=
  fun i ↦ if W.card < 2 * #{j ∈ W | F i j ≠ 0} then 1 else 0

def fixCol (F : Matrix (Fin r) (Fin n) (ZMod 2)) (R : Matrix (Fin s) (Fin n) (ZMod 2))
    (E : Finset (Fin n)) (j : Fin n) := F.col j - vote F (E ∩ family R j)

def sameShift (F Y : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)) :=
  ∀ j l, R.col j = R.col l → F.col j - Y.col j = F.col l - Y.col l

end GroupOptimization.DeltaModularIP.Shared.PathClass

end

/-! # Naming endpoints after projecting onto a bounded set of rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

variable {r n s t h : ℕ} {F Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {R : Matrix (Fin s) (Fin n) (ZMod 2)} {B : Finset (Fin r)} {E : Finset (Fin n)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}

def parts (t : ℕ) := height t + 1

def groups (t : ℕ) := 2^t * (1 + (parts t)^2)

abbrev Name (t : ℕ) := Option (Fin (parts t) × Fin (parts t))

abbrev Table (t : ℕ) := Bits t × Bits (height t) → Name t

def number (t : ℕ) : (Bits t × Name t) ≃ Fin (groups t) :=
  Fintype.equivFinOfCardEq (by
    simp [groups,Name,Bits,ZMod.card,pow_two,add_comm])

def key (t : ℕ) (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)) (B : Finset (Fin r)) (j : Fin n) :=
  (color t R j, view t B (F.col j))

def plan (t : ℕ) (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)) (B : Finset (Fin r)) (T : Table t) :
    Plan n (groups t) (parts t) where
  inner := {j | T (key t F R B j) = none}
  group j := number t (color t R j, T (key t F R B j))
  left u := ((number t).symm u).2.elim ⟨0,Nat.zero_lt_succ _⟩ Prod.fst
  right u := ((number t).symm u).2.elim ⟨0,Nat.zero_lt_succ _⟩ Prod.snd

def data (t : ℕ) (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)) (B : Finset (Fin r))
    (E : Finset (Fin n)) (T : Table t) : Matrix (Fin r) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if T (key t F R B j) = none then fixCol F R E j i else F i j

def Named (t : ℕ) (Y : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Finset (Fin r)) (X : Finset (Bits r)) (a c : Fin n → Bits r)
    (name : Bits r → Fin (parts t)) :=
  (∀ j, a j ∈ X ∧ c j ∈ X ∧ c j - a j = Y.col j ∧
    name (keep B (a j)) ≤ name (keep B (c j))) ∧
  Set.InjOn name (projects X B : Set (Bits r))

def tag (B : Finset (Fin r)) (a c : Fin n → Bits r) (name : Bits r → Fin (parts t))
    (j : Fin n) : Name t :=
  if keep B (a j) = keep B (c j) then none else some (name (keep B (a j)),name (keep B (c j)))

end GroupOptimization.DeltaModularIP.Shared.PathClass

end

/-! # Enumerating the possible corrections and endpoint assignments -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

variable {r n s t h : ℕ} {F Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {R : Matrix (Fin s) (Fin n) (ZMod 2)} {B : Finset (Fin r)} {E : Finset (Fin n)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}

def tableIndex (t : ℕ) (T : Table t) := Value.idx ((Fintype.equivFin (Table t)) T).val

end GroupOptimization.DeltaModularIP.Shared.PathClass

end

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open Finset Matrix GroupSFM GroupSFM.Machine PathCube BinaryCode PathPlacement
open scoped Classical

theorem padCode :
    open Module Function in
    open GroupConstrainedIP PathTest in
    ∀ (t : ℕ) {Ω : Type} {D : Env Ω} {n : Ω → ℕ} {x : ∀ i, Bits (n i)},
      SP D (fun i ↦ vector (x i)) → SP D (fun i ↦ vector (pad t (x i))) := by
  intro t Ω D n x data
  refine Run.fixedVector fun j ↦ ?_
  have found : SP D (fun i ↦ .bit (decide (∃ k : Fin (n i), k.val = j.val ∧ x i k ≠ 0))) := by
    refine data.len.any fun E l k ↦ ?_
    exact (k.eq (Run.const E j.val)).conj ((data.pull l).get (i := fun i ↦ i.2) k)
  refine found.iff fun i ↦ ?_
  constructor
  · rintro ⟨k,eq,ne⟩
    have lt : j.val < n i := eq ▸ k.isLt
    rw [pad,dite_eq_left lt,show (⟨j.val,lt⟩ : Fin (n i)) = k from Fin.ext eq.symm]
    exact ne
  intro ne
  by_cases lt : j.val < n i
  · exact ⟨⟨j.val,lt⟩,rfl,by simpa [pad,lt] using ne⟩
  simp [pad,lt] at ne

variable {Ω : Type} {D : Env Ω} {t : ℕ}

private theorem fixedEq {x : Ω → Bits t} (data : SP D (fun i ↦ vector (x i)))
    (v : Bits t) : SP D (fun i ↦ .bit (decide (x i = v))) := by
  refine (Run.fixedAll (P := fun i j ↦ x i j = v j) ?_).iff (fun _ ↦ funext_iff.symm)
  intro j
  have entry := data.get (i := fun _ ↦ j) (Run.const D j.val)
  by_cases zero : v j = 0
  · exact entry.neg.iff fun _ ↦ by simp [zero]
  exact entry.iff fun i ↦ (by decide : ∀ a b : ZMod 2, b ≠ 0 → (a ≠ 0 ↔ a = b))
    _ _ zero

private theorem cellCode {T : Ω → Table t} {u : Ω → Bits t} {v : Ω → Bits (height t)}
    (tab : SP D (fun i ↦ tableIndex t (T i))) (first : SP D (fun i ↦ vector (u i)))
    (last : SP D (fun i ↦ vector (v i))) :
    SP D (fun i ↦ .pair (.bit (decide (T i (u i,v i) = none)))
      (.idx (number t (u i,T i (u i,v i))).val)) := by
  let k := fun i ↦ (T i,u i,v i)
  refine Run.finiteBranch (key := k)
    (body := fun a _ ↦ .pair (.bit (decide (a.1 a.2 = none)))
      (.idx (number t (a.2.1,a.1 a.2)).val)) ?_ ?_
  · intro a
    have test := tab.eq (Run.const D ((Fintype.equivFin (Table t)) a.1).val)
    refine (test.conj ((fixedEq first a.2.1).conj (fixedEq last a.2.2))).iff fun i ↦ ?_
    constructor
    · exact fun h ↦ Prod.ext ((Fintype.equivFin (Table t)).injective (Fin.ext h.1))
        (Prod.ext h.2.1 h.2.2)
    · rintro rfl
      exact ⟨rfl,rfl,rfl⟩
  · intro a
    refine Run.both (P := fun _ _ ↦ True) ?_ (Run.const D _)
    cases decide (a.1 a.2 = none)
    · exact Run.no D
    · exact Run.yes D

theorem planCode :
    open Module Function in
    open GroupConstrainedIP PathTest in
    ∀ (t : ℕ) {Ω : Type} {D : Env Ω} {r n s : Ω → ℕ}
      {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
      {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)}
      {B : ∀ i, Finset (Fin (r i))} {T : Ω → Table t},
      SP D (fun i ↦ PathShift.input (F i) (R i)) → SP D (fun i ↦ .mask (B i)) →
      SP D (fun i ↦ tableIndex t (T i)) →
      SP D (fun i ↦ (plan t (F i) (R i) (B i) (T i)).encode) := by
  intro t Ω D r n s F R B T data mask tab
  have cols : SP D (fun i ↦ .idx (n i)) := data.fst.snd.fst
  have full := transposeCode data.snd cols
  have viewRows := transposeCode (PathShift.rowsCode data.fst.snd.snd mask) cols
  have cells : SP D (fun i ↦ .vec (n i) fun j ↦
      .pair (.bit (decide (T i (key t (F i) (R i) (B i) j) = none)))
        (.idx ((plan t (F i) (R i) (B i) (T i)).group j).val)) := by
    refine cols.vec fun _ l j ↦ ?_
    exact cellCode (tab.pull l)
      (padCode t ((full.pull l).get (i := fun i ↦ i.2) j))
      (padCode (height t) ((viewRows.pull l).get (i := fun i ↦ i.2) j))
  refine Run.both (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)
    (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)
  · refine cols.mask fun _ l j ↦ ?_
    exact ((cells.pull l).get (i := fun i ↦ i.2) j).fst.iff fun _ ↦ by simp [plan]
  · refine cols.vec fun _ l j ↦ ?_
    exact ((cells.pull l).get (i := fun i ↦ i.2) j).snd
  · simp only [plan,tagList]
    exact Run.fixedVector fun _ ↦ Run.const D _
  · simp only [plan,tagList]
    exact Run.fixedVector fun _ ↦ Run.const D _

end GroupOptimization.DeltaModularIP.Shared.PathClass

/-! # Tabulating the names of projected endpoints -/

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open Finset Matrix Function PathCube
open scoped Classical

private theorem pad_injective {s t : ℕ} (h : s ≤ t) : Injective (pad t (l := s)) := by
  intro x y eq
  funext i
  simpa [pad,i.isLt] using congrFun eq (i.castLE h)

theorem views :
    open Module in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode PathPlacement in
    ∀ {t r : ℕ} (B : Finset (Fin r)), B.card ≤ height t →
      ∀ x y, view t B x = view t B y ↔ keep B x = keep B y := by
  intro t r B small x y
  rw [view,view,(pad_injective small).eq_iff,keep_congr]
  constructor
  · intro same i hi
    obtain ⟨j,rfl⟩ : i ∈ Set.range (B.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]
      exact hi
    exact congrFun same j
  exact fun same ↦ funext fun i ↦ same _ (B.orderEmbOfFin_mem rfl i)

private theorem tag_eq {r n t : ℕ} {Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r} {name : Bits r → Fin (parts t)}
    {B : Finset (Fin r)} (shape : Shape univ X) (named : Named t Y B X a c name)
    {j l : Fin n} (eq : keep B (Y.col j) = keep B (Y.col l)) :
    tag B a c name j = tag B a c name l := by
  obtain ⟨aj,cj,yj,ordj⟩ := named.1 j
  obtain ⟨al,cl,yl,ordl⟩ := named.1 l
  rw [← yj,← yl,keep_sub,keep_sub] at eq
  by_cases same : keep B (a j) = keep B (c j)
  · have other : keep B (a l) = keep B (c l) := by
      apply Eq.symm
      rw [← sub_eq_zero,← eq,same,sub_self]
    simp [tag,same,other]
  have sh := PathCube.project shape B (subset_univ _)
  rcases uniquePair sh _ (mem_image_of_mem _ aj) _ (mem_image_of_mem _ cj)
      _ (mem_image_of_mem _ al) _ (mem_image_of_mem _ cl) eq same with ⟨e,f⟩|⟨e,f⟩
  · rw [tag,tag,e,f]
  rw [← f,← e] at ordl
  exact (same (named.2 (mem_image_of_mem _ aj) (mem_image_of_mem _ cj)
    (le_antisymm ordj ordl))).elim

theorem tableExists :
    open Module in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode PathPlacement in
    ∀ {r n s t : ℕ} (F Y : Matrix (Fin r) (Fin n) (ZMod 2))
      (R : Matrix (Fin s) (Fin n) (ZMod 2)), s ≤ t → sameShift F Y R →
      ∀ B : Finset (Fin r), B.card ≤ height t →
      ∀ {X : Finset (Bits r)} {a c : Fin n → Bits r} {name : Bits r → Fin (parts t)},
        Shape univ X → Named t Y B X a c name →
        ∃ T : Table t, ∀ j, T (key t F R B j) = tag B a c name j := by
  intro r n s t F Y R st shift B small X a c name shape named
  let K := key t F R B
  refine ⟨fun x ↦ if h : x ∈ Set.range K then tag B a c name h.choose else none, ?_⟩
  intro j
  have hj : K j ∈ Set.range K := ⟨j,rfl⟩
  change (if h : K j ∈ Set.range K then tag B a c name h.choose else none) = _
  rw [dite_eq_left hj]
  have eq : K hj.choose = K j := hj.choose_spec
  have col : R.col hj.choose = R.col j := pad_injective st (congrArg Prod.fst eq)
  have same : keep B (F.col hj.choose) = keep B (F.col j) :=
    (views B small _ _).mp (congrArg Prod.snd eq)
  apply tag_eq shape named
  have h := congrArg (keep B) (shift _ _ col)
  rwa [keep_sub,keep_sub,same,sub_right_inj] at h

theorem good_ok :
    open Module in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode PathPlacement in
    ∀ {r n s t : ℕ} (F : Matrix (Fin r) (Fin n) (ZMod 2))
      (R : Matrix (Fin s) (Fin n) (ZMod 2)), s ≤ t →
      ∀ (B : Finset (Fin r)) (E : Finset (Fin n)) (T : Table t),
        good F (data t F R B E T) (plan t F R B T) := by
  intro r n s t F R st B E T j l eq
  have pair := (number t).injective eq
  have col : R.col j = R.col l := pad_injective st (congrArg Prod.fst pair)
  have same : T (key t F R B j) = T (key t F R B l) := congrArg Prod.snd pair
  refine ⟨by simp [plan,same],?_⟩
  have fam : family R j = family R l := by simp [family,col]
  funext i
  change F i j - F i l = data t F R B E T i j - data t F R B E T i l
  by_cases inner : T (key t F R B l) = none
  · simp [data,same,inner,fixCol,fam]
  simp [data,same,inner]

end GroupOptimization.DeltaModularIP.Shared.PathClass

/-! # Combining the small witnesses for each column class -/

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open Finset Matrix PathCube PathTest
open scoped Classical

private theorem select (one : (
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode PathPlacement in
    ∀ {r n : ℕ} (F Y : Matrix (Fin r) (Fin n) (ZMod 2)), IsPath Y →
      ∀ (J : Finset (Fin n)) (z : Bits r), (∀ j ∈ J, F.col j - Y.col j = z) →
      (∃ E ⊆ J, E.card ≤ 3 ∧ vote F E = z) ∨
        ∃ B : Finset (Fin r), B.card ≤ 4 ∧ ∀ j ∈ J, PathHit.hits Y B j)) {r n s : ℕ} (F Y : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)) (path : IsPath Y) (shift : sameShift F Y R)
    (x : Bits s) :
    ∃ (B : Finset (Fin r)) (E : Finset (Fin n)), B.card ≤ 4 ∧ E.card ≤ 3 ∧
      (∀ j ∈ E, R.col j = x) ∧
      ∀ j, R.col j = x → ¬ PathHit.hits Y B j → vote F E = F.col j - Y.col j := by
  let J := univ.filter (fun j ↦ R.col j = x)
  have mem (j) : j ∈ J ↔ R.col j = x := by simp [J]
  by_cases h : J.Nonempty
  · obtain ⟨j,hj⟩ := h
    have eq (i) (hi : i ∈ J) : F.col i - Y.col i = F.col j - Y.col j :=
      shift i j (((mem i).mp hi).trans ((mem j).mp hj).symm)
    rcases one F Y path J _ eq with ⟨E,sub,size,hE⟩ | ⟨B,size,hB⟩
    · exact ⟨∅,E,by simp,size,fun i hi ↦ (mem i).mp (sub hi),
        fun i hi _ ↦ hE.trans (eq i ((mem i).mpr hi)).symm⟩
    exact ⟨B,∅,size,by simp,by simp,
      fun i hi miss ↦ (miss (hB i ((mem i).mpr hi))).elim⟩
  exact ⟨∅,∅,by simp,by simp,by simp,fun i hi _ ↦ (h ⟨i,(mem i).mpr hi⟩).elim⟩

theorem separate_of (one : (
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode PathPlacement in
    ∀ {r n : ℕ} (F Y : Matrix (Fin r) (Fin n) (ZMod 2)), IsPath Y →
      ∀ (J : Finset (Fin n)) (z : Bits r), (∀ j ∈ J, F.col j - Y.col j = z) →
      (∃ E ⊆ J, E.card ≤ 3 ∧ vote F E = z) ∨
        ∃ B : Finset (Fin r), B.card ≤ 4 ∧ ∀ j ∈ J, PathHit.hits Y B j)) :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode PathPlacement in
    ∀ {r n s t : ℕ} (F Y : Matrix (Fin r) (Fin n) (ZMod 2))
      (R : Matrix (Fin s) (Fin n) (ZMod 2)), s ≤ t → IsPath Y → sameShift F Y R →
      ∃ (B : Finset (Fin r)) (E : Finset (Fin n)), B.card ≤ height t ∧
        E.card ≤ 3 * 2^t ∧ ∀ j, keep B (Y.col j) = 0 → fixCol F R E j = Y.col j := by
  intro r n s t F Y R st path shift
  choose B E smallB smallE sub rule using select one F Y R path shift
  have count : (univ : Finset (Bits s)).card ≤ 2^t := by
    simpa [Bits, Fintype.card_fun, ZMod.card] using
      (Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) st)
  refine ⟨univ.biUnion B, univ.biUnion E, ?_, ?_, ?_⟩
  · unfold height
    rw [Nat.mul_comm 4]
    exact (card_biUnion_le_card_mul univ B 4 (fun x _ ↦ smallB x)).trans
      (Nat.mul_le_mul_right _ count)
  · rw [Nat.mul_comm 3]
    exact (card_biUnion_le_card_mul univ E 3 (fun x _ ↦ smallE x)).trans
      (Nat.mul_le_mul_right _ count)
  intro j zero
  have miss : ¬ PathHit.hits Y (B (R.col j)) j := by
    rintro ⟨i,hi,nz⟩
    have h : i ∈ univ.biUnion B := mem_biUnion.mpr ⟨_,mem_univ _,hi⟩
    exact nz (by simpa [keep,h] using congrFun zero i)
  have eq : univ.biUnion E ∩ family R j = E (R.col j) := by
    ext i
    simp only [family,mem_inter,mem_biUnion,mem_univ,mem_filter,true_and]
    constructor
    · rintro ⟨⟨x,hx⟩,same⟩
      rw [← same,sub x i hx]
      exact hx
    exact fun hi ↦ ⟨⟨_,hi⟩,sub _ _ hi⟩
  rw [fixCol,eq,rule _ j rfl miss,sub_sub_cancel]

end GroupOptimization.DeltaModularIP.Shared.PathClass

/-! # Recovering a common correction from disjoint paths -/

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open Finset Matrix PathCube

private theorem vote_eq {r n : ℕ} (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (E : Finset (Fin n)) (z : Bits r)
    (few : ∀ i, 2 * #{j ∈ E | F i j ≠ z i} < E.card) : vote F E = z := by
  funext i
  unfold vote
  have small := few i
  by_cases zero : z i = 0
  · rw [zero] at small
    rw [ite_eq_right (by omega),zero]
  have count := card_filter_add_card_filter_not (s := E) (fun j ↦ F i j ≠ 0)
  have bound : #{j ∈ E | ¬ F i j ≠ 0} ≤ #{j ∈ E | F i j ≠ z i} := by
    apply card_le_card
    intro j hj
    obtain ⟨mem,eq⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem,fun he ↦ zero (he.symm.trans (not_not.mp eq))⟩
  rw [ite_eq_left (by omega)]
  exact (by decide : ∀ x : ZMod 2, x ≠ 0 → 1 = x) _ zero

theorem oneClass :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode PathPlacement in
    open scoped Classical in
    ∀ {r n : ℕ} (F Y : Matrix (Fin r) (Fin n) (ZMod 2)), IsPath Y →
      ∀ (J : Finset (Fin n)) (z : Bits r), (∀ j ∈ J, F.col j - Y.col j = z) →
      (∃ E ⊆ J, E.card ≤ 3 ∧ vote F E = z) ∨
        ∃ B : Finset (Fin r), B.card ≤ 4 ∧ ∀ j ∈ J, PathHit.hits Y B j := by
  intro r n F Y path J z shift
  rcases PathHit.four Y path J with ⟨f,inside,apart⟩ | hit
  · left
    have agrees (i j) (hj : j ∈ J) (zero : Y i j = 0) : F i j = z i := by
      have eq : F i j - Y i j = z i := congrFun (shift j hj) i
      simpa [zero] using eq
    by_cases empty : ∃ j ∈ J, ∀ i, Y i j = 0
    · obtain ⟨j,hj,h⟩ := empty
      refine ⟨{j},singleton_subset_iff.mpr hj,by simp,vote_eq _ _ _ ?_⟩
      intro i
      simp [agrees i j hj (h i)]
    have inj : Function.Injective f := by
      intro a b eq
      by_contra ne
      apply empty
      refine ⟨f a,inside a,fun i ↦ ?_⟩
      by_contra nz
      exact apart a b ne ⟨i,nz,eq ▸ nz⟩
    let E := univ.image f
    have sub : E ⊆ J := by
      intro j hj
      obtain ⟨a,_,rfl⟩ := mem_image.mp hj
      exact inside a
    have three : E.card = 3 := by simp [E,card_image_of_injective _ inj]
    refine ⟨E,sub,three.le,vote_eq _ _ _ ?_⟩
    intro i
    have small : #{j ∈ E | F i j ≠ z i} ≤ 1 := by
      apply card_le_one.mpr
      intro j hj k hk
      obtain ⟨mj,dj⟩ := mem_filter.mp hj
      obtain ⟨mk,dk⟩ := mem_filter.mp hk
      obtain ⟨a,_,rfl⟩ := mem_image.mp mj
      obtain ⟨b,_,rfl⟩ := mem_image.mp mk
      by_contra ne
      exact apart a b (fun e ↦ ne (congrArg f e))
        ⟨i,fun h ↦ dj (agrees i _ (inside a) h),fun h ↦ dk (agrees i _ (inside b) h)⟩
    omega
  exact Or.inr hit

end GroupOptimization.DeltaModularIP.Shared.PathClass

/-! # Computing a majority correction and applying it to the inner columns -/

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open GroupSFM GroupSFM.Machine Matrix BinaryCode PathPlacement
open scoped Classical

variable {Ω : Type} {D : Env Ω} {r n s : Ω → ℕ}
    {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)}
    {E : ∀ i, Finset (Fin (n i))}

private theorem sameCode {x y : ∀ i, Fin (s i) → ZMod 2}
    (hx : SP D (fun i ↦ vector (x i))) (hy : SP D (fun i ↦ vector (y i))) :
    SP D (fun i ↦ .bit (decide (x i = y i))) := by
  have d := difference hx hy
  refine (d.len.all (R := fun i j ↦ ¬ (x i - y i) j ≠ 0)
    (fun _ l j ↦ ((d.pull l).get (i := fun i ↦ i.2) j).neg)).iff fun i ↦ ?_
  simp [funext_iff,sub_eq_zero]

private theorem selectionCode {j : ∀ i, Fin (n i)}
    (mat : SP D (fun i ↦ matrix (R i)))
    (e : SP D (fun i ↦ .mask (E i))) (key : SP D (fun i ↦ .idx (j i).val)) :
    SP D (fun i ↦ .mask (E i ∩ family (R i) (j i))) := by
  have cols := transposeCode mat e.len
  have ref := cols.get (i := j) key
  refine e.len.mask fun _ l k ↦ ?_
  have current := (cols.pull l).get (i := fun i ↦ i.2) k
  refine (((e.pull l).mem k).conj (sameCode current (ref.pull l))).iff fun i ↦ ?_
  simp only [family,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

private theorem tally (mat : SP D (fun i ↦ matrix (F i)))
    (e : SP D (fun i ↦ .mask (E i))) :
    SP D (fun i ↦ vector (vote (F i) (E i))) := by
  refine mat.len.vec fun H l j ↦ ?_
  have row := (mat.pull l).get (i := fun i ↦ i.2) j
  have yes : SP H (fun i ↦ .mask ((E i.1).filter fun k ↦ F i.1 i.2 k ≠ 0)) := by
    refine (e.len.pull l).mask fun _ q k ↦ ?_
    have bit := (row.pull q).get (i := fun i ↦ i.2) k
    exact (((e.pull (q.trans l)).mem k).conj bit).iff fun _ ↦ by rw [Finset.mem_filter]
  refine ((e.card.pull l).lt ((Run.const H 2).mul yes.card)).iff fun i ↦ ?_
  simp [vote]

theorem voteCode :
    open Finset Module Function in
    open GroupConstrainedIP PathCube PathTest in
    ∀ {Ω : Type} {D : Env Ω} {r n s : Ω → ℕ}
      {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
      {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)}
      {E : ∀ i, Finset (Fin (n i))},
      SP D (fun i ↦ PathShift.input (F i) (R i)) → SP D (fun i ↦ .mask (E i)) →
      SP D (fun i ↦ matrix (Matrix.of fun j l ↦ fixCol (F i) (R i) (E i) l j)) := by
  intro Ω D r n s F R E src e
  have mat := src.fst.snd.snd
  have cols := transposeCode mat e.len
  have fixed : SP D (fun i ↦ matrix (Matrix.of fun j ↦ fixCol (F i) (R i) (E i) j)) := by
    refine e.len.vec fun _ l j ↦ ?_
    have mask := selectionCode (j := fun i ↦ i.2) (src.snd.pull l) (e.pull l) j
    exact difference ((cols.pull l).get (i := fun i ↦ i.2) j) (tally (mat.pull l) mask)
  exact transposeCode fixed mat.len

theorem dataCode_of («calc» : (
    open Finset Module Function in
    open GroupConstrainedIP PathCube PathTest in
    ∀ (t : ℕ) {Ω : Type} {D : Env Ω} {r n s : Ω → ℕ}
      {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
      {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)}
      {B : ∀ i, Finset (Fin (r i))} {T : Ω → Table t},
      SP D (fun i ↦ PathShift.input (F i) (R i)) → SP D (fun i ↦ .mask (B i)) →
      SP D (fun i ↦ tableIndex t (T i)) →
      SP D (fun i ↦ (plan t (F i) (R i) (B i) (T i)).encode))) (t : ℕ) {Ω : Type} {D : Env Ω} {r n s : Ω → ℕ}
    {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)}
    {B : ∀ i, Finset (Fin (r i))} {E : ∀ i, Finset (Fin (n i))} {T : Ω → Table t}
    (src : SP D (fun i ↦ PathShift.input (F i) (R i))) (b : SP D (fun i ↦ .mask (B i)))
    (e : SP D (fun i ↦ .mask (E i))) (tab : SP D (fun i ↦ tableIndex t (T i))) :
    SP D (fun i ↦ PathPlacement.input (data t (F i) (R i) (B i) (E i) (T i))
      (plan t (F i) (R i) (B i) (T i))) := by
  have assignment := «calc» t src b tab
  have fixed := voteCode src e
  refine (src.fst.fst.both (src.fst.snd.fst.both (Q := fun _ _ ↦ True) ?_)).both assignment
  refine b.len.vec fun _ l j ↦ ?_
  have old := (src.fst.snd.snd.pull l).get (i := fun i ↦ i.2) j
  have new := (fixed.pull l).get (i := fun i ↦ i.2) j
  refine (e.len.pull l).vec fun _ q k ↦ ?_
  have inner := (assignment.fst.fst.pull (q.trans l)).mem k
  refine (inner.ite ((new.pull q).get (i := fun i ↦ i.2) k)
    ((old.pull q).get (i := fun i ↦ i.2) k)).congr fun i ↦ ?_
  simp only [plan,Finset.mem_filter,Finset.mem_univ,true_and,data,Matrix.of_apply]
  split <;> rfl

end GroupOptimization.DeltaModularIP.Shared.PathClass

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open Finset PathCube PathPlacement
open scoped Classical

theorem names :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {r n t : ℕ} {X : Finset (Bits r)}, Shape univ X →
      ∀ (Y : Matrix (Fin r) (Fin n) (ZMod 2)), (∀ j, link X (Y.col j)) →
      ∀ B : Finset (Fin r), B.card ≤ height t → ∃ a c name, Named t Y B X a c name := by
  intro r n t X shape Y links B small
  let Z := projects X B
  have count : Fintype.card ↥Z ≤ Fintype.card (Fin (parts t)) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (PathCube.project shape B (subset_univ _)).size.trans (Nat.add_le_add_right small 1)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le count
  let name (x : Bits r) : Fin (parts t) :=
    if h : x ∈ Z then e ⟨x,h⟩ else ⟨0,Nat.zero_lt_succ _⟩
  have inj : Set.InjOn name (Z : Set (Bits r)) := by
    intro x hx y hy eq
    have ax : x ∈ Z := hx
    have ay : y ∈ Z := hy
    rw [show name x = e ⟨x,ax⟩ by simp [name,ax],
      show name y = e ⟨y,ay⟩ by simp [name,ay]] at eq
    exact congrArg Subtype.val (e.injective eq)
  have ordered (j) : ∃ a c, a ∈ X ∧ c ∈ X ∧ c - a = Y.col j ∧
      name (keep B a) ≤ name (keep B c) := by
    obtain ⟨a,ha,c,hc,eq⟩ := links j
    rcases le_total (name (keep B a)) (name (keep B c)) with le|le
    · exact ⟨a,c,ha,hc,eq,le⟩
    exact ⟨c,a,hc,ha,by rw [← neg_sub,PathCube.minus,eq],le⟩
  choose a c good using ordered
  exact ⟨a,c,name,good,inj⟩

theorem located :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {r t : ℕ} {X : Finset (Bits r)}, Shape univ X → ∀ (B : Finset (Fin r))
      (name : Bits r → Fin (parts t)), ∃ f : Fin r → Fin (parts t),
      ∀ x ∈ X, ∀ y ∈ X, keep B x = keep B y →
        supported (Part f (name (keep B x))) (y-x) := by
  intro r t X shape B name
  have place (i : Fin r) : ∃ d : Fin (parts t), ∀ x ∈ X, ∀ y ∈ X,
      keep B x = keep B y → x i ≠ y i → d = name (keep B x) := by
    by_cases h : ∃ u ∈ X, ∃ v ∈ X, keep B u = keep B v ∧ u i ≠ v i
    · obtain ⟨u,hu,v,hv,same,ne⟩ := h
      have off : i ∉ B := fun hi ↦ ne (keep_congr.mp same i hi)
      exact ⟨name (keep B u),fun x hx y hy eq xy ↦ congrArg name
        (singleFiber shape B i (mem_univ _) off u hu v hv x hx y hy ne same xy eq)⟩
    exact ⟨name 0,fun x hx y hy eq xy ↦ (h ⟨x,hx,y,hy,eq,xy⟩).elim⟩
  choose f property using place
  refine ⟨f,?_⟩
  intro x hx y hy eq i off
  apply sub_eq_zero.mpr
  by_contra ne
  exact off (mem_filter.mpr ⟨mem_univ _,property i x hx y hy eq (Ne.symm ne)⟩)

end GroupOptimization.DeltaModularIP.Shared.PathClass

/-! # The correct table preserves every required difference -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

variable {r n s t h : ℕ} {F Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {R : Matrix (Fin s) (Fin n) (ZMod 2)} {B : Finset (Fin r)} {E : Finset (Fin n)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}

theorem separate :
    ∀ {r n s t : ℕ} (F Y : Matrix (Fin r) (Fin n) (ZMod 2))
      (R : Matrix (Fin s) (Fin n) (ZMod 2)), s ≤ t → IsPath Y → sameShift F Y R →
      ∃ (B : Finset (Fin r)) (E : Finset (Fin n)), B.card ≤ height t ∧
        E.card ≤ 3 * 2^t ∧ ∀ j, keep B (Y.col j) = 0 → fixCol F R E j = Y.col j := separate_of oneClass

theorem shifted (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (R : Matrix (Fin s) (Fin n) (ZMod 2)) (D : Matrix (Fin r) (Fin s) (ZMod 2)) :
    sameShift F (F + D * R) R := by
  intro j l eq
  funext i
  change F i j - (F i j + D i ⬝ᵥ R.col j) = F i l - (F i l + D i ⬝ᵥ R.col l)
  rw [eq]
  abel

theorem placement :
    ∀ {r n s t : ℕ} (F : Matrix (Fin r) (Fin n) (ZMod 2))
      (R : Matrix (Fin s) (Fin n) (ZMod 2)), s ≤ t → PathShift.fits F R →
      ∃ (B : Finset (Fin r)) (E : Finset (Fin n)) (T : Table t),
        B.card ≤ height t ∧ E.card ≤ 3 * 2^t ∧ possible (data t F R B E T) (plan t F R B T) := by
  rintro r n s t F R st ⟨D,path⟩
  let Y := F + D * R
  have shift : sameShift F Y R := shifted F R D
  obtain ⟨B,E,small,few,fixes⟩ := separate F Y R st path shift
  obtain ⟨X,shape,links⟩ := (realization Y).mp path
  obtain ⟨a,c,name,named⟩ := names shape Y links B small
  obtain ⟨T,tags⟩ := tableExists F Y R st shift B small shape named
  obtain ⟨f,loc⟩ := located shape B name
  let P := plan t F R B T
  let M := data t F R B E T
  have indep (j) : j ∈ P.inner ↔ keep B (a j) = keep B (c j) := by
    simp [P,plan,tags,tag]
  have col (j) (hj : j ∉ P.inner) : M.col j = F.col j := by
    have neq : T (key t F R B j) ≠ none := by simpa [P,plan] using hj
    funext i
    simp [M,data,neq]
  have apart (j) (hj : j ∉ P.inner) :
      P.left (P.group j) = name (keep B (a j)) ∧
      P.right (P.group j) = name (keep B (c j)) := by
    have neq := mt (indep j).mpr hj
    simp [P,plan,tags,tag,neq]
  have edge (j) : c j - a j = Y.col j := (named.1 j).2.2.1
  have first (j) := (named.1 j).1
  have last (j) := (named.1 j).2.1
  refine ⟨B,E,T,small,few,X,a,c,f,shape,first,last,?_,?_,?_⟩
  · intro j hj
    have same := (indep j).mp hj
    have zero : keep B (Y.col j) = 0 := by rw [← edge,keep_sub,same,sub_self]
    have eq : M.col j = Y.col j := by
      rw [← fixes j zero]
      funext i
      simp [M,data,tags,tag,same]
    change c j - a j = M.col j ∧ ∃ e, supported (Part f e) (M.col j)
    rw [eq,← edge]
    exact ⟨rfl,_,loc _ (first j) _ (last j) same⟩
  · intro j hj
    change P.left (P.group j) ≠ P.right (P.group j)
    rw [(apart j hj).1,(apart j hj).2]
    exact fun eq ↦ hj ((indep j).mpr (named.2 (mem_image_of_mem _ (first j))
      (mem_image_of_mem _ (last j)) eq))
  intro j l h
  obtain ⟨hj,hl,same⟩ : j ∉ P.inner ∧ l ∉ P.inner ∧ P.group j = P.group l := h
  have src : keep B (a l) = keep B (a j) := by
    apply named.2 (mem_image_of_mem _ (first l)) (mem_image_of_mem _ (first j))
    rw [← (apart l hl).1,← (apart j hj).1,same]
  have dst : keep B (c l) = keep B (c j) := by
    apply named.2 (mem_image_of_mem _ (last l)) (mem_image_of_mem _ (last j))
    rw [← (apart l hl).2,← (apart j hj).2,same]
  have ca := loc _ (first l) _ (first j) src
  have cc := loc _ (last l) _ (last j) dst
  rw [src,← (apart j hj).1] at ca
  rw [dst,← (apart j hj).2] at cc
  refine ⟨ca,cc,?_⟩
  have hue : color t R j = color t R l := congrArg Prod.fst ((number t).injective same)
  have read : R.col j = R.col l := by
    funext i
    simpa [color,pad,i.isLt] using congrFun hue (i.castLE st)
  change _ = M.col j - M.col l
  rw [edge,edge,col j hj,col l hl]
  have eq := shift j l read
  calc
    Y.col j - Y.col l = F.col j - (F.col j - Y.col j) - Y.col l := by abel
    _ = _ := by rw [eq]; abel

end GroupOptimization.DeltaModularIP.Shared.PathClass

end

/-! # Joint enumeration of witnesses and endpoint tables -/

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open GroupSFM GroupSFM.Machine Stable Graphic.Grid
open scoped Classical

private theorem smallMask (k : ℕ) {Ω : Type} {D : Env Ω} {n : Ω → ℕ}
    {a : ∀ i, Fin ((n i + 1)^k)} (size : SP D (fun i ↦ .idx (n i)))
    (idx : SP D (fun i ↦ .idx (a i).val)) :
    SP D (fun i ↦ .mask (smallSet (Numbering.fin (n i)) k (a i))) := by
  have code := smallCode k (L := fun i ↦ Numbering.fin (n i)) (a := a) size idx
  refine code.congr fun i ↦ ?_
  apply congrArg (Value.vec (n i))
  funext j
  exact congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

theorem listCode_of (ok : (
    open Finset Matrix Module Function in
    open GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement in
    ∀ {r n s t : ℕ} (F : Matrix (Fin r) (Fin n) (ZMod 2))
      (R : Matrix (Fin s) (Fin n) (ZMod 2)), s ≤ t →
      ∀ (B : Finset (Fin r)) (E : Finset (Fin n)) (T : Table t),
        good F (data t F R B E T) (plan t F R B T))) (place : (
    open Finset Matrix Module Function in
    open GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement in
    ∀ {r n s t : ℕ} (F : Matrix (Fin r) (Fin n) (ZMod 2))
      (R : Matrix (Fin s) (Fin n) (ZMod 2)), s ≤ t → PathShift.fits F R →
      ∃ (B : Finset (Fin r)) (E : Finset (Fin n)) (T : Table t),
        B.card ≤ height t ∧ E.card ≤ 3 * 2^t ∧ possible (data t F R B E T) (plan t F R B T))) :
    open Finset Matrix Module Function in
    open GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement in
    ∀ (t : ℕ) {Ω : Type} {D : Env Ω} {r n s : Ω → ℕ}
      {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
      {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)},
      SP D (fun i ↦ PathShift.input (F i) (R i)) → (∀ i, s i ≤ t) →
      ∃ (l : Ω → ℕ) (P : ∀ i, Fin (l i) → Plan (n i) (groups t) (parts t))
        (Y : ∀ i, Fin (l i) → Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)),
        SP D (fun i ↦ .vec (l i) fun j ↦ PathPlacement.input (Y i j) (P i j)) ∧
        (∀ i j, good (F i) (Y i j) (P i j)) ∧
        ∀ i, PathShift.fits (F i) (R i) → ∃ j, possible (Y i j) (P i j) := by
  intro t Ω D r n s F R src bound
  let cnt := fun i ↦ (r i + 1)^(height t) * (n i + 1)^(3*2^t) * Fintype.card (Table t)
  let B := fun i (j : Fin (cnt i)) ↦ smallSet (Numbering.fin (r i)) (height t) (row (row j))
  let E := fun i (j : Fin (cnt i)) ↦ smallSet (Numbering.fin (n i)) (3*2^t) (col (row j))
  let T := fun i (j : Fin (cnt i)) ↦ (Fintype.equivFin (Table t)).symm (col j)
  refine ⟨cnt, fun i j ↦ plan t (F i) (R i) (B i j) (T i j),
    fun i j ↦ data t (F i) (R i) (B i j) (E i j) (T i j), ?_,
    fun i _ ↦ ok _ _ (bound i) _ _ _, ?_⟩
  · have rows : SP D (fun i ↦ .idx (r i)) := src.fst.snd.snd.len
    have cols : SP D (fun i ↦ .idx (n i)) := src.fst.snd.fst
    have bs := smallCount (height t) rows
    have es := smallCount (3*2^t) cols
    have pair := bs.mul es
    have tables := Run.const D (Fintype.card (Table t))
    have count : SP D (fun i ↦ .idx (cnt i)) := pair.mul tables
    refine count.vec fun H l j ↦ ?_
    have both := (pair.pull l).gridRow (tables.pull l) j
    have b := (bs.pull l).gridRow (es.pull l) both
    have e := (es.pull l).unpackVertex (bs.pull l) both
    have tab : SP H (fun i ↦ tableIndex t (T i.1 i.2)) := by
      refine ((tables.pull l).unpackVertex (pair.pull l) j).congr fun i ↦ ?_
      simp only [tableIndex,T,Equiv.apply_symm_apply]
      rfl
    exact dataCode_of planCode t (src.pull l)
      (smallMask (height t) (a := fun i : Steps cnt ↦ row (row i.2)) (rows.pull l) b)
      (smallMask (3*2^t) (a := fun i : Steps cnt ↦ col (row i.2)) (cols.pull l) e) tab
  intro i fits
  obtain ⟨U,V,W,hu,hv,h⟩ := place (F i) (R i) (bound i) fits
  obtain ⟨u,eu⟩ := smallSet_covers (Numbering.fin (r i)) (height t) U hu
  obtain ⟨v,ev⟩ := smallSet_covers (Numbering.fin (n i)) (3*2^t) V hv
  change Fin ((r i + 1)^(height t)) at u
  change Fin ((n i + 1)^(3*2^t)) at v
  refine ⟨pack (pack u v) ((Fintype.equivFin (Table t)) W),?_⟩
  dsimp only [B,E,T]
  erw [row_pack (pack u v),row_pack u v,col_pack u v,col_pack (pack u v),
    Equiv.symm_apply_apply,eu,ev]
  exact h

end GroupOptimization.DeltaModularIP.Shared.PathClass

/-! # Extracting a graph from the output of a placement program -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {Ω : Type} {src : Ω → Value} {r n s : Ω → ℕ} {t k p : ℕ}
    {F D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)}
    {P : ∀ i, Plan (n i) k p}

def accept {r n k p : ℕ} (F D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p)
    (z : Value) :=
  (¬ possible D P ∧ z = noResult) ∨
    ∃ y, Envelope.accepted (space F) (2*k) y ∧ z = withResult y

theorem useGraph {r n k p : ℕ} {F D Y : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
    (h : good F D P) (ok : solution D P Y) {z} (res : graphicAnswer Y z) :
    accept F D P z := by
  rcases res with ⟨bad,_⟩|⟨a,c,rep,rfl⟩
  · obtain ⟨T,G,tree,eq⟩ := ok.1
    have eq' : space Y = Subdivision.tension (ZMod 2) G.tail G.head := by
      rw [← pathSpace T G tree,Binary.rowSpace,eq]
      rfl
    exact (bad ⟨_,_,_,eq'⟩).elim
  exact Or.inr ⟨_,⟨_,a,c,by rw [← rep]; exact (error_ok F D P h Y ok).2,rfl⟩,rfl⟩

theorem openReply {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {P : Plan n k p} {z} (h : reply D P z) :
    ∃ (b : Bool) (y : Value), z = .pair (.bit b) y ∧
      (b = false → ¬ possible D P) ∧ (b = true → ∃ Y, solution D P Y ∧ y = matrix Y) := by
  rcases h with ⟨bad,rfl⟩|⟨Y,ok,rfl⟩
  · exact ⟨false,_,rfl,fun _ ↦ bad,fun h ↦ by contradiction⟩
  exact ⟨true,_,rfl,fun h ↦ by contradiction,fun _ ↦ ⟨_,ok,rfl⟩⟩

theorem runChild (solve : Solve k p) (arg : Binary src (fun i ↦ input (D i) (P i)))
    (ok : ∀ i, good (F i) (D i) (P i)) :
    Procedure src (fun i ↦ accept (F i) (D i) (P i)) := by
  obtain ⟨_,_,_,run⟩ := solve
  have ht : Binary src (fun i ↦ .idx (r i)) :=
    Binary.map arg.fst.fst arg.fst.snd.snd fun _ h ↦ h.len
  have dim := (indexBound ht).add (indexBound arg.fst.snd.fst)
  obtain ⟨v,dat,ans⟩ := subroutine arg dim fun i ↦ run (D i) (P i)
  choose b y eq no yes using fun i ↦ openReply (ans i)
  have raw := (show Binary src v from dat).congr eq
  refine Procedure.branch (C := fun i ↦ b i = true) (raw.fst.congr (fun _ ↦ by simp)) ?_ ?_
  · choose Y goodY code using fun i : {i // b i = true} ↦ yes i.val i.property
    have mat := (raw.snd.pull Subtype.val).congr code
    have seed := arg.fst.fst.pull (fun i : {i // b i = true} ↦ i.val)
    have chart := graphicCode (A := Y) (seed.pair ((arg.fst.snd.fst.pull Subtype.val).pair mat))
    exact chart.mono fun i _ v ↦ useGraph (ok i.val) (goodY i) v
  have miss : Binary src (fun _ ↦ noResult) :=
    Binary.map arg.fst.fst arg fun H _ ↦ (Run.no H).both (Run.no H)
  exact (miss.pull Subtype.val).result fun i ↦
    Or.inl ⟨no _ (Bool.eq_false_iff.mpr i.property),rfl⟩

end GroupOptimization.DeltaModularIP.Shared.PathClass

end

/-! # Accounting for the two binary arrays in a path correction query -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

structure Query (t : ℕ) where
  r : ℕ
  n : ℕ
  s : ℕ
  F : Matrix (Fin r) (Fin n) (ZMod 2)
  R : Matrix (Fin s) (Fin n) (ZMod 2)
  bound : s ≤ t

variable {t k : ℕ}

def Query.dim (i : Query t) := i.r + i.n + i.s
def Query.src (i : Query t) := PathShift.input i.F i.R

theorem sourceTime :
    Time (@Query.dim t) (fun i ↦ TrimodularIP.Margin.size i.src) := by
  have nr : Time (@Query.dim t) Query.r := Small.base.mono fun i ↦ by unfold Query.dim; omega
  have nc : Time (@Query.dim t) Query.n := Small.base.mono fun i ↦ by unfold Query.dim; omega
  have ns : Time (@Query.dim t) Query.s := Small.base.mono fun i ↦ Nat.le_add_left ..
  have first := SignTable.sourceTime (A := Query.F) nr nc
  have rest := SignTable.sourceTime (A := Query.R) ns nc
  refine ((first.add rest).add (.const 1)).mono fun i ↦ (size_pair ..).trans ?_
  simp only [TrimodularIP.Margin.size,SignTable.source,Value.words,Value.width]
  omega

theorem finish (program : Procedure (@Query.src t)
    (fun i ↦ PathShift.reply i.F i.R k)) : PathShift.ShiftAt t k := by
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp program
  have words : Time (@Query.dim t) (fun u ↦ u.src.words) :=
    sourceTime.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make (@Query.dim t) Query.src words) y := code.rescale sourceTime
  obtain ⟨q,d,e,run⟩ := Act.finish active ok
  exact ⟨q,d,e,fun {_ _ _} F R bound ↦ run ⟨_,_,_,F,R,bound⟩⟩

end GroupOptimization.DeltaModularIP.Shared.PathClass

end
