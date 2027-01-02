import GroupOptimization.DeltaModularIP.Shared.Jump.Recover

/-! # Finite tables with prescribed times -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Timed

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

/-- The base value is read when the row precedes the column. Ties are
broken by putting columns first. -/
structure Data (R C S T : Type) where
  base : R → Bits C
  jump : R → Bits C
  out : R → Bits S
  feed : C → Bits T

def reading (P : Data R C S T) (i : R) (j : C) (b : Bool) :=
  if b then P.base i j + P.jump i j else P.base i j

def table (P : Data R C S T) (p : I → R) (q : J → C) (x : I → ℤ) (y : J → ℤ) :
    Chart I J S T :=
  ⟨fun i j ↦ reading P (p i) (q j) (decide (y j ≤ x i)), P.out ∘ p,P.feed ∘ q⟩

def admissible (P : Data R C S T) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : I → R) (q : J → C) (x : I → ℤ) (y : J → ℤ),
    valid (table P p q x y)

def path (P : Data (Fin (d+1)) (Fin d) S T) :=
  ∀ i j, P.jump i j = if i = j.castSucc ∨ i = j.succ then 1 else 0

def PathBound : Prop :=
  ∀ h : ℕ, ∃ r : ℕ, ∀ {d : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (P : Data (Fin (d+1)) (Fin d) S T),
    Fintype.card S ≤ h → Fintype.card T ≤ h → path P → admissible P → d ≤ r

def reversed (P : Data R C S T) : Data C R T S :=
  ⟨fun j i ↦ P.base i j,fun j i ↦ P.jump i j,P.feed,P.out⟩

def sub (P : Data R C S T) (p : I → R) (q : J → C) : Data I J S T :=
  ⟨fun i j ↦ P.base (p i) (q j),fun i j ↦ P.jump (p i) (q j),P.out ∘ p,P.feed ∘ q⟩

end GroupOptimization.DeltaModularIP.Shared.Timed

end

/-! # Pullback, reversal, and restriction of timed charts -/

namespace GroupOptimization.DeltaModularIP.Shared.Timed

open Border Relations Function Matrix
open scoped Classical

private theorem distinct {R C I J S T : Type} [Fintype I]
    (A : Chart R C S T) (p : I → R) (q : J → C)
    (det : detects (pick A p q).entry) : Injective p := by
  intro i j eq
  have zero : (Pi.single i 1 : Bits I) - Pi.single j 1 = 0 := by
    apply det
    funext c
    change ((Pi.single i 1 : Bits I) - Pi.single j 1) ⬝ᵥ
      (fun t ↦ A.entry (p t) (q c)) = 0
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    simp [eq]
  by_contra ne
  have same := congrFun (sub_eq_zero.mp zero) i
  simp [ne] at same

theorem pullback :
    open Finset Module Binary Cap Saturation in
    open Track in
    ∀ {R C S T I J : Type} (A : Chart R C S T) (p : I → R) (q : J → C),
      valid A → valid (pick A p q) := by
  intro R C S T I J A p q good K L _ _ a b _ _ bad
  have rows := distinct A (p ∘ a) (q ∘ b) bad.2.2.1
  have cols := distinct (transposeChart A) (q ∘ b) (p ∘ a)
    (transposeObstruction _ bad).2.2.1
  exact good _ _ rows cols bad

theorem reverse :
    open Finset Module Binary Cap Saturation in
    open Track in
    ∀ {R C S T : Type} (P : Data R C S T), admissible P → admissible (reversed P) := by
  intro R C S T P good I J _ _ p q x y
  have eq : table (reversed P) p q x y =
      transposeChart (table P q p (fun j ↦ -y j) (fun i ↦ -x i)) := by
    simp [table, transposeChart, reading, reversed]
  rw [eq]
  intro U V _ _ a b ia ib
  exact Border.transposeValid (table P q p (fun j ↦ -y j) (fun i ↦ -x i))
    (good q p (fun j ↦ -y j) (fun i ↦ -x i)) a b ia ib

theorem restrict :
    open Finset Module Binary Cap Saturation in
    open Track in
    ∀ {R C S T I J : Type} (P : Data R C S T) (p : I → R) (q : J → C),
      admissible P → admissible (sub P p q) := by
  intro R C S T I J P p q good K L _ _ a b x y
  exact good (p ∘ a) (q ∘ b) x y

end GroupOptimization.DeltaModularIP.Shared.Timed

/-! # Obtaining admissible data from arbitrarily many copies -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Timed

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def fromBand (B : Band I J S T) : Data I J S T :=
  ⟨B.upper,B.upper + B.lower,B.middle.out,B.middle.feed⟩

def enough (B : Band I J S T) :=
  ∀ k : ℕ, ∃ t ≥ k, valid (tile B t)

end GroupOptimization.DeltaModularIP.Shared.Timed

end

namespace GroupOptimization.DeltaModularIP.Shared.Timed

open Finset Border

theorem spread :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Track in
    ∀ {I J : Type} [Fintype I] [Fintype J] (x : I → ℤ) (y : J → ℤ),
      ∃ k : ℕ, ∀ t ≥ k, ∃ (u : I → Fin t) (v : J → Fin t), ∀ i j,
        (u i < v j ↔ x i < y j) ∧ (v j < u i ↔ y j ≤ x i) := by
  intro I J _ _ x y
  let b := max (univ.sup fun i ↦ (x i).natAbs) (univ.sup fun j ↦ (y j).natAbs)
  have bx (i) : (x i).natAbs ≤ b :=
    (le_sup (f := fun i ↦ (x i).natAbs) (mem_univ i)).trans (le_max_left _ _)
  have by' (j) : (y j).natAbs ≤ b :=
    (le_sup (f := fun j ↦ (y j).natAbs) (mem_univ j)).trans (le_max_right _ _)
  refine ⟨4*b+2, ?_⟩
  intro t big
  let u (i : I) : Fin t := ⟨2 * (x i + b).toNat + 1, by have := bx i; omega⟩
  let v (j : J) : Fin t := ⟨2 * (y j + b).toNat, by have := by' j; omega⟩
  refine ⟨u, v, ?_⟩
  intro i j
  have hi := bx i
  have hj := by' j
  simp only [Fin.lt_def, u, v]
  omega

theorem readBand_of_pullback (pull : (
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Track in
    ∀ {R C S T I J : Type} (A : Chart R C S T) (p : I → R) (q : J → C),
      valid A → valid (pick A p q))) :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Track in
    ∀ {I J S T : Type} (B : Band I J S T), enough B → admissible (fromBand B) := by
  intro R C S T B many I J _ _ p q x y
  obtain ⟨k, chooseTimes⟩ := spread x y
  obtain ⟨t, large, ok⟩ := many k
  obtain ⟨u, v, order⟩ := chooseTimes t large
  have eq : table (fromBand B) p q x y =
      pick (tile B t) (fun i ↦ (u i, p i)) (fun j ↦ (v j, q j)) := by
    apply Chart.mk.injEq _ _ _ _ _ _ |>.mpr
    refine ⟨?_, rfl, rfl⟩
    funext i j
    have bit : ∀ a b : ZMod 2, a + (a + b) = b := by decide
    by_cases lt : x i < y j
    · simp [reading, fromBand, tile, (order i j).1.mpr lt, lt.not_ge]
    · simp [reading, fromBand, tile, (order i j).2.mpr (le_of_not_gt lt),
        mt (order i j).1.mp lt, le_of_not_gt lt, bit]
  rw [eq]
  intro I' J' _ _ p' q'
  exact pull (tile B t) (fun i ↦ (u i, p i)) (fun j ↦ (v j, q j)) ok p' q'

theorem readPath :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Track in
    ∀ {S T : Type} {d : ℕ} (B : Band (Fin (d+1)) (Fin d) S T),
      Jump.path B → path (fromBand B) := by
  intro S T d B h i j
  have bit : ∀ a b : ZMod 2, a + b = if a ≠ b then 1 else 0 := by decide
  change B.upper i j + B.lower i j = _
  have test : B.upper i j ≠ B.lower i j ↔ i = j.castSucc ∨ i = j.succ := h i j
  simp only [bit, test]

end GroupOptimization.DeltaModularIP.Shared.Timed

/-! # Realizing every finite occurrence table in a repeated block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Timed

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem readBand :
    open Relations Border Track in
    ∀ {I J S T : Type} (B : Band I J S T), enough B → admissible (fromBand B) := readBand_of_pullback pullback

end GroupOptimization.DeltaModularIP.Shared.Timed

end

/-! # Preserving validity on a common finite border alphabet -/

namespace GroupOptimization.DeltaModularIP.Shared.Timed

open Border Function Finset

theorem preserve :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Track in
    ∀ {R C S T E F : Type} (A : Chart R C S T) (B : Chart R C E F)
      (u : S → E) (v : T → F), valid A → B.entry = A.entry →
      (∀ i s, B.out i (u s) = A.out i s) → (∀ j t, B.feed j (v t) = A.feed j t) → valid B := by
  intro R C S T E F A B u v good entry out feed I J _ _ p q hp hq obstruction
  obtain ⟨ne,card,detect,silent⟩ := obstruction
  have same : (pick B p q).entry = (pick A p q).entry := by simp [pick,entry]
  apply good p q hp hq
  refine ⟨ne,card,same ▸ detect,?_⟩
  intro t
  obtain ⟨x,hx,hzero⟩ := silent (v t)
  refine ⟨x,?_,?_⟩
  · rw [← same,hx]
    exact funext fun j ↦ feed (q j) t
  · funext s
    simpa only [evaluate, pick, comp_apply, out, Pi.zero_apply] using congrFun hzero (u s)

theorem pad :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Track in
    ∀ {S T : Type} [Fintype S] [Fintype T] {h d t : ℕ}
      (B : Band (Fin (d+1)) (Fin d) S T),
      Fintype.card S ≤ h → Fintype.card T ≤ h → Jump.path B → valid (tile B t) →
      ∃ D : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h), Jump.path D ∧ valid (tile D t) := by
  intro S T _ _ h d t B hs ht path good
  obtain ⟨u⟩ : Nonempty (S ↪ Fin h) :=
    Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hs)
  obtain ⟨v⟩ : Nonempty (T ↪ Fin h) :=
    Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using ht)
  let D : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h) :=
    ⟨⟨B.middle.entry, fun i ↦ extend u (B.middle.out i) 0,
        fun j ↦ extend v (B.middle.feed j) 0⟩, B.upper, B.lower⟩
  exact ⟨D,path,preserve (tile B t) (tile D t) u v good rfl
    (fun i ↦ u.injective.extend_apply (B.middle.out i.2) 0)
    (fun j ↦ v.injective.extend_apply (B.middle.feed j.2) 0)⟩

private theorem finite_band (R C S T : Type) [Fintype R] [Fintype C] [Fintype S] [Fintype T] :
    Finite (Band R C S T) := by
  apply Finite.of_injective (fun B : Band R C S T ↦
    (B.middle.entry, B.middle.out, B.middle.feed, B.upper, B.lower))
  rintro ⟨⟨_,_,_⟩,_,_⟩ ⟨⟨_,_,_⟩,_,_⟩
  simp [and_assoc]

theorem chooseBand :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Track in
    ∀ h d : ℕ, (∀ t, ∃ B : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h),
      Jump.path B ∧ valid (tile B t)) →
      ∃ B : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h), Jump.path B ∧ enough B := by
  classical
  intro h d validAt
  let B := Band (Fin (d+1)) (Fin d) (Fin h) (Fin h)
  let _ : Finite B := finite_band _ _ _ _
  let _ : Fintype {b : B // Jump.path b} := Fintype.ofFinite _
  by_contra fail
  have bounded (b : {b : B // Jump.path b}) : ∃ k, ∀ t ≥ k, ¬valid (tile b.val t) := by
    have bad : ¬enough b.val := fun good ↦ fail ⟨b.val,b.property,good⟩
    unfold enough at bad
    push Not at bad
    exact bad
  choose k hk using bounded
  obtain ⟨b,path,good⟩ := validAt (univ.sup k)
  exact hk ⟨b,path⟩ _ (le_sup (f := k) (mem_univ _)) good

end GroupOptimization.DeltaModularIP.Shared.Timed
