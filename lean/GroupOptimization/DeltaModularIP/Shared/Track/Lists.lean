import GroupOptimization.DeltaModularIP.Shared.Border.Cycle
import GroupOptimization.DeltaModularIP.Shared.Track.Cells

/-! # A reversed pair of staircases forces an alternating square -/

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Function Border
open scoped Classical

theorem noSquare :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations in
    ∀ {R C S T : Type} (A : Chart R C S T) (B : Band Bool Bool S T)
      (p : Fin 4 → Bool → R) (q : Fin 4 → Bool → C) (g : Bool → Fin 4 → Bool → ZMod 2),
      valid A → Injective (uncurry p) → Injective (uncurry q) →
      (∀ b, stairs A p (fun i ↦ q i b) (g b) b) → ¬ recurring A B p q := by
  intro R C S T A B p q g good ip iq steps same
  obtain ⟨f,_,up,down⟩ := acyclic B 4 (by decide)
    (uniformValid A B p q good ip iq same)
  have read (a b : Bool) (j : Fin 4) :
      (if 1 < j then B.upper a b else if j < 1 then B.lower a b else B.middle.entry a b) =
        if 1 < j ∨ (1 = j ∧ a = b) then g b 1 a else g b 1 a + 1 :=
    (congrArg (fun Z ↦ Z.entry (1,a) (j,b)) same).symm.trans (steps b 1 j a)
  have mid (a b : Bool) : B.middle.entry a b = if a = b then g b 1 a else g b 1 a + 1 := by
    simpa using read a b 1
  have forward (a b : Bool) (ne : a ≠ b) : f (.inl a) < f (.inr b) := by
    have high : B.upper a b = g b 1 a := by
      simpa [show (1 : Fin 4) < 2 by decide] using read a b 2
    apply up
    change B.middle.entry a b + B.upper a b = 1
    rw [mid,ite_eq_right ne,high]
    exact (by decide : ∀ z : ZMod 2, z + 1 + z = 1) _
  have back (b : Bool) : f (.inr b) < f (.inl b) := by
    have low : B.lower b b = g b 1 b + 1 := by
      simpa [show (0 : Fin 4) < 1 by decide, show (1 : Fin 4) ≠ 0 by decide] using read b b 0
    apply down
    change B.middle.entry b b + B.lower b b = 1
    rw [mid,ite_eq_left rfl,low]
    exact (by decide : ∀ z : ZMod 2, z + (z + 1) = 1) _
  exact (lt_asymm ((forward false true (by decide)).trans (back true))
    ((forward true false (by decide)).trans (back false)))

theorem noLadder :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations in
    ∀ h : ℕ, ∃ n : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T],
      Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T)
      (p : Fin n → Bool → R) (q : Fin n → Bool → C) (g : Bool → Fin n → Bool → ZMod 2),
      valid A → Injective (uncurry p) → Injective (uncurry q) →
      ¬ (∀ b, stairs A p (fun i ↦ q i b) (g b) b) := by
  intro h
  obtain ⟨n,select⟩ := uniform (I := Bool) (J := Bool) h 1 4 (by decide)
  refine ⟨n,?_⟩
  intro R C S T _ _ hs ht A p q g good ip iq steps
  obtain ⟨e,B,same,_⟩ := select hs ht (by decide : Fintype.card Unit ≤ 1) le_rfl
    A p q (fun _ _ ↦ ())
  refine noSquare A B (p ∘ e) (q ∘ e) (fun b ↦ g b ∘ e) good
    (ip.comp (e.injective.prodMap injective_id)) (iq.comp (e.injective.prodMap injective_id))
    ?_ same
  intro b i j a
  simpa only [comp_apply, e.lt_iff_lt, e.injective.eq_iff] using steps b (e i) (e j) a

end GroupOptimization.DeltaModularIP.Shared.Track

/-! # Bounded cuts suffice for two threshold orders -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem orient :
    open Relations Border in
    ∀ n : ℕ, ∃ k : ℕ, ∀ {I P Q : Type} [LinearOrder P] [LinearOrder Q]
      (x : I → P) (y : I → Q) (D : Finset (conflict x y)), k ≤ D.card →
      (D : Set (conflict x y)).Pairwise (fun i j ↦ Disjoint (region x y i) (region x y j)) →
      ∃ v : Fin n → Bool → I, reversal x y v ∨ reversal x (OrderDual.toDual ∘ y) v := orient_of_thin thin findPair

theorem align :
    open Relations Border in
    ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T I P Q : Type} [Fintype S] [Fintype T] [Fintype I]
      [LinearOrder P] [LinearOrder Q] [Fintype P] [Fintype Q],
      Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T) (p : I → R)
      (D E : Set C) (x : I → P) (y : I → Q) (u z : I → ZMod 2),
      valid A → Injective p → Disjoint D E → Axis A p D x u → Axis A p E y z →
      ∃ H K, H.ncard + K.ncard ≤ k ∧ Cuts x y H K := align_of_ladders orient reverseAxis ladder noLadder

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # Simultaneously ordering the rows of a chart -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

private theorem aligned_int {n : ℕ} (x y : I → Fin n) (D : Set I) (ok : aligned x y D) :
    aligned (fun i ↦ ((x i).val : ℤ)) (fun i ↦ ((y i).val : ℤ)) D := by
  rcases ok with inc|dec
  · left
    intro i hi j hj le
    exact Int.ofNat_le.mpr (inc i hi j hj (Int.ofNat_lt.mp le))
  right
  intro i hi j hj le
  exact Int.ofNat_le.mpr (dec i hi j hj (Int.ofNat_lt.mp le))

theorem splitScores :
    ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T I : Type} [Fintype S] [Fintype T] [Fintype I] [Fintype C],
      Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T) (p : I → R),
      valid A → Injective p → (∀ i j, A.out (p i) = A.out (p j)) →
      let x := fun d i ↦ ((score A d (p i)).val : ℤ)
      ∀ a b, ∃ c : I → Fin (4^k), ∀ j, aligned (x a) (x b) (cell c j) := by
  intro h
  obtain ⟨k,cut⟩ := align h
  refine ⟨k,?_⟩
  intro R C S T I _ _ _ _ rows cols A p good inj group x a b
  by_cases eq : a = b
  · subst b
    exact ⟨fun _ ↦ ⟨0,by positivity⟩,fun _ ↦ Or.inl (fun _ _ _ _ lt ↦ lt.le)⟩
  have dis : Disjoint (columnClass A a) (columnClass A b) :=
    Set.disjoint_left.mpr (fun j ha hb ↦ eq (Eq.trans (Eq.symm ha) hb))
  obtain ⟨U,V,small,withCuts⟩ := cut rows cols A p _ _ _ _ _ _ good inj dis
    (scoreAxis A a p good group) (scoreAxis A b p good group)
  obtain ⟨c,hc⟩ := separate U V k small
  let code := fun i ↦ c (score A a (p i)) (score A b (p i))
  refine ⟨code,fun l ↦ aligned_int _ _ _ (withCuts _ ?_)⟩
  intro i hi j hj
  exact hc _ _ _ _ ((show code i = l from hi).trans (Eq.symm hj))

theorem tracks_of_classes (classes : (
    ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T] [Fintype R] [Fintype C],
      Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T), valid A →
      ∃ c : R → Fin k, ∀ j, (∀ i ∈ cell c j, ∀ l ∈ cell c j, A.out i = A.out l) ∧
        oriented (fun d i ↦ ((score A d i).val : ℤ)) (cell c j))) :
    ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T] [Fintype R] [Fintype C],
      Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T), valid A →
      ∃ c : R → Fin k, ∃ f, curves A c f := by
  intro h
  obtain ⟨k,all⟩ := classes h
  refine ⟨k,?_⟩
  intro R C S T _ _ _ _ rows cols A good
  obtain ⟨c,pieces⟩ := all rows cols A good
  choose f one sorted using fun j ↦ arrange _ _ (pieces j).2
  refine ⟨c,fun i ↦ f (c i) i,?_⟩
  intro j
  constructor
  · intro u hu v hv eq
    apply one j
    change c u = j at hu
    change c v = j at hv
    simpa only [hu,hv] using eq
  intro l
  obtain ⟨u,step⟩ := line A (cell c j) (f j) good (one j) (pieces j).1 (sorted j) l
  refine ⟨u,?_⟩
  intro x hx y hy le
  apply step x hx y hy
  change c x = j at hx
  change c y = j at hy
  simpa only [hx,hy] using le

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # The bounded track decomposition before contact refinement -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem rowClasses :
    open Relations Border in
    ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T] [Fintype R] [Fintype C],
      Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T), valid A →
      ∃ c : R → Fin k, ∀ j, (∀ i ∈ cell c j, ∀ l ∈ cell c j, A.out i = A.out l) ∧
        oriented (fun d i ↦ ((score A d i).val : ℤ)) (cell c j) := rowClasses_of_scores splitScores

theorem tracks :
    open Relations Border in
    ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T] [Fintype R] [Fintype C],
      Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T), valid A →
      ∃ c : R → Fin k, ∃ f, curves A c f := tracks_of_classes rowClasses

end GroupOptimization.DeltaModularIP.Shared.Track

end

/-! # Gap orders as threshold axes of the transposed chart -/

namespace GroupOptimization.DeltaModularIP.Shared.Track

open Border Function
open scoped Classical

private theorem opposite : ∀ x y : ZMod 2, x ≠ y ↔ x = y + 1 := by decide

theorem contactAxis :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations in
    ∀ {R C S T K I : Type} {A : Chart R C S T} {n : ℕ} (L : Plan A K n) (a : K) (p : I → C),
      tight L → (∀ i, contacts L a (p i)) →
      Axis (transposeChart A) p (cell L.place a) (L.gap a ∘ p) (fun i ↦ L.base a (p i) + 1) := by
  intro R C S T K I A n L a p ht hit i j lt
  obtain ⟨r,place,pos⟩ := ht a _ (hit j)
  refine ⟨r,place,?_,?_⟩
  · intro u le
    change A.entry r (p u) = L.base a (p u) + 1
    rw [← opposite, ne_eq, L.read a r _ place]
    have h : L.gap a (p u) < L.gap a (p j) := lt_of_le_of_lt le lt
    omega
  intro u le
  change A.entry r (p u) ≠ L.base a (p u) + 1
  rw [ne_eq, ← opposite, ne_eq, not_not, L.read a r _ place]
  exact lt_of_lt_of_le (show L.pos r < L.gap a (p j) by omega) le

theorem contactCuts :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations in
    ∀ h : ℕ, ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype C] [Fintype S] [Fintype T]
      {A : Chart R C S T} {n : ℕ} (L : Plan A K n) (a b : K), valid A →
      Fintype.card S ≤ h → Fintype.card T ≤ h → tight L →
      ∃ H Y, H.ncard + Y.ncard ≤ r ∧
        Cuts (L.gap a ∘ (Subtype.val : shared L a b → C)) (L.gap b ∘ Subtype.val) H Y := by
  intro h
  obtain ⟨r,cut⟩ := align h
  refine ⟨r,?_⟩
  intro R C S T K _ _ _ A n L a b validA hs ht tightL
  by_cases eq : a = b
  · subst b
    refine ⟨∅,∅,by simp,?_⟩
    exact fun _ _ ↦ .inl (fun _ _ _ _ lt ↦ lt.le)
  let p : shared L a b → C := Subtype.val
  have dis : Disjoint (cell L.place a) (cell L.place b) :=
    Set.disjoint_left.mpr fun i ha hb ↦ eq ((show L.place i = a from ha).symm.trans hb)
  exact cut ht hs (transposeChart A) p _ _ _ _ _ _ (transposeValid A validA)
    Subtype.val_injective dis (contactAxis L a p tightL (fun i ↦ i.property.1))
      (contactAxis L b p tightL (fun i ↦ i.property.2))

end GroupOptimization.DeltaModularIP.Shared.Track

namespace GroupOptimization.DeltaModularIP.Shared.Track

theorem agreement :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T K J : Type} {A : Chart R C S T} {n : ℕ} (L : Plan A K n)
      (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
      (∀ a b, ∃ X ⊆ H a, ∃ Y ⊆ H b,
        Cuts (L.gap a ∘ (Subtype.val : shared L a b → C)) (L.gap b ∘ Subtype.val) X Y) →
      compatible M := by
  intro R C S T K J A n L M g H ref cuts a b
  obtain ⟨X, hx, Y, hy, test⟩ := cuts (g a) (g b)
  let D := {i : shared L (g a) (g b) | i.val ∈ shared M a b}
  have keep := (retain L M g H ref).1
  have sub : shared M a b ⊆ shared L (g a) (g b) :=
    fun i hi ↦ ⟨(keep a i hi.1).1, (keep b i hi.2).1⟩
  have agree := test D (by
    intro i hi j hj
    change i.val ∈ shared M a b at hi
    change j.val ∈ shared M a b at hj
    simp only [Function.comp_apply, ← ref.gap]
    exact ⟨fun t ht ↦ oneSide L M g H ref a _ _ hi.1 hj.1 t (hx ht),
      fun t ht ↦ oneSide L M g H ref b _ _ hi.2 hj.2 t (hy ht)⟩)
  rw [show M.gap a = L.gap (g a) from funext (ref.gap a),
      show M.gap b = L.gap (g b) from funext (ref.gap b)]
  exact agree.imp
    (fun pos i hi j hj ↦ pos ⟨i, sub hi⟩ hi ⟨j, sub hj⟩ hj)
    (fun neg i hi j hj ↦ neg ⟨i, sub hi⟩ hi ⟨j, sub hj⟩ hj)

theorem compatibleRefinement :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ h : ℕ, ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype C] [Fintype S] [Fintype T] [Fintype K]
      {A : Chart R C S T} {n : ℕ} (L : Plan A K n), valid A →
      Fintype.card S ≤ h → Fintype.card T ≤ h → tight L →
      ∃ H : K → Set (Fin (n+1)), (∀ a, (H a).ncard ≤ Fintype.card K * r) ∧
        ∀ {J : Type} (M : Plan A J n) (g : J → K), Refines L M g H → compatible M := by
  intro h
  obtain ⟨r, cut⟩ := contactCuts h
  refine ⟨r + r, ?_⟩
  intro R C S T K _ _ _ _ A n L valid smallS smallT tight
  choose X Y size test using fun a b ↦ cut L a b valid smallS smallT tight
  let H (a : K) := ⋃ b ∈ (Set.univ : Set K), X a b ∪ Y b a
  refine ⟨H, ?_, ?_⟩
  · intro a
    have bound (b : K) (_ : b ∈ (Set.univ : Set K)) : (X a b ∪ Y b a).ncard ≤ r + r :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add
        (le_trans (Nat.le_add_right _ _) (size a b))
        (le_trans (Nat.le_add_left _ _) (size b a)))
    simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using
      Interpolation.unionBound Set.univ (fun b ↦ X a b ∪ Y b a) (r + r) bound
  · intro J M g ref
    apply agreement L M g H ref
    intro a b
    refine ⟨X a b, ?_, Y a b, ?_, test a b⟩
    · exact fun i hi ↦ Set.mem_iUnion₂.mpr ⟨b, Set.mem_univ b, Or.inl hi⟩
    · exact fun i hi ↦ Set.mem_iUnion₂.mpr ⟨a, Set.mem_univ a, Or.inr hi⟩

theorem prepare :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T] [Fintype R] [Fintype C],
      Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T), valid A →
      ∃ (K : Type) (_ : Fintype K) (n : ℕ) (L : Plan A K n),
        Fintype.card K ≤ k ∧ tight L ∧ compatible L := by
  intro h
  obtain ⟨k, make⟩ := tracks h
  obtain ⟨r, cut⟩ := compatibleRefinement h
  refine ⟨k * 2^(k * r), ?_⟩
  intro R C S T _ _ _ _ smallS smallT A valid
  obtain ⟨c, f, ordered⟩ := make smallS smallT A valid
  obtain ⟨n, L, tight, _, _⟩ := readPositions A c f ordered
  obtain ⟨H, size, ready⟩ := cut L valid smallS smallT tight
  obtain ⟨J, inst, M, g, bound, ref⟩ := refineLists L H _ size
  exact ⟨J, inst, n, M, by simpa using bound, (retain L M g H ref).2.1 tight, ready M g ref⟩

end GroupOptimization.DeltaModularIP.Shared.Track
