import GroupOptimization.DeltaModularIP.Shared.Records.Series

/-! # Comparisons of positions in an ordered sample -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rails

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

def earlier (v : Fin m → I → Rim n) (a b : I) :=
  ∀ i j, v i a < v j b

def together (v : Fin m → I → Rim n) (a b : I) :=
  ¬earlier v a b ∧ ¬earlier v b a

def rises (v : Fin m → I → Rim n) (a b : I) :=
  ∀ i j, i < j → v i a < v j b

structure Rules (v : Fin m → I → Rim n) : Prop where
  trans : ∀ {a b c}, rises v a b → rises v b c → rises v a c
  opposite : ∀ {a b c}, ¬rises v a b → ¬rises v b c → ¬rises v a c
  all : ∀ a b, earlier v a b ↔ rises v a b ∧ ¬rises v b a

def before (b : Bool) (x y : Rim n) := if b then x < y else y < x

def forward (v : Fin m → I → Rim n) (a : I) : Bool := decide (rises v a a)

end GroupOptimization.DeltaModularIP.Shared.Rails

end

/-! # The strict order and cohorts determined by uniform comparisons -/

namespace GroupOptimization.DeltaModularIP.Shared.Rails

open Records SquareTest
open scoped Classical

variable {I : Type} {n m : ℕ} {v : Fin m → I → Rim n}

private theorem falls (ord : Orderly v) {a b : I} (h : ¬rises v a b)
    (i j : Fin m) (lt : i < j) : v j b < v i a := by
  apply lt_of_le_of_ne _ (ord.apart i j lt a b).symm
  exact le_of_not_gt fun e ↦ h fun u w uw ↦ (ord.pair i j u w lt uw a b).mp e

theorem compare :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Block PairRepair CyclicTest in
    ∀ {I : Type} {m n : ℕ} (v : Fin m → I → Rim n), 3 ≤ m → Orderly v → Rules v := by
  intro I m n v size ord
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  let k : Fin m := ⟨2, by omega⟩
  have ij : i < j := by simp [i, j, Fin.lt_def]
  have jk : j < k := by simp [j, k, Fin.lt_def]
  constructor
  · intro a b c ab bc u w uw
    exact (ord.pair i k u w (ij.trans jk) uw a c).mp ((ab _ _ ij).trans (bc _ _ jk))
  · intro a b c ab bc ac
    exact (ac _ _ (ij.trans jk)).not_gt ((falls ord bc _ _ jk).trans (falls ord ab _ _ ij))
  · intro a b
    constructor
    · exact fun h ↦ ⟨fun u w _ ↦ h u w, fun rev ↦ (h j i).not_gt (rev _ _ ij)⟩
    rintro ⟨ab, ba⟩ u w
    rcases lt_trichotomy u w with lt | rfl | gt
    · exact ab _ _ lt
    · apply (ord.atOne i u a b).mp
      by_contra miss
      have first := le_of_not_gt miss
      have second := le_of_not_gt (mt (ord.atOne i j a b).mpr miss)
      exact (falls ord ba _ _ ij).not_ge (first.trans ((ab _ _ ij).le.trans second))
    · exact falls ord ba _ _ gt

private theorem symmetricRise (rules : Rules v) {a b : I} :
    together v a b ↔ (rises v a b ↔ rises v b a) := by
  rw [together, rules.all, rules.all]
  tauto

private theorem sharedRise (rules : Rules v) {a b : I} (h : together v a b) :
    rises v a a ↔ rises v a b := by
  have sym := (symmetricRise rules).mp h
  exact ⟨fun aa ↦ Classical.byContradiction fun ab ↦ rules.opposite ab (mt sym.mpr ab) aa,
    fun ab ↦ rules.trans ab (sym.mp ab)⟩

theorem cohorts :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Block PairRepair CyclicTest in
    ∀ {I : Type} {m n : ℕ} (v : Fin m → I → Rim n), 3 ≤ m → Orderly v →
      Equivalence (together v) ∧ ∀ a b, together v a b → forward v a = forward v b ∧
        ∀ i j, i < j → before (forward v a) (v i a) (v j b) := by
  intro I m n v size ord
  have rules := compare v size ord
  have same {a b : I} (h : together v a b) : rises v a a ↔ rises v b b :=
    (sharedRise rules h).trans (((symmetricRise rules).mp h).trans
      (sharedRise rules h.symm).symm)
  refine ⟨⟨fun _ ↦ (symmetricRise rules).mpr Iff.rfl, fun h ↦ h.symm, ?_⟩, ?_⟩
  · intro a b c ab bc
    apply (symmetricRise rules).mpr
    have ba := sharedRise rules ab.symm
    have cb := sharedRise rules bc
    have rev := (symmetricRise rules).mp ab
    have fwd := (symmetricRise rules).mp bc
    by_cases bb : rises v b b
    · exact iff_of_true (rules.trans (rev.mpr (ba.mp bb)) (cb.mp bb))
        (rules.trans (fwd.mp (cb.mp bb)) (ba.mp bb))
    · exact iff_of_false (rules.opposite (mt (fun h ↦ ba.mpr (rev.mp h)) bb) (mt cb.mpr bb))
        (rules.opposite (mt (fun h ↦ cb.mpr (fwd.mpr h)) bb) (mt ba.mpr bb))
  · intro a b ab
    refine ⟨by simp only [forward, same ab], ?_⟩
    intro i j lt
    by_cases aa : rises v a a
    · simpa [before, forward, aa] using (sharedRise rules ab).mp aa i j lt
    · simpa [before, forward, aa] using falls ord (mt (sharedRise rules ab).mpr aa) i j lt

end GroupOptimization.DeltaModularIP.Shared.Rails

/-! # Centering both lists by three row corrections -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Rails

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

def transform (rev : Bool) (i : Fin m) := if rev then i.rev else i

def sampleRow {P : J → Bits (Rim n)} (p : Pattern P h m) (rev : Bool) (i : Fin m) :=
  p.row (transform rev i)

def sampleCol {P : J → Bits (Rim n)} (p : Pattern P h m) (rev : Bool) (i : Fin m) :=
  ends p.gaps (transform rev i)

def eraser {P : J → Bits (Rim n)} (p : Pattern P h m) (rev : Bool) :=
  if rev then p.low else p.high

def firstTail {P : J → Bits (Rim n)} (p : Pattern P h m) :=
  p.first.below - p.first.above

structure Centered {P : J → Bits (Rim n)} (p : Pattern P h m) (rev : Bool)
    (Q : J → Bits (Rim n)) : Prop where
  first : board Q p.first.row p.first.col 0 Laminar.triple (firstTail p)
  second : board Q (single (sampleRow p rev)) (sampleCol p rev) 0
    (fun _ ↦ p.diag - eraser p rev) (fun _ ↦ p.low - p.high)
  vertical : ∀ i j a b, Q (p.first.row i a) (ends p.gaps j b) = 0
  horizontal : ∀ i j a, Q (p.row i) (p.first.col j a) = 0

end GroupOptimization.DeltaModularIP.Shared.Rails

end

/-! # Three common row corrections for the ordered lists -/

namespace GroupOptimization.DeltaModularIP.Shared.Rails

open Function Relations PairRepair SquareTest Records Module
open scoped Classical

variable {I J K : Type} {n h m : ℕ} {P : J → Bits (Rim n)}

private theorem patch (f : Fin m → I → J) (v : I → K) (base : J → K)
    (consistent : ∀ i j a b, f i a = f j b → v a = v b) :
    ∃ w : J → K, (∀ i a, w (f i a) = v a) ∧ ∀ j, (∀ i a, f i a ≠ j) → w j = base j := by
  let w (j : J) := if hj : j ∈ Set.range (uncurry f) then v hj.choose.2 else base j
  refine ⟨w, ?_, ?_⟩
  · intro i a
    have hj : f i a ∈ Set.range (uncurry f) := ⟨(i,a),rfl⟩
    simp only [w,dite_eq_left hj]
    exact consistent hj.choose.1 i _ _ hj.choose_spec
  · intro j outside
    have no : j ∉ Set.range (uncurry f) := by
      rintro ⟨⟨i,a⟩,eq⟩
      exact outside i a eq
    simp [w,no]

private theorem eraser_eq (p : Pattern P h m) (rev : Bool) (large : 2 ≤ m)
    (i j : Fin m) (a b : Arm) (eq : ends p.gaps i a = ends p.gaps j b) :
    eraser p rev a = eraser p rev b := by
  have same : i = j := by
    rcases lt_trichotomy i j with lt | same | gt
    · exact (p.ordered.apart i j lt a b eq).elim
    · exact same
    · exact (p.ordered.apart j i gt b a eq.symm).elim
  subst j
  have agree (k) : ends p.gaps k a = ends p.gaps k b := by
    apply le_antisymm
    · exact le_of_not_gt fun lt ↦ ((p.ordered.atOne k i b a).mp lt).ne eq.symm
    · exact le_of_not_gt fun lt ↦ ((p.ordered.atOne k i a b).mp lt).ne eq
  let u : Fin m := ⟨0,by omega⟩
  let v : Fin m := ⟨1,by omega⟩
  have test := p.constant.2 u v Nat.zero_lt_one
  cases rev
  · change p.high a = p.high b
    have read := congrFun test.1 ()
    rw [← read]
    exact congrArg (P (p.row u)) (agree v)
  · change p.low a = p.low b
    have read := congrFun test.2 ()
    rw [← read]
    exact congrArg (P (p.row v)) (agree u)

private theorem corrections (p : Pattern P h m) (rev : Bool) (large : 2 ≤ m) :
    ∃ w : Option Bool → Bits (Rim n),
      (∀ a j b, w (some a) (p.first.col j b) = p.first.above a b) ∧
      (∀ i a j b, w (some a) (ends p.gaps j b) = P (p.first.row i a) (ends p.gaps j b)) ∧
      (∀ j b, w none (ends p.gaps j b) = eraser p rev b) ∧
      (∀ i j a, w none (p.first.col j a) = P (p.row i) (p.first.col j a)) := by
  let u : Fin m := ⟨0,by omega⟩
  have first (a : Bool) := patch p.first.col (p.first.above a) (P (p.first.row u a))
    (fun i j b c eq ↦ congrArg (p.first.above a) (congrArg Prod.snd
      (p.first.cols (a₁ := (i,b)) (a₂ := (j,c)) eq)))
  choose w onFirst offFirst using first
  obtain ⟨z,onSecond,offSecond⟩ := patch (ends p.gaps) (eraser p rev) (P (p.row u))
    (eraser_eq p rev large)
  refine ⟨fun t ↦ t.elim z w, onFirst, ?_, onSecond, ?_⟩
  · intro i a j b
    exact (offFirst a _ fun k c ↦ (p.separate k j k j c b).1).trans
      (congrFun (congrFun (p.vertical u j i j) a) b)
  · intro i j a
    exact (offSecond _ fun k b ↦ (p.separate j k j k a b).1.symm).trans
      (congrFun (congrFun (p.horizontal u j i j) ()) a)

private theorem edit_rows (P : J → Bits (Rim n)) (w : Option Bool → Bits (Rim n))
    (tag : J → Option Bool) : Laminar.edit P (P - w ∘ tag) Set.univ 3 := by
  have sub : rows (P - (P - w ∘ tag)) Set.univ ≤ Submodule.span (ZMod 2) (Set.range w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,_,rfl⟩
    rw [sub_sub_cancel]
    exact Submodule.subset_span ⟨tag j,rfl⟩
  refine (Submodule.finrank_mono sub).trans ((finrank_span_le_ncard _ (Set.toFinite _)).trans ?_)
  rw [← Set.image_univ]
  exact le_trans Set.ncard_image_le (by simp [Set.ncard_univ])

theorem center :
    open Finset Matrix Binary Cap Saturation in
    open Block CyclicTest in
    ∀ {J : Type} [Fintype J] {n h m : ℕ} {P : J → Bits (Rim n)} (p : Pattern P h m)
      (rev : Bool), 2 ≤ m → ∃ Q, Centered p rev Q ∧ Laminar.edit P Q Set.univ 3 := by
  intro J _ n h m P p rev large
  obtain ⟨w, first, vertical, second, horizontal⟩ := corrections p rev large
  obtain ⟨tag,onFirst,offFirst⟩ := patch p.first.row some (fun _ ↦ none)
    (fun i j a b eq ↦ congrArg some (congrArg Prod.snd
      (p.first.rows (a₁ := (i,a)) (a₂ := (j,b)) eq)))
  let Q := P - w ∘ tag
  have onSecond (i) : tag (p.row i) = none := offFirst _ fun j a ↦ p.outside j i a
  refine ⟨Q,?_, edit_rows P w tag⟩
  constructor
  · constructor
    · intro i
      funext a b
      simp [block,Q,onFirst,first,p.first.diag]
    · intro i j lt
      constructor
      · funext a b
        simp [block,Q,onFirst,first,p.first.upper i j lt]
      · funext a b
        simp [block,Q,onFirst,first,p.first.lower i j lt,firstTail]
  · have read (i j : Fin m) (a : Arm) : Q (p.row i) (ends p.gaps j a) =
        P (p.row i) (ends p.gaps j a) - eraser p rev a := by
      simp [Q,onSecond,second]
    constructor
    · intro i
      funext _ a
      exact (read _ _ _).trans (congrArg (· - eraser p rev a)
        (congrFun (congrFun (p.constant.1 (transform rev i)) ()) a))
    · intro i j lt
      cases rev
      · have test := p.constant.2 i j lt
        constructor
        · funext _ a
          exact (read i j a).trans ((congrArg (· - p.high a)
            (congrFun (congrFun test.1 ()) a)).trans (sub_self _))
        · funext _ a
          exact (read j i a).trans (congrArg (· - p.high a) (congrFun (congrFun test.2 ()) a))
      · have test := p.constant.2 j.rev i.rev (by simp [lt])
        constructor
        · funext _ a
          exact (read i.rev j.rev a).trans ((congrArg (· - p.low a)
            (congrFun (congrFun test.2 ()) a)).trans (sub_self _))
        · funext _ a
          exact (read j.rev i.rev a).trans ((congrArg (· - p.low a)
            (congrFun (congrFun test.1 ()) a)).trans
              ((by decide : ∀ x y : ZMod 2, x-y = y-x) _ _))
  · intro i j a b
    simp [Q,onFirst,vertical i]
  · intro i j a
    simp [Q,onSecond,horizontal i]

end GroupOptimization.DeltaModularIP.Shared.Rails
