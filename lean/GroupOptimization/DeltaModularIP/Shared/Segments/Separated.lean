import GroupOptimization.DeltaModularIP.Shared.PairDual.Count

/-! # Two readings of each site as one segment of an ordered track -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Segments

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates PairDual Track

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def switches (p : Fin (n+1) → Fin k) (v : Label n → ℕ) (a : Fin k) (x : ℕ) :=
  (∃ i : Label n, p i.1 = a ∧ v i < x) ∧ ∃ i : Label n, p i.1 = a ∧ x ≤ v i

def separate (v : Label n → ℕ) (i j : Fin (n+1)) :=
  (∀ b c, v (i,b) < v (j,c)) ∨ ∀ b c, v (j,b) < v (i,c)

structure Layout (P : Road n S T) (k : ℕ) where
  place : Fin (n+1) → Fin k
  pos : Label n → ℕ
  gap : Fin k → Fin n → ℕ
  base : Fin k → Fin n → ZMod 2
  distinct : ∀ i, pos (i,false) ≠ pos (i,true)
  disjoint : ∀ i j, i ≠ j → place i = place j → separate pos i j
  read : ∀ i j, row P i j = base (place i.1) j ↔ pos i < gap (place i.1) j
  agree : ∀ a b, aligned (gap a) (gap b)
    {j | switches place pos a (gap a j) ∧ switches place pos b (gap b j)}

end GroupOptimization.DeltaModularIP.Shared.Segments

end

/-! # A table with early and late copies of all links -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Segments

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates PairDual Track

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def rounds (P : Road n S T) (r : ℕ) :
    Chart (Fin (n+1) × Fin r) (Fin n × Fin (r+1)) S T :=
  table P Prod.fst Prod.fst (fun i ↦ 2*(i.2.val : ℤ)+1) (fun j ↦ 2*(j.2.val : ℤ))

def side (u v : Fin r) (i : Label n) := (i.1,if i.2 then v else u)

end GroupOptimization.DeltaModularIP.Shared.Segments

end

/-! # Repeated site assignments and the three column times -/

namespace GroupOptimization.DeltaModularIP.Shared.Segments

open Timed PairDual

theorem common :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Signal Mates Track in
    ∀ {K : Type} [Fintype K] {n k : ℕ}, Fintype.card K ≤ k →
      ∀ f : Fin (n+1) × Fin (k^(n+1)+1) → K, ∃ u v, u < v ∧
        ∀ i, f (i,u) = f (i,v) := by
  intro K _ n k small f
  let assignment (u : Fin (k^(n+1)+1)) (i : Fin (n+1)) := f (i,u)
  have bound : Fintype.card (Fin (n+1) → K) < Fintype.card (Fin (k^(n+1)+1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_left small _)
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt assignment bound
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨u,v,lt,congrFun eq⟩
  exact ⟨v,u,gt,congrFun eq.symm⟩

theorem earlyLate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Signal Mates Track in
    ∀ {n r : ℕ} {S T : Type} (P : Road n S T) (u v : Fin r), u < v →
      (∀ i j, (rounds P r).entry (side u v i) (j,v.castSucc) = row P i j) ∧
      (∀ i j, (rounds P r).entry i (j,0) = P.base i.1 j + P.jump i.1 j) ∧
      (∀ i j, (rounds P r).entry i (j,Fin.last r) = P.base i.1 j) := by
  intro n r S T P u v lt
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,b⟩ j
    have test : decide (2*(v.val : ℤ) ≤ 2*((if b then v else u).val : ℤ) + 1) = b := by
      cases b <;> simp
      omega
    exact congrArg (reading P i j) test
  · intro i j
    have test : 2*(0 : ℤ) ≤ 2*(i.2.val : ℤ) + 1 := by omega
    simp only [rounds, table, Fin.val_zero, Nat.cast_zero, reading, decide_eq_true test,
      ite_true]
  · intro i j
    have test : ¬2*(r : ℤ) ≤ 2*(i.2.val : ℤ) + 1 := by omega
    simp only [rounds, table, Fin.val_last, reading, decide_eq_false test,
      Bool.false_eq_true, ite_false]

end GroupOptimization.DeltaModularIP.Shared.Segments

/-! # Selecting one segment from each parity class -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Segments

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates PairDual Track

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def parity (i : Fin (n+1)) : Fin 2 := ⟨i.val % 2,by omega⟩

end GroupOptimization.DeltaModularIP.Shared.Segments

end

/-! # Selecting a layout on the parity refinement of common tracks -/

namespace GroupOptimization.DeltaModularIP.Shared.Segments

open Signal Track Function

theorem selectOf (early : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Mates PairDual in
    ∀ {n r : ℕ} {S T : Type} (P : Road n S T) (u v : Fin r), u < v →
      (∀ i j, (rounds P r).entry (side u v i) (j,v.castSucc) = row P i j) ∧
      (∀ i j, (rounds P r).entry i (j,0) = P.base i.1 j + P.jump i.1 j) ∧
      (∀ i j, (rounds P r).entry i (j,Fin.last r) = P.base i.1 j))) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Mates PairDual in
    ∀ {n r d k : ℕ} {S T K : Type} {P : Road n S T}
      (L : Plan (rounds P r) K d) (u v : Fin r) (_e : K × Fin 2 ↪ Fin k), u < v →
      (∀ i, L.place (i,u) = L.place (i,v)) → compatible L →
      (∀ i j, i ≠ j → parity i = parity j → L.place (i,u) = L.place (j,u) →
        separate (fun x ↦ (L.pos (side u v x)).val) i j) →
      Nonempty (Layout P k) := by
  intro n r d k S T K P L u v e uv same comp sep
  let place (i : Fin (n+1)) := e (L.place (i,u),parity i)
  let pos (i : Label n) := (L.pos (side u v i)).val
  let owner : Fin k → K := extend e Prod.fst (fun _ ↦ L.place (0,u))
  let col (j : Fin n) := (j,v.castSucc)
  let gap (a : Fin k) (j : Fin n) := (L.gap (owner a) (col j)).val
  let base (a : Fin k) (j : Fin n) := L.base (owner a) (col j)
  have atPlace (i : Label n) : L.place (side u v i) = owner (place i.1) := by
    unfold owner place
    rw [e.injective.extend_apply]
    rcases i with ⟨i,_|_⟩
    · rfl
    exact (same i).symm
  have hit (a : Fin k) (j : Fin n) (h : switches place pos a (gap a j)) :
      contacts L (owner a) (col j) := by
    obtain ⟨⟨i,hi,lt⟩,⟨l,hl,le⟩⟩ := h
    exact ⟨⟨side u v i,(atPlace i).trans (congrArg owner hi),lt⟩,
      ⟨side u v l,(atPlace l).trans (congrArg owner hl),le⟩⟩
  refine ⟨⟨place,pos,gap,base,?_,?_,?_,?_⟩⟩
  · intro i eq
    exact uv.ne (congrArg Prod.snd (L.distinct (i,u) (i,v) (same i) (Fin.ext eq)))
  · intro i j ne eq
    obtain ⟨pl,par⟩ := Prod.mk.inj (e.injective eq)
    exact sep i j ne par pl
  · intro i j
    rw [← (early P u v uv).1 i j]
    exact L.read _ _ (col j) (atPlace i)
  intro a b
  rcases comp (owner a) (owner b) with inc | dec
  · left
    intro i hi j hj lt
    exact inc (col i) ⟨hit a i hi.1,hit b i hi.2⟩
      (col j) ⟨hit a j hj.1,hit b j hj.2⟩ lt
  right
  intro i hi j hj lt
  exact dec (col i) ⟨hit a i hi.1,hit b i hi.2⟩
    (col j) ⟨hit a j hj.1,hit b j hj.2⟩ lt

end GroupOptimization.DeltaModularIP.Shared.Segments

namespace GroupOptimization.DeltaModularIP.Shared.Segments

open Border Timed Signal Track

theorem uniqueLink :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Mates PairDual in
    ∀ {n : ℕ} {S T : Type} (P : Road n S T), path P → ∀ i j : Fin (n+1),
      i ≠ j → i.val % 2 = j.val % 2 → ∃ e, P.jump i e = 1 ∧ P.jump j e = 0 := by
  intro n S T P hp i j ne parityEq
  have incident : ∃ e : Fin n, i = e.castSucc ∨ i = e.succ := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨⟨i.val, by omega⟩, .inl rfl⟩
    · exact ⟨⟨i.val-1, by omega⟩, .inr (Fin.ext (by simp only [Fin.val_succ]; omega))⟩
  obtain ⟨e, here⟩ := incident
  have away : ¬(j = e.castSucc ∨ j = e.succ) := by
    rintro (rfl | rfl) <;> rcases here with rfl | rfl <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at parityEq <;> omega
  exact ⟨e, (hp i e).trans (ite_eq_left here), (hp j e).trans (ite_eq_right away)⟩

theorem between :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Mates PairDual in
    ∀ {R C S T K : Type} {A : Chart R C S T} {d : ℕ}
      (L : Plan A K d) (a b c : R) (j : C), L.place a = L.place b → L.place a = L.place c →
      L.pos a ≤ L.pos b → L.pos b ≤ L.pos c →
      A.entry a j = A.entry c j → A.entry a j = A.entry b j := by
  intro R C S T K A d L a b c j ab ac low high eq
  have check := L.read (L.place a) b j ab.symm
  by_cases h : A.entry a j = L.base (L.place a) j
  · have right := (L.read _ c j ac.symm).mp (eq.symm.trans h)
    exact h.trans (check.mpr (high.trans_lt right)).symm
  have other : A.entry b j ≠ L.base (L.place a) j :=
    fun hb ↦ h ((L.read _ a j rfl).mpr (low.trans_lt (check.mp hb)))
  exact (show ∀ x y z : ZMod 2, x ≠ z → y ≠ z → x = y by decide) _ _ _ h other

theorem separatedOf (early : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Mates PairDual in
    ∀ {n r : ℕ} {S T : Type} (P : Road n S T) (u v : Fin r), u < v →
      (∀ i j, (rounds P r).entry (side u v i) (j,v.castSucc) = row P i j) ∧
      (∀ i j, (rounds P r).entry i (j,0) = P.base i.1 j + P.jump i.1 j) ∧
      (∀ i j, (rounds P r).entry i (j,Fin.last r) = P.base i.1 j))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Mates PairDual in
    ∀ {n r d : ℕ} {S T K : Type} {P : Road n S T}
      (L : Plan (rounds P r) K d) (u v : Fin r), path P → u < v →
      (∀ i, L.place (i,u) = L.place (i,v)) →
      ∀ i j, i ≠ j → parity i = parity j → L.place (i,u) = L.place (j,u) →
        separate (fun x ↦ (L.pos (side u v x)).val) i j := by
  intro n r d S T K P L u v hp uv same
  obtain ⟨_, start, stop⟩ := early P u v uv
  let pos (i : Fin (n+1)) (b : Bool) := L.pos (side u v (i,b))
  have place (i : Fin (n+1)) (b : Bool) : L.place (side u v (i,b)) = L.place (i,u) := by
    cases b
    · rfl
    · exact (same i).symm
  have exclude (i j : Fin (n+1)) (ne : i ≠ j) (par : parity i = parity j)
      (track : L.place (i,u) = L.place (j,u)) (a b c : Bool)
      (lo : pos i a ≤ pos j b) (hi : pos j b ≤ pos i c) : False := by
    obtain ⟨e, one, zero⟩ := uniqueLink P hp i j ne (congrArg Fin.val par)
    have test (q) := between L (side u v (i,a)) (side u v (j,b)) (side u v (i,c)) q
      ((place i a).trans (track.trans (place j b).symm))
      ((place i a).trans (place i c).symm) lo hi
    have atStart := test (e, 0)
    have atStop := test (e, Fin.last r)
    simp only [start, side, one, zero, add_zero, true_implies] at atStart
    simp only [stop, side, true_implies] at atStop
    rw [atStop] at atStart
    exact one_ne_zero (add_left_cancel (atStart.trans (add_zero _).symm))
  have ordered (i j : Fin (n+1)) (ne : i ≠ j) (par : parity i = parity j)
      (track : L.place (i,u) = L.place (j,u)) (le : pos i false ≤ pos j false) :
      ∀ b c, pos i b < pos j c := by
    intro b c
    have lt : pos i false < pos j c := lt_of_not_ge fun rev ↦
      exclude j i ne.symm par.symm track.symm c false false rev le
    exact lt_of_not_ge fun rev ↦ exclude i j ne par track false c b lt.le rev
  intro i j ne par track
  exact (le_total (pos i false) (pos j false)).imp (ordered i j ne par track)
    (ordered j i ne.symm par.symm track.symm)

end GroupOptimization.DeltaModularIP.Shared.Segments
