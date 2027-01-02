import GroupOptimization.DeltaModularIP.Shared.Signal.Route
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Order.WellFoundedSet

/-! # Matchings of path terminals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

structure Matching (n : ℕ) where
  mate : Label n → Label n
  twice : Involutive mate
  diff : ∀ i, mate i ≠ i

def index (i : Label n) := if i.2 then n+1+i.1.val else i.1.val

def primary (M : Matching n) (i : Label n) := index i < index (M.mate i)

abbrev First (M : Matching n) := {i // primary M i}

def adjacent (i j : Label n) :=
  i.2 = j.2 ∧ (i.1.val + 1 = j.1.val ∨ j.1.val + 1 = i.1.val)

def breaks (M : Matching n) : Set (Fin n × Bool) :=
  {e | ¬adjacent (M.mate (e.1.castSucc,e.2)) (M.mate (e.1.succ,e.2))}

def discrepancies [Fintype T] (P : Road n S T) (M : Matching n) :=
  Set.range (fun x i ↦ ends P x 0 i + ends P x 0 (M.mate i))

def home (M : Matching n) (i : Label n) := if primary M i then i else M.mate i

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Ordering the terminals and choosing one end of each matched pair -/

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Signal Function
open scoped Classical

theorem coordinates :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border Timed in
    ∀ {n : ℕ}, Injective (index (n := n)) ∧ (∀ i : Label n, index i < 2*(n+1)) ∧
      (∀ (i j : Fin (n+1)) (b : Bool), index (i,b) < index (j,b) ↔ i < j) ∧
      (∀ i j : Label n, adjacent i j → index i + 1 = index j ∨ index j + 1 = index i) := by
  intro n
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ eq
    cases b <;> cases c <;> simp [index] at eq ⊢ <;> omega
  · rintro ⟨i,b⟩
    cases b <;> simp [index] <;> omega
  · intro i j b
    cases b <;> simp [index]
  rintro ⟨i,b⟩ ⟨j,c⟩ ⟨same,step⟩
  change b = c at same
  subst c
  cases b <;> simp [index] at step ⊢ <;> omega

private theorem flip {n : ℕ} (M : Matching n) (i : Label n) :
    primary M (M.mate i) ↔ ¬primary M i := by
  have ne : index (M.mate i) ≠ index i := coordinates.1.ne (M.diff i)
  unfold primary
  rw [M.twice i]
  omega

theorem homeSpec :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border Timed in
    ∀ {n : ℕ} (M : Matching n) (i : Label n),
      primary M (home M i) ∧ home M (M.mate i) = home M i ∧
      (home M i = i ↔ primary M i) := by
  intro n M i
  by_cases h : primary M i
  · simp [home, flip M i, h, M.twice i]
  simp [home, flip M i, h, M.diff i]

theorem firstSide :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations Border Timed in
    ∀ {n : ℕ} (M : Matching n), (∀ i, primary M (M.mate i) ↔ ¬primary M i) ∧
      Fintype.card (First M) = n+1 := by
  intro n M
  refine ⟨flip M,?_⟩
  let f : First M × Bool → Label n := fun p ↦ if p.2 then p.1.val else M.mate p.1.val
  let g : Label n → First M × Bool :=
    fun i ↦ (⟨home M i,(homeSpec M i).1⟩,decide (primary M i))
  have left : LeftInverse g f := by
    rintro ⟨⟨i,h⟩,b⟩
    cases b <;> simp [g,f,home,h,flip M i,M.twice i]
  have right : RightInverse g f := by
    intro i
    by_cases h : primary M i <;> simp [g,f,home,h,M.twice i]
  have card := Fintype.card_congr (show First M × Bool ≃ Label n from ⟨f,g,left,right⟩)
  simp only [Label,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at card
  omega

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Orienting the mate map on intervals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def oriented (b : Bool) (x y : ℕ) := if b then x < y else y < x

def follows (M : Matching n) (u v : Label n) :=
  u.2 = v.2 ∧ u.1 ≤ v.1 ∧ ∀ i : Fin n, u.1 ≤ i.castSucc → i.succ ≤ v.1 →
    adjacent (M.mate (i.castSucc,u.2)) (M.mate (i.succ,u.2))

def heading (M : Matching n) (u : Label n) : Bool :=
  decide (∃ i : Fin n, u.1 = i.castSucc ∧ index (M.mate u) < index (M.mate (i.succ,u.2)))

end GroupOptimization.DeltaModularIP.Shared.Mates

end

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Function

theorem noBacktrack :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal in
    ∀ {n : ℕ} (v : Fin (n+1) → ℕ), Injective v →
      ∀ a b : Fin (n+1), a < b →
      (∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b →
        v i.castSucc + 1 = v i.succ ∨ v i.succ + 1 = v i.castSucc) →
      (v a + b.val = v b + a.val ∧
        ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b → v i.castSucc < v i.succ) ∨
      (v a + a.val = v b + b.val ∧
        ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b → v i.succ < v i.castSucc) := by
  intro n v inj a b
  induction b using Fin.induction with
  | zero => exact fun lt ↦ (Fin.zero_le a).not_gt lt |>.elim
  | succ j ih =>
    intro lt adj
    have le : a ≤ j.castSucc := Nat.le_of_lt_succ lt
    have step := adj j le le_rfl
    have cases' (i : Fin n) (hi : i.succ ≤ j.succ) : i.succ ≤ j.castSucc ∨ i = j := by
      rcases (Fin.succ_le_succ_iff.mp hi).lt_or_eq with h | h
      · exact .inl h
      · exact .inr h
    rcases le.eq_or_lt with rfl | strict
    · have only (i : Fin n) (lo : j.castSucc ≤ i.castSucc) (hi : i.succ ≤ j.succ) : i = j :=
        le_antisymm (Fin.succ_le_succ_iff.mp hi) (Fin.castSucc_le_castSucc_iff.mp lo)
      rcases step with up | down
      · left
        refine ⟨by simp only [Fin.val_castSucc, Fin.val_succ]; omega, ?_⟩
        intro i lo hi
        rw [only i lo hi]
        omega
      · right
        refine ⟨by simp only [Fin.val_castSucc, Fin.val_succ]; omega, ?_⟩
        intro i lo hi
        rw [only i lo hi]
        omega
    have prev := ih strict (fun i lo hi ↦ adj i lo (hi.trans Fin.castSucc_lt_succ.le))
    have sj : a.val < j.val := strict
    let l : Fin n := ⟨j.val-1, by omega⟩
    have pred : l.succ = j.castSucc := Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, l]; omega)
    have lo : a ≤ l.castSucc := by simp only [Fin.le_def, Fin.val_castSucc, l]; omega
    have hi : l.succ ≤ j.castSucc := pred.le
    have diff : v l.castSucc ≠ v j.succ :=
      inj.ne (lt_trans Fin.castSucc_lt_succ (pred.trans_lt Fin.castSucc_lt_succ)).ne
    have before := adj l lo (hi.trans Fin.castSucc_lt_succ.le)
    rw [pred] at before
    rcases prev with ⟨eq, inc⟩ | ⟨eq, dec⟩
    · have pos := inc l lo hi
      rw [pred] at pos
      have up : v j.castSucc + 1 = v j.succ := by omega
      left
      refine ⟨by simp only [Fin.val_castSucc, Fin.val_succ] at eq ⊢; omega, ?_⟩
      intro i li ri
      rcases cases' i ri with old | rfl
      · exact inc i li old
      · omega
    · have neg := dec l lo hi
      rw [pred] at neg
      have down : v j.succ + 1 = v j.castSucc := by omega
      right
      refine ⟨by simp only [Fin.val_castSucc, Fin.val_succ] at eq ⊢; omega, ?_⟩
      intro i li ri
      rcases cases' i ri with old | rfl
      · exact dec i li old
      · omega

private theorem head_iff {n : ℕ} (M : Matching n) (s : Bool) (i : Fin n) :
    heading M (i.castSucc, s) = true ↔
      index (M.mate (i.castSucc, s)) < index (M.mate (i.succ, s)) := by
  rw [heading, decide_eq_true_eq]
  constructor
  · rintro ⟨j, eq, lt⟩
    obtain rfl := Fin.castSucc_injective _ eq
    exact lt
  · exact fun lt ↦ ⟨i, rfl, lt⟩

private theorem interval (coords : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal in
    ∀ {n : ℕ}, Injective (index (n := n)) ∧ (∀ i : Label n, index i < 2*(n+1)) ∧
      (∀ (i j : Fin (n+1)) (b : Bool), index (i,b) < index (j,b) ↔ i < j) ∧
      (∀ i j : Label n, adjacent i j → index i + 1 = index j ∨ index j + 1 = index i))) {n : ℕ} (M : Matching n) (s : Bool)
    (a b : Fin (n+1)) (lt : a < b) (run : follows M (a,s) (b,s)) :
    index (M.mate (b,s)) + a.val ≤ index (M.mate (a,s)) + b.val ∧
    ∀ i, a ≤ i → i < b → (heading M (i,s) = true ↔
      index (M.mate (a,s)) < index (M.mate (b,s))) := by
  let v (i : Fin (n+1)) := index (M.mate (i,s))
  have inj : Injective v := fun _ _ eq ↦
    congrArg Prod.fst (M.twice.injective (coords.1 eq))
  have adj (i : Fin n) (lo : a ≤ i.castSucc) (hi : i.succ ≤ b) :=
    coords.2.2.2 _ _ (run.2.2 i lo hi)
  have dir := noBacktrack v inj a b lt adj
  change v b + a.val ≤ v a + b.val ∧ ∀ i, a ≤ i → i < b →
    (heading M (i,s) = true ↔ v a < v b)
  constructor
  · rcases dir with ⟨eq, _⟩ | ⟨eq, _⟩ <;> omega
  intro i lo hi
  let j : Fin n := ⟨i.val, by omega⟩
  have next : j.succ ≤ b := hi
  rw [show i = j.castSucc from rfl, head_iff]
  change v j.castSucc < v j.succ ↔ v a < v b
  rcases dir with ⟨eq, inc⟩ | ⟨eq, dec⟩
  · exact iff_of_true (inc j lo next) (by omega)
  · exact iff_of_false (dec j lo next).not_gt (by omega)

theorem followsOrder_of_index (coords : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal in
    ∀ {n : ℕ}, Injective (index (n := n)) ∧ (∀ i : Label n, index i < 2*(n+1)) ∧
      (∀ (i j : Fin (n+1)) (b : Bool), index (i,b) < index (j,b) ↔ i < j) ∧
      (∀ i j : Label n, adjacent i j → index i + 1 = index j ∨ index j + 1 = index i))) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal in
    ∀ {n : ℕ} (M : Matching n) (u v : Label n), follows M u v →
      (primary M v → primary M u) ∧
      (index u < index v → oriented (heading M u) (index (M.mate u)) (index (M.mate v))) ∧
      (∀ w, follows M v w → index v < index w → heading M v = heading M u) := by
  rintro n M ⟨a, s⟩ ⟨b, t⟩ run
  have same : s = t := run.1
  subst t
  rcases (show a ≤ b from run.2.1).eq_or_lt with rfl | lt
  · exact ⟨id, fun bad ↦ (lt_irrefl _ bad).elim, fun _ _ _ ↦ rfl⟩
  obtain ⟨bound, head⟩ := interval coords M s a b lt run
  refine ⟨?_, ?_, ?_⟩
  · unfold primary
    have shift : index (a,s) + b.val = index (b,s) + a.val := by
      cases s <;> simp [index] <;> omega
    omega
  · intro _
    have ne : index (M.mate (a,s)) ≠ index (M.mate (b,s)) := fun eq ↦
      lt.ne (congrArg Prod.fst (M.twice.injective (coords.1 eq)))
    unfold oriented
    split
    · exact (head a le_rfl lt).mp (by assumption)
    · exact lt_of_le_of_ne (le_of_not_gt (mt (head a le_rfl lt).mpr (by assumption))) ne.symm
  · rintro ⟨c, t⟩ tail later
    have st : s = t := tail.1
    subst t
    have bc : b < c := (coords.2.2.1 b c s).mp later
    have full : follows M (a,s) (c,s) := by
      refine ⟨rfl, (lt.trans bc).le, ?_⟩
      intro i lo hi
      rcases le_or_gt b i.castSucc with le | gt
      · exact tail.2.2 i le hi
      · exact run.2.2 i lo gt
    have all := (interval coords M s a c (lt.trans bc) full).2
    exact Bool.eq_iff_iff.mpr ((all b lt.le bc).trans (all a le_rfl (lt.trans bc)).symm)

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Splitting a matching at broken adjacencies -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def earlier (M : Matching n) (u : Label n) :=
  {e ∈ breaks M | index (e.1.castSucc,e.2) < index u}

def sectionNo (M : Matching n) (u : Label n) :=
  (earlier M u).ncard + if u.2 then 1 else 0

def piece (M : Matching n) (u : Label n) :=
  2 * sectionNo M u + if primary M u then 0 else 1

structure Blocks (M : Matching n) (b : ℕ) where
  key : Label n → Fin b
  sign : Fin b → Bool
  mono : ∀ u v, index u < index v → key u ≤ key v
  same : ∀ u v, key u = key v → u.2 = v.2 ∧ (primary M u ↔ primary M v)
  order : ∀ u v, key u = key v → index u < index v →
    oriented (sign (key u)) (index (M.mate u)) (index (M.mate v))

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Ordering matching labels by section and primary status -/

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Signal

theorem sections_of_index (coords : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {n : ℕ}, Injective (index (n := n)) ∧ (∀ i : Label n, index i < 2*(n+1)) ∧
      (∀ (i j : Fin (n+1)) (b : Bool), index (i,b) < index (j,b) ↔ i < j) ∧
      (∀ i j : Label n, adjacent i j → index i + 1 = index j ∨ index j + 1 = index i))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {n : ℕ} (M : Matching n) (u v : Label n),
      sectionNo M u < (breaks M).ncard + 2 ∧
        (index u ≤ index v → sectionNo M u ≤ sectionNo M v ∧
          (sectionNo M u = sectionNo M v → follows M u v)) := by
  rintro n M ⟨a,c⟩ ⟨b,d⟩
  constructor
  · have h : earlier M (a,c) ⊆ breaks M := fun _ he ↦ he.1
    have := Set.ncard_le_ncard h
    unfold sectionNo
    split <;> omega
  intro le
  have sub : earlier M (a,c) ⊆ earlier M (b,d) :=
    fun _ he ↦ ⟨he.1,he.2.trans_le le⟩
  have count := Set.ncard_le_ncard sub
  have side : (if c then 1 else 0 : ℕ) ≤ (if d then 1 else 0 : ℕ) := by
    cases c <;> cases d <;> simp [index] at le ⊢
    omega
  refine ⟨Nat.add_le_add count side, ?_⟩
  intro eq
  simp only [sectionNo] at eq
  have cd : c = d := by
    cases c <;> cases d <;> simp at eq side ⊢
    omega
  subst d
  have same := Set.eq_of_subset_of_ncard_le sub (by omega)
  have cmp := (coords (n := n)).2.2.1
  refine ⟨rfl, le_of_not_gt (fun h ↦ le.not_gt ((cmp b a c).mpr h)), ?_⟩
  intro i lo hi
  by_contra bad
  have mem : (i,c) ∈ earlier M (b,c) :=
    ⟨bad,(cmp _ _ c).mpr (Fin.castSucc_lt_succ.trans_le hi)⟩
  rw [← same] at mem
  exact lo.not_gt ((cmp i.castSucc a c).mp mem.2)

theorem pieces_of_sections (sec : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {n : ℕ} (M : Matching n) (u v : Label n),
      sectionNo M u < (breaks M).ncard + 2 ∧
        (index u ≤ index v → sectionNo M u ≤ sectionNo M v ∧
          (sectionNo M u = sectionNo M v → follows M u v)))) (follow : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {n : ℕ} (M : Matching n) (u v : Label n), follows M u v →
      (primary M v → primary M u) ∧
      (index u < index v → oriented (heading M u) (index (M.mate u)) (index (M.mate v))) ∧
      (∀ w, follows M v w → index v < index w → heading M v = heading M u))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {n k : ℕ} (M : Matching n), (breaks M).ncard ≤ k →
      ∃ B : Blocks M (2 * (k+2)), ∀ u, (B.key u).val = piece M u := by
  intro n k M small
  let key (u : Label n) : Fin (2 * (k+2)) :=
    ⟨piece M u, by
      have := (sec M u u).1
      unfold piece
      split <;> omega⟩
  have parts (u v : Label n) (eq : key u = key v) :
      sectionNo M u = sectionNo M v ∧ (primary M u ↔ primary M v) := by
    have h : piece M u = piece M v := congrArg Fin.val eq
    by_cases hu : primary M u <;> by_cases hv : primary M v <;>
      simp [piece,hu,hv] at h ⊢ <;> omega
  have travel (u v : Label n) (eq : key u = key v) (le : index u ≤ index v) :
      follows M u v := ((sec M u v).2 le).2 (parts u v eq).1
  have chooseSign (i : Fin (2 * (k+2))) : ∃ s : Bool, ∀ u v, key u = i → key v = i →
      index u < index v → s = heading M u := by
    let members := {u | key u = i}
    by_cases ne : members.Nonempty
    · obtain ⟨w,hw,least⟩ := Set.exists_min_image members index members.toFinite ne
      refine ⟨heading M w, ?_⟩
      intro u v hu hv lt
      have left := travel w u (Eq.trans hw hu.symm) (least u hu)
      have right := travel u v (hu.trans hv.symm) lt.le
      exact ((follow M w u left).2.2 v right lt).symm
    exact ⟨false, fun u _ hu _ _ ↦ (ne ⟨u,hu⟩).elim⟩
  choose sign hsign using chooseSign
  refine ⟨⟨key,sign,?_,?_,?_⟩, fun _ ↦ rfl⟩
  · intro u v lt
    change piece M u ≤ piece M v
    obtain ⟨le, step⟩ := (sec M u v).2 lt.le
    unfold piece
    rcases le.eq_or_lt with eq | less
    · rw [eq]
      by_cases hv : primary M v
      · rw [ite_eq_left hv, ite_eq_left ((follow M _ _ (step eq)).1 hv)]
      rw [ite_eq_right hv]
      split <;> omega
    split <;> split <;> omega
  · intro u v eq
    refine ⟨?_, (parts u v eq).2⟩
    rcases le_total (index u) (index v) with le | le
    · exact (travel u v eq le).1
    exact (travel v u eq.symm le).1.symm
  · intro u v eq lt
    rw [hsign _ u v rfl eq.symm lt]
    exact (follow M u v (travel u v eq lt.le)).2.1 lt

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Boundedly many monotone intervals of the matching involution -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem followsOrder :
    open Relations Border Timed Signal in
    ∀ {n : ℕ} (M : Matching n) (u v : Label n), follows M u v →
      (primary M v → primary M u) ∧
      (index u < index v → oriented (heading M u) (index (M.mate u)) (index (M.mate v))) ∧
      (∀ w, follows M v w → index v < index w → heading M v = heading M u) := followsOrder_of_index coordinates

theorem sections :
    open Relations Border Timed Signal in
    ∀ {n : ℕ} (M : Matching n) (u v : Label n),
      sectionNo M u < (breaks M).ncard + 2 ∧
        (index u ≤ index v → sectionNo M u ≤ sectionNo M v ∧
          (sectionNo M u = sectionNo M v → follows M u v)) := sections_of_index coordinates

theorem pieces :
    open Relations Border Timed Signal in
    ∀ {n k : ℕ} (M : Matching n), (breaks M).ncard ≤ k →
      ∃ B : Blocks M (2 * (k+2)), ∀ u, (B.key u).val = piece M u := pieces_of_sections sections followsOrder

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Primary labels of a matching -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def starts (M : Matching n) (i : Label n) :=
  primary M i ∧ ¬∃ j : Fin n, j.succ = i.1 ∧ primary M (j.castSucc,i.2)

def heads (M : Matching n) : Set (Label n) := {i | starts M i}

def position (M : Matching n) (B : Blocks M b) (i : Label n) :=
  (B.key i,i.2,B.sign (B.key i))

def pairTag (M : Matching n) (B : Blocks M b) (i : First M) :=
  (position M B i.val,position M B (M.mate i.val),decide (starts M i.val))

structure Aligned (M : Matching n) (N : Matching m) (g : Label n → Label m) : Prop where
  ordered : ∀ u v, index u < index v → index (g u) < index (g v)
  side : ∀ u, (g u).2 = u.2
  paired : ∀ u, g (M.mate u) = N.mate (g u)
  anchored : heads N ⊆ Set.range g

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # A finite description of all marked terminal values -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def paired (M : Matching n) (y : Bits (Label n)) := ∀ i, y (M.mate i) = y i

def balance (w : Label n → Bits (Fin d)) (y : Bits (Label n)) := ∑ i, y i • w i

structure Book (n : ℕ) (S T : Type) (d : ℕ) where
  weight : Label n → Bits (Fin d)
  shift : Label n → Fin d → Bits T → ZMod 2
  report : Fin d → Bits S
  blank : Fin d → Bool

def residual (D : Book n S T d) (v : Bits (Label n)) (t : Fin d) (z : Bits T) :=
  fun i ↦ v i + D.shift i t z

def accepts (M : Matching n) (D : Book n S T d) (v : Bits (Label n)) (t : Fin d) (z : Bits T) :=
  paired M (residual D v t z) ∧ balance D.weight (residual D v t z) = 0

structure Encodes [Fintype T] (P : Road n S T) (M : Matching n) (D : Book n S T d) : Prop where
  skip : ∀ i, ¬primary M i → D.weight i = 0
  zero : ∀ t, D.blank t = true → ∀ i, D.shift i t 0 = 0
  read : ∀ x z, ∃ t, accepts M D (ends P x z) t z ∧ D.report t = evaluate P.out x
  restore : ∀ v t z, accepts M D v t z →
    ∃ x, v = ends P x z ∧ D.report t = evaluate P.out x ∧ (x = 0 → D.blank t = true)

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Omitted primary labels and the preceding retained values -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def shore (g : Label n → Label m) (b : Bool) (i : Fin (n+1)) := (g (i,b)).1

def holes (N : Matching m) (g : Label n → Label m) (b : Bool) : Set (Fin m) :=
  {i | primary N (i.succ,b) ∧ (i.succ,b) ∉ Set.range g}

def joined (N : Matching m) (g : Label n → Label m) (v : Bits (Label m)) :=
  ∀ b, ∀ i ∈ holes N g b, v (i.castSucc,b) = v (i.succ,b)

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Retained terminals and filling the gaps on each shore -/

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Signal Relations Function
open scoped Classical

theorem shores :
    open Finset Matrix Module Binary Cap Saturation in
    open Border Timed in
    ∀ {n m : ℕ} {M : Matching n} {N : Matching m} {g : Label n → Label m},
      Aligned M N g → Injective g ∧ (∀ i, primary N (g i) ↔ primary M i) ∧
      (∀ b, StrictMono (shore g b)) ∧ (∀ b i, g (i,b) = (shore g b i,b)) ∧
      ∀ b j, (j,b) ∈ Set.range g ↔ j ∈ Set.range (shore g b) := by
  intro n m M N g h
  have order (u v : Label n) : index (g u) < index (g v) ↔ index u < index v := by
    refine ⟨fun lt ↦ ?_,h.ordered u v⟩
    rcases lt_trichotomy (index u) (index v) with less | eq | more
    · exact less
    · exact (lt.ne (congrArg (index ∘ g) (coordinates.1 eq))).elim
    exact (lt.asymm (h.ordered v u more)).elim
  have side (b : Bool) (i : Fin (n+1)) : g (i,b) = (shore g b i,b) :=
    Prod.ext rfl (h.side _)
  refine ⟨?_,?_,?_,side,?_⟩
  · intro i j eq
    apply coordinates.1
    exact le_antisymm (le_of_not_gt (fun lt ↦ (h.ordered j i lt).ne (congrArg index eq.symm)))
      (le_of_not_gt (fun lt ↦ (h.ordered i j lt).ne (congrArg index eq)))
  · intro i
    rw [primary,← h.paired,order]
    rfl
  · intro b i j lt
    have cmp := h.ordered (i,b) (j,b) ((coordinates.2.2.1 i j b).mpr lt)
    rw [side,side] at cmp
    exact (coordinates.2.2.1 _ _ b).mp cmp
  intro b j
  constructor
  · rintro ⟨⟨i,c⟩,eq⟩
    rw [side] at eq
    obtain ⟨e,rfl⟩ := Prod.mk.inj eq
    exact ⟨i,e⟩
  rintro ⟨i,rfl⟩
  exact ⟨(i,b),side b i⟩

theorem anchors :
    open Finset Matrix Module Binary Cap Saturation in
    open Border Timed in
    ∀ {n m : ℕ} {M : Matching n} {N : Matching m} {g : Label n → Label m},
      Aligned M N g → (∀ b, ∀ i ∈ holes N g b, primary N (i.castSucc,b)) ∧
      ∀ v : Bits (Label m), joined N g v → v ∘ g = 0 → ∀ i, primary N i → v i = 0 := by
  intro n m M N g h
  have prev (b : Bool) (i : Fin m) (hi : i ∈ holes N g b) : primary N (i.castSucc,b) := by
    by_contra notFirst
    refine hi.2 (h.anchored ⟨hi.1,?_⟩)
    rintro ⟨j,eq,hj⟩
    have e : j = i := Fin.succ_injective _ eq
    exact notFirst (e ▸ hj)
  refine ⟨prev,?_⟩
  intro v ok zero
  have retained (i : Label m) (hi : i ∈ Set.range g) : v i = 0 := by
    obtain ⟨j,rfl⟩ := hi
    exact congrFun zero j
  rintro ⟨i,b⟩
  induction i using Fin.induction with
  | zero =>
    intro hi
    apply retained
    refine h.anchored ⟨hi,?_⟩
    rintro ⟨j,eq,_⟩
    exact Fin.succ_ne_zero j eq
  | succ i ih =>
    intro hi
    by_cases hit : (i.succ,b) ∈ Set.range g
    · exact retained _ hit
    have hole : i ∈ holes N g b := ⟨hi,hit⟩
    exact (ok b i hole).symm.trans (ih (prev b i hole))

theorem fill :
    open Finset Matrix Module Binary Cap Saturation in
    open Border Timed in
    ∀ {n m : ℕ} {M : Matching n} {N : Matching m} {g : Label n → Label m},
      Aligned M N g → ∀ v : Bits (Label m), ∃ w : Bits (Label m),
      (∀ i, w (g i) = v (g i)) ∧
      (∀ b (i : Fin m), (i.succ,b) ∉ Set.range g → w (i.castSucc,b) = w (i.succ,b)) ∧
      (joined N g v → ∀ i, primary N i → w i = v i) := by
  intro n m M N g h v
  let row (b : Bool) := Fin.induction (motive := fun _ : Fin (m+1) ↦ ZMod 2)
    (v (0,b)) (fun i a ↦ if (i.succ,b) ∈ Set.range g then v (i.succ,b) else a)
  let w : Bits (Label m) := fun i ↦ row i.2 i.1
  have keep (i : Label m) (hi : i ∈ Set.range g) : w i = v i := by
    obtain ⟨j,b⟩ := i
    change row b j = v (j,b)
    cases j using Fin.cases with
    | zero => rfl
    | succ j => simp only [row, Fin.induction_succ, ite_eq_left hi]
  have copy (b : Bool) (i : Fin m) (off : (i.succ,b) ∉ Set.range g) :
      w (i.castSucc,b) = w (i.succ,b) := by
    change row b i.castSucc = row b i.succ
    simp only [row, Fin.induction_succ, ite_eq_right off]
  refine ⟨w,fun i ↦ keep _ (Set.mem_range_self i),copy,?_⟩
  intro ok i hi
  have agree : joined N g (w - v) := by
    intro b j hj
    rw [Pi.sub_apply,Pi.sub_apply,copy b j hj.2,ok b j hj]
  have zero : (w - v) ∘ g = 0 :=
    funext fun j ↦ sub_eq_zero.mpr (keep _ (Set.mem_range_self j))
  exact sub_eq_zero.mp ((anchors h).2 _ agree zero i hi)

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Prefix sums and cancellation between retained labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def prefixAt [AddCommMonoid V] (A : Fin n → V) (i : Fin n) :=
  ∑ j, if j < i then A j else 0

end GroupOptimization.DeltaModularIP.Shared.Mates

end

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset
open scoped Classical

variable {I V : Type} [AddCommGroup V] {m : ℕ}

private theorem nextPrefix (A : Fin (m+1) → V) (j : Fin m) :
    prefixAt A j.succ = A j.castSucc + prefixAt A j.castSucc := by
  apply sub_eq_iff_eq_add.mp
  unfold prefixAt
  rw [← sum_sub_distrib, sum_eq_single_of_mem j.castSucc (mem_univ _)]
  · simp
  intro i _ ne
  have same : i < j.succ ↔ i < j.castSucc := by
    simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
    have : i.val ≠ j.val := fun eq ↦ ne (Fin.ext eq)
    omega
  simp only [same, sub_self]

private theorem lastPrefix (A : Fin (m+1) → V) :
    (∑ j, A j) = A (Fin.last m) + prefixAt A (Fin.last m) := by
  apply sub_eq_iff_eq_add.mp
  unfold prefixAt
  rw [← sum_sub_distrib, sum_eq_single_of_mem (Fin.last m) (mem_univ _)]
  · simp
  intro i _ ne
  rw [ite_eq_left (lt_of_le_of_ne (Fin.le_last i) ne), sub_self]

private theorem cancelGaps (D : Fin (m+1) → I → V) (u : Fin (m+1) → I)
    (zero : (∑ j, D j) = 0)
    (change : ∀ j : Fin m, prefixAt D j.succ = 0 ∨ u j.castSucc = u j.succ) :
    (∑ j, D j (u j)) = 0 := by
  let E (j) := D j (u j)
  have partialEval (i : Fin (m+1)) : prefixAt E i = prefixAt D i (u i) := by
    induction i using Fin.induction with
    | zero => simp [prefixAt]
    | succ j ih =>
      rw [nextPrefix, ih]
      have same : prefixAt D j.succ (u j.castSucc) = prefixAt D j.succ (u j.succ) := by
        rcases change j with h | h
        · simp [h]
        · rw [h]
      rw [← same, nextPrefix, Pi.add_apply]
  change (∑ j, E j) = 0
  rw [lastPrefix, partialEval]
  rw [lastPrefix] at zero
  exact congrFun zero (u (Fin.last m))

theorem gapSum :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Border Timed Signal in
    ∀ {I V : Type} [AddCommGroup V] {n m : ℕ} (e : Fin (n+1) → Fin (m+1))
      (A : Fin (n+1) → I → V) (B : Fin (m+1) → I → V) (u : Fin (m+1) → I),
      StrictMono e → (∀ i, A i = B (e i)) →
      (∀ i, prefixAt A i = prefixAt B (e i)) → (∑ i, A i) = (∑ j, B j) →
      (∀ j : Fin m, j.succ ∉ Set.range e → u j.castSucc = u j.succ) →
        (∑ j, B j (u j)) = ∑ i, A i (u (e i)) := by
  intro I V _ n m e A B u inc retained prefixes total stable
  let C (j) := if j ∈ Set.range e then B j else 0
  have off (j) (miss : j ∉ Set.range e) : C j = 0 := ite_eq_right miss
  have hit (i) : A i = C (e i) :=
    (retained i).trans (ite_eq_left (Set.mem_range_self i)).symm
  have sum : (∑ i, A i) = ∑ j, C j := Fintype.sum_of_injective e inc.injective A C off hit
  have pre (i) : prefixAt A i = prefixAt C (e i) := by
    unfold prefixAt
    refine Fintype.sum_of_injective e inc.injective _ _ ?_ ?_
    · intro j miss
      simp [off j miss]
    intro j
    simp only [inc.lt_iff_lt, hit]
  let D := B - C
  have zero : (∑ j, D j) = 0 := by
    simp only [D, Pi.sub_apply, sum_sub_distrib, ← total, ← sum, sub_self]
  have change (j : Fin m) : prefixAt D j.succ = 0 ∨ u j.castSucc = u j.succ := by
    by_cases used : j.succ ∈ Set.range e
    · left
      obtain ⟨i, hi⟩ := used
      rw [← hi]
      have eq : prefixAt D (e i) = prefixAt B (e i) - prefixAt C (e i) := by
        unfold prefixAt
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        split <;> simp [D]
      rw [eq, ← prefixes, ← pre, sub_self]
    exact .inr (stable j used)
  have gaps := cancelGaps D u zero change
  simp only [D, Pi.sub_apply, sum_sub_distrib, sub_eq_zero] at gaps
  rw [gaps]
  symm
  refine Fintype.sum_of_injective e inc.injective _ _ ?_ ?_
  · intro j miss
    rw [off j miss]
    rfl
  intro i
  rw [hit]

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Synchronized matching coordinates and prefixes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

abbrev Arg (T : Type) (d : ℕ) := ZMod 2 × Fin d × Bits T

def charge (D : Book n S T d) (i : Label n) : Arg T d → Bits (Fin d) :=
  fun r ↦ (r.1 + D.shift i r.2.1 r.2.2) • D.weight i

def letter (D : Book n S T d) (i : Label n) :=
  (D.shift i,D.weight i,prefixAt (fun j ↦ charge D (j,i.2)) i.1)

def header (D : Book n S T d) :=
  (D.blank,D.report,fun b : Bool ↦ ∑ j, charge D (j,b))

structure Embeds (M : Matching n) (N : Matching m) (D : Book n S T d)
    (E : Book m S T d) (g : Label n → Label m) : Prop extends Aligned M N g where
  head : header D = header E
  same : ∀ i, letter D i = letter E (g i)

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Each omitted run contributes zero to the equations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

variable {M : Matching n} {N : Matching m} {D : Book n S T d} {E' : Book m S T d}
  {g : Label n → Label m}

private theorem oneShore (sum : (
    ∀ {I V : Type} [AddCommGroup V] {n m : ℕ} (e : Fin (n+1) → Fin (m+1))
      (A : Fin (n+1) → I → V) (B : Fin (m+1) → I → V) (u : Fin (m+1) → I),
      StrictMono e → (∀ i, A i = B (e i)) →
      (∀ i, prefixAt A i = prefixAt B (e i)) → (∑ i, A i) = (∑ j, B j) →
      (∀ j : Fin m, j.succ ∉ Set.range e → u j.castSucc = u j.succ) →
        (∑ j, B j (u j)) = ∑ i, A i (u (e i)))) (co : (
    ∀ {n m : ℕ} {M : Matching n} {N : Matching m} {g : Label n → Label m},
      Aligned M N g → Injective g ∧ (∀ i, primary N (g i) ↔ primary M i) ∧
      (∀ b, StrictMono (shore g b)) ∧ (∀ b i, g (i,b) = (shore g b i,b)) ∧
      ∀ b j, (j,b) ∈ Set.range g ↔ j ∈ Set.range (shore g b)))
    (h : Embeds M N D E' g) (skip : ∀ i, ¬primary N i → E'.weight i = 0)
    (v w : Bits (Label m)) (kept : ∀ i, w (g i) = v (g i))
    (same : ∀ b (i : Fin m), (i.succ,b) ∉ Set.range g → w (i.castSucc,b) = w (i.succ,b))
    (valid : ∀ i, primary N i → w i = v i) (t : Fin d) (z : Bits T) (b : Bool) :
    (∑ j, residual E' v t z (j,b) • E'.weight (j,b)) =
      ∑ i, residual D (v ∘ g) t z (i,b) • D.weight (i,b) := by
  obtain ⟨_,_,mono,eq,mem⟩ := co h.toAligned
  have letters (i : Fin (n+1)) := h.same (i,b)
  simp only [eq,letter,Prod.mk.injEq] at letters
  have total := congrFun (congrArg (fun p ↦ p.2.2) h.head) b
  let u (j : Fin (m+1)) : Arg T d := (w (j,b),t,z)
  have zero := sum (shore g b) (fun i ↦ charge D (i,b)) (fun j ↦ charge E' (j,b)) u (mono b)
    (fun i ↦ by unfold charge; rw [(letters i).1,(letters i).2.1]) (fun i ↦ (letters i).2.2)
    total (fun i hi ↦ by
      unfold u
      rw [same b i (mt (mem b i.succ).mp hi)])
  refine Eq.trans ?_ (zero.trans ?_)
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hj : primary N (j,b)
    · simp only [charge,u,valid _ hj,residual]
    simp only [charge,u,skip _ hj,smul_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp only [charge,u,← eq,kept,residual,Function.comp_apply]

theorem conservedOf (sum : (
    ∀ {I V : Type} [AddCommGroup V] {n m : ℕ} (e : Fin (n+1) → Fin (m+1))
      (A : Fin (n+1) → I → V) (B : Fin (m+1) → I → V) (u : Fin (m+1) → I),
      StrictMono e → (∀ i, A i = B (e i)) →
      (∀ i, prefixAt A i = prefixAt B (e i)) → (∑ i, A i) = (∑ j, B j) →
      (∀ j : Fin m, j.succ ∉ Set.range e → u j.castSucc = u j.succ) →
        (∑ j, B j (u j)) = ∑ i, A i (u (e i)))) (co : (
    ∀ {n m : ℕ} {M : Matching n} {N : Matching m} {g : Label n → Label m},
      Aligned M N g → Injective g ∧ (∀ i, primary N (g i) ↔ primary M i) ∧
      (∀ b, StrictMono (shore g b)) ∧ (∀ b i, g (i,b) = (shore g b i,b)) ∧
      ∀ b j, (j,b) ∈ Set.range g ↔ j ∈ Set.range (shore g b))) (pad : (
    ∀ {n m : ℕ} {M : Matching n} {N : Matching m} {g : Label n → Label m},
      Aligned M N g → ∀ v : Bits (Label m), ∃ w : Bits (Label m),
      (∀ i, w (g i) = v (g i)) ∧
      (∀ b (i : Fin m), (i.succ,b) ∉ Set.range g → w (i.castSucc,b) = w (i.succ,b)) ∧
      (joined N g v → ∀ i, primary N i → w i = v i))) :
    ∀ {S T : Type} {n m d : ℕ} {M : Matching n} {N : Matching m}
      {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m},
      Embeds M N D E g → (∀ i, ¬primary N i → E.weight i = 0) →
      ∀ v t z, joined N g v →
        balance E.weight (residual E v t z) = balance D.weight (residual D (v ∘ g) t z) := by
  intro S T n m d M N D E g h skip v t z join
  obtain ⟨w,kept,same,valid⟩ := pad h.toAligned v
  unfold balance
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm, sum_comm (s := univ (α := Fin (n+1)))]
  exact Finset.sum_congr rfl fun b _ ↦ oneShore sum co h skip v w kept same (valid join) t z b

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Preservation of the weighted homogeneous tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem conserved :
    open Relations Border Timed Signal in
    ∀ {S T : Type} {n m d : ℕ} {M : Matching n} {N : Matching m}
      {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m},
      Embeds M N D E g → (∀ i, ¬primary N i → E.weight i = 0) →
      ∀ v t z, joined N g v →
        balance E.weight (residual E v t z) = balance D.weight (residual D (v ∘ g) t z) := conservedOf gapSum shores fill

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # First positions of runs and their keys -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem startCount_of_index (coords : (
    ∀ {n : ℕ}, Injective (index (n := n)) ∧ (∀ i : Label n, index i < 2*(n+1)) ∧
      (∀ (i j : Fin (n+1)) (b : Bool), index (i,b) < index (j,b) ↔ i < j) ∧
      (∀ i j : Label n, adjacent i j → index i + 1 = index j ∨ index j + 1 = index i))) :
    ∀ {n b : ℕ} (M : Matching n) (B : Blocks M b),
      Set.InjOn B.key (heads M) ∧ (heads M).ncard ≤ b := by
  intro n b M B
  obtain ⟨inj,_,order,_⟩ := coords (n := n)
  have compare (u v : Label n) (hv : starts M v) (eq : B.key u = B.key v)
      (lt : index u < index v) : False := by
    obtain ⟨side,_⟩ := B.same _ _ eq
    have eqU : (u.1,v.2) = u := by rw [← side]
    have lower : u.1 < v.1 := (order _ _ v.2).mp (by rw [eqU]; exact lt)
    apply hv.2
    let j : Fin n := ⟨v.1.val - 1,by omega⟩
    have succ : j.succ = v.1 := Fin.ext (show v.1.val - 1 + 1 = v.1.val by omega)
    let w := (j.castSucc,v.2)
    have left : index u ≤ index w := by
      have le : u.1 ≤ j.castSucc := by change u.1.val ≤ v.1.val-1; omega
      by_contra! rev
      have bad : j.castSucc < u.1 := (order _ _ v.2).mp (by rw [eqU]; exact rev)
      exact le.not_gt bad
    have right : index w < index v := by
      have lt' : j.castSucc < v.1 := by change v.1.val-1 < v.1.val; omega
      simpa only [Prod.mk.eta] using (order _ _ v.2).mpr lt'
    have le : B.key u ≤ B.key w := by
      rcases lt_or_eq_of_le left with e | e
      · exact B.mono _ _ e
      · exact le_of_eq (congrArg B.key (inj e))
    have same : B.key w = B.key v := le_antisymm (B.mono _ _ right) (eq ▸ le)
    exact ⟨j,succ,(B.same _ _ same).2.mpr hv.1⟩
  have unique : Set.InjOn B.key (heads M) := by
    intro u hu v hv eq
    rcases lt_trichotomy (index u) (index v) with lt | e | gt
    · exact (compare u v hv eq lt).elim
    · exact inj e
    · exact (compare v u hu eq.symm gt).elim
  refine ⟨unique,?_⟩
  have le := Fintype.card_le_of_injective (fun i : heads M ↦ B.key i.val)
    (fun i j eq ↦ Subtype.ext (unique i.property j.property eq))
  simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Nat.card_fin] using le

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Order on a full matching from order on the primary labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

structure Lift (M : Matching n) (N : Matching m) (B : Blocks M b) (D : Blocks N b)
    (g : Label n → Label m) : Prop where
  primary_iff : ∀ i, primary N (g i) ↔ primary M i
  monotoneOnFirst : ∀ i j, primary M i → primary M j → index i < index j → index (g i) < index (g j)
  respect : ∀ i, g (M.mate i) = N.mate (g i)
  color : ∀ i, position M B i = position N D (g i)
  head : ∀ i, starts M i → starts N (g i)

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Lifting a map on primary terminals to their matched partners -/

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Signal
open scoped Classical

theorem lifting :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border Timed in
    ∀ {n m b : ℕ} (M : Matching n) (N : Matching m) (B : Blocks M b) (D : Blocks N b)
      (e : First M → First N),
      (∀ i j : First M, index i.val < index j.val → index (e i).val < index (e j).val) →
      (∀ i, pairTag M B i = pairTag N D (e i)) →
        ∃ g, Lift M N B D g ∧ ∀ i : First M, g i.val = (e i).val := by
  intro n m b M N B D e order tag
  let rep (i : Label n) : First M := ⟨home M i,(homeSpec M i).1⟩
  let g (i : Label n) :=
    if primary M i then (e (rep i)).val else N.mate (e (rep i)).val
  have first (i : First M) : g i.val = (e i).val := by
    have eq : rep i.val = i := Subtype.ext ((homeSpec M _).2.2.mpr i.property)
    simp [g,i.property,eq]
  have respect (i : Label n) : g (M.mate i) = N.mate (g i) := by
    have eq : rep (M.mate i) = rep i := Subtype.ext (homeSpec M i).2.1
    by_cases h : primary M i <;> simp [g,eq,(firstSide M).1 i,h,N.twice _]
  refine ⟨g,⟨?_,?_,respect,?_,?_⟩,first⟩
  · intro i
    by_cases h : primary M i <;>
      simp [g,h,(firstSide N).1,(e (rep i)).property]
  · intro i j hi hj lt
    rw [first ⟨i,hi⟩,first ⟨j,hj⟩]
    exact order _ _ lt
  · intro i
    by_cases h : primary M i
    · rw [first ⟨i,h⟩]
      exact congrArg Prod.fst (tag ⟨i,h⟩)
    let j : First M := ⟨M.mate i,(firstSide M).1 i |>.mpr h⟩
    have eq : M.mate j.val = i := M.twice i
    rw [← eq,respect,first]
    exact congrArg (fun p ↦ p.2.1) (tag j)
  intro i hi
  let j : First M := ⟨i,hi.1⟩
  rw [first j]
  have eq : decide (starts M i) = decide (starts N (e j).val) :=
    congrArg (fun p ↦ p.2.2) (tag j)
  exact of_decide_eq_true (eq.symm.trans (decide_eq_true hi))

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Extending an embedding of representative labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem startCount :
    ∀ {n b : ℕ} (M : Matching n) (B : Blocks M b),
      Set.InjOn B.key (heads M) ∧ (heads M).ncard ≤ b := startCount_of_index coordinates

theorem extend_of_order (liftPairs : (
    ∀ {n m b : ℕ} (M : Matching n) (N : Matching m) (B : Blocks M b) (D : Blocks N b)
      (e : First M → First N),
      (∀ i j : First M, index i.val < index j.val → index (e i).val < index (e j).val) →
      (∀ i, pairTag M B i = pairTag N D (e i)) →
        ∃ g, Lift M N B D g ∧ ∀ i : First M, g i.val = (e i).val)) (order : (
    ∀ {n m b : ℕ} (M : Matching n) (N : Matching m) (B : Blocks M b) (D : Blocks N b)
      (g : Label n → Label m), Lift M N B D g →
      ∀ u v, index u < index v → index (g u) < index (g v))) :
    ∀ {n m b : ℕ} (M : Matching n) (N : Matching m) (B : Blocks M b) (D : Blocks N b)
      (e : First M → First N), (heads M).ncard = (heads N).ncard →
      (∀ i j : First M, index i.val < index j.val → index (e i).val < index (e j).val) →
      (∀ i, pairTag M B i = pairTag N D (e i)) →
        ∃ g, Aligned M N g ∧ ∀ i : First M, g i.val = (e i).val := by
  intro n m b M N B D e size mono colors
  obtain ⟨g,hg,matchFirst⟩ := liftPairs M N B D e mono colors
  have strict := order M N B D g hg
  have inj : Injective g := by
    intro i j eq
    apply (coordinates (n := n)).1
    rcases lt_trichotomy (index i) (index j) with lt | same | gt
    · exact ((strict _ _ lt).ne (congrArg index eq)).elim
    · exact same
    · exact ((strict _ _ gt).ne (congrArg index eq.symm)).elim
  refine ⟨g,⟨strict,fun i ↦ (congrArg (fun t ↦ t.2.1) (hg.color i)).symm,
    hg.respect,?_⟩,matchFirst⟩
  have sub : g '' heads M ⊆ heads N := by
    rintro _ ⟨i,hi,rfl⟩
    exact hg.head _ hi
  have size' : (heads N).ncard ≤ (g '' heads M).ncard := by
    rw [Set.ncard_image_of_injective _ inj,size]
  have eq := Set.eq_of_subset_of_ncard_le sub size'
  rw [← eq]
  exact Set.image_subset_range _ _

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Terminal values with zero discrepancies and zero output -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def defect [Fintype T] (P : Road n S T) (M : Matching n) (x : Bits (Fin (n+1))) :=
  ((fun i ↦ ends P x 0 i + ends P x 0 (M.mate i)),evaluate P.out x)

def primaryValues [Fintype T] (P : Road n S T) (M : Matching n) (x : Bits (Fin (n+1))) :
    Bits (First M) := fun i ↦ ends P x 0 i.val

end GroupOptimization.DeltaModularIP.Shared.Mates

end

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Module Relations Border Signal Binary
open scoped Classical

private def linear {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module (ZMod 2) E] [Module (ZMod 2) F] (g : E → F)
    (add : ∀ x y, g (x+y) = g x + g y) : E →ₗ[ZMod 2] F where
  toFun := g
  map_add' := add
  map_smul' := by
    intro r x
    have zero : g 0 = 0 := by
      have eq := add 0 0
      rw [add_zero] at eq
      exact add_left_cancel (eq.symm.trans (add_zero _).symm)
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) r with rfl | rfl <;> simp [zero]

theorem defectLinear :
    open Finset Matrix Function Cap Saturation in
    open Timed in
    ∀ {S T : Type} [Fintype T] {n : ℕ} (P : Road n S T) (M : Matching n),
      ∃ (d : Bits (Fin (n+1)) →ₗ[ZMod 2] (Bits (Label n) × Bits S))
        (p : Bits (Fin (n+1)) →ₗ[ZMod 2] Bits (First M)),
        (∀ x, d x = defect P M x) ∧ (∀ x, p x = primaryValues P M x) ∧
        Set.InjOn p (LinearMap.ker d) := by
  intro S T _ n P M
  obtain ⟨plus, recover, _⟩ := endRules P
  have sum (x y) : ends P (x+y) 0 = ends P x 0 + ends P y 0 := by
    simpa only [add_zero] using plus x y 0 0
  have addD (x y) : defect P M (x+y) = defect P M x + defect P M y := by
    apply Prod.ext
    · funext i
      simp only [defect, sum, Prod.fst_add, Pi.add_apply]
      ac_rfl
    · funext i
      simp only [defect, evaluate, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have addP (x y) : primaryValues P M (x+y) = primaryValues P M x + primaryValues P M y := by
    funext i
    simp only [primaryValues, sum, Pi.add_apply]
  refine ⟨linear _ addD, linear _ addP, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  intro x hx y hy eq
  have paired (w) (hw : defect P M w = 0) (i : Label n) :
      ends P w 0 i = ends P w 0 (M.mate i) := by
    have bit : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact bit _ _ (congrFun (congrArg Prod.fst hw) i)
  have agree (i : Label n) : ends P x 0 i = ends P y 0 i := by
    by_cases first : primary M i
    · exact congrFun (show primaryValues P M x = primaryValues P M y from eq) ⟨i, first⟩
    rw [paired x hx i, paired y hy i]
    exact congrFun (show primaryValues P M x = primaryValues P M y from eq)
      ⟨M.mate i, ((firstSide M).1 i).mpr first⟩
  funext i
  rw [← recover x 0 i, ← recover y 0 i, agree, agree (i,true)]

theorem encodable :
    open Finset Matrix Function Cap Saturation in
    open Timed in
    ∀ {S T : Type} [Fintype S] [Fintype T] {n : ℕ} (P : Road n S T) (M : Matching n),
      ∃ U : Space (First M), Nat.card ↥(Binary.dual U) ≤ (Set.range (defect P M)).ncard ∧
        ∀ y : Bits (First M), y ∈ U ↔ ∃ x, defect P M x = 0 ∧ primaryValues P M x = y := by
  intro S T _ _ n P M
  obtain ⟨d, p, hd, hp, inj⟩ := defectLinear P M
  let U := (LinearMap.ker d).map p
  refine ⟨U, ?_, ?_⟩
  · have zero : LinearMap.ker d ⊓ LinearMap.ker p = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      rw [Submodule.mem_bot]
      exact inj hx.1 (Submodule.zero_mem _) ((LinearMap.mem_ker.mp hx.2).trans
        (map_zero p).symm)
    have dim := finrank_map_add_finrank_inf_ker (LinearMap.ker d) p
    rw [zero, finrank_bot, add_zero] at dim
    have rank := d.finrank_range_add_finrank_ker
    rw [finrank_pi, Fintype.card_fin] at rank
    have equal : finrank (ZMod 2) (dual U) = finrank (ZMod 2) (LinearMap.range d) := by
      rw [finrank_dual, (firstSide M).2, show finrank (ZMod 2) U = _ from dim]
      omega
    rw [← funext hd, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (LinearEquiv.ofFinrankEq _ _ equal).toEquiv).le
  · intro y
    simp only [U, Submodule.mem_map, LinearMap.mem_ker, hd, hp]

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Extending the primary order to both ends of every pair -/

namespace GroupOptimization.DeltaModularIP.Shared.Mates

theorem fullOrder :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal in
    ∀ {n m b : ℕ} (M : Matching n) (N : Matching m) (B : Blocks M b) (D : Blocks N b)
      (g : Label n → Label m), Lift M N B D g →
      ∀ u v, index u < index v → index (g u) < index (g v) := by
  intro n m b M N B D g lift u v lt
  have key (i) : B.key i = D.key (g i) := congrArg Prod.fst (lift.color i)
  have sign : B.sign (B.key v) = D.sign (D.key (g v)) :=
    congrArg (fun t ↦ t.2.2) (lift.color v)
  by_contra! rev
  have back : D.key (g v) ≤ D.key (g u) := by
    rcases rev.lt_or_eq with h | h
    · exact D.mono _ _ h
    exact le_of_eq (congrArg D.key (coordinates.1 h))
  have eq : B.key u = B.key v := by
    rw [← key, ← key] at back
    exact le_antisymm (B.mono _ _ lt) back
  have equiv := (B.same u v eq).2
  by_cases prim : primary M u
  · exact rev.not_gt (lift.monotoneOnFirst u v prim (equiv.mp prim) lt)
  have pu := ((firstSide M).1 u).mpr prim
  have pv := ((firstSide M).1 v).mpr (mt equiv.mpr prim)
  have forward : oriented (D.sign (D.key (g v))) (index (N.mate (g u)))
      (index (N.mate (g v))) := by
    rw [← lift.respect, ← lift.respect, ← sign, ← eq]
    have h := B.order u v eq lt
    cases hsign : B.sign (B.key u) <;> rw [hsign] at h
    · exact lift.monotoneOnFirst _ _ pv pu h
    · exact lift.monotoneOnFirst _ _ pu pv h
  rcases rev.lt_or_eq with h | h
  · have same : D.key (g v) = D.key (g u) := by rw [← key, ← key, eq]
    have reverse := D.order _ _ same h
    unfold oriented at forward reverse
    split at forward <;> split at reverse <;> first | contradiction | omega
  · rw [coordinates.1 h] at forward
    unfold oriented at forward
    split at forward <;> exact lt_irrefl _ forward

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Lifting accepted values by copying primary residuals -/

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Function Signal Relations
open scoped Classical

theorem liftOf (cons : (
    open Finset Matrix Module Binary Cap Saturation in
    open Border Timed in
    ∀ {S T : Type} {n m d : ℕ} {M : Matching n} {N : Matching m}
      {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m},
      Embeds M N D E g → (∀ i, ¬primary N i → E.weight i = 0) →
      ∀ v t z, joined N g v →
        balance E.weight (residual E v t z) = balance D.weight (residual D (v ∘ g) t z))) :
    open Finset Matrix Module Binary Cap Saturation in
    open Border Timed in
    ∀ {S T : Type} {n m d : ℕ} {M : Matching n} {N : Matching m}
      {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m},
      Embeds M N D E g → (∀ i, ¬primary N i → E.weight i = 0) →
      ∀ u t z, accepts M D u t z → ∃ v, v ∘ g = u ∧ joined N g v ∧ accepts N E v t z := by
  intro S T n m d M N D E g emb skip u t z ok
  have inj := (shores emb.toAligned).1
  obtain ⟨w,keep,copy,_⟩ := fill emb.toAligned (extend g u 0)
  have read (i : Label n) : residual E w t z (g i) = residual D u t z i := by
    have same : D.shift i = E.shift (g i) := congrArg Prod.fst (emb.same i)
    rw [residual,residual,keep,inj.extend_apply,same]
  let v : Bits (Label m) := fun i ↦ residual E w t z (home N i) + E.shift i t z
  have primaryEq (i : Label m) (h : primary N i) : v i = w i := by
    simp only [v,residual,(homeSpec N i).2.2.mpr h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have joinedV : joined N g v := by
    intro b i h
    rw [primaryEq _ ((anchors emb.toAligned).1 b i h),primaryEq _ h.1,copy b i h.2]
  have res (i : Label m) : residual E v t z i = residual E w t z (home N i) := by
    change (residual E w t z (home N i) + E.shift i t z) + E.shift i t z = _
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have pull : v ∘ g = u := by
    funext i
    have eq : residual E v t z (g i) = residual D u t z i := by
      rw [res,home]
      split
      · exact read i
      rw [← emb.paired,read]
      exact ok.1 i
    have same : D.shift i = E.shift (g i) := congrArg Prod.fst (emb.same i)
    rw [residual,residual,same] at eq
    exact add_right_cancel eq
  refine ⟨v,pull,joinedV,?_,?_⟩
  · intro i
    rw [res,res,(homeSpec N i).2.1]
  rw [cons emb skip v t z joinedV,pull]
  exact ok.2

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Restricting to the kept values and testing for zero -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem restrictValues :
    ∀ {S T : Type} {n m d : ℕ} {M : Matching n} {N : Matching m}
      {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m},
      Embeds M N D E g → (∀ i, ¬primary N i → E.weight i = 0) →
      ∀ v t z, joined N g v → accepts N E v t z → accepts M D (v ∘ g) t z := by
  intro S T n m d M N D E g h skip v t z join ok
  have res (i) : residual D (v ∘ g) t z i = residual E v t z (g i) := by
    unfold residual
    rw [show D.shift i = E.shift (g i) from congrArg Prod.fst (h.same i)]
    rfl
  refine ⟨?_, (conserved h skip v t z join).symm.trans ok.2⟩
  intro i
  rw [res,res,h.paired]
  exact ok.1 _

theorem vanish :
    ∀ {S T : Type} {n m d : ℕ} {M : Matching n} {N : Matching m}
      {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m},
      Embeds M N D E g → ∀ v t, joined N g v → v ∘ g = 0 →
      accepts N E v t 0 → (∀ i, E.shift i t 0 = 0) → v = 0 := by
  intro S T n m d M N D E g h v t join zero ok blank
  have nil := (anchors h.toAligned).2 v join zero
  funext i
  by_cases hi : primary N i
  · exact nil i hi
  have pair := ok.1 i
  simp only [residual,blank,add_zero] at pair
  exact pair.symm.trans (nil _ (((firstSide N).1 i).mpr hi))

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Compressing matched paths into smaller systems -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def diagonal (v : Bits (Label n)) := ∀ i, v (i,false) = v (i,true)

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # The routing determined by the retained labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem liftValues :
    ∀ {S T : Type} {n m d : ℕ} {M : Matching n} {N : Matching m}
      {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m},
      Embeds M N D E g → (∀ i, ¬primary N i → E.weight i = 0) →
      ∀ u t z, accepts M D u t z → ∃ v, v ∘ g = u ∧ joined N g v ∧ accepts N E v t z := liftOf conserved

theorem diagonalTest :
    ∀ {S T : Type} [Fintype T] {n : ℕ} (P : Road n S T) x z,
      diagonal (ends P x z) ↔ x = 0 := by
  intro S T _ n P x z
  have h := (endRules P).2.1 x z
  constructor
  · intro eq
    funext i
    rw [← h i,eq i,CharTwo.add_self_eq_zero]
    rfl
  intro zero i
  have e := h i
  rw [show x i = 0 from congrFun zero i] at e
  exact add_right_cancel (e.trans (CharTwo.add_self_eq_zero (ends P x z (i,true))).symm)

theorem correspondence :
    ∀ {n m : ℕ} {M : Matching n} {N : Matching m} {g : Label n → Label m},
      Aligned M N g → ∃ A : Routing m (n+1), ∀ v, meets A v ↔ joined N g v ∧ diagonal (v ∘ g) := by
  intro n m M N g al
  obtain ⟨_,_,mono,eq,_⟩ := shores al
  refine ⟨⟨holes N g false,holes N g true,shore g false,shore g true,mono _,mono _⟩,?_⟩
  intro v
  simp only [meets,joined,Mates.diagonal,Function.comp_apply,eq]
  exact ⟨fun h ↦ ⟨fun b ↦ by cases b; exact h.1; exact h.2.1,h.2.2⟩,
    fun h ↦ ⟨h.1 false,h.1 true,h.2⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # A proper embedding contradicts admissibility -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem compression :
    ∀ {S T : Type} [Fintype T] {n m d : ℕ} {M : Matching n} {N : Matching m}
      {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m}
      {P : Road n S T} {Q : Road m S T}, Embeds M N D E g → Encodes P M D → Encodes Q N E →
      ∃ A : Routing m (n+1), solves Q A := by
  intro S T _ n m d M N D E g P Q h p q
  obtain ⟨A,route⟩ := correspondence h.toAligned
  refine ⟨A,?_,?_⟩
  · intro z
    obtain ⟨t,ok,out⟩ := p.read 0 z
    obtain ⟨v,eq,join,ok'⟩ := liftValues h q.skip _ _ _ ok
    obtain ⟨x,xv,rep,_⟩ := q.restore _ _ _ ok'
    refine ⟨x,?_,?_⟩
    · rw [← xv,route,eq,diagonalTest]
      exact ⟨join,rfl⟩
    have same : D.report = E.report := congrArg (fun a ↦ a.2.1) h.head
    rw [← rep,← same,out]
    funext i
    simp [evaluate]
  intro x hx
  obtain ⟨join,di⟩ := (route _).mp hx
  obtain ⟨t,ok,_⟩ := q.read x 0
  obtain ⟨y,eq,_,nil⟩ := p.restore _ _ _ (restrictValues h q.skip _ _ _ join ok)
  rw [eq,diagonalTest] at di
  have same : D.blank = E.blank := congrArg Prod.fst h.head
  have zero := (endRules P).1 0 0 0 0
  rw [zero_add,zero_add,CharTwo.add_self_eq_zero] at zero
  rw [di,zero] at eq
  have van := vanish h _ _ join eq ok (q.zero t (by rw [← same]; exact nil di))
  apply (diagonalTest Q _ 0).mp
  rw [van]
  exact fun _ ↦ rfl

theorem noGrowth :
    ∀ {S T : Type} [Fintype T] {n m d : ℕ} {M : Matching n} {N : Matching m}
      {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m}
      {P : Road n S T} {Q : Road m S T}, Embeds M N D E g → Encodes P M D → Encodes Q N E →
      path Q → admissible Q → m ≤ n := by
  intro S T _ n m d M N D E g P Q h p q path good
  obtain ⟨A,sol⟩ := compression h p q
  by_contra! lt
  exact noRouting Q A path good (by omega) sol

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Extending ordered matchings to both shores -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem extendPairs :
    open Relations Border Timed Signal in
    ∀ {n m b : ℕ} (M : Matching n) (N : Matching m) (B : Blocks M b) (D : Blocks N b)
      (e : First M → First N), (heads M).ncard = (heads N).ncard →
      (∀ i j : First M, index i.val < index j.val → index (e i).val < index (e j).val) →
      (∀ i, pairTag M B i = pairTag N D (e i)) →
        ∃ g, Aligned M N g ∧ ∀ i : First M, g i.val = (e i).val := extend_of_order lifting fullOrder

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Recording the dual equations at the primary labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Binary Function Relations Signal

theorem weights :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    open Border Timed in
    ∀ {n d : ℕ} (M : Matching n) (U : Space (First M)),
      Nat.card ↥(Binary.dual U) ≤ d →
      ∃ w : Label n → Bits (Fin d), (∀ i, ¬primary M i → w i = 0) ∧
        ∀ y : Bits (Label n), balance w y = 0 ↔ (fun i : First M ↦ y i.val) ∈ U := by
  classical
  intro n d M U small
  obtain ⟨e⟩ : Nonempty (↥(dual U) ↪ Fin d) := by
    apply Embedding.nonempty_of_card_le
    rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card]
  let test : Fin d → ↥(dual U) := extend e id 0
  have all (x : ↥(dual U)) : test (e x) = x := e.injective.extend_apply id 0 x
  let w (i : Label n) : Bits (Fin d) :=
    if hi : primary M i then fun j ↦ (test j).val ⟨i,hi⟩ else 0
  have skip (i) (off : ¬primary M i) : w i = 0 := by simp [w, off]
  refine ⟨w, skip, ?_⟩
  intro y
  have eval (j) : (test j).val ⬝ᵥ (fun i : First M ↦ y i.val) = balance w y j := by
    rw [dotProduct, balance, Finset.sum_apply]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro i off
      rw [skip i (fun hi ↦ off ⟨⟨i,hi⟩,rfl⟩), smul_zero, Pi.zero_apply]
    · intro i
      simp [w, i.property, mul_comm]
  constructor
  · intro h
    rw [← dual_dual U]
    apply mem_dual.mpr
    intro x hx
    have eq := eval (e ⟨x,hx⟩)
    rw [all, h] at eq
    exact eq
  · intro h
    funext j
    rw [← eval, dotProduct_comm]
    exact mem_dual.mp (test j).property _ h

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Using boundedly many representatives for the remaining parameters -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def describes [Fintype T] (P : Road n S T) (M : Matching n) (w : Label n → Bits (Fin d)) :=
  ∀ y : Bits (Label n), paired M y ∧ balance w y = 0 ↔
    ∃ x, defect P M x = 0 ∧ ends P x 0 = y

def bookOf [Fintype T] (P : Road n S T) (w : Label n → Bits (Fin d))
    (f : Fin d → Bits (Fin (n+1))) : Book n S T d :=
  ⟨w,(fun i t z ↦ ends P (f t) z i),(fun t ↦ evaluate P.out (f t)),fun t ↦ decide (f t = 0)⟩

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Recovering terminal data from a representative and a balanced residual -/

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Signal Relations Border
open scoped Classical

variable {S T : Type} [Fintype T] {n : ℕ}

private theorem add_defect (P : Road n S T) (M : Matching n)
    (x y : Bits (Fin (n+1))) : defect P M (x+y) = defect P M x + defect P M y := by
  have sum := (endRules P).1 x y 0 0
  rw [zero_add] at sum
  apply Prod.ext
  · funext i
    simp only [defect,Prod.fst_add,sum,Pi.add_apply]
    exact add_add_add_comm _ _ _ _
  funext s
  simp [defect,evaluate,add_mul,Finset.sum_add_distrib]

theorem buildBook :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Timed in
    ∀ {S T : Type} [Fintype S] [Fintype T] {n d : ℕ} (P : Road n S T) (M : Matching n)
      (w : Label n → Bits (Fin d)) (f : Fin d → Bits (Fin (n+1))),
      (∀ i, ¬primary M i → w i = 0) → describes P M w →
      (∀ x, ∃ t, defect P M (f t) = defect P M x) → (∀ t, defect P M (f t) = 0 → f t = 0) →
      Encodes P M (bookOf P w f) := by
  intro S T _ _ n d P M w f skip describe cover blank
  refine ⟨skip,?_,?_,?_⟩
  · intro t ht i
    have eq : f t = 0 := of_decide_eq_true ht
    have zero := (endRules P).1 0 0 0 0
    rw [zero_add,zero_add,CharTwo.add_self_eq_zero] at zero
    change ends P (f t) 0 i = 0
    rw [eq,zero]
    rfl
  · intro x z
    obtain ⟨t,h⟩ := cover x
    refine ⟨t,(describe _).mpr ⟨x + f t,?_,?_⟩,congrArg Prod.snd h⟩
    · rw [add_defect,h]
      exact Prod.ext (funext fun i ↦ CharTwo.add_self_eq_zero _)
        (funext fun i ↦ CharTwo.add_self_eq_zero _)
    have sum := (endRules P).1 x (f t) z z
    rw [show z + z = 0 from funext fun i ↦ CharTwo.add_self_eq_zero _] at sum
    exact sum
  intro v t z ok
  obtain ⟨y,hy,eq⟩ := (describe _).mp ok
  refine ⟨y + f t,?_,?_,?_⟩
  · have sum := (endRules P).1 y (f t) 0 z
    rw [zero_add,eq] at sum
    change ends P (y + f t) z = v + ends P (f t) z + ends P (f t) z at sum
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero] at sum
    exact sum.symm
  · have h := add_defect P M y (f t)
    rw [hy,zero_add] at h
    exact congrArg Prod.snd h.symm
  intro zero
  have eq' : y = f t := add_right_cancel (zero.trans (CharTwo.add_self_eq_zero (f t)).symm)
  exact decide_eq_true (blank t (eq' ▸ hy))

end GroupOptimization.DeltaModularIP.Shared.Mates

namespace GroupOptimization.DeltaModularIP.Shared.Mates

private theorem to_sublist {I : Type} {u v : List I} (h : List.SublistForall₂ Eq u v) :
    u.Sublist v := by
  induction h with
  | nil => exact List.nil_sublist _
  | cons eq _ ih => subst_vars; exact .cons_cons _ ih
  | cons_right _ ih => exact .cons _ ih

theorem words :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal in
    ∀ {I : Type} [Fintype I] (n : ℕ → ℕ) (w : ∀ i, Fin (n i) → I),
      ∃ i j, i < j ∧ ∃ e : Fin (n i) ↪o Fin (n j), ∀ x, w i x = w j (e x) := by
  intro I _ n w
  have finite : (Set.univ : Set I).PartiallyWellOrderedOn Eq :=
    Set.finite_univ.partiallyWellOrderedOn
  have lists := finite.partiallyWellOrderedOn_sublistForall₂ Eq
  obtain ⟨i, j, lt, sub⟩ := lists.exists_lt (f := fun i ↦ List.ofFn (w i))
    (fun _ _ _ ↦ Set.mem_univ _)
  obtain ⟨g, matchAt⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp (to_sublist sub)
  let e (i) := Fin.castOrderIso (List.length_ofFn (f := w i))
  refine ⟨i, j, lt, ((e i).symm.toOrderEmbedding.trans g).trans (e j).toOrderEmbedding, ?_⟩
  intro x
  have eq := matchAt ((e i).symm x)
  rw [List.get_ofFn, List.get_ofFn] at eq
  change w i (e i ((e i).symm x)) = w j (e j (g ((e i).symm x))) at eq
  rw [OrderIso.apply_symm_apply] at eq
  exact eq

theorem orderedWords :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal in
    ∀ {I J : Type} [Fintype I] [Fintype J] (V : ℕ → Type) [∀ i, Fintype (V i)]
      (pos : ∀ i, V i → ℕ) (w : ∀ i, V i → I) (head : ℕ → J),
      (∀ i, Nonempty (V i)) → (∀ i, Injective (pos i)) →
      ∃ i j, i < j ∧ head i = head j ∧ ∃ e : V i → V j,
        (∀ u v, pos i u < pos i v → pos j (e u) < pos j (e v)) ∧ ∀ x, w i x = w j (e x) := by
  intro I J _ _ V _ pos w head nonempty inj
  let _ : ∀ i, LinearOrder (V i) := fun i ↦ LinearOrder.lift' (pos i) (inj i)
  let n (i) := Fintype.card (V i)
  let order (i) : Fin (n i) ≃o V i := Fintype.orderIsoFinOfCardEq (V i) rfl
  obtain ⟨i, j, lt, f, same⟩ := words n (fun i a ↦ (head i, w i (order i a)))
  obtain ⟨u⟩ := nonempty i
  let e (a : V i) := order j (f ((order i).symm a))
  refine ⟨i, j, lt, congrArg Prod.fst (same ((order i).symm u)), e, ?_, ?_⟩
  · intro a b ab
    exact (order j).strictMono (f.strictMono ((order i).symm.strictMono ab))
  · intro x
    have eq := congrArg Prod.snd (same ((order i).symm x))
    simpa only [OrderIso.apply_symm_apply] using eq

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Subsequence comparison of two matched paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem pairWords_of_ordered (select : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (V : ℕ → Type) [∀ i, Fintype (V i)]
      (pos : ∀ i, V i → ℕ) (w : ∀ i, V i → I) (head : ℕ → J),
      (∀ i, Nonempty (V i)) → (∀ i, Injective (pos i)) →
      ∃ i j, i < j ∧ head i = head j ∧ ∃ e : V i → V j,
        (∀ u v, pos i u < pos i v → pos j (e u) < pos j (e v)) ∧ ∀ x, w i x = w j (e x))) :
    ∀ {I J : Type} [Fintype I] [Fintype J] (n : ℕ → ℕ) (M : ∀ i, Matching (n i)) (k : ℕ)
      (w : ∀ i, First (M i) → I) (head : ℕ → J), (∀ i, (breaks (M i)).ncard ≤ k) →
      ∃ i j, i < j ∧ head i = head j ∧ ∃ (g : Label (n i) → Label (n j))
        (e : First (M i) → First (M j)), Aligned (M i) (M j) g ∧
        ∀ u : First (M i), g u.val = (e u).val ∧ w i u = w j (e u) := by
  intro I J _ _ n M k w head few
  choose B _hB using fun i ↦ pieces (M i) (few i)
  let V (i : ℕ) := First (M i)
  let pos (i : ℕ) (x : V i) := index x.val
  let label (i : ℕ) (x : V i) := (pairTag (M i) (B i) x,w i x)
  let num (i : ℕ) : Fin (2*(k+2)+1) :=
    ⟨(heads (M i)).ncard,Nat.lt_succ_of_le (startCount (M i) (B i)).2⟩
  have live (i : ℕ) : Nonempty (V i) :=
    Fintype.card_pos_iff.mp (by change 0 < Fintype.card (First (M i)); rw [(firstSide _).2]; omega)
  have inj (i : ℕ) : Injective (pos i) :=
    (coordinates (n := n i)).1.comp Subtype.val_injective
  obtain ⟨i,j,lt,h,e,order,same⟩ :=
    select V pos label (fun i ↦ (num i,head i)) live inj
  have size : (heads (M i)).ncard = (heads (M j)).ncard :=
    congrArg Fin.val (congrArg Prod.fst h)
  obtain ⟨g,hg,agree⟩ := extendPairs (M i) (M j) (B i) (B j) e size order
    (fun x ↦ congrArg Prod.fst (same x))
  exact ⟨i,j,lt,congrArg Prod.snd h,g,e,hg,fun x ↦ ⟨agree x,congrArg Prod.snd (same x)⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Matching-preserving subsequence selection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem pairWords :
    open Relations Border Timed Signal in
    ∀ {I J : Type} [Fintype I] [Fintype J] (n : ℕ → ℕ) (M : ∀ i, Matching (n i)) (k : ℕ)
      (w : ∀ i, First (M i) → I) (head : ℕ → J), (∀ i, (breaks (M i)).ncard ≤ k) →
      ∃ i j, i < j ∧ head i = head j ∧ ∃ (g : Label (n i) → Label (n j))
        (e : First (M i) → First (M j)), Aligned (M i) (M j) g ∧
        ∀ u : First (M i), g u.val = (e u).val ∧ w i u = w j (e u) := pairWords_of_ordered orderedWords

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Representatives for each attainable boundary defect -/

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Function Signal Relations Border
open scoped Classical

theorem defectSize :
    open Finset Matrix Module Binary Cap Saturation in
    open Timed in
    ∀ {S T : Type} [Fintype S] [Fintype T] {n : ℕ} (P : Road n S T) (M : Matching n),
      (Set.range (defect P M)).ncard ≤ (discrepancies P M).ncard * Fintype.card (Bits S) := by
  intro S T _ _ n P M
  have sub : Set.range (defect P M) ⊆ discrepancies P M ×ˢ (Set.univ : Set (Bits S)) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x,rfl⟩,trivial⟩
  simpa only [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard sub

theorem representatives :
    open Finset Matrix Module Binary Cap Saturation in
    open Timed in
    ∀ {S T : Type} [Fintype S] [Fintype T] {n d : ℕ} (P : Road n S T) (M : Matching n),
      (Set.range (defect P M)).ncard ≤ d →
      ∃ f : Fin d → Bits (Fin (n+1)),
        (∀ x, ∃ t, defect P M (f t) = defect P M x) ∧ (∀ t, defect P M (f t) = 0 → f t = 0) := by
  intro S T _ _ n d P M size
  have zero : defect P M 0 = 0 := by
    have add := (endRules P).1 0 0 0 0
    rw [zero_add, zero_add, CharTwo.add_self_eq_zero] at add
    exact Prod.ext (funext fun i ↦ by simp [defect,add])
      (funext fun i ↦ by simp [defect,evaluate])
  let D := Set.range (defect P M)
  have pick (y : D) : ∃ x, defect P M x = y.val ∧ (y.val = 0 → x = 0) := by
    by_cases h : y.val = 0
    · exact ⟨0,zero.trans h.symm,fun _ ↦ rfl⟩
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,hx,fun e ↦ (h e).elim⟩
  choose f read clear using pick
  obtain ⟨e⟩ : Nonempty (D ↪ Fin d) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact size
  have : Nonempty D := ⟨⟨_,0,rfl⟩⟩
  refine ⟨f ∘ invFun e,?_,?_⟩
  · intro x
    let y : D := ⟨_,x,rfl⟩
    refine ⟨e y,?_⟩
    rw [comp_apply, leftInverse_invFun e.injective y, read]
  intro t h
  exact clear _ ((read (invFun e t)).symm.trans h)

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Equations for the common values on the pairs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem describe :
    ∀ {S T : Type} [Fintype S] [Fintype T] {n d : ℕ} (P : Road n S T) (M : Matching n),
      (Set.range (defect P M)).ncard ≤ d →
      ∃ w : Label n → Bits (Fin d), (∀ i, ¬primary M i → w i = 0) ∧ describes P M w := by
  intro S T _ _ n d P M small
  obtain ⟨U,size,members⟩ := encodable P M
  obtain ⟨w,skip,eq⟩ := weights M U (size.trans small)
  have same (x) (hx : defect P M x = 0) : paired M (ends P x 0) := by
    intro i
    have z : ends P x 0 i + ends P x 0 (M.mate i) = 0 :=
      congrFun (congrArg Prod.fst hx) i
    exact (by decide : ∀ a b : ZMod 2, a+b = 0 → b = a) _ _ z
  refine ⟨w,skip,fun y ↦ ?_⟩
  rw [eq,members]
  constructor
  · rintro ⟨agree,x,hx,h⟩
    refine ⟨x,hx,funext fun i ↦ ?_⟩
    by_cases hp : primary M i
    · exact congrFun h ⟨i,hp⟩
    rw [← same x hx i,← agree i]
    exact congrFun h ⟨M.mate i,((firstSide M).1 i).mpr hp⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨same x hx,x,hx,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Mates

end

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Timed Signal

theorem endpointOf (ng : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {S T : Type} [Fintype T] {n m d : ℕ} {M : Matching n} {N : Matching m}
      {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m}
      {P : Road n S T} {Q : Road m S T}, Embeds M N D E g → Encodes P M D → Encodes Q N E →
      path Q → admissible Q → m ≤ n)) (enc : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {S T : Type} [Fintype S] [Fintype T] {n k : ℕ} (P : Road n S T) (M : Matching n),
      (discrepancies P M).ncard ≤ k →
      ∃ D : Book n S T (k * Fintype.card (Bits S)), Encodes P M D)) (words : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {S T : Type} [Fintype S] [Fintype T] {d : ℕ}
      (n : ℕ → ℕ) (M : ∀ i, Matching (n i)) (D : ∀ i, Book (n i) S T d)
      (k : ℕ), (∀ i, (breaks (M i)).ncard ≤ k) →
      ∃ i j, i < j ∧ ∃ g, Embeds (M i) (M j) (D i) (D j) g)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {S T : Type} [Fintype S] [Fintype T] (k : ℕ), ∃ r : ℕ,
      ∀ {n : ℕ} (P : Road n S T) (M : Matching n), path P → admissible P →
      (breaks M).ncard ≤ k → (discrepancies P M).ncard ≤ k → n ≤ r := by
  intro S T _ _ k
  by_contra! unbounded
  choose n P M paths good few small large using unbounded
  choose D coded using fun r ↦ enc (P r) (M r) (small r)
  let seq : ℕ → ℕ := Nat.rec 0 (fun _ r ↦ n r)
  have inc : StrictMono (fun i ↦ n (seq i)) :=
    strictMono_nat_of_lt_succ fun i ↦ large (n (seq i))
  obtain ⟨i, j, lt, g, embed⟩ := words (fun i ↦ n (seq i)) (fun i ↦ M (seq i))
    (fun i ↦ D (seq i)) k (fun i ↦ few (seq i))
  exact (inc lt).not_ge (ng embed (coded (seq i)) (coded (seq j)) (paths (seq j)) (good (seq j)))

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Synchronizing both letters of each matched pair -/

namespace GroupOptimization.DeltaModularIP.Shared.Mates

theorem bookWords :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal in
    ∀ {S T : Type} [Fintype S] [Fintype T] {d : ℕ}
      (n : ℕ → ℕ) (M : ∀ i, Matching (n i)) (D : ∀ i, Book (n i) S T d)
      (k : ℕ), (∀ i, (breaks (M i)).ncard ≤ k) →
      ∃ i j, i < j ∧ ∃ g, Embeds (M i) (M j) (D i) (D j) g := by
  classical
  intro S T _ _ d n M D k few
  let _ : Fintype (Relations.Bits T) := Fintype.ofFinite _
  let _ : Fintype (Arg T d) := Fintype.ofFinite _
  let _ : Fintype (Arg T d → Relations.Bits (Fin d)) := Fintype.ofFinite _
  let tag (i : ℕ) (u : First (M i)) :=
    (letter (D i) u.val, letter (D i) ((M i).mate u.val))
  obtain ⟨i,j,lt,head,g,e,aligned,same⟩ :=
    pairWords n M k tag (fun i ↦ header (D i)) few
  refine ⟨i,j,lt,g,aligned,head,?_⟩
  intro v
  by_cases h : primary (M i) v
  · let u : First (M i) := ⟨v,h⟩
    change letter (D i) u.val = letter (D j) (g u.val)
    rw [(same u).1]
    exact congrArg Prod.fst (same u).2
  · let u : First (M i) := ⟨(M i).mate v, ((firstSide (M i)).1 v).mpr h⟩
    have back : (M i).mate u.val = v := (M i).twice v
    rw [← back, aligned.paired, (same u).1]
    exact congrArg Prod.snd (same u).2

end GroupOptimization.DeltaModularIP.Shared.Mates

/-! # Bounded data for every matched path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem encode :
    open Relations Border Timed Signal in
    ∀ {S T : Type} [Fintype S] [Fintype T] {n k : ℕ} (P : Road n S T) (M : Matching n),
      (discrepancies P M).ncard ≤ k →
      ∃ D : Book n S T (k * Fintype.card (Bits S)), Encodes P M D := by
  intro S T _ _ n k P M size
  have small := (defectSize P M).trans (Nat.mul_le_mul_right _ size)
  obtain ⟨f,all,zero⟩ := representatives P M small
  obtain ⟨w,skip,desc⟩ := describe P M small
  exact ⟨_,buildBook P M w f skip desc all zero⟩

end GroupOptimization.DeltaModularIP.Shared.Mates

end

/-! # Admissible paths with bounded matching errors have bounded length -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem endpointBound :
    open Relations Border Timed Signal in
    ∀ {S T : Type} [Fintype S] [Fintype T] (k : ℕ), ∃ r : ℕ,
      ∀ {n : ℕ} (P : Road n S T) (M : Matching n), path P → admissible P →
      (breaks M).ncard ≤ k → (discrepancies P M).ncard ≤ k → n ≤ r := endpointOf noGrowth encode bookWords

end GroupOptimization.DeltaModularIP.Shared.Mates

end
