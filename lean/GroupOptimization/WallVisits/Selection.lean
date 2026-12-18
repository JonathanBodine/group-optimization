module

public import GroupOptimization.WallBridge.Panel
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Greedy selection from first visits

Paper II, Claim C.A. At each step the entire current batch can be
used afresh. A single ordering of the lines records the witness
for every successive pair of batches.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Visits

open DirectedPaths FenceTraversals Finset

def lines (s l : ℕ) := s*(l+1)
def batch (s l : ℕ) := (s-1)*lines s l + 1
def amount (s l : ℕ) := l * batch s l

variable {s l n b : ℕ}

/-- Flatten a block index and a position in the block. -/
def slot (i : Fin n) (a : Fin b) : Fin (n*b) :=
  ⟨i.val*b+a.val,by
    have h := Nat.mul_le_mul_right b i.isLt
    rw [Nat.succ_mul] at h
    omega⟩

theorem before {i j : Fin n} (h : i < j) (a t : Fin b) : slot i a < slot j t := by
  have he := Nat.mul_le_mul_right b (show i.val+1 ≤ j.val from h)
  rw [Nat.succ_mul] at he
  change i.val*b+a.val < j.val*b+t.val
  omega

theorem unique {i j : Fin n} {a t : Fin b} (h : slot i a = slot j t) : i = j ∧ a = t := by
  rcases lt_trichotomy i j with hl|rfl|hl
  · exact ((before hl a t).ne h).elim
  · have he : i.val*b+a.val = i.val*b+t.val := congrArg Fin.val h
    exact ⟨rfl,Fin.ext (by omega)⟩
  exact ((before hl t a).ne h.symm).elim

theorem occupy (i : Fin (n*b)) : ∃ j a, slot (n := n) (b := b) j a = i := by
  have hb : 0 < b := Nat.pos_of_mul_pos_left i.pos
  exact ⟨⟨i.val / b,(Nat.div_lt_iff_lt_mul hb).mpr i.isLt⟩,
    ⟨i.val % b,Nat.mod_lt _ hb⟩,Fin.ext (Nat.div_add_mod' _ _)⟩

private theorem order_selection {α : Type*} [DecidableEq α] (R : Fin n → α → α → Prop)
    (pick : ∀ i A, (A : Finset α).Nonempty → ∃ x ∈ A, ∀ y ∈ A, x ≠ y → R i x y)
    (A : Finset α) (ha : A.card = n) :
    ∃ e : Fin n ↪ α, (∀ i, e i ∈ A) ∧ ∀ i j, i < j → R i (e i) (e j) := by
  induction n generalizing A with
  | zero => exact ⟨⟨Fin.elim0,fun i ↦ Fin.elim0 i⟩,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,hx,hs⟩ := pick 0 A (card_pos.mp (by omega))
    obtain ⟨e,he,hr⟩ := ih (fun i ↦ R i.succ) (fun i ↦ pick i.succ)
      (A.erase x) (by rw [card_erase_of_mem hx,ha]; omega)
    let f : Fin (n+1) → α := Fin.cons x e
    have inj : Function.Injective f := by
      intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact fun _ ↦ rfl
      · exact fun h ↦ ((mem_erase.mp (he _)).1 (by simpa [f] using h.symm)).elim
      · exact fun h ↦ ((mem_erase.mp (he _)).1 (by simpa [f] using h)).elim
      · exact fun h ↦ congrArg Fin.succ (e.injective (by simpa [f] using h))
    refine ⟨⟨f,inj⟩,?_,?_⟩
    · intro i
      induction i using Fin.cases
      · exact hx
      · rename_i i
        simpa [f] using (mem_erase.mp (he i)).2
    intro i j
    change i < j → R i (f i) (f j)
    induction j using Fin.cases
    · exact fun h ↦ (Fin.not_lt_zero _ h).elim
    rename_i j
    induction i using Fin.cases
    · intro _
      rw [show f 0 = x from rfl,show f j.succ = e j by simp [f]]
      exact hs _ (mem_erase.mp (he j)).2 (mem_erase.mp (he j)).1.symm
    · rename_i i
      simpa [f] using hr i j

/-- In each of the l batches, s assigned lines precede every next
assigned line in at least s paths, with the paths allowed to depend
on the pair of lines. -/
theorem assign (hs : 1 ≤ s) (hl : 2 ≤ l)
    (first : Fin l → Fin (batch s l) → Fin (lines s l) → ℕ) :
    ∃ e : Fin (l+1) → Fin s → Fin (lines s l),
      (∀ i j a b, e i a = e j b → i = j ∧ a = b) ∧
      ∀ (i : Fin l) (a b : Fin s), ∃ pick : Fin s ↪ Fin (batch s l),
        ∀ t, first i (pick t) (e i.castSucc a) ≤ first i (pick t) (e i.succ b) := by
  classical
  let index (t : Fin ((l+1)*s)) : Fin l :=
    if h : t.val/s < l then ⟨_,h⟩ else ⟨0,by omega⟩
  let R (t : Fin ((l+1)*s)) (x y : Fin (lines s l)) :=
    ∃ pick : Fin s ↪ Fin (batch s l), ∀ a,
      first (index t) (pick a) x ≤ first (index t) (pick a) y
  have pick (t) (A : Finset (Fin (lines s l))) (h : A.Nonempty) :
      ∃ x ∈ A, ∀ y ∈ A, x ≠ y → R t x y := by
    choose f hf hm using fun i ↦ A.exists_min_image (first (index t) i) h
    have big : A.card * (s-1) < (univ : Finset (Fin (batch s l))).card := by
      rw [card_univ,Fintype.card_fin,batch,Nat.mul_comm (s-1)]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by simpa using A.card_le_univ))
    obtain ⟨x,hx,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun i _ ↦ hf i) big
    let S := univ.filter fun a ↦ f a = x
    have hsize : s ≤ S.card := by change s-1 < S.card at hc; omega
    let d := S.orderEmbOfCardLe hsize
    refine ⟨x,hx,fun y hy _ ↦ ⟨d.toEmbedding,fun a ↦ ?_⟩⟩
    have he : f (d a) = x := (mem_filter.mp (S.orderEmbOfCardLe_mem _ _)).2
    exact he ▸ hm (d a) y hy
  obtain ⟨g,_,hg⟩ := order_selection R pick (univ : Finset (Fin (lines s l)))
    (by rw [card_univ,Fintype.card_fin,lines,Nat.mul_comm])
  refine ⟨fun i a ↦ g (slot i a),fun _ _ _ _ he ↦ unique (g.injective he),fun i a b ↦ ?_⟩
  have he : index (slot i.castSucc a) = i := by
    have hv : (slot i.castSucc a).val/s = i.val := by
      change (i.val*s + a.val) / s = i.val
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs,Nat.div_eq_of_lt a.isLt,Nat.zero_add]
    unfold index
    split
    · exact Fin.ext hv
    · omega
  have hr := hg (slot i.castSucc a) (slot i.succ b) (before Fin.castSucc_lt_succ _ _)
  unfold R at hr
  rwa [he] at hr

end GroupOptimization.WallBridge.Visits
