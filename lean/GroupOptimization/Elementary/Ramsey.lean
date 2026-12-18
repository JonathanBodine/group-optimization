module

public import GroupOptimization.Elementary.Growth
public import GroupOptimization.Statements.OrderedReturns
import all GroupOptimization.Combinatorics.PairRamsey
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi

/-!
# Keeping the Ramsey parameter

Reuse DirectedPaths thinning and expose a power bound at the last pigeonhole
step. The two-direction test has four colors. Comparing p rows
simultaneously needs at most 3^(p²).

The selection proofs adapt the last steps of GroupOptimization.Combinatorics.PairRamsey,
GroupOptimization.Digraph.WholeRowGrid and GroupOptimization.EP.WellLinkedFenceSetup.
-/

namespace GroupOptimization.Elementary

open GroupOptimization.DirectedPaths

private theorem ramsey_le (c n : ℕ) : ramseyBound c n ≤ (c+1)^n := by
  induction n with
  | zero => simp [ramseyBound]
  | succ n ih =>
    rw [ramseyBound, pow_succ, mul_comm _ (c+1), add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))

@[expose] public section

def pairs (c h : ℕ) := (c+1)^(c*h+1)

theorem pair (c h : ℕ) (hc : 0 < c) : ∀ n : ℕ, pairs c h ≤ n →
    ∀ color : (i j : Fin n) → i < j → Fin c,
      ∃ S : Finset (Fin n), S.card = h ∧
        ∃ k : Fin c, ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i < j, color i j hij = k := by
  classical
  let m := c * h + 1
  intro n hn color
  let base : Fin c := ⟨0, hc⟩
  let color' (i j : Fin n) := if h : i < j then color i j h else base
  obtain ⟨T, _, ht, label, hl⟩ := first_color_subset hc color' m Finset.univ (by simpa using (ramsey_le c m).trans hn)
  obtain ⟨k, _, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i (_ : i ∈ T) => Finset.mem_univ (label i))
    (show (Finset.univ : Finset (Fin c)).card * h < T.card by simp [ht, m])
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hk.le
  refine ⟨S, hcard, k, ?_⟩
  intro i hi j hj hij
  obtain ⟨hiT, hlabel⟩ := Finset.mem_filter.mp (hS hi)
  simpa [color', hij] using (hl i hiT j (Finset.mem_filter.mp (hS hj)).1 hij).trans hlabel

def thin (m l : ℕ) := pairs 4 (max m l + 1)

theorem thin_family (m l : ℕ) : ∀ n, thin m l ≤ n → ∀ R : Fin n → Fin n → Prop,
    (∃ z, ∃ e : Fin m ↪ Fin n, ∀ i, e i ≠ z ∧ R z (e i)) ∨
    (∃ e : Fin l ↪ Fin n, ∀ i j, i ≠ j → ¬ R (e i) (e j)) := by
  classical
  let h := max m l + 1
  let C := Bool × Bool
  intro n hn R
  have card : Fintype.card C = 4 := by simp [C]
  have hN := pair (Fintype.card C) h Fintype.card_pos
  let color (i j : Fin n) : C := (decide (R i j), decide (R j i))
  obtain ⟨S,hS,c,hc⟩ := hN n (by rwa [card]) (fun i j _ => Fintype.equivFin C (color i j))
  let e := S.orderEmbOfFin hS
  let tag := (Fintype.equivFin C).symm c
  have eqtag (i j : Fin h) (hij : i < j) : color (e i) (e j) = tag :=
    (Fintype.equivFin C).eq_symm_apply.mpr
      (hc _ (S.orderEmbOfFin_mem hS i) _ (S.orderEmbOfFin_mem hS j) (e.strictMono hij))
  have hm : m ≤ max m l := le_max_left ..
  have hl : l ≤ h := (le_max_right ..).trans (Nat.le_succ _)
  let z : Fin h := ⟨0,Nat.zero_lt_succ _⟩
  let last : Fin h := Fin.last _
  let left : Fin m ↪ Fin h := (Fin.castLEOrderEmb (show m ≤ h by dsimp [h]; omega)).toEmbedding
  let right : Fin m ↪ Fin h := ⟨fun i => ⟨i.val+1,by dsimp [h]; omega⟩,
    by intro x y he; exact Fin.ext (by have := congrArg Fin.val he; simpa using this)⟩
  by_cases hf : tag.1 = true
  · refine Or.inl ⟨e z,right.trans e.toEmbedding,fun i => ?_⟩
    have less : z < right i := Nat.zero_lt_succ _
    have eq := congrArg Prod.fst (eqtag z (right i) less)
    exact ⟨(e.strictMono less).ne', of_decide_eq_true (eq.trans hf)⟩
  by_cases hb : tag.2 = true
  · refine Or.inl ⟨e last,left.trans e.toEmbedding,fun i => ?_⟩
    have less : left i < last := (show i.val < max m l from lt_of_lt_of_le i.isLt hm)
    have eq := congrArg Prod.snd (eqtag (left i) last less)
    exact ⟨(e.strictMono less).ne, of_decide_eq_true (eq.trans hb)⟩
  let b := Fin.castLEOrderEmb hl
  refine Or.inr ⟨(b.trans e).toEmbedding,fun i j hne hR => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hf ((congrArg Prod.fst (eqtag _ _ (b.strictMono hlt))).symm.trans (decide_eq_true hR))
  · exact hb ((congrArg Prod.snd (eqtag _ _ (b.strictMono hgt))).symm.trans (decide_eq_true hR))

def comparisons (p H minimum : ℕ) := max minimum (pairs ((3^p)^p) H)

theorem comparison (p H minimum : ℕ) :
    minimum ≤ comparisons p H minimum ∧ OrderedReturns.RamseySize (comparisons p H minimum) p H := by
  classical
  let C := Fin p → Fin p → Ordering
  let e := Fintype.equivFin C
  let size := comparisons p H minimum
  have hc : Fintype.card C = (3^p)^p := by
    simp [C, show Fintype.card Ordering = 3 by decide]
  have hn := pair (Fintype.card C) H Fintype.card_pos
  refine ⟨le_max_left .., fun color ↦ ?_⟩
  obtain ⟨S,hs,k,hk⟩ := hn size (by rw [hc]; exact le_max_right ..) (fun i j _ ↦ e (color i j))
  let emb := S.orderEmbOfFin hs
  exact ⟨emb,e.symm k, fun i j hij ↦ e.eq_symm_apply.mpr
    (hk _ (S.orderEmbOfFin_mem hs i) _ (S.orderEmbOfFin_mem hs j) (emb.strictMono hij))⟩

namespace Small

variable {α : Type*} {s x y z : α → ℕ}

theorem pairs (hx : Small s x) (hy : Small s y) :
    Small s (fun i ↦ Elementary.pairs (x i) (y i)) :=
  (hx.add (const 1)).pow ((hx.mul hy).add (const 1))

theorem thin (hx : Small s x) (hy : Small s y) :
    Small s (fun i ↦ Elementary.thin (x i) (y i)) :=
  (const 4).pairs ((hx.max hy).add (const 1))

theorem comparisons (hx : Small s x) (hy : Small s y) (hz : Small s z) :
    Small s (fun i ↦ Elementary.comparisons (x i) (y i) (z i)) :=
  hz.max ((((const 3).pow hx).pow hx).pairs hy)

end Small
end
end GroupOptimization.Elementary
