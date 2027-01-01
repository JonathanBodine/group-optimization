import GeneralDeltaIP.Paper6.TableScalar
import GeneralDeltaIP.FlowAnchor.Marginal

/-! # Polynomial length and constantly many step types

Merge all stationary occurrences into one. The number of moving
occurrences is bounded by the sum of the three coordinate widths.
A type records only the key and gain, not the assigned price. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Compact

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open scoped Classical

variable {G D : Type} [AddCommGroup G] {T : Menu G} {i j : Fin T.size}

structure Schedule (T : Menu G) (i j : Fin T.size) (D : Type) [Fintype D] where
  q : D → Triple
  h : D → G
  c : D → ℤ
  keys : ∑ k, q k = T.q j - T.q i
  gain : ∑ k, h k = T.h j - T.h i
  cost : ∑ k, c k = T.c j - T.c i
  good : ∀ k, q k ∈ UnitTransferOrZero ∧ ConformalTo (q k) (T.q j - T.q i)
  sub : ∀ S : Finset D, ∃ k, T.q k = T.q i + ∑ a ∈ S, q a ∧
      T.h k = T.h i + ∑ a ∈ S, h a ∧ T.c k ≤ T.c i + ∑ a ∈ S, c a

theorem schedule (ex : T.Exchange) (i j : Fin T.size) :
    ∃ (d : ℕ), Nonempty (Schedule T i j (Fin d)) := by
  obtain ⟨d,v,g,w,q,h,c,p,u⟩ := ex i j
  refine ⟨d,⟨v,g,w,q,h,c,p,fun S ↦ ?_⟩⟩
  obtain ⟨_,⟨a,ka,ha,rfl⟩,le⟩ := u S
  exact ⟨a,ka,ha,le⟩

theorem as_exchange (all : ∀ i j, ∃ (D : Type) (_ : Fintype D), Nonempty (Schedule T i j D)) :
    T.Exchange := by
  intro i j
  obtain ⟨D,_,⟨P⟩⟩ := all i j
  let e := (Fintype.equivFin D).symm
  refine ⟨_,P.q ∘ e,P.h ∘ e,P.c ∘ e,(e.sum_comp P.q).trans P.keys,
    (e.sum_comp P.h).trans P.gain,(e.sum_comp P.c).trans P.cost,fun k ↦ P.good _,fun S ↦ ?_⟩
  obtain ⟨a,u,v,w⟩ := P.sub (S.image e)
  rw [sum_image e.injective.injOn] at u v w
  exact ⟨_,⟨a,u,v,rfl⟩,w⟩

theorem width (ex : T.Exchange) (i j : Fin T.size) (k : Fin 3) :
    |(T.q j - T.q i) k| ≤ T.size := by
  obtain ⟨l,u,C,ok,_,small⟩ := Tables.scalarStructure T (Nat.zero_lt_of_lt i.isLt) ex
  have a := ok.inBox i
  have b := ok.inBox j
  rw [Pi.sub_apply,abs_le]
  exact ⟨by linarith [a.2.2 k,b.2.1 k,small k],by linarith [a.2.1 k,b.2.2 k,small k]⟩

namespace Schedule

variable [Fintype D] (P : Schedule T i j D)

abbrev Slots := Option {l // P.q l ≠ 0}

def slot (l : D) : P.Slots := if h : P.q l ≠ 0 then some ⟨l,h⟩ else none

theorem short (ex : T.Exchange) : Fintype.card P.Slots ≤ 3 * T.size + 1 := by
  unfold Slots
  rw [Fintype.card_option,Fintype.card_subtype]
  apply Nat.add_le_add_right
  let f (l : D) := ∑ k, |P.q l k|
  have row (k : Fin 3) : ∑ l, |P.q l k| = |(T.q j - T.q i) k| := by
    rw [← P.keys,Finset.sum_apply]
    rcases Flow.Tables.same_sign (fun l ↦ (P.good l).2) k with h|h
    · rw [abs_of_nonneg (sum_nonneg fun l _ ↦ h l)]
      exact sum_congr rfl fun l _ ↦ abs_of_nonneg (h l)
    rw [abs_of_nonpos (sum_nonpos fun l _ ↦ h l),← sum_neg_distrib]
    exact sum_congr rfl fun l _ ↦ abs_of_nonpos (h l)
  have count : (↑(univ.filter fun l ↦ P.q l ≠ 0).card : ℤ) ≤ ∑ l, f l := by
    rw [← sum_boole]
    apply sum_le_sum
    intro l _
    by_cases ne : P.q l = 0
    · simp [f,ne]
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
    change P.q l k ≠ 0 at hk
    rw [ite_eq_left ne]
    exact (show 1 ≤ |P.q l k| from abs_pos.mpr hk).trans
      (single_le_sum (fun a _ ↦ abs_nonneg (P.q l a)) (mem_univ k))
  unfold f at count
  rw [sum_comm] at count
  have h := count.trans (sum_le_sum fun k _ ↦ (row k).trans_le (width ex i j k))
  simp at h
  exact_mod_cast h

def bundle {H : Type} [AddCommMonoid H] (f : D → H) (k : P.Slots) :=
  ∑ l with P.slot l = k, f l

theorem bundle_key : ∀ k, P.bundle P.q k ∈ UnitTransferOrZero ∧
    ConformalTo (P.bundle P.q k) (T.q j - T.q i) := by
  rintro (_|⟨k,hk⟩)
  · have zero : P.bundle P.q none = 0 := by
      refine sum_eq_zero fun l hl ↦ ?_
      have h := (mem_filter.mp hl).2
      by_contra ne
      simp [slot,ne] at h
    simp [zero,UnitTransferOrZero,W,ConformalTo]
  have eq : P.bundle P.q (some ⟨k,hk⟩) = P.q k := by
    unfold bundle
    rw [sum_eq_single k]
    · intro l hl ne
      have h := (mem_filter.mp hl).2
      by_contra nz
      simp [slot,nz,ne] at h
    simp [slot,hk]
  rw [eq]
  exact P.good k

def packed : Schedule T i j P.Slots where
  q := P.bundle P.q
  h := P.bundle P.h
  c := P.bundle P.c
  keys := (sum_fiberwise univ P.slot _).trans P.keys
  gain := (sum_fiberwise univ P.slot _).trans P.gain
  cost := (sum_fiberwise univ P.slot _).trans P.cost
  good := P.bundle_key
  sub S := by
    unfold bundle
    rw [sum_fiberwise_eq_sum_filter,sum_fiberwise_eq_sum_filter,sum_fiberwise_eq_sum_filter]
    exact P.sub _

end Schedule
end GroupOptimization.GeneralDeltaIP.Paper.S6.Compact
