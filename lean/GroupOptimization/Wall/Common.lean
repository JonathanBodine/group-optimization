module

public import GroupOptimization.Wall.Band

/-!
# A band with a common subgroup

Choosing a common subgroup for Theorem 1.3. At every strict descent the allowed subgroup
order falls by a factor of at least two. The number of levels is
exactly one plus the integer base-two logarithm.
-/

@[expose] public section

namespace GroupOptimization.Wall

open GainGraphs WallAccess PackingTransversals Sizes
open scoped Classical

variable {V E G : Type*} {D : GainMultidigraph V E G} {m w b i : ℕ}
  [AddCommGroup G] [Fintype G]

theorem falls {K H : AddSubgroup G} (h : H < K) (hk : Fintype.card K < 2^(i+1)) :
    Fintype.card H < 2^i := by
  have hd : Fintype.card H ∣ Fintype.card K := by
    simpa [Nat.card_eq_fintype_card] using AddSubgroup.card_dvd_of_le h.le
  have hlt : Fintype.card H < Fintype.card K := by
    simpa [Nat.card_eq_fintype_card] using AddSubgroup.card_lt_of_lt h
  obtain ⟨d,he⟩ := hd
  have hh := halved hlt he.symm
  rw [pow_succ] at hk
  omega

theorem final_scale {K : AddSubgroup G} (hm : 2 ≤ m) (hk : Fintype.card K < 2^(i+1)) :
    K ≠ ⊥ → 2 ≤ U m ^ i := by
  intro hn
  have hu := (extra hm).trans (margin hm).le
  cases i with
  | succ i => exact le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  | zero =>
    have : Subsingleton K := Fintype.card_le_one_iff_subsingleton.mp (by norm_num at hk; omega)
    exfalso
    apply hn
    apply le_bot_iff.mp
    intro g hg
    exact AddSubgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨g,hg⟩ : K) 0))

theorem level_bound {u : ℕ} (hu : u ≤ m) : u < 2 ^ L m :=
  hu.trans_lt (Nat.lt_pow_succ_log_self (by decide) m)

variable [Fintype V] [Fintype E]

end GroupOptimization.Wall
