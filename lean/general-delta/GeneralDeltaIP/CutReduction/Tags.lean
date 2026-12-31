import GeneralDeltaIP.CutReduction.System

/-! # Passing tags between corners and cuts

Recombine each residual tag with its three singleton prices. This
recovers an allowed tag and preserves both components of the total.
Conversely, subtracting those prices embeds any allowed assignment.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]
variable [Fintype V] {T : I → TransferTable G} {c : I → Fin 3 → V} {X : Finset V}

def decode (a : Index I → Tag G) (i : I) : Tag G :=
  a (.inl i) + ∑ j, a (.inr (i, j))

theorem allowed {a : Index I → Tag G} (ha : (system T c).Admits X a) (i : I) :
    (T i).allow (trace (c i) X) (decode a i) := by
  have right (j) : a (.inr (i, j)) = fixed T c X i j :=
    mem_singleton.mp (ha (.inr (i, j)))
  rw [decode, sum_congr rfl (fun j _ ↦ right j), fixed_sum]
  exact mem_offers.mp (ha (.inl i))

variable [Fintype I]

theorem total (a : Index I → Tag G) : ∑ i, decode a i = ∑ j, a j := by
  unfold Index at *
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [decode, sum_add_distrib]

theorem effective {a : I → Tag G}
    (ok : ∀ i, (T i).allow (trace (c i) X) (a i)) (nz : (∑ i, (a i).2) ≠ 0) :
    X ∈ (system T c).L ∧ (system T c).Effective X := by
  let b : Index I → Tag G := Sum.elim (fun i ↦ a i - (T i).price (trace (c i) X))
    (fun p ↦ fixed T c X p.1 p.2)
  have ha : (system T c).Admits X b := by
    rintro (i|⟨i, j⟩)
    · apply mem_offers.mpr
      change (T i).allow _ (a i - (T i).price _ + (T i).price _)
      rw [sub_add_cancel]
      exact ok i
    exact mem_singleton_self _
  have eq : decode b = a := by
    funext i
    simp [decode, b, fixed_sum]
  refine ⟨(mem_domain T c).mpr fun i ↦ ⟨_, ha (.inl i)⟩, b, ha, ?_⟩
  rw [← Prod.snd_sum, ← total, eq, Prod.snd_sum]
  exact nz

end GroupOptimization.GeneralDeltaIP.Packing.CutReduction
