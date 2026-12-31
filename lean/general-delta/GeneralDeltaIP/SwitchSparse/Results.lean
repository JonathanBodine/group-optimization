import GeneralDeltaIP.SwitchSparse.Basic
import GeneralDeltaIP.SwitchInterior.Results
import GeneralDeltaIP.SwitchChoose.Results
import GeneralDeltaIP.SwitchTemplates.Results

/-! # Interior correction from distinct restrictions to two subsets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {S T X Y : Set V} {D : Set I} {b : I → Bits V}

theorem repair : Repair := repair_of_templates templates

theorem sparseBound : SparseBound := by
  intro m
  obtain ⟨h,n,bound⟩ := interiorBound m
  refine ⟨h,3*n,?_⟩
  intro E V I _ _ _ a z A S even mobile no
  obtain ⟨D,X,Y,best⟩ := choose A S
  obtain ⟨x,y,dis,ia,ib⟩ := best.1
  have inj : Injective (Subtype.val : D → I) := Subtype.val_injective
  have rich : Rich (A ∘ (Subtype.val : D → I)) S :=
    ⟨X,Y,x,y,dis,fun i l eq ↦ inj (ia i.property l.property eq),
      fun i l eq ↦ inj (ib i.property l.property eq)⟩
  have size := bound a z (A ∘ (Subtype.val : D → I)) S (fun i ↦ even i.val) mobile
    (fun minor ↦ no ((rowMinor _ _ A Subtype.val inj).trans minor)) rich
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at size
  obtain ⟨U,rank,good⟩ := repair _ _ _ _ _ best
  exact ⟨U,rank.trans (Nat.mul_le_mul_left _ size),good⟩

end GroupOptimization.GeneralDeltaIP.Switch
