import GeneralDeltaChallenges.SwitchLists

/-! # Restricting a system of unit differences a second time -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}

theorem Units.comp {A : I → Bits V} {a : R → I} {x : R × Bool → V}
    (h : Units A a x) {b : J → R} (inj : Injective b) :
    Units A (a ∘ b) (x ∘ Prod.map b id) := by
  constructor
  · exact h.1.comp (inj.prodMap injective_id)
  intro i j
  change A (a (b i)) (x (b j,false)) - A (a (b i)) (x (b j,true)) = _
  simpa only [inj.eq_iff] using h.2 (b i) (b j)

theorem twoLists_of_one (one : OneList) : TwoLists := by
  intro R _
  obtain ⟨m,second⟩ := one (Fintype.card R)
  obtain ⟨n,first⟩ := one m
  refine ⟨n,?_⟩
  intro I V W _ A B size ai bi
  obtain ⟨a,x,inj,ha⟩ := first A size ai
  obtain ⟨b,y,inb,hb⟩ := second (B ∘ a) (by simp) (bi.comp inj)
  let e := Fintype.equivFin R
  exact ⟨a ∘ b ∘ e,_,_,inj.comp (inb.comp e.injective),
    ha.comp (inb.comp e.injective),hb.comp e.injective⟩

end GroupOptimization.GeneralDeltaIP.Switch
