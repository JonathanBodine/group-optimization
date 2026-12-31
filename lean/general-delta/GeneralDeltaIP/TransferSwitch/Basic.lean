import GeneralDeltaChallenges.TransferOrient
import GeneralDeltaIP.ConsoleKit.Results

/-! # Converting the register exchange to an exchange of path values -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.GeneralDeltaIP.Alignment GroupOptimization.GeneralDeltaIP.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

theorem switchOf (impl : Implement) (run : Sequence) : Switch := by
  intro n C S T _ P o h u L l r route tip order align
  obtain ⟨f,can,effect⟩ := run _ _ (impl P o h u L l r route tip order align)
  have lift : performs P o (fun _ _ a b ↦ extras b = extras a ∧
      sites b L.far = sites a L.near ∧ sites b L.mid = sites a L.mid ∧ fixed l r a b) := by
    apply weaken can
    rintro x z a b ⟨e,off⟩
    have hv := effect (inspect L (u x z) a)
    rw [← e] at hv
    refine ⟨?_,add_right_cancel hv.1,add_right_cancel hv.2.1,off⟩
    funext s
    cases s
    exact hv.2.2
  rcases order with order|order
  · refine ⟨L.mid,L.near,L.far,L.mid,?_,?_,?_⟩
    · unfold occupied; omega
    · unfold occupied; omega
    apply weaken lift
    rintro x z a b ⟨e,one,two,off⟩
    exact ⟨e,fun _ ↦ ⟨one,two,fun t ht ↦ off t (by unfold betweenSites; omega)⟩⟩
  · refine ⟨L.near,L.mid,L.mid,L.far,?_,?_,?_⟩
    · unfold occupied; omega
    · unfold occupied; omega
    apply weaken lift
    rintro x z a b ⟨e,one,two,off⟩
    exact ⟨e,fun _ ↦ ⟨two,one,fun t ht ↦ off t (by unfold betweenSites; omega)⟩⟩

theorem finiteSingleOf (no : NoSwap) (relays : Route) (terminal : Node) (choose : Orient)
    (exchange : Switch) : FiniteSingle := by
  intro S T _ _
  obtain ⟨b,stop⟩ := no S T
  refine ⟨b+4,by omega,?_⟩
  rintro n C P q h valid path paint short c i ⟨left,right⟩ singleton
  by_contra bad
  let l : Fin (n+1) := ⟨i.val-4,by omega⟩
  let r : Fin (n+1) := ⟨i.val+4,by omega⟩
  have il : l.val+4 = i.val := by dsimp [l]; omega
  have ir : i.val+4 = r.val := rfl
  obtain ⟨L,tip,order,aligned⟩ := choose h i l r il ir short bad
  have slot := terminal P (start P q) c L.tip (tip.symm ▸ singleton)
  obtain ⟨a,d,e,f,ad,ef,swap⟩ :=
    exchange P _ h _ L l r (relays P q h path paint) slot order aligned
  exact stop P q valid path l r a d e f ⟨by omega,by omega⟩ ad ef swap

end GroupOptimization.GeneralDeltaIP.Transfer
