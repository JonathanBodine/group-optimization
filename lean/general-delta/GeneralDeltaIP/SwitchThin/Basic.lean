import GeneralDeltaChallenges.SwitchFrames
import GeneralDeltaIP.SwitchRectangle.Results
import GeneralDeltaIP.GridTransfer.Minor

/-! # Restricting a freely switchable array to a rectangle -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Function

/-- Restriction to the same indices on the two axes and the output
rectangle preserves both distinguished unit entries of every row. -/
private theorem restrict_toggle {p q m : ℕ} (A : Rect p q → Bits (Axis p q))
    {a : Fin m → Fin p} {b : Fin m → Fin q} (ha : Injective a) (hb : Injective b)
    (X Y : Fin m → Bits (Fin m))
    (left : ∀ i j l, A (a i,b j) (.inl (a l)) = X i l)
    (right : ∀ i j l, A (a i,b j) (.inr (b l)) = Y j l)
    (u v : Bits (Rect m m)) :
    (fun e k ↦ toggle A (extend (Prod.map a b) u 0) (extend (Prod.map a b) v 0)
      (Prod.map a b e) (Sum.map a b k)) =
    toggle (p := m) (q := m) (fun e ↦ Sum.elim (X e.1) (Y e.2)) u v := by
  have inj := ha.prodMap hb
  funext e k
  simp only [toggle,Pi.add_apply,inj.extend_apply]
  obtain ⟨i,j⟩ := e
  cases k <;> simp [Pi.single_apply,ha.eq_iff,hb.eq_iff,left,right]

theorem thinBlock_of_minor (minor : FrameMinor) : ThinBlock := by
  intro m
  obtain ⟨p,q,choose⟩ := rectangle m
  refine ⟨p,q,?_⟩
  rintro E _ U ⟨A,free⟩
  obtain ⟨a,b,X,Y,ha,hb,left,right⟩ := choose
    (fun i j l ↦ A (i,j) (.inl l)) (fun i j l ↦ A (i,j) (.inr l))
  refine ⟨X,Y,fun u v ↦ ?_⟩
  rw [← restrict_toggle A ha hb X Y left right u v]
  exact (free _ _).trans (minor _ _ _ (ha.prodMap hb) (ha.sumMap hb))

end GroupOptimization.GeneralDeltaIP.Switch
