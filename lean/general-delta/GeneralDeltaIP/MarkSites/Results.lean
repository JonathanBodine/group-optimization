import GeneralDeltaIP.MarkSites.Potentials
import GeneralDeltaIP.WingCost.Basic

/-! # Recovering the six edge voltages from the contracted sites -/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Block Wing

namespace Contraction

variable {ι V : Type} {G : Ends ι V} {S : Site → Set V}
    {v : V → ZMod 2} {q : Site → ZMod 2} {k : ZMod 2}

theorem edge (val : ∀ j, ∀ w ∈ S j, v w = q j + k)
    {t : ι} {i j : Site} (h : across G t (S i) (S j)) :
    G.diff v t = q i + q j := by
  obtain ⟨x,hx,y,hy,meet⟩ := h
  change v (G.head t) - v (G.tail t) = _
  rcases meet with ⟨p,r⟩ | ⟨p,r⟩
  · rw [p,r,val i x hx,val j y hy]
    exact (by decide : ∀ a b c : ZMod 2, b+c-(a+c) = a+b) _ _ _
  rw [p,r,val i x hx,val j y hy]
  exact (by decide : ∀ a b c : ZMod 2, a+c-(b+c) = a+b) _ _ _

theorem read (val : ∀ j, ∀ w ∈ S j, v w = q j + k)
    {r : Fin 3 → ι} {star outside : Bool} (h : Mark.Reads G r S star outside) (j : Fin 3) :
    G.diff v (r j) = voltage star (fun t ↦ q (.inl t)) (q (.inr outside)) j := by
  cases star with
  | true => exact edge val (h j)
  | false =>
    simp only [Mark.Reads,Bool.false_eq_true,ite_false] at h
    fin_cases j
    · exact edge val h.1
    · exact edge val h.2.1
    exact edge val h.2.2

end Contraction

theorem contractSites : ContractSites := by
  intro ι V n G W S r f cog b h inside outside
  refine ⟨Contraction.pins G S,fun x ↦ ?_⟩
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    obtain ⟨⟨v,rfl⟩,zero⟩ := mem_center_iff.mp hy
    choose q val using Contraction.constant h zero i
    have agree (j) (w) (hw : w ∈ S i j) : v w = q j + 0 := by rw [add_zero,val j w hw]
    exact ⟨fun j ↦ q (.inl j),q (.inr false),q (.inr true),
      Contraction.read agree (inside i),Contraction.read agree (outside i)⟩
  intro paint
  choose a u z left right using paint
  let q (i : Fin n) : Site → ZMod 2 := Sum.elim (a i) (fun t ↦ if t then z i else u i)
  obtain ⟨v,k,pin,val⟩ := Contraction.extend h q
  refine ⟨G.diff v,mem_center_iff.mpr ⟨⟨v,rfl⟩,pin⟩,?_⟩
  funext ⟨i,t⟩
  cases t with
  | inl j => exact (Contraction.read (val i) (inside i) j).trans (left i j).symm
  | inr j => exact (Contraction.read (val i) (outside i) j).trans (right i j).symm

end GroupOptimization.GeneralDeltaIP.Mark
