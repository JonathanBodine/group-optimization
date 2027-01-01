import GeneralDeltaIP.AstraPacking.Sink
import GeneralDeltaIP.AstraPacking.Requests
import GeneralDeltaIP.DeviceLoads.Results

/-! # Reading a bank at an incident slot of the sink -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing GroupConstrainedIP
variable {D : Arena N n e} {I : Type} [Fintype I] {w : I → ℝ}
  {γ : (Fin N → ℤ) →+ G} {H : AddSubgroup G} {x : I → Fin n → ℤ} {k J : ℕ}
variable (P : Node G D b l) {A : P.Local} {t : Transfer} {a : G}

theorem realization (model : P.Models A) (r) :
    offer (A.arm r) t a ↔
      ∃ u, P.Legal r u ∧ P.signal r u = t ∧ P.label (P.clip r u) = a := by
  constructor
  · rintro ⟨x,hx,tx,px⟩
    obtain ⟨u,h,read,eq⟩ := (model.2 r t a _).mp ⟨x,hx,tx,px,rfl⟩
    exact ⟨u,h,read,congrArg Prod.fst eq⟩
  rintro ⟨x,h,read,rfl⟩
  obtain ⟨u,lift,eq,pay,_⟩ := (model.2 r t _ (P.pay r x).2).mpr ⟨x,h,read,rfl⟩
  exact ⟨u,lift,eq,pay⟩

theorem at_bank (model : P.Models A) (all : P.R = univ)
    {j : Fin l} (hj : P.L.S.incident P.u j) :
    offer (A.arm (.inr j)) t a ↔
      offer (bank P.L (wing P.L.S P.u j) j P.label) t a := by
  let U := wing P.L.S P.u j
  have owner (i) : P.hub.owner i = .inr j ↔ P.L.home i ∈ U :=
    P.hub.own_right.trans (and_iff_right hj)
  have clip : P.clip (.inr j) = restrict P.L U := by
    ext u i
    simp [Node.clip,restrict,owner]
  have eq (u : Fin n → ℤ) : P.Legal (.inr j) u ↔ (bank P.L U j P.label).Lift u := by
    have bits : P.bits (.inr j) = (bank P.L U j P.label).F := by
      simp [Node.bits,bank,owner]
    have pin : P.pins (.inr j) = ∅ := by simp [Node.pins,all]
    unfold Node.Legal
    rw [bits,pin]
    rfl
  rw [realization P model]
  simp only [Node.signal,ite_eq_left hj,eq,clip]
  rfl

variable [Fintype G]

def high (J : ℕ) (r : Fin N ⊕ Fin l) (t : Transfer) : Prop :=
  match r with
  | .inl _ => False
  | .inr j => P.L.S.incident P.u j ∧ large (bank P.L univ j P.label) (rate (Fintype.card G) J) t

def Center (J : ℕ) := P.R = univ ∧
  ∀ j, P.L.S.incident P.u j → ready P.L P.label J j (wing P.L.S P.u j)

theorem prices (model : P.Models A) (cen : Center P J) (r) :
    Rates (A.arm r) (high P J r) := by
  rcases r with i|j
  · refine ⟨0,?_,fun _ _ h ↦ False.elim h⟩
    intro a h
    obtain ⟨u,_,sig,rfl⟩ := (realization P model _).mp h
    have zz : P.clip (.inl i) u = 0 := by
      funext k
      by_cases own : P.hub.owner k = .inl i
      · have eq : k = i := by simpa [eq_comm] using (P.hub.own_left.mp own).1
        subst k
        have e := congrFun sig 0
        have nz : P.L.sign (D.π i) ≠ 0 := by
          intro no
          simpa [no] using P.L.unit (D.π i)
        change P.L.sign (D.π i) * P.clip (.inl i) u i = 0 at e
        exact (mul_eq_zero.mp e).resolve_left nz
      · simp [Node.clip,own]
    rw [zz,map_zero]; rfl
  by_cases hj : P.L.S.incident P.u j
  · obtain ⟨c,zero,charge⟩ := cen.2 j hj
    exact ⟨c,fun a ha ↦ zero a ((at_bank P model cen.1 hj).mp ha),
      fun t ht h i a ha ↦ charge t ht h.2 i a ((at_bank P model cen.1 hj).mp ha)⟩
  refine ⟨0,?_,fun _ _ h ↦ (hj h.1).elim⟩
  intro a h
  obtain ⟨u,_,_,rfl⟩ := (realization P model _).mp h
  rw [P.idle hj,map_zero]; rfl

theorem capacity (model : P.Models A) (cen : Center P J) (r)
    (h : high P J r t) : (A.arm r).Can ((threshold (Fintype.card G) J : ℤ) • t) := by
  rcases r with i|j
  · exact False.elim h
  have large : (bank P.L univ j P.label).Can ((threshold (Fintype.card G) J : ℤ) • t) := h.2
  obtain ⟨u,hx,tx⟩ := full P.L (wing P.L.S P.u j) j _ large
  obtain ⟨v,hv,tv,_⟩ := (at_bank P model cen.1 h.1).mpr ⟨u,hx,tx,rfl⟩
  exact ⟨_,hv,tv⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
