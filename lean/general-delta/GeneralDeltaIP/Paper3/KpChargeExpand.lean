import GeneralDeltaIP.Paper3.KpChargeCore

/-!
# Extending the section response through private pivot equations
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} [Fintype E] [Fintype M] {k : ℕ}
    {X : Space E} {D : Set E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R T Y : Set M} {i : E} {w : Bits E}

variable (p : Pivot (privateSpace X t i) (t ⁻¹' {i}) D)
    (c : Core (center (privateSpace X t i) Dᶜ) D f g R Y i (sees X t f R i))

def combined := ((ordinary R f).comp p.lift) + c.resp.comp p.residue

theorem combined_eq (w : Bits E) :
    combined p c w = ordinary R f (p.lift w) + c.resp (p.residue w) := rfl

theorem combined_inside (sub : support w ⊆ D) : combined p c w = c.resp w := by
  rw [combined_eq,(p.kept sub).1,(p.kept sub).2,map_zero,zero_add]

theorem combined_conserve (mem : w ∈ privateSpace X t i) :
    combined p c w = ordinary R f w := by
  obtain ⟨eq,h⟩ := p.preserves mem
  rw [combined_eq,c.conserve _ h,eq,map_sub,add_sub_cancel]

def expandCore (vis : Visible X t f g R Y) (sub : D ⊆ t ⁻¹' {i}) :
    Core (privateSpace X t i) (t ⁻¹' {i}) f g R Y i (sees X t f R i) where
  pins := c.pins ∪ p.pins
  inside := Set.union_subset (c.inside.trans sub) (fun _ h ↦ h.1.1)
  resp := combined p c
  support := by
    intro w a nz
    by_cases n : ordinary R f (p.lift w) a ≠ 0
    · exact ordinary_support (p.lives _) n
    apply c.support (p.residue w)
    intro z
    apply nz
    rw [combined_eq,Pi.add_apply,not_ne_iff.mp n,z,zero_add]
  kills := by
    rintro e (inD|outside)
    · rw [combined_inside _ _ (single_support (c.inside inD))]
      exact c.kills _ inD
    obtain ⟨l,r⟩ := p.discarded (single_support outside)
    rw [combined_eq,l,r,map_zero,map_zero,zero_add]
  conserve := fun _ h ↦ combined_conserve p c h
  read := by
    intro q zero x tr off
    have traced : Traced (center (privateSpace X t i) Dᶜ) f g x q 0 :=
      fun _ h ↦ tr _ (Section.mem.mp h).1
    obtain ⟨v,read⟩ := c.realize zero traced (fun _ h ↦ off _ (.inl h))
    refine ⟨v,?_⟩
    intro e he
    let y : Bits E := Pi.single e 1
    have eq := Pasting.dot_eq (p.error (single_support he) (fun _ h ↦ (Section.mem.mp h).2))
      (show Set.EqOn x 0 p.pins from fun _ h ↦ off _ (.inr h))
    rw [sub_dotProduct,sub_dotProduct,dotProduct_zero,single_dotProduct,one_mul] at eq
    have calc' := sub_eq_iff_eq_add.mp (sub_eq_zero.mp eq)
    change x e = combined p c y ⬝ᵥ Sum.elim q v
    rw [combined_eq,add_dotProduct,ordinary_dot vis zero v (Section.mem.mp (p.lives y)).1,
      ← tr _ (p.lives y),← read _ (p.supported y),add_comm]
    exact calc'
  graph := by
    rcases c.graph with ⟨nt,j,slots,price⟩|⟨no,link⟩
    · left
      refine ⟨nt,j,?_,?_⟩
      · intro a ha
        have h := slots a ha
        exact ⟨sub h.1,(combined_inside _ _ (single_support h.1)).trans h.2⟩
      intro q u x tr off
      exact price q u x (fun _ h ↦ tr _ (Section.mem.mp h).1) (fun _ h ↦ off _ (.inl h))
    right
    refine ⟨?_,?_⟩
    · intro w
      rw [combined_eq,Pi.add_apply,no,add_zero]
      rfl
    intro a ha b hb ne
    obtain ⟨eq,e,he,resp,price⟩ := link a ha b hb ne
    refine ⟨eq,e,sub he,(combined_inside _ _ (single_support he)).trans resp,?_⟩
    intro q u x tr off
    exact price q u x (fun _ h ↦ tr _ (Section.mem.mp h).1) (fun _ h ↦ off _ (.inl h))

def expand (vis : Visible X t f g R Y) (sub : D ⊆ t ⁻¹' {i}) :
    Choice X t f g R Y i := (expandCore p c vis sub).choice vis

theorem expand_eq (vis : Visible X t f g R Y) (sub : D ⊆ t ⁻¹' {i}) (w : Bits E) :
    (expand p c vis sub).resp w = ordinary R f (p.lift w) + c.resp (p.residue w) := rfl

theorem expand_star (vis : Visible X t f g R Y) (sub : D ⊆ t ⁻¹' {i}) (w : Bits E) :
    (expand p c vis sub).resp w (.inr i) = c.resp (p.residue w) (.inr i) := by
  rw [expand_eq,Pi.add_apply]
  exact zero_add _

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
