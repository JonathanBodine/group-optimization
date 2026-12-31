import GeneralDeltaChallenges.SectorsSplit
import GeneralDeltaIP.CarveRim.Results
import GeneralDeltaIP.CarveAttach.Results

/-! # The two sets of opposite contacts lie on different sides -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Sectors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

theorem inverse (reg : Region a b H z c d t 1 A) :
    Region a b H z c d t 0 (closed z A)ᶜ := by
  refine ⟨Set.disjoint_left.mpr fun x hx hy ↦ hx (Or.inr hy),?_⟩
  intro v hv i hi hit
  obtain ⟨eq,same⟩ := reg.inc v hv i hi hit
  refine ⟨?_,same⟩
  simp only [Set.mem_compl_iff,closed,Set.mem_union,hv,or_false,eq]
  exact (by decide : ∀ x : ZMod 2, ¬ x = 1 ↔ x = 0) _

theorem dichotomy (pg : Page a b H p c d q z e t A)
    (tied : Tied a b H S) (dis : Disjoint S (Set.range z)) :
    S ⊆ A ∨ Disjoint S (closed z A) := by
  by_cases h : (S ∩ A).Nonempty
  · exact Or.inl ((attach pg.row pg.col pg.reg).2.2.1 S tied dis h)
  exact Or.inr (Set.disjoint_left.mpr fun i hi v ↦ v.elim
    (fun a ↦ h ⟨i,hi,a⟩) (Set.disjoint_left.mp dis hi))

theorem split_of (deny : Same) : Split := by
  intro E V F _ m n a b H p c d q z e t A Q I O wit pg fr circ opp
  have ord := order wit pg.row pg.col pg.sep
  rcases dichotomy pg opp.inner (opp.outI.mono_right circ.sub) with hi|hi <;>
    rcases dichotomy pg opp.outer (opp.outO.mono_right circ.sub) with ho|ho
  · exact (deny 1 pg.col pg.reg (ord 1) fr circ opp hi ho).elim
  · exact Or.inl ⟨hi,ho⟩
  · exact Or.inr ⟨ho,hi⟩
  exact (deny 0 pg.col (inverse pg.reg) (ord 0) fr circ opp
    (fun _ h ↦ Set.disjoint_left.mp hi h) (fun _ h ↦ Set.disjoint_left.mp ho h)).elim

end GroupOptimization.GeneralDeltaIP.Sectors
