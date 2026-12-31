import GeneralDeltaChallenges.CliquePoleWires
import GeneralDeltaIP.CliqueMakeSeam.Basic
import GeneralDeltaIP.CliqueSpokes.Results

/-! # Joint rows of physical coordinates and terminal readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique.Physical

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}
    {L : Fin n → Set (M ⊕ E)}
    {m d a : ℕ} {D : Set M} {I : Set E} {S : Set (M ⊕ E)}
    {F : Set (Hub Y k)} {j₀ : F → E}
    {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}
    {b N : ℕ}

variable [Fintype M]

theorem scores_add (r₀ : Poles S F m → M) (p q : Bits M) (u v : Bits (Fin k)) :
    scores r₀ (p+q) (u+v) = scores r₀ p u + scores r₀ q v := by
  funext i
  rcases i with _ | (h | _) <;> try rfl
  change h.val.1 ⬝ᵥ ((fun y : Y ↦ p y.val) + (fun y : Y ↦ q y.val)) +
    h.val.2 ⬝ᵥ (u+v) = price h.val p u + price h.val q v
  rw [dotProduct_add,dotProduct_add,add_add_add_comm]
  rfl

theorem scores_zero (r₀ : Poles S F m → M) : scores r₀ 0 0 = 0 := by
  funext j
  rcases j with _ | (_ | _) <;> simp [scores,price,dotProduct]

variable [Fintype E]

def rows (U X : Space E) (P : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (r₀ : Poles S F m → M) :
    Relations.Rel E (Poles S F m) where
  carrier := {w | phys E _ w ∈ center U P ∧
    ∃ p u, Traced X f g (phys E _ w) p u ∧ scores r₀ p u = marks E _ w}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq,map_zero]
    exact ⟨Submodule.zero_mem _,0,0,fun _ _ ↦ by simp,scores_zero r₀⟩
  add_mem' := by
    rintro x y ⟨hx,p,u,tr,eq⟩ ⟨hy,q,v,tr',eq'⟩
    refine ⟨by rw [map_add]; exact Submodule.add_mem _ hx hy,p+q,u+v,?_,?_⟩
    · intro w hw
      rw [map_add,dotProduct_add,tr w hw,tr' w hw,dotProduct_add,dotProduct_add,
        add_add_add_comm]
    rw [map_add,scores_add,eq,eq']
  smul_mem' := by
    rintro a x ⟨hx,p,u,tr,eq⟩
    rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl
    · simp only [zero_smul,Set.mem_ofPred_eq,map_zero]
      exact ⟨Submodule.zero_mem _,0,0,fun _ _ ↦ by simp,scores_zero r₀⟩
    rw [one_smul]
    exact ⟨hx,p,u,tr,eq⟩

theorem columns (dualEq : dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (P : Set E) (r₀ : Poles S F m → M) :
    (rows U X P f g r₀).map (phys E _) = center U P := by
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩
    exact hw.1
  intro x hx
  obtain ⟨p,u,tr⟩ := (mem_iff_traced dualEq).mp hx.1
  exact ⟨Sum.elim x (scores r₀ p u),⟨hx,p,u,tr,rfl⟩,rfl⟩

theorem constant (U : Space E) (P : Set E) (vis : Visible X t f g R Y)
    (lay : Layout X t f g R Y D I S F j₀ r₀ L₀) :
    Sum.elim (0 : Bits E) (1 : Bits (Poles S F m)) ∈ rows U X P f g r₀ := by
  refine ⟨Submodule.zero_mem _,1,0,?_,?_⟩
  · change Traced X f g 0 1 0
    intro w hw
    simpa [dotProduct] using (vis.even w hw).symm
  change scores r₀ 1 0 = 1
  funext j
  rcases j with _ | (h | _) <;> try rfl
  have odd := (moveSpoke X t f g R Y vis (j₀ h) h.val (lay.selected h).2.1).2.1
  simpa [scores,price,dotProduct] using odd

end GroupOptimization.GeneralDeltaIP.Clique.Physical
