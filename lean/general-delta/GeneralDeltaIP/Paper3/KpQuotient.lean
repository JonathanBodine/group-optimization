import GeneralDeltaIP.Paper3.KpGraphRank
import GeneralDeltaIP.Paper3.KpExtractResults

/-! # Projecting out a bounded-dimensional gain group -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

variable {j l n s : ℕ} {A R V₀ V₁ : Space E} {Q P : Set E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin j)}
    {e : Edge n → E}


theorem projections (j : ℕ) :
    ∃ p : Space (Fin j) → Bits (Fin j) →ₗ[ZMod 2] Bits (Fin j),
      ∀ Γ, LinearMap.ker (p Γ) = Γ := by
  choose D c using fun Γ : Space (Fin j) ↦ Γ.exists_isCompl
  exact ⟨fun Γ ↦ (D Γ).projection Γ (c Γ).symm,
    fun Γ ↦ Submodule.ker_projection (c Γ).symm⟩

theorem project_display (disp : SplitDisplay V₀ Q l t A R f g)
    (p : Bits (Fin j) →ₗ[ZMod 2] Bits (Fin j)) :
    ∃ V₁ ≤ V₀, SplitDisplay V₁ Q l t A R f (p.comp g) ∧
      distance V₀ V₁ ≤ finrank (ZMod 2) (LinearMap.ker p) := by
  let V₁ := dual (dual R ⊓ LinearMap.ker (p.comp g))
  have eq : dual V₁ = dual R ⊓ LinearMap.ker (p.comp g) := dual_dual _
  have le : R ≤ V₁ := by
    rw [← dual_dual R,← dual_dual V₁,eq]
    exact dual_antitone inf_le_left
  have sub : V₁ ≤ V₀ := by
    rw [← dual_dual V₁,← dual_dual V₀,eq,disp.extra]
    apply dual_antitone
    apply inf_le_inf le_rfl
    exact fun x hx ↦ LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero])
  have near := disp.dist
  rw [distance_comm,distance_of_le disp.le] at near
  refine ⟨V₁,sub,⟨le,?_,disp.visible,eq,disp.cells,disp.indecomposable,disp.marked⟩,?_⟩
  · rw [distance_comm,distance_of_le le]
    exact (Nat.sub_le_sub_right (Submodule.finrank_mono sub) _).trans near
  rw [← distance_dual,disp.extra,eq,inf_comm,inf_comm (dual R),LinearMap.ker_comp]
  refine (distance_inf_le ..).trans ?_
  have bound := Mark.distance_comap g ⊥ (LinearMap.ker p)
  rwa [Submodule.comap_bot,distance_of_le bot_le,finrank_bot,Nat.sub_zero] at bound

theorem restrict_join (join : U ⊔ R = V₀) (near : distance U V₀ ≤ j)
    (sub : V₁ ≤ V₀) (le : R ≤ V₁) :
    (V₁ ⊓ U) ⊔ R = V₁ ∧ distance (V₁ ⊓ U) V₁ ≤ j ∧
      distance U (V₁ ⊓ U) ≤ distance V₀ V₁ := by
  refine ⟨by rw [inf_sup_assoc_of_le U le,join,inf_eq_left.mpr sub],?_,?_⟩
  · have loss := (distance_inf_le U V₀ V₁).trans near
    rwa [inf_eq_right.mpr sub,inf_comm] at loss
  have start : U ≤ V₀ := join ▸ le_sup_left
  have loss := distance_inf_le V₀ V₁ U
  rwa [inf_eq_right.mpr start] at loss

theorem quotient_words (le : U ≤ V₀) (near : distance U V₀ ≤ j) :
    ∃ H : Space E, finrank (ZMod 2) H ≤ j ∧ V₀ ⊓ dual H = U := by
  obtain ⟨C,h⟩ := (dual V₀).exists_isCompl
  let H := C ⊓ dual U
  have sum : dual V₀ ⊔ H = dual U := by
    unfold H
    rw [← sup_inf_assoc_of_le C (dual_antitone le),h.sup_eq_top,top_inf_eq]
  have dis : dual V₀ ⊓ H = ⊥ := by rw [show H = C ⊓ dual U from rfl,← inf_assoc,h.inf_eq_bot,bot_inf_eq]
  refine ⟨H,?_,?_⟩
  · have rank := Submodule.finrank_sup_add_finrank_inf_eq (dual V₀) H
    rw [sum,dis,finrank_bot,add_zero] at rank
    rw [distance_comm,← distance_dual,distance_of_le (dual_antitone le),rank] at near
    rw [Nat.add_sub_cancel_left] at near
    exact near
  simpa only [dual_sup,dual_dual] using congrArg dual sum

def modelSize (j : ℕ) := (j+1)*(4*j+5)

/-- A large saturated gain model would give a family of disjoint four-point
columns after restricting to one of the disjoint submodels. -/
theorem exclude {T : E → Set M} {good : E → (M → Bits (Fin j)) → Prop}
    (flag : nonregularity U ≤ s)
    (small : ∀ i, (T i).ncard ≤ 3)
    (dv : dual V₀ = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (dr : dual R = A ⊓ LinearMap.ker f)
    (join : U ⊔ R = V₀) (near : distance U V₀ ≤ j)
    (release : Extract.Releases A t f g T good) :
    ∀ Γ, cliqueBound s < finrank (ZMod 2) (Γ : Space (Fin j)) →
      ¬ Gain.Saturated T good Γ (modelSize j) := by
  intro Γ high sat
  obtain ⟨P,list⟩ := Extract.extract (n := 4*j+5) (by omega) small dv dr join near release sat
  exact high.not_ge (Gain.rank_bound ((center_flag _ _).trans flag) (by omega) list)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
