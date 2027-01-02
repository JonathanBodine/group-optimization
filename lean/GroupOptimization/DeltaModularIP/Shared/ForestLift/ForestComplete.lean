import GroupOptimization.DeltaModularIP.Shared.ForestLift.ForestPattern
import GroupOptimization.DeltaModularIP.Shared.StarRepair.StarAtlas

/-! # The signed comparison on the components meeting the last deletion set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open StarRepair Subdivision

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

variable {a z : E → V} {A : Fin 4 → Finset V} {M : Fin 4 → V → E → ℚ}
    {L : Submodule ℚ (E → ℚ)} {P : Set E}

theorem local_basis [Fintype V] [Fintype E] {D : ℕ} (cap : rho L ≤ D)
    (close : distance (modTwo L) (tension (ZMod 2) a z) ≤ k)
    (trial : Atlas L a z A M b) (h : Sector a z A T P)
    (B : Basis T (a ∘ (Subtype.val : P → E)) (z ∘ Subtype.val))
    (known : ∀ t i, onDomain a z A (B.atEdge t) i) :
    Local T (a ∘ (Subtype.val : P → E)) (z ∘ Subtype.val) B
      (fun e ↦ onDomain a z A e) (project L P) (fun i e t ↦ M i.castSucc t e)
      (k + Nat.log 2 D + 4*b) := by
  let u := a ∘ (Subtype.val : P → E)
  let v := z ∘ (Subtype.val : P → E)
  let X (i : View) (e : P) (t : V) := M i.castSucc t e
  let d := k + Nat.log 2 D + 4*b
  refine ⟨h.valid,h.root,fun e ↦ h.links e e.property,?_,fun e ↦ h.seen e e.property,
    fun e ↦ h.full e e.property,known,?_,?_⟩
  · exact fun i ↦ (h.mark _).mpr (signed_on (trial.signs i.castSucc) P)
  · intro i
    have le := double_inside (trial.inside i.castSucc) P
    rw [restricted] at le
    exact le
  have bspan := (binarySpan _ _ _ _ (signed_on (trial.signs (0 : View).castSucc) P)).2
  have cmp := (distance_project_le _ _ P).trans close
  have rd := finrank_le_finrank_add_distance (project (modTwo L) P)
    (project (tension (ZMod 2) a z) P)
  have eq : project (tension (ZMod 2) a z) P = tension (ZMod 2) u v := by
    rw [project,tension,← LinearMap.range_comp]
    rfl
  rw [eq] at rd cmp
  change finrank (ZMod 2) (tension (ZMod 2) u v) ≤
    finrank ℚ (rows (X 0)) + (removed A).card at bspan
  have loss := rank_loss_le_log_of_atMost (rho_le_iff.mp cap) P
  calc
    _ ≤ finrank (ZMod 2) (project (modTwo L) P) + Nat.log 2 D :=
      (Nat.sub_le_iff_le_add.mp loss).trans_eq (Nat.add_comm _ _)
    _ ≤ (finrank ℚ (rows (X 0)) + 4*b + k) + Nat.log 2 D := by
      exact Nat.add_le_add_right ((rd.trans
        (Nat.add_le_add (bspan.trans (Nat.add_le_add_left trial.total _)) cmp))) _
    _ ≤ _ := (show ∀ n, n + 4*b + k + Nat.log 2 D ≤ n + d from
      fun n ↦ by unfold d; omega) (finrank ℚ (rows (X 0)))

theorem localMatch :
    ∀ {V E : Type} [Fintype V] [Fintype E] {D k b : ℕ}
      (a z : E → V) (L : Submodule ℚ (E → ℚ)), rho L ≤ D →
      distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
      ∀ (A : Fin 4 → Finset V) (M : Fin 4 → V → E → ℚ), Atlas L a z A M b →
      ∀ (T : Tree V) (P : Set E), Sector a z A T P →
      let d := k + Nat.log 2 D + 4*b
      ∃ X : V → P → ℚ, Marked (a ∘ Subtype.val) (z ∘ Subtype.val) (removed A) X ∧
        distance (project L P) (generated X) ≤ d + joinBound d := by
  intro V E _ _ D k b a z L cap close A M trial T P h
  let u := a ∘ (Subtype.val : P → E)
  let v := z ∘ (Subtype.val : P → E)
  let R (e : P) := onDomain a z A e
  have ed (t : live T) : ∃ e : P, adjacent u v e t (T.up t) ∧ ∀ i, R e i := by
    obtain ⟨e,mem,hit,known⟩ := h.steps t t.property
    exact ⟨⟨e,mem⟩,hit,known⟩
  choose p hit known using ed
  let B : Basis T u v := ⟨p,hit⟩
  have given := local_basis cap close trial h B known
  obtain ⟨Y,sign,dist⟩ := glue _ _ _ _ _ _ _ given
  exact ⟨fun t e ↦ Y e t,(h.mark Y).mp sign,dist⟩

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # Gluing on the common forest and adding the untouched components -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open StarRepair Subdivision

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

variable {a z : E → V} {A : Fin 4 → Finset V} {M : Fin 4 → V → E → ℚ}
    {L : Submodule ℚ (E → ℚ)} {P : Set E}

theorem combine [Fintype E] (L : Submodule ℚ (E → ℚ)) (P : Set E)
    (X : Submodule ℚ (P → ℚ)) (Y : Submodule ℚ (↥(Pᶜ) → ℚ)) :
    distance L (cutSum P X Y) ≤ cutOrder L P +
      (2 * distance (project L P) X + 2 * distance (project L Pᶜ) Y) := by
  apply (distance_le_codimSum _ _).trans
  apply (codimSum_triangle L (cutSum P (project L P) (project L Pᶜ)) _).trans
  rw [codimSum_cutSum_project,codimSum_cutSum]
  exact Nat.add_le_add_left (Nat.add_le_add (codimSum_le_twice_distance _ _)
    (codimSum_le_twice_distance _ _)) _

theorem comparison :
    ∀ {V E : Type} [Fintype V] [Fintype E] {D k : ℕ}
      (a z : E → V) (L : Submodule ℚ (E → ℚ)), rho L ≤ D →
      distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
      ∃ (S : Finset V) (M : V → E → ℚ),
        S.card ≤ 4 * (D * budget D k) ∧ Marked a z S M ∧
        distance L (generated M) ≤ editBound D k := by
  intro V E _ _ D k a z L cap close
  cases isEmpty_or_nonempty V with
  | inl empty =>
    let emptyE : IsEmpty E := ⟨fun e ↦ isEmptyElim (a e)⟩
    refine ⟨∅,0,by simp,fun t ↦ isEmptyElim t,?_⟩
    rw [Subsingleton.elim L (generated (0 : V → E → ℚ)),distance_self]
    exact Nat.zero_le _
  | inr liveV =>
    obtain ⟨A,M,h⟩ := localAtlas a z L cap close 4
    obtain ⟨T,P,sel⟩ := partition a z A h.apart
    obtain ⟨X,ok,bound⟩ := localMatch a z L cap close A M h T P sel
    have other := near a z L cap close (removed A) _ (h.signs 3) Pᶜ
      (inside_on (h.inside 3) sel.rest)
    rw [restricted] at other
    obtain ⟨Z,sign,eq⟩ := patch a z _ P X _ sel.split ok (signed_on (h.signs 3) Pᶜ)
    refine ⟨_,Z,h.total,sign,?_⟩
    rw [eq]
    apply (combine _ _ _ _).trans
    exact Nat.add_le_add ((thinCut a z L cap close _ _ sel.split).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.total) _))
      (Nat.add_le_add (Nat.mul_le_mul_left _ bound)
        (Nat.mul_le_mul_left _ (other.trans (Nat.add_le_add_left h.total _))))

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end
