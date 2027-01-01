import GeneralDeltaIP.Paper3.KpReserve

/-! # Fitting the low-order charges inside the chosen physical interior -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open Signed Routing Placing
variable {m n b d s : ℕ} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I₀ P : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {j₀ : F → E} {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}

theorem arrange_with (d m : ℕ) (many : 5 ≤ m) (L : Fin n → Set (M ⊕ E)) (Z : Set M)
    (size : Fintype.card (Hub Y k) ≤ d) (big : 8*markerBound d+20*d+m+5 ≤ n)
    (vis : Visible X t f g R Y) (full : Full (stars (sees X t f R)) L)
    (incl : Z ⊆ R)
    (initial : Low (stars (sees X t f R)) L (Sum.inl '' Z) d) (pos : 0 < d) :
    ∃ (D : Set M) (I : Set E) (S : Set (M ⊕ E)) (F : Set (Hub Y k))
      (j₀ : F → E) (r₀ : Poles S F m → M) (L₀ : Poles S F m → Set (M ⊕ E)),
      Z ⊆ D ∧ (∀ i, sees X t f R i ⊆ D → i ∈ I) ∧
      {i | ∃ x ∈ R ∩ D, Sum.inl x ∈ L i}.ncard ≤ markerBound d ∧
      Layout X t f g R Y D I S F j₀ r₀ L₀ := by
  let T := sees X t f R
  let tag (h : Hub Y k) (v : M ⊕ E) := ∃ i, v = Sum.inr i ∧ Spoke X t f g R Y i h
  have sub (i : E) : T i ⊆ R := Set.inter_subset_right
  have markers : Markers (stars T) (Sum.inl '' R) tag := by
    rintro h _ ⟨i,rfl,spoke⟩
    have small := (moveSpoke X t f g R Y vis i h spoke).1
    exact ⟨by simp,(Set.ncard_le_ncard (adjacent T i)).trans (le_trans Set.ncard_image_le small)⟩
  obtain ⟨A,B,F,q,cut,sep,present,closed,hits,all,chosen,inj,res⟩ :=
    route_from _ L _ _ tag d m size (by simpa using big) full (regular vis.small sub) markers (Set.image_mono incl) initial pos
  choose j eq spoke using fun h : F ↦ (chosen h).1
  have equal : q = fun h ↦ Sum.inr (j h) := funext eq
  rw [equal] at res
  obtain ⟨r,L₀,model,root,ordinary,boundary,contact,spare⟩ :=
    roots many cut sep vis.small sub res
  let D := Sum.inl ⁻¹' A
  refine ⟨D,interior T A,A ∩ B,F,j,r,L₀,?_,?_,?_,inside cut sep,?_,border cut,boundary,?_,?_,?_,
    model,root,ordinary,spare⟩
  · exact fun _ h ↦ present (Set.mem_image_of_mem _ h)
  · intro i hi
    refine Or.inl (closed (.inr i) (by simp) ?_)
    rintro v hv
    obtain ⟨u,hu,rfl⟩ := adjacent T i hv
    exact hi hu
  · refine le_trans (Set.ncard_le_ncard ?_) hits
    rintro i ⟨x,⟨_,hx⟩,inL⟩
    exact Set.not_disjoint_iff.mpr ⟨_,inL,hx⟩
  · intro i out
    exact not_not.mp (fun empty ↦ out (.inr empty))
  · intro i out h sp
    exact all h (.inr i) ⟨i,rfl,sp⟩ (fun hit ↦ out (.inl hit))
  · intro h
    refine ⟨?_,spoke h,contact h⟩
    rintro (inside|empty)
    · exact (chosen h).2 ((eq h).symm ▸ inside)
    exact empty ⟨_,contact h⟩
  intro a b same
  exact inj (by rw [eq,eq,same])

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
