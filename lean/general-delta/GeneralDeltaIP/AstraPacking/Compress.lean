import GeneralDeltaIP.AstraPacking.SideProjection
import GeneralDeltaChallenges.Motions
import GeneralDeltaIP.HighLabels.Pools

/-! # Compressing one corrected label, retaining prescribed zero trace entries -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
variable {A : Arm G} {m q J : ℕ} {t s : Transfer} {z : G}

def offer (A : Arm G) (t : Transfer) (z : G) :=
  ∃ x, A.Lift x ∧ x ∘ A.σ = t ∧ A.label x = z

theorem zero (A : Arm G) : offer A 0 0 :=
  ⟨0, ⟨mulVec_zero _, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩, rfl, map_zero _⟩

def corrected (A : Arm G) (h : Transfer →+ G) : (Fin A.n → ℤ) →+ G where
  toFun x := A.label x + h (x ∘ A.σ)
  map_zero' := by change A.label 0 + h 0 = 0; simp
  map_add' x y := by
    change A.label (x+y) + h (x ∘ A.σ + y ∘ A.σ) = _
    rw [map_add,map_add]; abel

def keep (I : Finset (Fin 3)) (t : Transfer) : Prop := ∀ i ∈ I, t i = 0

def valid (I : Finset (Fin 3)) (t : Transfer) : Prop :=
  t 0 + t 1 + t 2 = 0 ∧ keep I t

def cut (A : Arm G) (I : Finset (Fin 3)) := A.J ∪ I.image A.σ

theorem restricted {I : Finset (Fin 3)} {x : Fin A.n → ℤ} :
    ArmLift A.E A.F (cut A I) x ↔ A.Lift x ∧ valid I (x ∘ A.σ) := by
  constructor
  · intro hx
    exact ⟨⟨hx.ker,hx.bits,fun _ h ↦ hx.pins _ (mem_union_left _ h)⟩, A.balance x hx.ker,
      fun _ h ↦ hx.pins _ (mem_union_right _ (mem_image_of_mem _ h))⟩
  · rintro ⟨hx,_,hk⟩
    refine ⟨hx.ker,hx.bits,fun i hi ↦ ?_⟩
    rcases mem_union.mp hi with h|h
    · exact hx.pins i h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact hk j hj

variable [Fintype G]

def sq (q : ℕ) := q*q

theorem compressSum {I : Type} [Fintype I] (f : I → G) :
    ∃ S : Finset I, S.card ≤ sq (Fintype.card G) ∧ ∑ i ∈ S, f i = ∑ i, f i := by
  let L := (univ : Finset (Finset I)).filter fun S ↦ ∑ i ∈ S, f i = ∑ i, f i
  obtain ⟨S,hs,small⟩ := exists_min_image L Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have eq := (mem_filter.mp hs).2
  refine ⟨S,?_,eq⟩
  by_contra! big
  obtain ⟨a,_,many⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := S) (t := univ) (f := f) (n := Fintype.card G)
    (fun _ _ ↦ mem_univ _) univ_nonempty (by rw [card_univ]; exact big.le)
  obtain ⟨U,sub,card⟩ := exists_subset_card_eq many
  have us : U ⊆ S := sub.trans (filter_subset _ _)
  have vanish : ∑ i ∈ U, f i = 0 := by
    rw [sum_congr rfl (fun i hi ↦ (mem_filter.mp (sub hi)).2),sum_const,card,
      card_nsmul_eq_zero]
  have hz : ∑ i ∈ S \ U, f i = ∑ i, f i := by
    simpa [vanish,eq] using sum_sdiff us (f := f)
  have := small (S \ U) (mem_filter.mpr ⟨mem_univ _, hz⟩)
  rw [card_sdiff_of_subset us, card] at this
  have p := Fintype.card_pos (α := G)
  have low := card_le_card us
  omega

theorem compress {I : Finset (Fin 3)} {x : Fin A.n → ℤ}
    (hx : A.Lift x) (hk : keep I (x ∘ A.σ)) (γ : (Fin A.n → ℤ) →+ G) :
    ∃ y, A.Lift y ∧ valid I (y ∘ A.σ) ∧ Box (sq (Fintype.card G)) (y ∘ A.σ) ∧
      γ y = γ x := by
  obtain ⟨m,f,atoms,total,_,box,move⟩ := HighMotion.moves (A := A)
    (u := 0) ⟨mulVec_zero _, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩ hx
  obtain ⟨S,size,eq⟩ := compressSum fun i ↦ γ (f i)
  have hl : A.Lift (∑ i ∈ S, f i) := by simpa using (move S).1
  refine ⟨_,hl,⟨A.balance _ hl.ker, ?_⟩, ?_, ?_⟩
  · intro j hj
    have zz : x (A.σ j) = 0 := hk j hj
    change (∑ i ∈ S, f i) (A.σ j) = 0
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    have h := box i (A.σ j)
    simp [zz] at h
    exact le_antisymm h.2 h.1
  · intro j
    rw [Function.comp_apply, Finset.sum_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    have h := sum_le_sum (s := S) (fun i _ ↦ (atoms i).unit (A.σ j))
    exact h.trans (by simpa using size)
  · have e : ∑ i, f i = x := by ext j; simpa [Finset.sum_apply] using total j
    simpa only [← map_sum,e] using eq

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
