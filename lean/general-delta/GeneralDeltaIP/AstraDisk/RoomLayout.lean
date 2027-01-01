import GeneralDeltaChallenges.AstraDiskRooms
import GeneralDeltaIP.AstraDisk.OneCap

/-! # Extending the geometric disk witness to the whole set of physical labels -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V F : Type} {m n k : ℕ} {a b : E → V}
    {H : Set E} {v : V → Plane} {u : H → Plane} {J : H × Bool → Set Plane}
    {U D W : Set Sphere} {p : Fin (m+1) → V} {y : Fin (n+1) → V}
    {e : Fin (n+1) → H} {X : Set V}
    {l r : E → F} {q : Fin (m+1) → F} {f : F → Set Plane} {A : Set Plane}

variable [Fintype E]

structure Layout (a b : E → V) (H : Set E) (v : V → Plane) (u : H → Plane)
    (J : H × Bool → Set Plane) (U : Set Sphere) (p : Fin (m+1) → V)
    (l r : E → F) (q : Fin (m+1) → F) (f : F → Set Plane) (A : Set Plane) : Prop where
  map : BorderMap a b H v u J U p
  poly : PolySet A
  sub : ink v u J ⊆ A
  two : ∀ i, twoDirections A (u i)
  edge : ∀ i : H, sides A (u i) = {f (l i),f (r i)}
  gap : ∀ j, ∃ z ∈ finitePart U, z ∈ f (q j)
  disk : Faces.Witness a b H p l r q

lemma liftWitness
    (d : Faces.Witness (a ∘ Subtype.val : H → V) (b ∘ Subtype.val) univ p
      (l ∘ Subtype.val) (r ∘ Subtype.val) q) : Faces.Witness a b H p l r q := by
  constructor
  · intro z t
    have dot (x : Relations.Bits V) :
        Surface.word (a ∘ Subtype.val : H → V) (b ∘ Subtype.val) univ x ⬝ᵥ (z ∘ Subtype.val) =
        Surface.word a b H x ⬝ᵥ z := by
      change univ.indicator (Clique.cuts _ _ x) ⬝ᵥ (z ∘ Subtype.val : Relations.Bits H) =
        H.indicator (Clique.cuts _ _ x) ⬝ᵥ z
      rw [indicator_univ]
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
      · intro e out
        rw [indicator_of_notMem (show e ∉ H from fun m ↦ out ⟨⟨_,m⟩,rfl⟩),zero_mul]
      intro e
      rw [indicator_of_mem e.property]
      rfl
    have k := d.law (z ∘ Subtype.val) t
    simp only [Faces.cycle,dot,Faces.sides,mem_univ,forall_const,comp_apply,Subtype.forall] at k
    exact k
  intro x g same
  obtain ⟨c,j,k⟩ := d.around x g (fun e _ ↦ same e e.property)
  exact ⟨c,fun e m ↦ j ⟨e,m⟩ trivial,k⟩

lemma BorderMap.layout (h : BorderMap a b H v u J U p) :
    ∃ (F : Type) (_ : Fintype F) (l r : E → F) (q : Fin (m+1) → F)
      (f : F → Set Plane) (A : Set Plane), Layout a b H v u J U p l r q f A := by
  have k : Caps (a ∘ Subtype.val : H → V) (b ∘ Subtype.val) v u J
      (fun _ ↦ U) (single p) := by
    refine ⟨h.pic,fun _ ↦ h.rim,?_,fun _ ↦ h.free⟩
    exact fun _ _ ne ↦ (ne (Subsingleton.elim ..)).elim
  obtain ⟨F,ft,l,r,q,f,A,d⟩ := k.survey
  let zero : E → F := fun _ ↦ q ⟨(),0⟩
  let L := extend Subtype.val l zero
  let R := extend Subtype.val r zero
  have el : L ∘ (Subtype.val : H → E) = l := funext (Subtype.val_injective.extend_apply _ zero)
  have er : R ∘ (Subtype.val : H → E) = r := funext (Subtype.val_injective.extend_apply _ zero)
  refine ⟨F,ft,L,R,fun i ↦ q ⟨(),i⟩,f,A,h,d.poly,d.sub,d.two,?_,?_,liftWitness ?_⟩
  · intro i
    change sides A (u i) = {f ((L ∘ Subtype.val) i),f ((R ∘ Subtype.val) i)}
    rw [el,er]
    exact d.edge i
  · intro j
    obtain ⟨z,m,h,_⟩ := d.gap ⟨(),j⟩
    exact ⟨z,m,h⟩
  rw [el,er]
  exact d.witness

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
