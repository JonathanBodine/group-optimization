import GeneralDeltaChallenges.CliqueRainbow
import GeneralDeltaIP.GridAvoidChoice.Results

/-! # A rainbow subclique for a coloring with bounded fibers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Function
open scoped Classical

namespace Coloring

variable {n s l : ℕ} {C : Type}

def internal (S : Set (Fin n)) := {e : Edge n | e.val.1 ∈ S ∧ e.val.2 ∈ S}

def ends (e : Edge n) : Finset (Fin n) := {e.val.1,e.val.2}

/-- A forbidden vertex is an endpoint of an edge of the same color as
some edge internal to the remaining vertices. -/
def forbidden (tag : Edge n → C) (S : Set (Fin n)) : Set (Fin n) :=
  (internal S).toFinset.biUnion fun e ↦ (tag ⁻¹' {tag e}).toFinset.biUnion ends

theorem count (tag : Edge n → C) (few : ∀ c, (tag ⁻¹' {c}).ncard ≤ l)
    (S : Set (Fin n)) (size : S.ncard ≤ s) : (forbidden tag S).ncard ≤ s*s*(l*2) := by
  have pairs : (internal S).ncard ≤ s*s := by
    have sub : Subtype.val '' internal S ⊆ S ×ˢ S := by
      rintro _ ⟨e,h,rfl⟩
      exact h
    have le := Set.ncard_le_ncard sub
    rw [Subtype.val_injective.injOn.ncard_image,Set.ncard_prod] at le
    exact le.trans (Nat.mul_le_mul size size)
  have cost (e : Edge n) (_ : e ∈ (internal S).toFinset) :
      ((tag ⁻¹' {tag e}).toFinset.biUnion ends).card ≤ l*2 := by
    refine (card_biUnion_le_card_mul _ _ 2 ?_).trans (Nat.mul_le_mul_right 2 ?_)
    · intro d _
      exact (card_insert_le _ _).trans (by simp)
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact few _
  rw [forbidden,Set.ncard_coe_finset]
  refine (card_biUnion_le_card_mul _ _ _ cost).trans (Nat.mul_le_mul_right _ ?_)
  rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  exact pairs

theorem unique (tag : Edge n → C) {Q : Set (Fin n)}
    (ok : ∀ x ∈ Q, x ∉ forbidden tag (Q \ {x}))
    (e d : Edge n) (he : e ∈ internal Q) (hd : d ∈ internal Q)
    (same : tag e = tag d) : e = d := by
  have hit (x : Fin n) (hx : x ∈ Q) (endpt : x ∈ ends e) :
      d.val.1 = x ∨ d.val.2 = x := by
    by_contra! ne
    have inside : d ∈ internal (Q \ {x}) := ⟨⟨hd.1,ne.1⟩,hd.2,ne.2⟩
    apply ok x hx
    exact mem_biUnion.mpr ⟨d,Set.mem_toFinset.mpr inside,
      mem_biUnion.mpr ⟨e,Set.mem_toFinset.mpr same,endpt⟩⟩
  have first := hit _ he.1 (by simp [ends])
  have second := hit _ he.2 (by simp [ends])
  have ed := e.property
  have dd := d.property
  exact Subtype.ext (Prod.ext (by omega) (by omega))

end Coloring

theorem rainbow : Rainbow := by
  intro s l
  let d := s*s*(l*2)
  refine ⟨s*(s+d)+1,?_⟩
  intro n size C tag few
  have many : s*(s+d) < (Set.univ : Set (Fin n)).ncard := by
    rw [Set.ncard_univ,Nat.card_fin]
    exact size
  obtain ⟨Q,_,count,ok⟩ := Grid.avoidChoice Set.univ (Coloring.forbidden tag) s d
    (fun S _ le ↦ Coloring.count tag few S le) many
  have num : Q.toFinset.card = s := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,count]
  let a := Q.toFinset.orderEmbOfFin num
  have inside (i : Fin s) : a i ∈ Q := Set.mem_toFinset.mp (Q.toFinset.orderEmbOfFin_mem num i)
  have edge (e : Edge s) : onEdges a e ∈ Coloring.internal Q := ⟨inside _,inside _⟩
  refine ⟨a,?_⟩
  intro e f same
  have eq := Coloring.unique tag ok _ _ (edge e) (edge f) same
  exact Subtype.ext (Prod.ext
    (a.injective (congrArg (fun d ↦ d.val.1) eq))
    (a.injective (congrArg (fun d ↦ d.val.2) eq)))

end GroupOptimization.GeneralDeltaIP.Clique
