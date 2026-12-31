import GeneralDeltaChallenges.CliqueClean
import GeneralDeltaIP.MarkDualPanel.Results

/-! # Distinct potentials on surviving marks

The dual of the potential space pinned on the surviving physical labels
records exactly the dependencies in the chosen section. Cleanliness
therefore rules out equal readings at any two surviving marks.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique.Cleaning

open Binary Block Replication Relations Wing Function
open scoped Classical

variable {E M : Type} (B : Relations.Rel E M) (S : Set (E ⊕ M))

def remain := {i : M | Sum.inr i ∉ S}

def pins := {e : E | Sum.inl e ∉ S}

def label (i : remain S) : E ⊕ M := .inr i.val

def potentials := copies (center B (Sum.inl '' pins S)) (label S)

variable [Fintype E] [Fintype M]

theorem dual_potentials :
    dual (potentials B S) = copies (center (dual B) S) (label S) := by
  have inj : Injective (label S) := fun _ _ h ↦ Subtype.ext (Sum.inr.inj h)
  have off : ∀ i, label S i ∉ Sum.inl '' pins S := by simp [label]
  rw [potentials,Mark.PanelDuality.dual_copies inj off]
  have eq : ((Sum.inl '' pins S) ∪ Set.range (label S))ᶜ = S := by
    ext x
    cases x with
    | inl e => simp [pins,label]
    | inr i =>
      constructor
      · intro h
        by_contra hn
        exact h (.inr ⟨⟨i,hn⟩,rfl⟩)
      · rintro h (⟨e,_,eq⟩ | ⟨j,eq⟩)
        · cases eq
        · exact j.property ((Sum.inr.inj eq).symm ▸ h)
  rw [eq]

theorem separates (clean : Clean (center (dual B) S)) :
    Separates (potentials B S) := by
  intro i j ne
  by_contra! h
  let z : Bits (remain S) := Pi.single i 1 - Pi.single j 1
  have mem : z ∈ dual (potentials B S) := by
    apply mem_dual.mpr
    intro x hx
    rw [show z = _ - _ from rfl,dotProduct_sub,dotProduct_single,dotProduct_single,h x hx,sub_self]
  rw [dual_potentials] at mem
  obtain ⟨x,hx,eq⟩ := mem_copies.mp mem
  have nz : x ≠ 0 := by
    rintro rfl
    have := congrFun eq i
    simp [z,ne] at this
  have sub : support (marks E M x) ⊆ {i.val,j.val} := by
    intro a ha
    change x (.inr a) ≠ 0 at ha
    have k : a ∈ remain S := fun hs ↦ ha ((mem_center_iff.mp hx).2 _ hs)
    by_contra out
    let t : remain S := ⟨a,k⟩
    have ti : t ≠ i := fun he ↦ out (.inl (congrArg Subtype.val he))
    have tj : t ≠ j := fun he ↦ out (.inr (congrArg Subtype.val he))
    apply ha
    change read (ZMod 2) (label S) x t = 0
    rw [eq]
    simp [z,ti,tj]
  have bound := (clean x hx nz).trans ((Set.ncard_le_ncard sub).trans (Set.ncard_insert_le _ _))
  simp at bound

theorem active_le :
    (active (center (dual B) S)).ncard ≤ (involved (potentials B S)).ncard := by
  have sub : active (center (dual B) S) ⊆ Subtype.val '' involved (potentials B S) := by
    rintro i ⟨x,hx,hi⟩
    have k : i ∈ remain S := fun hs ↦ hi ((mem_center_iff.mp hx).2 _ hs)
    refine ⟨⟨i,k⟩,?_,rfl⟩
    intro hu
    have mem : read (ZMod 2) (label S) x ∈ dual (potentials B S) := by
      rw [dual_potentials]
      exact mem_copies.mpr ⟨x,hx,rfl⟩
    have zero := mem_dual.mp mem _ hu
    rw [single_dotProduct,one_mul] at zero
    exact hi zero
  exact (Set.ncard_le_ncard sub).trans Set.ncard_image_le

end GroupOptimization.GeneralDeltaIP.Clique.Cleaning
