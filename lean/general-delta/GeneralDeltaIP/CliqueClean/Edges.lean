import GeneralDeltaIP.CliqueClean.Basic

/-! # Physical readings of the surviving differences

Separating the two endpoints forces their difference coordinate to
survive the physical pinning. Conversely every physical section word
lifts to a pinned potential word by surjectivity on physical labels.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique.Cleaning

open Binary Block Replication Relations Wing
open scoped Classical

variable {E M : Type} {U : Space E} {B : Relations.Rel E M} {q : Arc M → E}
    (P : Potentials U B q) (S : Set (E ⊕ M))

def original (e : Arc (remain S)) : Arc M :=
  ⟨(e.val.1.val,e.val.2.val),fun h ↦ e.property (Subtype.ext h)⟩

include P

theorem one_mem : 1 ∈ potentials B S := by
  refine mem_copies.mpr ⟨_,mem_center_iff.mpr ⟨P.constant,?_⟩,rfl⟩
  rintro _ ⟨i,_,rfl⟩
  rfl

theorem edge_survives (sep : Separates (potentials B S)) (e : Arc (remain S)) :
    q (original S e) ∈ (pins S)ᶜ := by
  intro hit
  obtain ⟨y,hy,diff⟩ := sep _ _ e.property
  obtain ⟨x,hx,rfl⟩ := mem_copies.mp hy
  obtain ⟨mem,zero⟩ := mem_center_iff.mp hx
  have eq := zero _ ⟨_,hit,rfl⟩
  rw [P.edges x mem (original S e)] at eq
  apply diff
  exact add_right_cancel (eq.trans (CharTwo.add_self_eq_zero _).symm)

theorem differences (sep : Separates (potentials B S)) :
    ∃ p : Arc (remain S) → ↥((pins S)ᶜ),
      copies (sectionSpace U (pins S)ᶜ) p = (potentials B S).map (pairValues (remain S)) := by
  let p : Arc (remain S) → ↥((pins S)ᶜ) := fun e ↦
    ⟨_,edge_survives P S sep e⟩
  refine ⟨p,?_⟩
  have read_eq (x : Bits (E ⊕ M)) (hx : x ∈ B) :
      read (ZMod 2) p (restrictCoords (ZMod 2) (pins S)ᶜ (phys E M x)) =
        pairValues (remain S) (read (ZMod 2) (label S) x) :=
    funext fun e ↦ P.edges x hx (original S e)
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨w,hw,zero,rfl⟩ := mem_sectionSpace.mp hy
    rw [← P.columns] at hw
    obtain ⟨x,hx,rfl⟩ := hw
    refine ⟨_,mem_copies.mpr ⟨x,mem_center_iff.mpr ⟨hx,?_⟩,rfl⟩,(read_eq x hx).symm⟩
    rintro _ ⟨i,hi,rfl⟩
    exact congrFun zero ⟨i,fun h ↦ h hi⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨x,hx,rfl⟩ := mem_copies.mp hy
  obtain ⟨mem,zero⟩ := mem_center_iff.mp hx
  have hu : phys E M x ∈ U := P.columns ▸ (show phys E M x ∈ B.map (phys E M) from ⟨x,mem,rfl⟩)
  refine mem_copies.mpr ⟨_,mem_sectionSpace.mpr ⟨_,hu,?_,rfl⟩,read_eq x mem⟩
  funext i
  exact zero _ ⟨i.val,not_not.mp i.property,rfl⟩

end GroupOptimization.GeneralDeltaIP.Clique.Cleaning
