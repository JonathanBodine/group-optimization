import GeneralDeltaIP.Paper3.WallRestrict
import GeneralDeltaIP.RankError.Results
import GeneralDeltaIP.RankError.Reindex

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallInputs

open Binary Relations Device Function Replication Block
open scoped Classical

variable {E M C : Type} {U Y : Space E} {V : Space M}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M}


/-!
An exact two-input relation for any split frame. Choose an information
set of the admissible marks. Triangle parity prevents all three marks
from becoming independent inputs. A pin-exposed form on a block has
to be one of its marks.
-/

variable {I : Type} {j : I → M}

def coord (V : Space M) (j : I → M) := (read (ZMod 2) j).domRestrict V

theorem chart [Fintype M] (V : Space M) :
    ∃ (I : Type) (_ : Fintype I) (j : I → M), Injective j ∧ Bijective (coord V j) := by
  obtain ⟨r,s,e,A,he⟩ := RankError.reindex V
  let j : Fin r → M := e ∘ Sum.inl
  refine ⟨Fin r,inferInstance,j,e.injective.comp Sum.inl_injective,?_,?_⟩
  · intro x y eq
    have mem (z : V) : read (ZMod 2) e z.val ∈ RankError.graph A := by
      rw [← he]
      exact ⟨_,z.property,rfl⟩
    have same : (⟨_,mem x⟩ : RankError.graph A) = ⟨_,mem y⟩ :=
      (RankError.graph_bijective A).1 eq
    exact Subtype.ext (read_injective e.surjective (congrArg Subtype.val same))
  intro z
  obtain ⟨y,hy⟩ := (RankError.graph_bijective A).2 z
  obtain ⟨x,hx,eq⟩ := mem_copies.mp (show y.val ∈ copies V e by rw [he]; exact y.property)
  exact ⟨⟨x,hx⟩,show read (ZMod 2) e x ∘ Sum.inl = z by rw [eq]; exact hy⟩

theorem two [Fintype M] [Fintype I] (shape : ∀ i, Shape V (s ⁻¹' {i}))
    (inj : Injective j) (full : Surjective (coord V j)) (i : C) :
    ((s ∘ j) ⁻¹' {i}).ncard ≤ 2 := by
  let X := (s ∘ j) ⁻¹' {i}
  have incl : j '' X ⊆ s ⁻¹' {i} := by rintro _ ⟨x,hx,rfl⟩; exact hx
  change X.ncard ≤ 2
  rw [← Set.ncard_image_of_injective X inj]
  rcases shape i with small|⟨e,simple,eq,even⟩
  · exact ((Set.ncard_le_ncard incl).trans (Set.ncard_le_one_iff_subsingleton.mpr small)).trans
      (by decide)
  have card : (s ⁻¹' {i}).ncard = 3 := by rw [← eq,Set.ncard_range_of_injective simple]; simp
  by_contra! many
  have same := Set.eq_of_subset_of_ncard_le incl (by omega)
  obtain ⟨x,hx⟩ := full 1
  have ones (k : Fin 3) : x.val (e k) = 1 := by
    obtain ⟨l,_,hl⟩ := same.symm.subset (eq.subset (Set.mem_range_self k))
    rw [← hl]
    exact congrFun hx l
  have bad := even _ x.property
  rw [Device.parity,ones,ones,ones] at bad
  revert bad
  decide

def data (j : I → M) (f : Bits E →ₗ[ZMod 2] Bits M) := (read (ZMod 2) j).comp f

def rel (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (j : I → M) : Relations.Rel E I :=
  (Y.comap (phys E I)) ⊓ LinearMap.ker (marks E I - (data j f).comp (phys E I))

theorem relMem {v : Bits (E ⊕ I)} : v ∈ rel Y f j ↔
    phys E I v ∈ Y ∧ marks E I v = data j f (phys E I v) := by
  simp [rel,LinearMap.mem_ker,sub_eq_zero]

theorem inject {x : Bits E} (hx : x ∈ Y) (j : I → M) (f : Bits E →ₗ[ZMod 2] Bits M) :
    Sum.elim x (data j f x) ∈ rel Y f j := relMem.mpr ⟨hx,rfl⟩

theorem surj (full : Surjective (coord (Y.map f) j)) (z : Bits I) :
    ∃ x ∈ Y, data j f x = z := by
  obtain ⟨⟨_,x,hx,rfl⟩,eq⟩ := full z
  exact ⟨x,hx,eq⟩

theorem inputs [Fintype M] [Fintype I] (fr : Frame t s Y f)
    (inj : Injective j) (full : Surjective (coord (Y.map f) j)) :
    Inputs t (s ∘ j) (rel Y f j) := by
  refine ⟨?_,?_,two fr.shape inj full⟩
  · intro A v hv
    obtain ⟨mem,eq⟩ := relMem.mp hv
    let B := Sum.elim t (s ∘ j) ⁻¹' A
    have ph : phys E I (B.indicator v) = (t ⁻¹' A).indicator (phys E I v) := by
      funext i
      change B.indicator v (.inl i) = _
      by_cases h : t i ∈ A <;> simp [B,h,phys,Replication.read]
    rw [relMem,ph]
    refine ⟨fr.blocks _ _ mem,?_⟩
    ext i
    change B.indicator v (.inr i) = f _ (j i)
    have he : v (.inr i) = f (phys E I v) (j i) := congrFun eq i
    rw [fr.blockMap _ _ mem]
    by_cases h : s (j i) ∈ A <;> simp [B,h,he]
  apply top_unique
  intro z _
  obtain ⟨x,hx,rfl⟩ := surj full z
  exact ⟨_,inject hx j f,rfl⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallInputs
