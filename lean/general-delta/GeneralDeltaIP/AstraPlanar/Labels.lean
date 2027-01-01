import GeneralDeltaIP.AstraPlanar.Changes

/-! # Label changes on the span of allowed differences and on subgroups -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset ResiduePatterns GroupConstrainedIP Ports
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {C : Set (Entry G)}

private lemma val_sum {H : AddSubgroup G} {I : Type} (S : Finset I) (f : I → H) :
    ((∑ i ∈ S, f i : H) : G) = ∑ i ∈ S, (f i : G) := map_sum H.subtype f S

omit [AddCommGroup G] in
lemma diff_mem {x y : Entry G} (m : x ∈ C) (n : y ∈ C) :
    x.q - y.q ∈ lattice C := AddSubgroup.subset_closure ⟨x,m,y,n,rfl⟩

lemma offset_h (a : G) {x₀ x : Entry G} (m : x₀ ∈ C) (f : lattice C →+ G) (n : x ∈ C) :
    (offset a x₀ f x).h = x.h + (a + f ⟨x.q - x₀.q,diff_mem n m⟩) := by
  simp only [offset,dite_eq_left (diff_mem n m)]

lemma Exchange.mark (h : Exchange C) (v : Valid C) (a : G) (x₀ : Entry G) (m : x₀ ∈ C)
    (f : lattice C →+ G) : Survives (offset a x₀ f '' C) := by
  refine ⟨v.image v.plane ?_,?_⟩
  · intro x mx y my eq lab
    change x.q = y.q at eq
    rw [offset_h a m f mx,offset_h a m f my] at lab
    have same : (⟨x.q - x₀.q,diff_mem mx m⟩ : lattice C) = ⟨y.q - x₀.q,diff_mem my m⟩ :=
      Subtype.ext (congrArg (· - x₀.q) eq)
    rw [same] at lab
    exact ⟨eq,add_right_cancel lab⟩
  rintro _ ⟨x,mx,rfl⟩ _ ⟨y,my,rfl⟩
  obtain ⟨D,w,q,g,c,step,sub⟩ := h x mx y my
  have mem (i) : D.step i ∈ lattice C := by
    obtain ⟨p,mp,_⟩ := sub {i}
    simpa only [sum_singleton,add_sub_cancel_left] using diff_mem mp mx
  let z := fun i ↦ (⟨D.step i,mem i⟩ : lattice C)
  have lab {u : Entry G} (mu : u ∈ C) (S : Finset (Fin D.n))
      (eq : u.q = x.q + ∑ i ∈ S, D.step i) (e : u.h = x.h + ∑ i ∈ S, D.label i) :
      (offset a x₀ f u).h = (offset a x₀ f x).h + ∑ i ∈ S, (D.label i + f (z i)) := by
    rw [offset_h a m f mu,offset_h a m f mx,e,sum_add_distrib,← map_sum]
    have E : (⟨u.q-x₀.q,diff_mem mu m⟩ : lattice C) =
        ⟨x.q-x₀.q,diff_mem mx m⟩ + ∑ i ∈ S, z i := by
      apply Subtype.ext
      simp only [AddSubgroup.coe_add,val_sum,z,eq]
      abel
    rw [E,map_add]
    abel
  refine ⟨⟨D.n,D.step,fun i ↦ D.label i + f (z i)⟩,w,q,?_,c,step,fun S ↦ ?_⟩
  · exact eq_sub_iff_add_eq'.mpr (lab my univ (by rw [q,add_sub_cancel])
      (by rw [g,add_sub_cancel])).symm
  obtain ⟨p,k,hp⟩ := sub S
  refine ⟨p,⟨_,k,?_⟩,hp⟩
  exact congrArg (fun b : G ↦ (⟨x.q + ∑ i ∈ S, D.step i,b,p⟩ : Entry G)) (lab k S rfl rfl)

lemma down_h (H : AddSubgroup G) {x : Entry G} (m : x.h ∈ H) : ((down H x).h : G) = x.h := by
  simp only [down,dite_eq_left m]

lemma Exchange.subgroup (h : Exchange C) (v : Valid C) (H : AddSubgroup G)
    (all : ∀ x ∈ C, x.h ∈ H) : Survives (down H '' C) := by
  refine ⟨v.image v.plane ?_,?_⟩
  · intro x mx y my eq lab
    exact ⟨eq,(down_h H (all x mx)).symm.trans
      ((congrArg Subtype.val lab).trans (down_h H (all y my)))⟩
  rintro _ ⟨x,mx,rfl⟩ _ ⟨y,my,rfl⟩
  obtain ⟨D,w,q,g,c,step,sub⟩ := h x mx y my
  have mem (i) : D.label i ∈ H := by
    obtain ⟨p,mp,_⟩ := sub {i}
    simpa only [sum_singleton,add_sub_cancel_left] using H.sub_mem (all _ mp) (all _ mx)
  let z := fun i ↦ (⟨D.label i,mem i⟩ : H)
  refine ⟨⟨D.n,D.step,z⟩,w,q,?_,c,step,fun S ↦ ?_⟩
  · apply Subtype.ext
    simp only [val_sum,AddSubgroup.coe_sub,z,g,down_h H (all _ mx),
      down_h H (all _ my)]
  obtain ⟨p,k,hp⟩ := sub S
  refine ⟨p,⟨_,k,?_⟩,hp⟩
  have eq : (down H ⟨x.q + ∑ i ∈ S, D.step i,x.h + ∑ i ∈ S, D.label i,p⟩).h =
      (down H x).h + ∑ i ∈ S, z i := by
    apply Subtype.ext
    simp only [val_sum,AddSubgroup.coe_add,z,down_h H (all _ mx),
      down_h H (all _ k)]
  exact congrArg (fun b : H ↦ (⟨x.q + ∑ i ∈ S, D.step i,b,p⟩ : Entry H)) eq

end GroupOptimization.GeneralDeltaIP.Astra.Planar
