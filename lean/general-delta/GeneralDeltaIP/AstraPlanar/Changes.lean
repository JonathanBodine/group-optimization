import GeneralDeltaIP.AstraPlanar.Splitting
import GeneralDeltaIP.Paper6.TableTruncation

/-! # Retention, translation and cost changes (12.2.iii) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset ResiduePatterns GroupConstrainedIP Ports
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {C : Set (Entry G)}

omit [AddCommGroup G] in
lemma Valid.image {H : Type} (v : Valid C) {F : Entry G → Entry H}
    (plane : ∀ x ∈ C, (F x).q ∈ W)
    (key : ∀ x ∈ C, ∀ y ∈ C, (F x).q = (F y).q → (F x).h = (F y).h →
      x.q = y.q ∧ x.h = y.h) : Valid (F '' C) := by
  refine ⟨v.finite.image F,?_,?_⟩
  · rintro _ ⟨x,m,rfl⟩
    exact plane x m
  rintro _ ⟨x,m,rfl⟩ _ ⟨y,n,rfl⟩ eq
  obtain ⟨u,w⟩ := Prod.mk.inj eq
  exact congrArg F (v.single m n (Prod.ext_iff.mpr (key x m y n u w)))

lemma Exchange.retain (h : Exchange C) (v : Valid C) {P : Entry G → Prop}
    (closed : ∀ x ∈ C, ∀ y ∈ C, ∀ u ∈ C, ∀ z ∈ C, P x → P y →
      Between x.q y.q u.q → u.q + z.q = x.q + y.q → u.c + z.c ≤ x.c + y.c → P u) :
    Survives {x ∈ C | P x} := by
  refine ⟨⟨v.finite.subset (fun _ m ↦ m.1),fun _ m ↦ v.plane _ m.1,
    v.single.mono (fun _ m ↦ m.1)⟩,?_⟩
  rintro x ⟨mx,px⟩ y ⟨my,py⟩
  obtain ⟨D,w,q,g,c,step,sub⟩ := h x mx y my
  refine ⟨D,w,q,g,c,step,fun S ↦ ?_⟩
  obtain ⟨p,mu,hp⟩ := sub S
  obtain ⟨t,mz,ht⟩ := sub Sᶜ
  refine ⟨p,⟨mu,closed _ mx _ my _ mu _ mz px py ?_ ?_ ?_⟩,hp⟩
  · have z := conformal_subsum (c := D.step)
      (fun a _ ↦ ConformalWithin (step a).2 (step a).1.2) (subset_univ S)
    rw [q] at z
    intro i
    have hi := z i
    simp only [Pi.add_apply,Pi.sub_apply] at hi ⊢
    omega
  · dsimp
    rw [add_add_add_comm,sum_add_sum_compl,q]
    abel
  · apply (add_le_add hp ht).trans
    rw [add_add_add_comm,sum_add_sum_compl,c]
    linarith

lemma Exchange.restrict (h : Exchange C) (v : Valid C) (l u : Triple) :
    Survives {x ∈ C | Box l u x.q} := by
  apply h.retain v
  exact fun _ _ _ _ z m _ _ a b mid _ _ ↦ box_mid a b (v.plane z m) mid

lemma Exchange.translate (h : Exchange C) (v : Valid C) (z : Triple) (mem : z ∈ W) :
    Survives (shift z '' C) := by
  refine ⟨v.image (fun _ m ↦ plane_add (v.plane _ m) mem)
    (fun _ _ _ _ a b ↦ ⟨add_right_cancel a,b⟩),?_⟩
  rintro _ ⟨x,m,rfl⟩ _ ⟨y,n,rfl⟩
  obtain ⟨D,w,q,g,c,step,sub⟩ := h x m y n
  simp only [shift,add_sub_add_right_eq_sub]
  refine ⟨D,w,q,g,c,step,fun S ↦ ?_⟩
  obtain ⟨p,k,hp⟩ := sub S
  exact ⟨p,⟨_,k,by simp only [shift,add_right_comm x.q z]⟩,hp⟩

lemma Exchange.affine (h : Exchange C) (v : Valid C) (f : Triple →+ ℚ) (d : ℚ) :
    Survives (tilt f d '' C) := by
  refine ⟨v.image v.plane (fun _ _ _ _ a b ↦ ⟨a,b⟩),?_⟩
  rintro _ ⟨x,m,rfl⟩ _ ⟨y,n,rfl⟩
  obtain ⟨D,w,q,g,c,step,sub⟩ := h x m y n
  refine ⟨D,fun i ↦ w i + f (D.step i),q,g,?_,step,fun S ↦ ?_⟩
  · simp only [sum_add_distrib,c,← map_sum,q,map_sub,tilt]
    abel
  obtain ⟨p,k,hp⟩ := sub S
  refine ⟨_,⟨_,k,rfl⟩,?_⟩
  simp only [tilt,map_add,map_sum,sum_add_distrib]
  linarith

end GroupOptimization.GeneralDeltaIP.Astra.Planar
