import GeneralDeltaIP.Paper3.KpExtractResults
import GeneralDeltaIP.CliqueArmLists.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Offer

open Binary Relations Clique Signed Function Block Matrix Kp.Gain
open scoped Classical

variable {E M : Type} {k l : ℕ} {U A W : Space E} {tag : E → E} {Q : Set E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
  {i : E} {u v : M} {h : E → M → Word k} {q : Reading M k}
  {D J : Set E} {X : Space E}


def Good (A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (i : E) (a : M → Word k) :=
  ∃ D q, SectionGain (privateSpace A tag i) (tag ⁻¹' {i}) D f g q ∧
    ∀ u v, a u + a v = q (pair u v)

def armsOf (q : Reading M k) (v : M) := q (Pi.single v 1)

theorem fromSection
    (sec : SectionGain (privateSpace A tag i) (tag ⁻¹' {i}) D f g q) :
    Good A tag f g i (armsOf q) :=
  ⟨D,q,sec,fun _ _ ↦ (map_add q _ _).symm⟩

theorem shift {a : M → Word k} (good : Good A tag f g i a) (z : Word k) :
    Good A tag f g i (fun x ↦ a x + z) := by
  obtain ⟨D,q,sec,eq⟩ := good
  refine ⟨D,q,sec,fun u v ↦ ?_⟩
  rw [add_add_add_comm,twice,add_zero,eq]

theorem elementary {x : Bits E} {e : E} (ind : ∀ y ∈ X, support y ⊆ J → y = 0)
    (mem : x ∈ X) (sub : support x ⊆ insert e J) (one : x e = 1) :
    Pair.Elementary X x := by
  refine ⟨mem,fun eq ↦ one_ne_zero (one.symm.trans (congrFun eq e)),?_⟩
  intro y hy nz small
  have ye : y e = 1 := by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (y e) with zero|h
    · apply False.elim
      apply nz (ind y hy ?_)
      intro v hv
      exact (sub (small hv)).resolve_left (fun eq ↦ hv (eq.symm ▸ zero))
    exact h
  have same : x + y = 0 := by
    apply ind _ (X.add_mem mem hy)
    intro v hv
    by_contra out
    have ne : v ≠ e := by
      rintro rfl
      exact hv (by rw [Pi.add_apply,one,ye,CharTwo.add_self_eq_zero])
    have vx : x v = 0 := by_contra fun h ↦ out ((sub h).resolve_left ne)
    have vy : y v = 0 := by_contra fun h ↦ out ((sub (small h)).resolve_left ne)
    exact hv (by rw [Pi.add_apply,vx,vy,zero_add])
  have eq : x = y := add_right_cancel (same.trans (show y + y = 0 from funext fun _ ↦ CharTwo.add_self_eq_zero _).symm)
  rw [eq]

variable [Fintype E] [Fintype M]

theorem live (disp : SplitDisplay U Q l tag A W f g) (i : E) :
    ∃ a, Good A tag f g i a := by
  let X := privateSpace A tag i
  by_cases quiet : ∀ y ∈ X.map f, y = 0
  · exact ⟨_,fromSection (TripleSections.empty quiet g)⟩
  push Not at quiet
  obtain ⟨_,⟨x,hx,rfl⟩,nz⟩ := quiet
  obtain ⟨v,hv⟩ := Function.ne_iff.mp nz
  have active : (boundary A tag f i).Nonempty := ⟨v,_,⟨x,hx,rfl⟩,hv⟩
  obtain ⟨comp,small,even⟩ := disp.local_data i (boundary_fiber active)
  obtain ⟨rank,shape,pairs⟩ := contactPairs A _ comp f even small
  obtain ⟨u,hu,w,hw,ne,fx⟩ := shape x hx nz
  obtain ⟨y,elem,fy⟩ := pairs _ hu _ hw ne
  obtain ⟨D,sub,sec⟩ := findSection A _ comp f rank y elem (by rwa [fy,← fx])
  obtain ⟨a,good⟩ := TripleSections.extend sub sec g
  exact ⟨_,fromSection good⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Offer
