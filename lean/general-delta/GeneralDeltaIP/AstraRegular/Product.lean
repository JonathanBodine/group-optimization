import GeneralDeltaIP.AstraRegular.Marks
import GeneralDeltaIP.AstraRegular.Components

/-! # Splitting private coordinates or finding a simultaneous elementary word -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Gadget

open Binary Relations Device Function Block
open scoped Classical

variable {E I : Type} {R : Relations.Rel E I}

variable (D : Normal R)

def zeroPart := {e | part D e = 0}

def code := Block.keep (LinearMap.range D.β) (zeroPart D)

def extend := D.β.comp (restrictCoords (ZMod 2) D.P)

theorem zeroPart_iff {e : E} :
    e ∈ zeroPart D ↔ ∀ z, D.α z e = 0 :=
  ⟨fun h ↦ DFunLike.congr_fun (show part D e = 0 from h),fun h ↦ LinearMap.ext h⟩

theorem private_sub : D.P ⊆ zeroPart D :=
  fun i hi ↦ (zeroPart_iff D).mpr fun z ↦ D.zero z i hi

theorem recover (t : Bits D.P) :
    restrictCoords (ZMod 2) D.P ((zeroPart D).indicator (D.β t)) = t :=
  funext fun i ↦ (Set.indicator_of_mem (private_sub D i.property) _).trans (D.slots t i)

theorem codeword (t : Bits D.P) : (zeroPart D).indicator (D.β t) ∈ code D :=
  Wing.mem_keep_iff.mpr ⟨_,⟨t,rfl⟩,rfl⟩

theorem project_extend {x} (hx : x ∈ code D) :
    (zeroPart D).indicator (extend D x) = x := by
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := Wing.mem_keep_iff.mp hx
  unfold extend
  rw [LinearMap.comp_apply,recover]

def Mixed (a b : Form I) :=
  ∃ i j, part D i = a ∧ part D j = b ∧
    ∃ x, Pair.Elementary (code D) x ∧ extend D x i ≠ 0 ∧ extend D x j ≠ 0

theorem split [Fintype E] {a b : Form I} (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b)
    (values : ∀ e, part D e = 0 ∨ part D e = a ∨ part D e = b)
    (separate : ¬ Mixed D a b) : Product D a b := by
  obtain ⟨tag,ind,comp⟩ := Clique.splitComponents (code D)
  let f (e : E) : Form E := (LinearMap.proj e).comp (extend D)
  let A := {k | ∃ i, part D i = a ∧ ∃ x ∈ center (code D) (tag ⁻¹' {k})ᶜ, f i x ≠ 0}
  let S := {e | part D e = a ∨ (part D e = 0 ∧ tag e ∈ A)}
  have side (e) (h : part D e = b) : e ∉ S := by
    simp [S,h,ne.symm,nb]
  refine ⟨S,fun _ h ↦ h.elim Or.inr (fun t ↦ Or.inl t.1),?_,?_⟩
  · intro e he
    exact (values e).imp_right fun h ↦ h.resolve_left fun h ↦ he (.inl h)
  have masked (x) (hx : Pair.Elementary (code D) x) :
      extend D ((tag ⁻¹' A).indicator x) = S.indicator (extend D x) := by
    obtain ⟨k,sub⟩ := hx.one_cell ind
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hx.2.1
    have component : Clique.Component (code D) (tag ⁻¹' {k}) :=
      (show tag r = k from sub hr) ▸ comp r
    have here : x ∈ center (code D) (tag ⁻¹' {k})ᶜ := Pair.mem_onSet.mpr ⟨hx.1,sub⟩
    have hit (e) (active : extend D x e ≠ 0) : e ∈ S ↔ k ∈ A := by
      rcases values e with z|left|right
      · have live : x e ≠ 0 := by
          rw [← project_extend D hx.1,Set.indicator_of_mem (show e ∈ zeroPart D from z)]
          exact active
        simp [S,z,na.symm,show tag e = k from sub live]
      · exact iff_of_true (.inl left) ⟨e,left,x,here,active⟩
      apply iff_of_false (side e right)
      rintro ⟨i,hi,w,hw,nw⟩
      obtain ⟨y,hy,u,v⟩ := Clique.together _ _ component (f i) (f e)
        ⟨w,hw,nw⟩ ⟨x,here,active⟩
      exact separate ⟨i,e,hi,right,y,Pair.elementary_of_onSet hy,u,v⟩
    by_cases hk : k ∈ A
    · have eq : (tag ⁻¹' A).indicator x = x := Splitting.keep
        (fun i hi ↦ show tag i ∈ A from (show tag i = k from sub hi).symm ▸ hk)
      rw [eq]
      exact (Splitting.keep fun i hi ↦ (hit i hi).mpr hk).symm
    have eq : (tag ⁻¹' A).indicator x = 0 := by
      funext e
      by_cases h : e ∈ tag ⁻¹' A
      · rw [Set.indicator_of_mem h]
        exact by_contra fun n ↦ hk ((show tag e = k from sub n) ▸ (show tag e ∈ A from h))
      exact Set.indicator_of_notMem h _
    rw [eq,map_zero]
    funext e
    by_cases h : e ∈ S
    · rw [Set.indicator_of_mem h]
      exact Eq.symm (by_contra fun n ↦ hk ((hit e n).mp h))
    exact (Set.indicator_of_notMem h _).symm
  let L := (extend D).comp (Device.keep (tag ⁻¹' A)) - (Device.keep S).comp (extend D)
  have eq : code D ≤ LinearMap.ker L := (span_elementary _).trans
    (Submodule.span_le.mpr (fun x hx ↦ LinearMap.mem_ker.mpr (sub_eq_zero.mpr (masked x hx))))
  intro t
  have hx := codeword D t
  let x := (zeroPart D).indicator (D.β t)
  have step : extend D ((tag ⁻¹' A).indicator x) = S.indicator (extend D x) :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp (eq hx))
  have slots : restrictCoords (ZMod 2) D.P ((tag ⁻¹' A).indicator x) =
      (Subtype.val ⁻¹' S).indicator t := by
    funext i
    have h : part D i.val = 0 := private_sub D i.property
    have ix : x i.val = t i := congrFun (recover D t) i
    change (tag ⁻¹' A).indicator x i.val = _
    by_cases choose : tag i.val ∈ A <;> simp [S,h,na.symm,choose,ix]
  unfold extend at step
  rw [LinearMap.comp_apply,LinearMap.comp_apply,slots,show restrictCoords (ZMod 2) D.P x = t
    from recover D t] at step
  exact step

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Gadget
