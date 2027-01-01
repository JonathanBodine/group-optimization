import GeneralDeltaIP.Paper3.KpOffer

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Offer

open Binary Relations Clique Signed Function Block Matrix Kp.Gain
open scoped Classical

variable {E M : Type} {k l : ℕ} {U A W : Space E} {tag : E → E} {Q : Set E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
  {i : E} {u v : M} {h : E → M → Word k} {q : Reading M k}
  {D J : Set E} {X : Space E}


variable [Fintype E] [Fintype M] [Nonempty E]

theorem install (disp : SplitDisplay U Q l tag A W f g)
    {a : M → Word k} (good : Good A tag f g i a)
    (root : (boundary A tag f i).Nonempty → u ∈ boundary A tag f i) :
    ∃ J slot, Slots (privateSpace A tag i) (tag ⁻¹' {i}) f g (boundary A tag f i)
      u (fun v ↦ a u + a v) J slot := by
  rcases (boundary A tag f i).eq_empty_or_nonempty with empty|active
  · refine ⟨∅,fun _ ↦ i,Set.empty_subset _,fun h ↦ (Set.not_nonempty_empty h).elim,?_,?_⟩
    · intro x _ sub
      exact funext fun e ↦ by_contra fun ne ↦ sub (show e ∈ support x from ne)
    intro v hv
    rw [empty] at hv
    exact False.elim hv
  obtain ⟨D,q,sec,eq⟩ := good
  obtain ⟨comp,small,even⟩ := disp.local_data i (boundary_fiber active)
  obtain ⟨_,_,pairs⟩ := contactPairs A _ comp f even small
  have rule : LabelRule (privateSpace A tag i) f u := by
    refine ⟨root,even,fun j hj ne ↦ ?_⟩
    obtain ⟨x,hx,fx⟩ := pairs u (root active) _ hj ne.symm
    exact ⟨x,hx.1,fx⟩
  obtain ⟨J,slot,rel⟩ := release _ _ D f g u q rule sec
  refine ⟨J,slot,rel.inside,fun _ ↦ active,rel.indep,?_⟩
  intro v hv ne
  simp only [eq]
  exact rel.link v hv ne

theorem releases (disp : SplitDisplay U Q l tag A W f g) :
    Extract.Releases A tag f g (boundary A tag f) (Good A tag f g) := by
  intro r h roots valid
  choose J slot ins using fun i ↦ install disp (valid i) (roots i)
  refine ⟨J,slot,ins,?_⟩
  intro x hx sub
  funext e
  let S := tag ⁻¹' {tag e}
  have mem : S.indicator x ∈ privateSpace A tag (tag e) :=
    Wing.mem_center_iff.mpr ⟨disp.cells.1 {tag e} x hx,fun _ hi ↦ Set.indicator_of_notMem hi x⟩
  have small : support (S.indicator x) ⊆ J (tag e) := by
    intro v hv
    have inside : v ∈ S := by
      by_contra out
      exact hv (Set.indicator_of_notMem out x)
    have nz : x v ≠ 0 := fun zero ↦ hv ((Set.indicator_of_mem inside x).trans zero)
    have eq : tag v = tag e := inside
    exact eq ▸ (show v ∈ J (tag v) from sub nz)
  have zero := (ins (tag e)).indep _ mem small
  exact (Set.indicator_of_mem (show e ∈ S from rfl) x).symm.trans (congrFun zero e)

variable {β : Fin k} {σ : E → Bits M} {F : E → Set M}
  {P : Word k →ₗ[ZMod 2] Word k}

theorem down (disp : SplitDisplay U Q l tag A W f g)
    (sys : ScalarSystem A tag f (P.comp g) β σ F) (valid : Valid (Good A tag f g) h) :
    ∃ z : Bits E, Allowed (boundary A tag f) (offer σ F) (fun i x ↦ P (h i x) β + z i) := by
  have one (i : E) : ∃ b, ∀ v ∈ boundary A tag f i, offer σ F i v (P (h i v) β + b) := by
    by_cases fixed : ∃ u ∈ boundary A tag f i, u ∉ F i
    · obtain ⟨u,hu,out⟩ := fixed
      obtain ⟨J,slot,ins⟩ := install disp (valid i) (u := u) (fun _ ↦ hu)
      refine ⟨P (h i u) β + σ i u,?_⟩
      intro v hv
      by_cases flex : v ∈ F i
      · exact .inr flex
      left
      by_cases ne : v = u
      · rw [ne,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
      obtain ⟨_,_,x,hx,sub,one,fx,gx⟩ := ins.link v hv ne
      have carries : Carries (privateSpace A tag i) f
          ((LinearMap.proj β).comp (P.comp g)) u v (P (h i u) β + P (h i v) β) := by
        refine ⟨x,elementary ins.indep hx sub one,fx,?_⟩
        change P (g x) β = _
        rw [gx,map_add,Pi.add_apply]
      have eq := ((sys.exactBits i u hu v hv (Ne.symm ne) _).mp carries).resolve_right
        (fun e ↦ e.elim out flex)
      exact (by decide : ∀ a b c d : ZMod 2, a+b=c+d → b+(a+c)=d) _ _ _ _ eq
    exact ⟨0,fun v hv ↦ .inr (by_contra fun out ↦ fixed ⟨v,hv,out⟩)⟩
  choose z hz using one
  exact ⟨z,hz⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Offer
