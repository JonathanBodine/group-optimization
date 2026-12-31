import GeneralDeltaChallenges.CliquePlace
import GeneralDeltaIP.CliqueSpokes.Results
import GeneralDeltaIP.CliqueContacts.Results
import GeneralDeltaIP.CliqueSection.Results
import GeneralDeltaIP.CliqueRelease.Results

/-! # Releasing one elementary word or a full three-contact section -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Placement

open Function Relations
open scoped Classical

variable {E M : Type} {k : ℕ} {X : Space E} {t : E → E} {i : E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {r : M} {x : Bits E}

theorem pin (elem : Pair.Elementary (privateSpace X t i) x) :
    ∃ J ⊆ t ⁻¹' {i}, ∃ e ∈ t ⁻¹' {i}, support x ⊆ insert e J ∧ x e = 1 ∧
      ∀ y ∈ privateSpace X t i, support y ⊆ J → y = 0 := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp elem.2.1
  have live : e ∈ support x := he
  have sub : support x ⊆ t ⁻¹' {i} := (Pair.mem_onSet.mp elem.1).2
  have one : x e = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ he
  refine ⟨support x \ {e},Set.sdiff_subset.trans sub,e,sub live,?_,one,?_⟩
  · intro j hj
    by_cases eq : j = e
    · exact .inl eq
    exact .inr ⟨hj,eq⟩
  intro y hy small
  by_contra nz
  have back := elem.2.2 _ hy nz (small.trans Set.sdiff_subset)
  exact (small (back live)).2 rfl

theorem empty (x : Bits E) (sub : support x ⊆ ∅) : x = 0 :=
  funext fun j ↦ by_contra fun nz ↦ sub (show j ∈ support x from nz)

variable [Fintype E] [Fintype M]

theorem links (vis : Visible X t f g R Y) (hr : r ∈ sees X t f R i) :
    ∃ J ⊆ t ⁻¹' {i}, ∃ slot : M → E,
      (∀ y ∈ privateSpace X t i, support y ⊆ J → y = 0) ∧
      ∀ v ∈ sees X t f R i, v ≠ r →
        slot v ∈ t ⁻¹' {i} ∧ ∃ x ∈ privateSpace X t i, support x ⊆ insert (slot v) J ∧
          x (slot v) = 1 ∧ f x = pair r v ∧ g x = 0 := by
  by_cases active : ∃ u ∈ sees X t f R i, u ≠ r
  case neg =>
    exact ⟨∅,Set.empty_subset _,fun _ ↦ i,fun x _ ↦ empty x,
      fun v hv ne ↦ (active ⟨v,hv,ne⟩).elim⟩
  obtain ⟨u,hu,ne⟩ := active
  obtain ⟨w,elem,eq,zero⟩ := allTraversals X t f g R Y vis i r hr u hu ne.symm
  by_cases many : 3 ≤ (sees X t f R i).ncard
  case neg =>
    have pairSub : ({r,u} : Set M) ⊆ sees X t f R i :=
      Set.insert_subset hr (Set.singleton_subset_iff.mpr hu)
    have same := Set.eq_of_subset_of_ncard_le pairSub (by rw [Set.ncard_pair ne.symm]; omega)
    obtain ⟨J,sub,e,he,small,one,ind⟩ := pin elem
    refine ⟨J,sub,fun _ ↦ e,ind,?_⟩
    intro v hv diff
    have id : v = u := (same.symm.subset hv).resolve_left diff
    subst v
    exact ⟨he,w,elem.1,small,one,eq,zero⟩
  let U := privateSpace X t i
  have same : sees X t f R i = contacts U f := by
    refine Set.inter_eq_self_of_subset_left ?_
    rintro v ⟨_,⟨y,hy,rfl⟩,nz⟩
    exact (vis.three i many y hy).1 nz
  have even : ∀ y ∈ U, ∑ v, f y v = 0 := fun y hy ↦ vis.even y hy.1
  have size := vis.small i
  rw [same] at size
  have comp := Spokes.component vis hr
  obtain ⟨rank,_,pairs⟩ := contactPairs X _ comp f even size
  have nz : f w ≠ 0 := by
    rw [eq]
    exact fun h ↦ (mem_pair.mpr (Or.inl ⟨rfl,ne.symm⟩)) (congrFun h r)
  obtain ⟨D,sub,sectioned⟩ := findSection X _ comp f rank w elem nz
  have gain : SectionGain U (t ⁻¹' {i}) D f g 0 :=
    ⟨sub,sectioned.equal,sectioned.faithful,sectioned.slot,
      fun x hx ↦ (vis.three i many x hx.1).2⟩
  have rule : LabelRule U f r := by
    refine ⟨fun _ ↦ hr.1,even,?_⟩
    intro v hv diff
    obtain ⟨x,hx,fx⟩ := pairs r hr.1 v hv diff.symm
    exact ⟨x,hx.1,fx⟩
  let _ : Nonempty E := ⟨i⟩
  obtain ⟨J,slot,ok⟩ := release U _ D f g r 0 rule gain
  refine ⟨J,ok.inside,slot,ok.indep,?_⟩
  intro v hv diff
  obtain ⟨inside,_,x,hx,small,one,value,off⟩ := ok.link v hv.1 diff
  exact ⟨inside,x,hx,small,one,value,off⟩

end GroupOptimization.GeneralDeltaIP.Clique.Placement
