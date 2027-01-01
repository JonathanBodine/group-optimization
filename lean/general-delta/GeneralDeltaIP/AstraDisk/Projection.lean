import GeneralDeltaIP.AstraDisk.Flaps

/-! # Projecting paths, connected subgraphs and disjoint connected pairs -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set WallGraph Binary Relations Interior Paper.S3
open scoped Classical

variable {E V : Type} {a b : E → V} {H : Set E} {C A X : Set V}
    {t : E → Set V} {x y : V} {e : E}

namespace Divides

variable (d : Divides a b H C t)
include d

lemma representative (sub : X ⊆ vertices a b H) (ht : Tied a b H X)
    (hn : (X ∩ nodes H t).Nonempty) (x : V) (hx : x ∈ X) :
    ∃ u ∈ X ∩ nodes H t, (x ∈ nodes H t → u = x) ∧
      ∀ e ∈ H, incident a b e x → u ∈ t e := by
  by_cases h : x ∈ nodes H t
  · exact ⟨x,⟨hx,h⟩,fun _ ↦ rfl,fun _ he hi ↦ d.nodeAt he hi h⟩
  obtain ⟨e,he,hi⟩ := Flap.touch.mp (sub hx)
  have hv : x ∈ vertices a b (piece H t (t e)) := Flap.touch.mpr ⟨e,⟨he,rfl⟩,hi⟩
  obtain ⟨u,hu,hu'⟩ := d.meets (tag_mem t he) hv ht hx hn
  refine ⟨u,⟨hu,node_of_mem (tag_mem t he) hu'⟩,fun hx' ↦ False.elim (h hx'),?_⟩
  intro f hf hf'
  rw [d.unique (tag_mem t he) hv h hf hf']
  exact hu'

lemma project (sub : X ⊆ vertices a b H) (ht : Tied a b H X)
    (hn : (X ∩ nodes H t).Nonempty) : nodeConnected H t (X ∩ nodes H t) := by
  have : Nonempty V := ⟨hn.choose⟩
  choose! r mem fix adj using d.representative sub ht hn
  intro f hf x hx y hy
  have eq := ht (f ∘ r) (by
    rintro u hu v hv ⟨e,he,hj⟩
    by_cases h : r u = r v
    · exact congrArg f h
    exact hf _ (mem u hu) _ (mem v hv) ⟨t e,tag_mem t he,
      adj u hu e he (joined hj).1,adj v hv e he (joined hj).2,h⟩) x hx.1 y hy.1
  simpa only [Function.comp_apply,fix x hx.1 hx.2,fix y hy.1 hy.2] using eq

lemma hull (ht : Tied a b H X) (hn : (X ∩ nodes H t).Nonempty)
    (he : e ∈ H) (hx : x ∈ X) (hi : incident a b e x) :
    e ∈ hullEdges H t (X ∩ nodes H t) := by
  obtain ⟨u,hu,hu'⟩ := d.meets (tag_mem t he) (hi.vertex ⟨he,rfl⟩) ht hx hn
  exact ⟨he,u,hu',hu,node_of_mem (tag_mem t he) hu'⟩

lemma nearby (N M : Set V)
    (h : (vertices a b (hullEdges H t N) ∩ vertices a b (hullEdges H t M)).Nonempty) :
    ∃ x ∈ N, ∃ y ∈ M, ∃ z, closeNodes H t x z ∧ closeNodes H t z y := by
  obtain ⟨z,hn,hm⟩ := h
  obtain ⟨e,⟨he,x,hx,hN⟩,hi⟩ := Flap.touch.mp hn
  obtain ⟨f,⟨hf,y,hy,hM⟩,hj⟩ := Flap.touch.mp hm
  have step {u v A} (ha : A ∈ t '' H) (hu : u ∈ A) (hv : v ∈ A) : closeNodes H t u v :=
    or_iff_not_imp_left.mpr fun ne ↦ ⟨A,ha,hu,hv,ne⟩
  refine ⟨x,hN,y,hM,?_⟩
  by_cases eq : t e = t f
  · exact ⟨x,.inl rfl,step (tag_mem t hf) (eq ▸ hx) hy⟩
  have hz : z ∈ t f := d.other (tag_mem t hf) (Flap.touch.mpr ⟨f,⟨hf,rfl⟩,hj⟩) he hi eq
  exact ⟨z,step (tag_mem t he) hx (d.nodeAt he hi (node_of_mem (tag_mem t hf) hz)),
    step (tag_mem t hf) hz hy⟩

end Divides

theorem projectionsAndHulls : ProjectionsAndHulls := by
  intro E V a b H C t d
  refine ⟨?_,?_,?_,d.nearby⟩
  · intro p e i j lt h hi hj ne no
    obtain ⟨he,hj'⟩ := h i le_rfl lt
    have ha := tag_mem t he
    obtain ⟨es,vs⟩ := d.run ha h ((joined hj').1.vertex ⟨he,rfl⟩) (fun _ ↦ rfl) no
    exact ⟨t (e i),⟨ha,d.nodeAt he (joined hj').1 hi,d.node ha (vs _ lt.le le_rfl) hj,ne⟩,es,vs⟩
  · obtain ⟨x,hx⟩ := d.corners
    have h := d.project Subset.rfl d.connected ⟨x,d.included hx,d.corners_nodes hx⟩
    rwa [inter_eq_self_of_subset_right d.nodes_sub] at h
  · intro X sub ht hn
    refine ⟨d.project sub ht hn,?_,?_,fun _ he _ hx hi ↦ d.hull ht hn he hx hi⟩
    · rintro Y _ ht' hn' hd x hx y hy ⟨e,he,hj⟩
      obtain ⟨_,u,hu,hu'⟩ := d.hull ht hn he hx (joined hj).1
      obtain ⟨_,v,hv,hv'⟩ := d.hull ht' hn' he hy (joined hj).2
      exact ⟨u,hu',v,hv',t e,tag_mem t he,hu,hv,disjoint_iff_forall_ne.mp hd hu'.1 hv'.1⟩
    · intro x hx
      obtain ⟨e,he,hi⟩ := Flap.touch.mp (sub hx)
      exact Flap.touch.mpr ⟨e,d.hull ht hn he hx hi,hi⟩


lemma Divides.side_mem {I : Set V} (d : Divides a b H C t) (he : e ∈ H)
    (hi : incident a b e x) (hx : onSide a b H t I x) : (t e ∩ I).Nonempty := by
  rcases hx with ⟨hn,hx⟩|⟨hn,A,ha,hv,hx⟩
  · exact ⟨x,d.nodeAt he hi hn,hx⟩
  rw [d.unique ha hv hn he hi]
  exact hx

theorem compassSeparation : CompassSeparation := by
  intro E V a b H C t d I D sub side P ht x hx hi y hy ho
  have no : ¬ onSide a b H t I y := by
    intro h
    rcases ho with ⟨hn,ho⟩|⟨_,A,ha,hv,yo,ya,hn⟩
    · exact ho (sub (h.resolve_right fun h' ↦ h'.1 hn).2)
    obtain ⟨e,he,hi'⟩ := Flap.touch.mp hv
    have mem := d.side_mem he.1 hi' h
    rw [show t e = A from he.2] at mem
    exact hn (side A ha mem ya)
  by_contra avoid
  have step {u v} (hv : v ∈ P) (adj : Adj a b H u v) (hu : onSide a b H t I u) :
      onSide a b H t I v := by
    obtain ⟨e,he,hj⟩ := adj
    have hA := d.side_mem he (joined hj).1 hu
    by_cases hn : v ∈ nodes H t
    · exact Or.inl ⟨hn,by_contra fun h ↦ avoid
        ⟨v,⟨hv,hn⟩,side _ (tag_mem t he) hA (d.nodeAt he (joined hj).2 hn),h⟩⟩
    exact Or.inr ⟨hn,t e,tag_mem t he,(joined hj).2.vertex ⟨he,rfl⟩,hA⟩
  have eq := ht (fun z ↦ if onSide a b H t I z then 1 else 0) (by
    rintro u hu v hv ⟨e,he,hj⟩
    have h : onSide a b H t I u ↔ onSide a b H t I v :=
      ⟨step hv ⟨e,he,hj⟩,step hu ⟨e,he,hj.symm⟩⟩
    simp [h]) _ hx _ hy
  simp [hi,no] at eq

end GroupOptimization.GeneralDeltaIP.Astra.Disk
