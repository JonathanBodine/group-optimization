import GeneralDeltaChallenges.Paper3WallPlacement
import GeneralDeltaIP.RectangleClean.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallRim

open Relations WallGraph Angular Carve Rooms Sectors Rectangle Scenery
open scoped Classical

open Binary

theorem retain {I V : Type} (G : Scene I V) (A B : Set V) (H : Set I)
    (dis : Disjoint A G.rim) (live : B.Nonempty)
    (sub : Carve.fringe G.a G.b G.graph A ⊆ H)
    (ends : H ⊆ complete G.a G.b G.graph (A ∪ B)) :
    ∃ K : Scene I V, total K = total G ∧ K.rim = B ∧
      K.a = G.a ∧ K.b = G.b ∧ K.graph = H := by
  obtain ⟨o,ho⟩ := live
  let r : V → V := fun v ↦ if v ∈ A ∪ B then v else o
  let extend : Bits V →ₗ[ZMod 2] Bits V :=
    ⟨⟨fun x ↦ x ∘ r,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  let read := (Surface.word G.a G.b G.graph + G.extra).comp extend
  have val (x : Bits V) : read x = wave G G.graph (x ∘ r) 0 := by
    funext e
    change G.graph.indicator (Clique.cuts G.a G.b (x ∘ r)) e + G.extra (x ∘ r) e = _
    by_cases h : e ∈ G.graph
    · rw [Set.indicator_of_mem h,G.quiet _ e h,add_zero,wave,ite_eq_left h]
      rfl
    simp [wave,h]
  have member (x : Bits V) : read x ∈ total G :=
    (totalSpec G _).mpr ⟨x ∘ r,0,G.hidden.zero_mem,(val x).symm⟩
  have retained (x : Bits V) (e) (he : e ∈ H) :
      read x e = x (G.a e) + x (G.b e) := by
    obtain ⟨hg,ha,hb⟩ := ends he
    rw [val,wave,ite_eq_left hg]
    simp only [Function.comp_apply,r,ite_eq_left ha,ite_eq_left hb]
  let extra := (Device.keep Hᶜ).comp read
  have outside (x : Bits V) (c : ZMod 2) (hx : ∀ v ∈ B, x v = c) : extra x = 0 := by
    have const (v) (hv : v ∉ A) : (x ∘ r) v = c := by
      by_cases vb : v ∈ B
      · simp [r,vb,hx v vb]
      simp [r,hv,vb,hx o ho]
    have quiet := G.outside (x ∘ r) c (fun v hv ↦ const v (Set.disjoint_right.mp dis hv))
    funext e
    change Hᶜ.indicator (read x) e = 0
    by_cases he : e ∈ H
    · exact Set.indicator_of_notMem (show e ∉ Hᶜ from fun h ↦ h he) _
    rw [Set.indicator_of_mem (show e ∈ Hᶜ from he),val,wave]
    by_cases hg : e ∈ G.graph
    · rw [ite_eq_left hg,const _ (fun h ↦ he (sub ⟨hg,Or.inl h⟩)),
        const _ (fun h ↦ he (sub ⟨hg,Or.inr h⟩)),CharTwo.add_self_eq_zero]
    simp [hg,quiet]
  let privateSpace := total G ⊓ LinearMap.ker (restrictCoords (ZMod 2) H)
  have vanish (z) (hz : z ∈ privateSpace) (e) (he : e ∈ H) : z e = 0 :=
    congrFun (LinearMap.mem_ker.mp hz.2) ⟨e,he⟩
  let K : Scene I V := {
    a := G.a
    b := G.b
    graph := H
    rim := B
    extra := extra
    hidden := privateSpace
    quiet := fun x e he ↦ Set.indicator_of_notMem (show e ∉ Hᶜ from fun h ↦ h he) (read x)
    privateZero := vanish
    outside := outside }
  have decomp (x z) (hz : z ∈ privateSpace) : wave K K.graph x z = read x + z := by
    funext e
    change (if e ∈ H then x (G.a e) + x (G.b e) else Hᶜ.indicator (read x) e + z e) =
      read x e + z e
    by_cases he : e ∈ H
    · rw [ite_eq_left he,retained x e he,vanish z hz e he,add_zero]
    rw [ite_eq_right he,Set.indicator_of_mem (show e ∈ Hᶜ from he)]
  refine ⟨K,?_,rfl,rfl,rfl,rfl⟩
  ext u
  rw [totalSpec]
  constructor
  · rintro ⟨x,z,hz,rfl⟩
    rw [decomp x z hz]
    exact (total G).add_mem (member x) (show z ∈ privateSpace from hz).1
  intro hu
  obtain ⟨x,z,_,eq⟩ := (totalSpec G u).mp hu
  have diff : u - read x ∈ privateSpace := by
    refine ⟨(total G).sub_mem hu (member x),LinearMap.mem_ker.mpr ?_⟩
    funext e
    change u e.val - read x e.val = 0
    rw [← eq,wave,ite_eq_left (ends e.property).1,retained x _ e.property,sub_self]
  exact ⟨x,_,diff,(decomp x _ diff).trans (add_sub_cancel ..)⟩


variable {E V : Type} {a b : E → V} {H L : Set E} {A : Set V} {n : ℕ}
    {y : Fin (n+1) → V} {e : Fin (n+1) → E}

theorem rimTied (loop : Loop a b H y e) : Tied a b H (Set.range y) := by
  intro w flat
  have along (i : Fin (n+1)) : w (y 0) = w (y i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      apply ih.trans
      apply flat _ (Set.mem_range_self _) _ (Set.mem_range_self _)
      refine ⟨e j.castSucc,loop.sub (Set.mem_range_self _),?_⟩
      simpa only [show finRotate _ j.castSucc = j.succ by simp] using loop.join j.castSucc
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (along i).symm.trans (along j)


theorem endsIn {x y' : V} (edge : Adj a b H x y') : x ∈ vertices a b H ∧ y' ∈ vertices a b H := by
  obtain ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := edge
  · exact ⟨.inl ⟨i,hi,rfl⟩,.inr ⟨i,hi,rfl⟩⟩
  exact ⟨.inr ⟨i,hi,rfl⟩,.inl ⟨i,hi,rfl⟩⟩

theorem graphTied (loop : Loop a b H y e) (inc : L ⊆ H)
    (ends : vertices a b H ⊆ A ∪ Set.range y)
    (access : Rural.Feeds a b L (A ∪ Set.range y) (Set.range y)) :
    Tied a b H (vertices a b H) := by
  intro w flat
  have agree (x) (hx : x ∈ vertices a b H) : w x = w (y 0) := by
    obtain ⟨T,_,conn,ht,z,hz,onRim⟩ := access x (ends hx)
    have part : w x = w z := by
      apply conn.more inc w _ x ht z hz
      exact fun i _ j _ edge ↦ flat i (endsIn edge).1 j (endsIn edge).2 edge
    apply part.trans
    apply rimTied loop w _ z onRim (y 0) (Set.mem_range_self _)
    exact fun i _ j _ edge ↦ flat i (endsIn edge).1 j (endsIn edge).2 edge
  exact fun _ hx _ hy ↦ (agree _ hx).trans (agree _ hy).symm

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallRim
