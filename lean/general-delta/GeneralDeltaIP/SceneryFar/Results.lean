import GeneralDeltaChallenges.SceneryFar
import GeneralDeltaIP.Scenery.Results
import GeneralDeltaIP.SceneryDivide.Results
import GeneralDeltaIP.TransportSeries.Results

/-! # Factoring the exterior at a vertex separator -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Relations PairRepair Transport
open scoped Classical

private theorem retain_shore {E V M F : Type} (G : Scene E V) (S : Set E)
    (p : M → V) (u : F → E) :
    retain u (shore G S p) = view G (G.graph \ S) u p := by
  have eq (x : Bits V × G.hidden) :
      Replication.read (ZMod 2) (Sum.map u (id : M → M)) (input G (G.graph \ S) id p x) =
        input G (G.graph \ S) u p x := by
    funext i
    cases i <;> rfl
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(eq x).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,⟨x,rfl⟩,eq x⟩

theorem separator : Separator := by
  intro E V M N F L G S D p q u v far near off miss
  rw [retain_shore]
  ext w
  obtain ⟨a,b,c,rfl⟩ : ∃ (a : Bits F) (b : Bits L) (c : Bits M),
      w = Sum.elim (Sum.elim a b) c := by
    refine ⟨fun i ↦ w (.inl (.inl i)),fun i ↦ w (.inl (.inr i)),fun i ↦ w (.inr i),?_⟩
    funext i
    rcases i with (i|i)|i <;> rfl
  rw [viewSpec,seriesSpec]
  have graph (i : L) : v i ∈ G.graph \ S := ⟨(near i).1,off i⟩
  constructor
  · rintro ⟨x,z,hz,h,rfl⟩
    refine ⟨x ∘ q,(viewSpec G (G.graph \ S) u q _ _).mpr
      ⟨x,z,hz,funext fun i ↦ congrFun h (.inl i),rfl⟩,x,?_⟩
    funext j
    rcases j with i|i|i
    · have hi : wave G (G.graph \ S) x z (v i) = b i := congrFun h (.inr i)
      simpa only [wave,ite_eq_left (graph i),edgeRead,LinearMap.pi_apply,Sum.elim_inl,
        Set.mem_univ,ite_true,LinearMap.add_apply,LinearMap.proj_apply,Function.comp_apply] using hi
    · rfl
    · rfl
  rintro ⟨d,hd,y,hy⟩
  obtain ⟨x,z,hz,ha,rfl⟩ := (viewSpec G (G.graph \ S) u q _ _).mp hd
  let t : Bits V := fun r ↦ if r ∈ D then x r else y r
  have outside (r) (hr : r ∈ D ∪ Set.range q) : t r = x r := by
    rcases hr with hr | ⟨i,rfl⟩
    · exact ite_eq_left hr
    exact (ite_eq_right (far.miss i)).trans (congrFun hy (.inr (.inl i)))
  have extra := boundaryValues G t x (fun r hr ↦ outside r (far.border hr))
  refine ⟨t,z,hz,?_,funext fun i ↦
    (ite_eq_right (miss i)).trans (congrFun hy (.inr (.inr i)))⟩
  funext j
  cases j with
  | inl i =>
    change wave G (G.graph \ S) t z (u i) = a i
    rw [← ha,Function.comp_apply]
    by_cases hu : u i ∈ G.graph \ S
    · obtain ⟨l,r⟩ := far.outer i hu
      simp only [wave,ite_eq_left hu,outside _ l,outside _ r]
    simp only [wave,ite_eq_right hu,extra]
  | inr i =>
    change wave G (G.graph \ S) t z (v i) = b i
    rw [wave,ite_eq_left (graph i)]
    simp only [t,ite_eq_right (near i).2.1,ite_eq_right (near i).2.2]
    simpa [edgeRead] using congrFun hy (.inl i)

end GroupOptimization.GeneralDeltaIP.Scenery
