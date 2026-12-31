import GeneralDeltaIP.TerminalBlock.Sketch
import GeneralDeltaIP.TerminalLines.Results

/-! # The line exposed by an assignment of vertices to terminals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}
variable {g : M ⊕ V → M ⊕ V} [Fintype M] [Fintype V]

theorem Rooted.restrictTo (d : Sketch S Q t h) (r : Rooted S h g) (hx : x ∈ whole S Q) :
    Sends S h (support (h x)) (roots M V) g := by
  refine ⟨r.fixes,?_,?_⟩
  · intro v hv
    by_cases mem : v ∈ roots M V
    · rwa [r.fixes _ mem]
    exact r.sends v ⟨(support_whole d hx hv).resolve_right mem,mem⟩
  intro v hv
  by_cases mem : v ∈ roots M V
  · rw [r.fixes _ mem,self_pair]
    exact Submodule.zero_mem _
  exact r.path v ⟨(support_whole d hx hv).resolve_right mem,mem⟩

theorem Sends.expose (d : Sketch S Q t h) (pub : Public Q t)
    (hx : x ∈ whole S Q) (s : Sends S h (support (h x)) (roots M V) g) :
    ∃ y ∈ Q, y ∈ lin (insert x (internal S h g)) ∧ h y = collapse g (h x) := by
  have delta := send_delta _ s.path
  obtain ⟨a,ha,eq⟩ := delta
  have inside : a ∈ whole S Q :=
    Submodule.mem_sup_right (Submodule.span_mono (show internal S h g ⊆ S from fun _ i ↦ i.1) ha)
  have read : h (x+a) = collapse g (h x) := by rw [map_add,eq,← add_assoc,twice,zero_add]
  refine ⟨x+a,(d.roots_iff pub ((whole S Q).add_mem hx inside)).mp ?_,?_,read⟩
  · rw [read]
    intro v hv
    obtain ⟨w,hw,rfl⟩ := send_support _ _ hv
    exact s.sends _ hw
  exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    (Submodule.span_mono (Set.subset_insert _ _) ha)

theorem Sends.only (d : Sketch S Q t h) (s : Sends S h (support (h x)) (roots M V) g)
    {w : K} (hw : w ∈ lin (insert x (internal S h g))) (hq : w ∈ Q) :
    h w = 0 ∨ h w = collapse g (h x) := by
  let c := (collapse g).comp h
  have fixes : c w = h w := by
    refine send_same (fun i hi ↦ s.fixes i ?_)
    rw [d.acts _ hq] at hi
    exact terminal_support _ hi
  have kills : lin (internal S h g) ≤ LinearMap.ker c :=
    Submodule.span_le.mpr fun _ hi ↦ LinearMap.mem_ker.mpr hi.2
  rw [lin,Submodule.span_insert] at hw
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
  rw [← fixes,map_add,LinearMap.mem_ker.mp (kills hv),add_zero]
  rcases one_point hu with rfl|rfl
  · exact .inl (map_zero _)
  exact .inr rfl

theorem obstruct : Obstruct := by
  rintro K _ _ _ M V _ _ S Q t h d pub x hx g ⟨s,high⟩ tr
  obtain ⟨y,hy,incl,eq⟩ := s.expose d pub hx
  have le : Q ≤ whole S Q := le_sup_left
  have simple := tr.line pub Set.Subset.rfl incl hy (by
    intro w hw hq
    rcases s.only d hw hq with zero|read
    · exact .inl (d.inj (le hq) (le Q.zero_mem) (zero.trans (map_zero h).symm))
    exact .inr (d.inj (le hq) (le hy) (read.trans eq.symm)))
  have low := (simple.terminal_map V).light
  rw [← d.acts _ hy,eq] at low
  omega

end GroupOptimization.GeneralDeltaIP.Terminal
