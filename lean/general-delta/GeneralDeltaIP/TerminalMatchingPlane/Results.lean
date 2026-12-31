import GeneralDeltaIP.TerminalMatchingPlane.Four

/-! # The plane traced by a matching between complementary pairs of roots

The two paths together read the four-bit word. Either path alone gives
a second independent word, while the original pair has distinct images
and cannot lie in the span of internal columns.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module Function Relations
open scoped Classical

namespace MatchingPlane

theorem count {M : Type} [Fintype M] {x : Bits M} {g : M → M}
    (simple : Simple x) (nz : x ≠ 0) (inj : Set.InjOn g (support x))
    (off : ∀ a ∈ support x, g a ∉ support x) :
    collapse g x ≠ 0 ∧ wt (x + collapse g x) = 4 := by
  have two := simple.two nz
  have second : wt (collapse g x) = 2 := by
    obtain ⟨a,b,rfl⟩ := simple.resolve_left nz
    have ne : a ≠ b := by rintro rfl; exact nz (self_pair _)
    have diff : g a ≠ g b := by
      rw [support_pair ne] at inj
      exact fun eq ↦ ne (inj (.inl rfl) (.inr rfl) eq)
    rw [collapse_pair,wt,support_pair diff,Set.ncard_pair diff]
  have dis : Disjoint (support x) (support (collapse g x)) := by
    apply Set.disjoint_left.mpr
    intro i hi hit
    obtain ⟨a,ha,rfl⟩ := send_support _ _ hit
    exact off _ ha hi
  have union : support (x + collapse g x) = support x ∪ support (collapse g x) := by
    ext i
    by_cases zero : x i = 0
    · simp [mem_support,zero]
    have other : collapse g x i = 0 :=
      not_ne_iff.mp (Set.disjoint_left.mp dis (show i ∈ support x from zero))
    simp [mem_support,other]
  constructor
  · intro bad
    simp [bad,wt] at second
  rw [wt,union,Set.ncard_union_eq dis]
  exact congrArg₂ (· + ·) two second

theorem rank {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {P B : Submodule (ZMod 2) K} {w y x : K} (dim : rk B = 3) (sub : P ≤ B)
    (hw : w ∈ P) (nw : w ≠ 0) (hy : y ∈ P) (ny : y ≠ 0) (diff : y ≠ w)
    (hx : x ∈ B) (out : x ∉ P) : rk P = 2 := by
  have miss : y ∉ lin {w} := fun h ↦ (one_point h).elim ny diff
  have lo : lin {w} ⊔ lin {y} ≤ P := sup_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy))
  have hi : P ⊔ lin {x} ≤ B := sup_le sub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have lower := Submodule.finrank_mono lo
  have upper := Submodule.finrank_mono hi
  rw [Submodule.finrank_sup_span_singleton miss,
    show finrank (ZMod 2) (lin {w}) = 1 from finrank_span_singleton nw] at lower
  rw [Submodule.finrank_sup_span_singleton out] at upper
  unfold rk at dim ⊢
  omega

end MatchingPlane

theorem traceMatching : TraceMatching := by
  intro K _ _ _ N W _ _ X B v h intf d dim _ w special x hx nz diff D g sends inj
  have sub : B ≤ whole X B := le_sup_left
  have simple : Simple (h x) := by
    rw [d.acts _ hx]
    exact ((special.2.2.2 x hx).mpr diff).terminal_map W
  have nonzero : h x ≠ 0 := fun eq ↦
    nz (d.inj (sub hx) (sub B.zero_mem) (eq.trans (map_zero h).symm))
  obtain ⟨live,four⟩ := MatchingPlane.count simple nonzero inj fun a ha ↦ (sends.sends _ ha).2
  let A := internal X h g
  let P := lin A ⊓ B
  have inside : A ⊆ X := fun _ i ↦ i.1
  have upper : lin A ≤ whole X B := (Submodule.span_mono inside).trans le_sup_right
  have outside : x ∉ P := by
    have kill : lin A ≤ LinearMap.ker ((collapse g).comp h) :=
      Submodule.span_le.mpr fun _ i ↦ LinearMap.mem_ker.mpr i.2
    exact fun hit ↦ live (LinearMap.mem_ker.mp (kill hit.1))
  have roots_x := (d.roots_iff intf.pub (sub hx)).mpr hx
  obtain ⟨u,hu,eq⟩ := send_delta _ sends.path
  have ub : u ∈ B := by
    apply (d.roots_iff intf.pub (upper hu)).mp
    rw [eq]
    apply (support_add _ _).trans
    refine Set.union_subset roots_x ?_
    intro i hi
    obtain ⟨a,ha,rfl⟩ := send_support _ _ hi
    exact (sends.sends _ ha).1
  rw [← eq] at four
  have uw : u = w := by
    by_contra no
    have low := (((special.2.2.2 u ub).mpr no).terminal_map W).light
    rw [← d.acts _ ub] at low
    omega
  subst u
  have hw : w ∈ P := ⟨hu,special.1⟩
  obtain ⟨a,ha⟩ := Function.ne_iff.mp nonzero
  obtain ⟨y,hy,read⟩ := sends.path a ha
  have ne : a ≠ g a := fun same ↦ (sends.sends a ha).2 (same ▸ (show a ∈ D from ha))
  have two : wt (h y) = 2 := by rw [read,wt,support_pair ne,Set.ncard_pair ne]
  have yb : y ∈ B := by
    apply (d.roots_iff intf.pub (upper hy)).mp
    rw [read,support_pair ne]
    exact Set.insert_subset (roots_x ha) (Set.singleton_subset_iff.mpr (sends.sends a ha).1)
  have ny : y ≠ 0 := by intro zero; simp [zero,wt] at two
  have yw : y ≠ w := by intro same; rw [same,four] at two; contradiction
  have rank := MatchingPlane.rank dim inf_le_right hw special.2.1 ⟨hy,yb⟩ ny yw hx outside
  exact ⟨P,⟨inf_le_right,rank,hw,A,inside,rfl⟩,outside⟩

end GroupOptimization.GeneralDeltaIP.Terminal
