import GeneralDeltaIP.FlowEquality.Lost

/-! # A single variation witnesses finitely many nonzero derivatives -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {I V J : Type} {f : I → Dart V} {Y : Finset V} {d e : Var V I}
  {δ : I ⊕ V → Var V I} {s : Fn V I}

theorem Varies.combine (a : Varies f Y d) (b : Varies f Y e) (t : Fn V I) :
    Varies f Y (d + t • e) := by
  constructor
  · intro v
    simp [a.1,b.1]
  intro i hit
  by_contra no
  have m := not_ne_iff.mp (mt (a.2 i) no)
  have n := not_ne_iff.mp (mt (b.2 i) no)
  simp [m,n] at hit

theorem many [Fintype V] (basis : Basis δ) (fixed : ∀ i, δ i s = 0)
    (L : Finset J) (b : J → Fn V I)
    (meet : ∀ i ∈ L, ¬Disjoint (active f δ (b i)) Y) :
    ∃ d, Varies f Y d ∧ d s = 0 ∧ ∀ i ∈ L, d (b i) ≠ 0 := by
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨0,⟨fun _ ↦ rfl,fun i h ↦ ?_⟩,rfl,by simp⟩
    exact (h rfl).elim
  | @insert i L _ ih =>
    obtain ⟨e,varies,zero,live⟩ := ih (fun _ h ↦ meet _ (mem_insert_of_mem h))
    obtain ⟨x,hx,m⟩ := not_disjoint_iff.mp (meet i (mem_insert_self ..))
    obtain ⟨j,touch,nz⟩ := active_mem.mp hx
    let g := δ (.inl j)
    have gvar : Varies f Y g := by
      refine ⟨fun v ↦ by simp [g,basis _],?_⟩
      intro k h
      have eq : j = k := by by_contra ne; simp [g,basis _,ne] at h
      subst k
      unfold touches at touch
      rcases touch with h|h
      · exact Or.inl (h ▸ m)
      exact Or.inr (h ▸ m)
    let bad := (insert i L).image fun k ↦ -(g (b k)) / e (b k)
    obtain ⟨t,safe⟩ := Infinite.exists_notMem_finset bad
    refine ⟨_,gvar.combine varies t,by simp [g,fixed,zero],?_⟩
    intro k hk
    by_cases ne : e (b k) = 0
    · have eq := (mem_insert.mp hk).resolve_right (fun m ↦ live k m ne)
      subst k
      simp [g,ne,nz]
    intro u
    apply safe
    refine mem_image.mpr ⟨k,hk,?_⟩
    simp only [add_apply,smul_apply,smul_eq_mul] at u
    exact (div_eq_iff ne).mpr (neg_eq_of_add_eq_zero_left ((add_comm _ _).trans u))

end GroupOptimization.GeneralDeltaIP.Flow.Equality
