import GeneralDeltaChallenges.TerminalProject

/-! # Projecting a boundary onto the terminal space

On the sum of the public space and the auxiliary columns, read the
public summand alone. The projection is injective on the boundary.
Every boundary trace then equals the original public trace after
adjoining the auxiliary columns.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations

namespace Projection

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {M : Type}
    {I X : Set K} {Q B : Submodule (ZMod 2) K}
    {t u : K →ₗ[ZMod 2] Bits M}

theorem extend (t : K →ₗ[ZMod 2] Bits M) (dis : Disjoint (lin I) Q) :
    ∃ u : K →ₗ[ZMod 2] Bits M, (∀ x ∈ Q, u x = t x) ∧ lin I ≤ LinearMap.ker u := by
  let F := Q.subtype.coprod (lin I).subtype
  have ker : LinearMap.ker F = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y⟩ (eq : x.val + y.val = 0)
    have mem : y.val ∈ Q := by
      rw [eq_neg_of_add_eq_zero_right eq]
      exact Q.neg_mem x.property
    have both : y.val ∈ lin I ⊓ Q := ⟨y.property,mem⟩
    rw [dis.eq_bot,Submodule.mem_bot] at both
    exact Prod.ext (Subtype.ext ((add_zero x.val).symm.trans (both ▸ eq))) (Subtype.ext both)
  obtain ⟨G,left⟩ := F.exists_leftInverse_of_injective ker
  let u := t.comp (Q.subtype.comp ((LinearMap.fst (ZMod 2) Q (lin I)).comp G))
  have read (x : Q) (y : lin I) : u (x.val + y.val) = t x.val := by
    change t (G (F (x,y))).1.val = _
    rw [show G (F (x,y)) = (x,y) from DFunLike.congr_fun left (x,y)]
  refine ⟨u,fun x hx ↦ ?_,fun y hy ↦ LinearMap.mem_ker.mpr ?_⟩
  · simpa using read ⟨x,hx⟩ 0
  simpa using read 0 ⟨y,hy⟩

theorem traces (meet : B = boundary X I Q) (read : ∀ x ∈ Q, u x = t x)
    (zero : lin I ≤ LinearMap.ker u) {R : Set K} (sub : R ⊆ X) :
    (lin R ⊓ B).map u = (lin (R ∪ I) ⊓ Q).map t := by
  rw [show lin (R ∪ I) = lin R ⊔ lin I from Submodule.span_union _ _]
  apply le_antisymm
  · rintro _ ⟨x,⟨hx,hb⟩,rfl⟩
    rw [meet] at hb
    obtain ⟨q,hq,i,hi,rfl⟩ := Submodule.mem_sup.mp hb.2
    refine ⟨q,⟨Submodule.mem_sup.mpr ⟨_,hx,-i,(lin I).neg_mem hi,by abel⟩,hq⟩,?_⟩
    rw [map_add,LinearMap.mem_ker.mp (zero hi),add_zero,read q hq]
  rintro _ ⟨q,⟨h,mem⟩,rfl⟩
  obtain ⟨x,hx,i,hi,rfl⟩ := Submodule.mem_sup.mp h
  have hb : x ∈ B := by
    rw [meet]
    exact ⟨Submodule.span_mono sub hx,
      Submodule.mem_sup.mpr ⟨_,mem,-i,(lin I).neg_mem hi,by abel⟩⟩
  refine ⟨x,⟨hx,hb⟩,?_⟩
  rw [← read _ mem,map_add,LinearMap.mem_ker.mp (zero hi),add_zero]

theorem injective [Fintype M] (pub : Public Q t) (meet : B = boundary X I Q)
    (dis : Disjoint (lin I) B) (read : ∀ x ∈ Q, u x = t x) (zero : lin I ≤ LinearMap.ker u) :
    Set.InjOn u (B : Set K) := by
  intro x hx y hy eq
  have mem : x - y ∈ B := B.sub_mem hx hy
  have both : x - y ∈ lin I ⊓ B := by
    refine ⟨?_,mem⟩
    rw [meet] at mem
    obtain ⟨q,hq,i,hi,same⟩ := Submodule.mem_sup.mp mem.2
    have vanish : t q = 0 := by
      have h := congrArg u same
      rw [map_add,map_sub,eq,sub_self,LinearMap.mem_ker.mp (zero hi),add_zero,read q hq] at h
      exact h
    have hq0 : q = 0 := pub.inj hq Q.zero_mem (vanish.trans (map_zero _).symm)
    rwa [← same,hq0,zero_add]
  rw [dis.eq_bot,Submodule.mem_bot] at both
  exact sub_eq_zero.mp both

end Projection

theorem projectTraces : ProjectTraces := by
  intro K _ _ _ M _ S X I Q B t pub tr xs isub meet db dq
  obtain ⟨u,read,zero⟩ := Projection.extend t dq
  refine ⟨u,Projection.injective pub meet db read zero,?_,?_,read,zero⟩
  · have bx : B ≤ lin X := by rw [meet]; exact inf_le_left
    rw [← inf_eq_right.mpr bx,Projection.traces meet read zero Set.Subset.rfl,← pub.full]
    exact Submodule.map_mono inf_le_right
  intro R sub
  rw [Projection.traces meet read zero sub]
  exact tr _ (Set.union_subset (sub.trans xs) isub)

end GroupOptimization.GeneralDeltaIP.Terminal
