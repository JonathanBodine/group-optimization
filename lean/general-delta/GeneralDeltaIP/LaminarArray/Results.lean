import GeneralDeltaChallenges.LaminarZones
import GeneralDeltaIP.LaminarBasics.Results
import GeneralDeltaIP.LaminarJoint.Results

/-! # A compatible array rooted separately in each zone -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations Function
open scoped Classical

theorem tagShape : TagShape := by
  intro I J f R P K tests A ha x hx B hb ne
  have b := (Set.mem_insert_iff.mp hb).resolve_left ne
  apply Set.Subset.antisymm
  · rintro C (rfl|hc)
    · exact Set.mem_insert _ _
    by_cases ca : C = A
    · exact .inl ca
    by_cases cb : C = B
    · exact .inr cb
    exact ((tests A ha B b.1 C hc.1 ne.symm (Ne.symm ca) (Ne.symm cb) x hx).elim b.2.2 hc.2.2).elim
  exact Set.insert_subset (Set.mem_insert _ _) (Set.singleton_subset_iff.mpr hb)

namespace ArrayProof

variable {I J : Type} {f : J → Bits I} {R : Set J} {P Q : Set (Set I)} {K A : Set I}

/-- The part containing a point is unique, and its tag contains that part. -/
theorem member (dis : parts P) (ha : A ∈ P) {x : I}
    (hx : x ∈ A ∩ zone f R P K Q) : A ∈ Q := by
  obtain ⟨inside,B,hb,xb,rfl⟩ := hx
  have eq : A = B := by_contra fun ne ↦ Set.disjoint_left.mp (dis ha hb ne) inside xb
  exact .inl eq

theorem fit [Fintype I] [Fintype J] (dis : parts P)
    (each : ∀ A ∈ P, compatible f R A) (loc : localFit f R P) (tests : testCols f R P K)
    (live : (zone f R P K Q).Nonempty) : fits f R Q := by
  obtain ⟨x,A,ha,hx,rfl⟩ := live
  by_cases more : ∃ B ∈ tag f R P K A x, B ≠ A
  · obtain ⟨B,hb,ne⟩ := more
    have b := (Set.mem_insert_iff.mp hb).resolve_left ne
    rw [tagShape f R P K tests A ha x hx B hb ne]
    exact jointFlips f R A B (dis ha b.1 ne.symm) b.2.1
      (loc.restrict Set.Subset.rfl (Set.insert_subset ha (Set.singleton_subset_iff.mpr b.1)))
  have eq : tag f R P K A x = {A} := Set.Subset.antisymm
    (fun B hb ↦ by_contra fun ne ↦ more ⟨B,hb,ne⟩)
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  rw [eq]
  refine ⟨f,?_,by rw [Set.sUnion_singleton]; exact each A ha⟩
  intro i _ B _ x _ y _
  simp

end ArrayProof

theorem zoneArray : ZoneArray := by
  intro I J _ _ f R P K dis each loc tests Q
  let Z := zone f R P K Q
  rcases Z.eq_empty_or_nonempty with empty|live
  · refine ⟨0,fun _ _ _ _ ↦ .inl Set.Subset.rfl,by simp,?_⟩
    intro i _ A _ x hx
    exact (Set.notMem_empty x (empty ▸ hx.2)).elim
  obtain ⟨h,flip,ok⟩ := ArrayProof.fit dis each loc tests live
  have sub : Z ⊆ ⋃₀ Q := by
    intro x hx
    obtain ⟨A,_,xa,eq⟩ := hx
    rw [← eq]
    exact Set.mem_sUnion.mpr ⟨A,Set.mem_insert _ _,xa⟩
  obtain ⟨g,root,supp,lam⟩ := rootCompatible h R Z (ok.restrict Set.Subset.rfl sub)
  refine ⟨g,lam,supp,?_⟩
  intro i hi A ha x hx y hy
  have p := flip i hi A (ArrayProof.member dis ha hx) x hx.1 y hy.1
  have q := root i hi Z rfl x hx.2 y hy.2
  rw [show f i - g i = (f i - h i) + (h i - g i) by abel]
  exact congrArg₂ (· + ·) p q

end GroupOptimization.GeneralDeltaIP.Laminar
