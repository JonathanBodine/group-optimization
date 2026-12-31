import GeneralDeltaChallenges.HeightAnchor
import GeneralDeltaIP.HeightContract.Results
import GeneralDeltaIP.MirrorContraction.Results
import GeneralDeltaIP.Mirror.Packing

/-! # Pinning comparisons along a path to the opposite height

Up to the first fixed vertex each nontrivial comparison costs at least
one live position. Thus the pins chosen along a path stay within its
cost radius. Pinning a short negative walk and its reverse then removes
a whole stable bad set from the surviving vertices of the contraction.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Gain Matrix
open scoped Classical

variable {n m r R : ℕ} {D : Atlas n} {F S T : Finset (Fin n)} {B : Finset D.V}
  {a b c : D.V} {j : D.J}

private theorem stepLink (ok : D.Local) (step : D.Step j a b)
    (ha : D.G.rev a ≠ a) (hb : D.G.rev b ≠ b) : a = b ∨ D.G.adj a b := by
  rcases step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ok.link j ha hb
  · exact (ok.link j hb ha).imp Eq.symm D.G.symm
  · exact (ok.link j (fun h ↦ ha (congrArg D.G.rev h)) (fun h ↦ hb (congrArg D.G.rev h))).imp
      (congrArg D.G.rev) D.G.flip
  exact (ok.link j (fun h ↦ hb (congrArg D.G.rev h)) (fun h ↦ ha (congrArg D.G.rev h))).imp
    (fun h ↦ congrArg D.G.rev h.symm) (fun h ↦ D.G.flip (D.G.symm h))

private theorem stepZone (ok : D.Local) (stable : D.G.Stable B) (step : D.Step j a b)
    (ha : D.G.rev a ≠ a) (near : D.Close B r a) (le : r ≤ R) :
    D.live F j ⊆ D.zone B R := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [ok.support j i (mem_filter.mp hi).2]
  have site : D.sites (D.block j) a ∨ D.sites (D.block j) (D.G.rev a) := by
    rcases step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl (ok.ends j).1
    · exact .inl (ok.ends j).2
    · exact .inr (by simpa using (ok.ends j).1)
    exact .inr (by simpa using (ok.ends j).2)
  obtain ⟨v,hv,path⟩ := near
  rcases site with h | h
  · exact ⟨a,h,ha,v,hv,path.mono Subset.rfl le⟩
  refine ⟨D.G.rev a,h,?_,D.G.rev v,stable v hv,(path.flip (.univ _)).mono Subset.rfl le⟩
  rw [D.G.rev_rev]
  exact Ne.symm ha

private theorem emptyLive (sub : S ⊆ T) (pin : D.live T j = ∅) : D.live S j = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨mem,nz⟩ := mem_filter.mp hi
  have h : i ∈ D.live T j := mem_filter.mpr ⟨sub mem,nz⟩
  rw [pin] at h
  exact notMem_empty _ h

private theorem stepEqual (step : D.Step j a b) {p : D.V → ℝ} (odd : D.Odd p)
    (test : D.value j p = 0) : p a = p b := by
  have eq : p (D.left j) = p (D.right j) := sub_eq_zero.mp test
  rcases step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact eq
  · exact eq.symm
  · rw [odd,odd,eq]
  rw [odd,odd,eq]

private theorem pinPath (ok : D.Local) (clean : D.Clean F) (stable : D.G.Stable B)
    (path : D.Path F m a c) (near : D.G.rev a = a ∨ D.Close B r a) (size : r + m ≤ R) :
    ∃ Z ⊆ D.zone B R, Z.card ≤ m ∧ ∀ p, D.Odd p →
      (∀ j, D.live (F \ Z) j = ∅ → D.value j p = 0) → p a = 0 ∨ p a = p c := by
  induction path generalizing r with
  | here v => exact ⟨∅,empty_subset _,by simp,fun _ _ _ ↦ .inr rfl⟩
  | @cons j a b c m step tail ih =>
    by_cases ha : D.G.rev a = a
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      intro p odd _
      left
      have h := odd a
      rw [ha] at h
      linarith
    by_cases same : a = b
    · subst b
      obtain ⟨Z,sub,cost,cert⟩ := ih near (by omega)
      exact ⟨Z,sub,by omega,cert⟩
    have pos : 0 < (D.live F j).card := by
      apply card_pos.mpr
      apply nonempty_iff_ne_empty.mpr
      intro pin
      apply same
      have eq := clean j pin
      rcases step with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [eq]
    have close := near.resolve_left ha
    have next : D.G.rev b = b ∨ D.Close B (r+1) b := by
      by_cases hb : D.G.rev b = b
      · exact .inl hb
      obtain ⟨v,hv,walk⟩ := close
      have edge := (stepLink ok step ha hb).resolve_left same
      exact .inr ⟨v,hv,walk.trans ⟨1,le_rfl,.step (mem_univ _) edge (.here (mem_univ _))⟩⟩
    obtain ⟨Z,sub,cost,cert⟩ := ih next (by omega)
    refine ⟨D.live F j ∪ Z,union_subset (stepZone ok stable step ha close (by omega)) sub,
      (card_union_le _ _).trans (Nat.add_le_add le_rfl cost),?_⟩
    intro p odd tests
    have pin : D.live (F \ (D.live F j ∪ Z)) j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨h,nz⟩ := mem_filter.mp hi
      obtain ⟨mem,miss⟩ := mem_sdiff.mp h
      exact miss (mem_union_left _ (mem_filter.mpr ⟨mem,nz⟩))
    rw [stepEqual step odd (tests j pin)]
    exact cert p odd fun k h ↦ tests k (emptyLive (sdiff_subset_sdiff Subset.rfl subset_union_right) h)

theorem anchorOf (opp : Opposite) : Anchor := by
  intro n H D F ok clean bound B stable v hv
  obtain ⟨m,le,path⟩ := opp D F ok bound v
  have near : D.Close B 0 v := ⟨v,hv,0,le_rfl,.here (mem_univ _)⟩
  obtain ⟨Z,sub,cost,cert⟩ := pinPath ok.toLocal clean stable path (.inr near)
    (R := 2*H) (by omega)
  refine ⟨Z,sub,cost.trans le,?_⟩
  intro p odd tests
  rcases cert p odd tests with h | h
  · exact h
  rw [odd v] at h
  linarith

private theorem walkSet {V : Type} {G : Mirror V} {A : Finset V} {u v : V}
    (walk : G.Walk A m u v) : ∃ B, B.card ≤ m+1 ∧ G.Walk B m u v := by
  induction walk with
  | here hv => exact ⟨{_},by simp,.here (mem_singleton_self _)⟩
  | @step k u v w hu edge tail ih =>
    obtain ⟨B,le,path⟩ := ih
    exact ⟨insert u B,(card_insert_le _ _).trans (Nat.succ_le_succ le),
      .step (mem_insert_self _ _) edge (path.mono (subset_insert _ _))⟩

private theorem shortSet {V : Type} {G : Mirror V} {A : Finset V} {K : ℕ}
    (short : G.Short A K) : ∃ B : Finset V, B.card ≤ 2*(K+1) ∧ G.Stable B ∧ G.Bad B := by
  obtain ⟨v,ne,m,le,walk⟩ := short
  obtain ⟨B,size,path⟩ := walkSet walk
  refine ⟨B ∪ B.image G.rev,?_,?_,m,v,ne,m,le_rfl,path.mono subset_union_left⟩
  · refine (card_union_le _ _).trans ?_
    have h : (B.image G.rev).card ≤ B.card := card_image_le
    omega
  intro x hx
  rcases mem_union.mp hx with mem | mem
  · exact mem_union_right _ (mem_image_of_mem _ mem)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp mem
  exact mem_union_left _ (by simpa using hy)

theorem shortDropOf (one : Anchor) : ShortDrop := by
  intro n k q K H D U F ok clean pres bound pack short
  obtain ⟨B,size,stable,bad⟩ := shortSet short
  choose Z sub cost cert using fun v : ↥B ↦ one D F ok clean bound B stable v v.property
  let S := univ.biUnion Z
  have forced (v) (hv : v ∈ B) : D.Forced (F \ S) v := by
    have incl : Z ⟨v,hv⟩ ⊆ S := fun _ hi ↦ mem_biUnion.mpr ⟨⟨v,hv⟩,mem_univ _,hi⟩
    intro p odd tests
    exact cert ⟨v,hv⟩ p odd fun j h ↦ tests j (emptyLive (sdiff_subset_sdiff Subset.rfl incl) h)
  have supp (x : Fin n → ℝ) (h : On (F \ S) x) : On F x :=
    fun i hi ↦ h i fun mem ↦ hi (sdiff_subset mem)
  obtain ⟨E,π,valid,_,presents,bounded,contr,fixed⟩ := contract D U (F \ S) ok
    (fun x h ↦ pres x (supp x h)) (fun x p h ↦ bound x p (supp x h))
  refine ⟨S,E,?_,valid,presents,bounded,packingContraction D.G E.G π contr q ?_⟩
  · refine (card_biUnion_le_card_mul univ Z (2*H) (fun v _ ↦ cost v)).trans
      (Nat.mul_le_mul_right _ ?_)
    simpa using size
  apply (pack.sdiff (subset_univ B) stable bad).mono
  intro v hv
  exact mem_sdiff.mpr ⟨mem_univ _,fun mem ↦ (mem_filter.mp hv).2 (fixed v (forced v mem))⟩

end GroupOptimization.GeneralDeltaIP.Terrain
