import GeneralDeltaChallenges.Paper2TUTrees
import GeneralDeltaIP.Paper2.TUStars

/-! # Local triangle lines and exact signed identification -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Assembly

open Matrix Polyhedra StarRefinement LaminarTrees
open scoped Classical

open private circulation triangle_flow from GroupOptimization.TU.StarRefinement
open private triangle_line from GroupOptimization.TU.LaminarTreeAlg

variable {n : ℕ} {o : Output}

structure Valid (o : Output) (n : ℕ) : Prop where
  proper : o.tree.proper n
  spec : ∀ i : Index o, BagSpec o.tree (bag o i) (o.extra i)

theorem bag_mem (o : Output) (i : Index o) : bag o i ∈ o.tree.bags :=
  List.get_mem ..

theorem Valid.injective (h : Valid o n) (i : Index o) :
    Function.Injective (bag o i).label :=
  (h.proper.2.1.1 _ (bag_mem o i)).1

theorem Valid.tu (h : Valid o n) (i : Index o) :
    (data o i).matrix.IsTotallyUnimodular :=
  (h.spec i).1

private theorem displayed {T : SumTree} (b : Bag) (s : Supplement b.rep)
    {M : Matroid (Fin b.edges)} (h : DisplaySpec T b M b.rep s) (x : ℕ → ℤ) :
    b.allows x ↔ (block b.rep s).matrix *ᵥ
      (fun i ↦ signed (b.neg i) (x (b.label i))) = 0 := by
  cases b with
  | mk id e d f g =>
    cases d with
    | graphic v G =>
      change G.incidence.map (fun z : ℤ ↦ (z : ℤ)) *ᵥ
        (fun i ↦ signed (g i) (x (f i))) = 0 ↔ _
      rw [show G.incidence.map (fun z : ℤ ↦ (z : ℤ)) = G.incidence by ext; simp]
      exact (h.2.1 (fun i ↦ signed (g i) (x (f i)))).symm
    | cographic v H => exact (h.2.2.1 _).symm
    | matrix r A =>
      let y := fun i ↦ signed (g i) (x (f i))
      change (∃ z, A *ᵥ z = 0 ∧ ∀ i, (z i : ℤ) = y i) ↔ A *ᵥ y = 0
      simp [← funext_iff]

theorem Valid.allows (h : Valid o n) (i : Index o) (x : ℕ → ℤ) :
    (bag o i).allows x ↔ (data o i).matrix *ᵥ reading o i x = 0 := by
  obtain ⟨_,_,_,_,hs⟩ := (h.spec i).2
  exact displayed _ _ hs x

private theorem star_vector {v e : ℕ} {G : Graph v e} {S : Set (Fin e)}
    (h : CoherentStar G S) :
    ∃ p : Fin v → ℤ, ∀ i, S.indicator (fun _ ↦ (1 : ℤ)) i = p (G.head i) - p (G.tail i) := by
  obtain ⟨_,c,hs,ht|hh⟩ := h
  · refine ⟨fun j ↦ if j = c then -1 else 0,fun i ↦ ?_⟩
    by_cases hi : i ∈ S
    · obtain ⟨a,b⟩ := ht.1 i hi
      simp [hi,a,b]
    · have hn : G.tail i ≠ c ∧ G.head i ≠ c := by simpa [hs] using hi
      simp [hi,hn.1,hn.2]
  · refine ⟨fun j ↦ if j = c then 1 else 0,fun i ↦ ?_⟩
    by_cases hi : i ∈ S
    · obtain ⟨a,b⟩ := hh.1 i hi
      simp [hi,a,b]
    · have hn : G.tail i ≠ c ∧ G.head i ≠ c := by simpa [hs] using hi
      simp [hi,hn.1,hn.2]

private theorem display_triangle {T : SumTree} (b : Bag) {M : Matroid (Fin b.edges)}
    (d : Display b.edges) (s : Supplement d) (h : DisplaySpec T b M d s)
    {l : Link} (hl : l ∈ T.links) (endpt : l.incident b.id) (len : l.keys.length = 3) :
    (block d s).matrix *ᵥ (b.label ⁻¹' l.labels).indicator (fun _ ↦ (1 : ℤ)) = 0 := by
  cases d with
  | graphic v G =>
    let D := b.label ⁻¹' l.labels
    let y := D.indicator (fun _ ↦ (1 : ℤ))
    apply (h.2.1 _).mpr
    have eq := (triangle_flow (h.2.2 l hl endpt len) y
      (fun i hi ↦ Set.indicator_of_notMem hi _)).mpr
      ⟨1,fun i hi ↦ Set.indicator_of_mem hi _⟩
    simpa [circulation,y,D] using eq
  | cographic v H =>
    exact (h.2.2.1 _).mpr (star_vector (h.2.2.2 l hl endpt len))
  | matrix r A =>
    have := h.2 l hl endpt
    omega

theorem Valid.positive (h : Valid o n) (i : Index o) {l : Link} (hl : l ∈ o.tree.links)
    (endpt : l.incident (bag o i).id) (len : l.keys.length = 3) :
    (data o i).matrix *ᵥ (keys o i l).indicator (fun _ ↦ (1 : ℤ)) = 0 := by
  obtain ⟨_,_,_,_,hs⟩ := (h.spec i).2
  exact display_triangle _ _ _ hs hl endpt len

theorem Valid.offset_zero (h : Valid o n) (i : Index o) (c : Link → ℤ) :
    (data o i).matrix *ᵥ offset o i c = 0 := by
  unfold offset
  rw [Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  obtain ⟨hl,hi,len⟩ := Finset.mem_filter.mp hl
  have eq : (keys o i l).indicator (fun _ ↦ c l) =
      c l • (keys o i l).indicator (fun _ ↦ (1 : ℤ)) := by
    ext k
    by_cases hk : k ∈ keys o i l <;> simp [hk]
  rw [eq, Matrix.mulVec_smul, h.positive i (List.mem_toFinset.mp hl) hi len, smul_zero]

theorem Valid.exact {r : ℕ} {A : Mat ℤ r n} {M : Matroid (Fin n)} (h : Valid o n)
    (tree : o.tree.decomposes A M) : Exact o A := by
  intro z
  rw [← tree.2.2.1 z]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro hall i
    refine ⟨0,?_⟩
    rw [mulVec_add, h.offset_zero, add_zero]
    exact (h.allows i x).mp (hall _ (bag_mem o i))
  · intro hall b hb
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    obtain ⟨c,hc⟩ := hall i
    rw [mulVec_add, h.offset_zero, add_zero] at hc
    exact (h.allows i x).mpr hc

end GroupOptimization.GeneralDeltaIP.Paper.S2.Assembly
