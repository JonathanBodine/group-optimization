module

public import GroupOptimization.Wall.Parameters

/-!
# Subgroup generation by disjoint rectangular bands

Wall bands for Theorem 1.3. The subbands keep every spoke of their
parent. Packing witnesses are lifted with support on the incident
vertices of their original band before they are summed.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Wall

open GainGraphs WallAccess PackingTransversals Finset
open scoped Classical

variable {V E G : Type*} {D : GainMultidigraph V E G} {w b n c h : ℕ}

theorem band_subset [Fintype E] (W : InteriorWall D w)
    (hb : b ≤ c) (hn : c+h ≤ b+n) : bandArcs W c h ⊆ bandArcs W b n := by
  intro e he
  obtain ⟨s,hs,hi⟩ := (mem_bandArcs W).mp he
  refine (mem_bandArcs W).mpr ⟨s,?_,hi⟩
  cases s <;> simp only [Segment.inBand,inRows] at hs ⊢ <;> omega

variable [AddCommGroup G] [Fintype V] [Fintype E] {K : AddSubgroup G}

def Window (W : InteriorWall D w) (b n : ℕ) := onArcs D (bandArcs W b n)

def Uniform (W : InteriorWall D w) (b n h : ℕ) (K : AddSubgroup G) : Prop :=
  ∀ c, b ≤ c → c+h ≤ b+n → cycleGroup (Window W c h) = K

omit [Fintype E] in
theorem grow (s : Finset E) {t : Finset E} (ht : t ⊆ s) :
    gainSpectrum (onArcs D t) ⊆ spectrumOn (onArcs D s) (incidentVerts (onArcs D t)).toFinset := by
  let R := onArcs D t
  let U := (incidentVerts R).toFinset
  let f : ArcRelabel R (onArcs D s) := ⟨fun e ↦ ⟨e.val,ht e.property⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  rintro _ ⟨P,rfl⟩
  have supported : P.totalGain ∈ spectrumOn R U := by
    refine ⟨P,?_,rfl⟩
    intro C hc v hv
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Set.mem_toFinset.mpr (Or.inl ⟨e,rfl⟩)
  exact map_supported (AddMonoidHom.id G) U (fun C _ ↦
    ⟨_,f.cycle_verts C,f.walk_gain (AddMonoidHom.id G) (fun _ ↦ rfl) _⟩) supported

theorem band_disjoint (W : InteriorWall D w) (b h k : ℕ) :
    Pairwise (fun i j : Fin k ↦ Disjoint
      (incidentVerts (Window W (b+i.val*h) h)).toFinset
      (incidentVerts (Window W (b+j.val*h) h)).toFinset) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,hrow⟩ := band_vertex_atom W _ _ (Set.mem_toFinset.mp hx)
  obtain ⟨a',ha',hrow'⟩ := band_vertex_atom W _ _ (Set.mem_toFinset.mp hy)
  rw [← atom_unique W ha ha'] at hrow'
  have dis {i j : ℕ} (hlt : i < j) : i*h+h ≤ j*h := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hlt
  unfold inRows at hrow hrow'
  obtain hlt | hlt := lt_or_gt_of_ne hij
  · have := dis hlt
    omega
  · have := dis hlt
    omega

variable [Fintype G]

theorem uniform_spectrum {W : InteriorWall D w}
    (gen : Uniform W b n h K) (room : (Fintype.card K-1)*h ≤ n)
    (bound : cycleGroup (Window W b n) ≤ K) : gainSpectrum (Window W b n) = K := by
  let k := Fintype.card K-1
  let S (i : Fin k) := gainSpectrum (Window W (b+i.val*h) h)
  have eq (i : Fin k) : AddSubgroup.closure (S i) = K := by
    have fit := Nat.mul_le_mul_right h i.isLt
    rw [Nat.succ_mul] at fit
    change k*h ≤ n at room
    exact (cycleGroup_eq _).symm.trans (gen (b+i.val*h) (by omega) (by omega))
  have zero (i : Fin k) : 0 ∈ S i := by
    unfold S
    rw [← spectrumOn_univ]
    exact zero_mem_on _
  have incl (i : Fin k) : S i ⊆ K := fun g hg ↦ eq i ▸ AddSubgroup.subset_closure hg
  have generate (i : Fin k) : K ≤ AddSubgroup.closure (totalDifferences (S i)) := by
    rw [← eq i]
    exact AddSubgroup.closure_mono (fun g hg ↦ ⟨g,hg,0,zero i,(sub_zero _).symm⟩)
  apply Set.Subset.antisymm
  · rw [cycleGroup_eq,AddSubgroup.closure_le] at bound
    exact bound
  intro g hg
  obtain ⟨f,hf,he⟩ := subgroup_sumset K S (fun i ↦ ⟨_,zero i⟩) incl generate g hg
  rw [← he,← spectrumOn_univ]
  apply spectrumOn_mono (subset_univ _)
  apply sum_mem_regions _ f _ (band_disjoint W b h k)
  intro i
  have fit := Nat.mul_le_mul_right h i.isLt
  rw [Nat.succ_mul] at fit
  change k*h ≤ n at room
  dsimp [k] at fit room
  exact grow _ (band_subset W (by omega) (by omega)) (hf i)

end GroupOptimization.Wall
