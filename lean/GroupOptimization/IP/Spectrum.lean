module

public import GroupOptimization.Corollaries.ErdosPosa

/-!
# Equality of the surviving packing spectrum

Paper II, Theorem 1.3 (the structural conclusion). PackingTransversals gives containment
in a proper subgroup. Switch into this subgroup, keeping the packing spectra
on all remaining vertex sets, and repeat whenever the spectrum is not yet
the whole group. The deletion budget grows from a uniform containment bound
`B` through order `m` to at most `(m - 1) * B`.

The unconditional bound in this module is existential. No computability
or elementary growth claim about the PackingTransversals thresholds is made.
-/

@[expose] public section

namespace GroupOptimization.IP.Spectrum

open GainGraphs WallAccess PackingTransversals
open scoped Classical

universe u v w

variable {V : Type u} {E : Type v} {G : Type w} [AddCommGroup G]
variable {D : GainMultidigraph V E G}

/-- Lift an entire packing through a vertex injection in the reverse
direction when all arcs have lifts. No preimage of an isolated vertex is
required, including when the target graph is empty. -/
theorem lift_spectrum {V' E' : Type*} {R : GainMultidigraph V' E' G}
    (f : V' → V) (hf : Function.Injective f) (g : E → E')
    (hs : ∀ e, f (R.src (g e)) = D.src e) (ht : ∀ e, f (R.dst (g e)) = D.dst e)
    (hg : ∀ e, R.gain (g e) = D.gain e) :
    gainSpectrum D ⊆ gainSpectrum R := by
  have root (C : SimpleCycle D) : ∃ v, f v = C.start := by
    obtain ⟨a, _, he⟩ := List.mem_map.mp (List.mem_toFinset.mp (cycle_start_mem C))
    exact ⟨R.src (g a), (hs a).trans he⟩
  choose base hbase using root
  have follow (l : List E) (x y : V') :
      Follows D (f x) l (f y) → Follows R x (l.map g) y := by
    induction l generalizing x with
    | nil => exact fun h ↦ hf h
    | cons a l ih =>
      intro h
      refine ⟨hf ((hs a).trans h.1), ih _ ?_⟩
      rw [ht]
      exact h.2
  have tails (l : List E) : ((l.map g).map R.src).map f = l.map D.src := by
    simp [List.map_map, Function.comp_def, hs]
  let lift (C : SimpleCycle D) : SimpleCycle R :=
    { start := base C
      finish := base C
      arcs := C.arcs.map g
      follows := follow _ _ _ (by rw [hbase]; simpa only [C.closed] using C.follows)
      closed := rfl
      nonempty := by simpa using C.nonempty
      nodupVerts := List.Nodup.of_map f ((tails C.arcs).symm ▸ C.nodupVerts) }
  have mem (C : SimpleCycle D) {x : V'} (hx : x ∈ (lift C).verts) : f x ∈ C.verts := by
    apply List.mem_toFinset.mpr
    rw [← tails]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hx)
  refine spectrum_subset_of_cycle_map lift ?_ ?_
  · intro C
    simp [SimpleCycle.gain, Walk.gain, lift, List.map_map, Function.comp_def, hg]
  · intro C Z hd
    exact Finset.disjoint_left.mpr fun _ hx hy ↦
      Finset.disjoint_left.mp hd (mem C hx) (mem Z hy)

/-- Keeping the vertex type fixed and deleting incident arcs gives
exactly the same packing spectrum as induced vertex deletion. -/
theorem deletion_eq [Fintype V] [Fintype E] (S : Finset V) :
    gainSpectrum (D.deleteVerts S) = spectrumOn D (Finset.univ \ S) := by
  refine Set.Subset.antisymm (deletion_spectrum S) ?_
  let U := Finset.univ \ S
  let ar (e : inside D U) : {e : E // D.src e ∉ S ∧ D.dst e ∉ S} :=
    ⟨e.val, by simpa [U] using (Finset.mem_filter.mp e.property).2⟩
  have h := lift_spectrum (D := onArcs D (inside D U)) (R := D.deleteVerts S)
    Subtype.val Subtype.val_injective ar (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rwa [← spectrumOn_univ (D := onArcs D (inside D U)), restrict_spectrum,
    Finset.inter_univ] at h

end GroupOptimization.IP.Spectrum
