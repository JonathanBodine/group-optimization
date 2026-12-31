import GeneralDeltaIP.TerminalPairs.Support

/-! # The pair condition for marker words

The local realization of an elementary marker word is elementary
whenever its public reading is nonzero. Equal traces differ by an
element of the original space with zero public reading.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Function Clique Relations

namespace LocalLift

variable {E J C R M : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R} {f : Bits E →ₗ[ZMod 2] Bits M}

theorem transfer (ker : LinearMap.ker g = A ⊓ LinearMap.ker f)
    {x y : Bits E} (hy : y ∈ A) (same : g x = g y) : x ∈ A ∧ f x = f y := by
  have mem : x - y ∈ LinearMap.ker g :=
    LinearMap.mem_ker.mpr (by rw [map_sub,same,sub_self])
  rw [ker] at mem
  exact ⟨(A.sub_mem_iff_left hy).mp mem.1,
    sub_eq_zero.mp ((map_sub f x y).symm.trans (LinearMap.mem_ker.mp mem.2))⟩

theorem elementary [Fintype E] [Fintype J]
    (stage : Stage A p g X c) (ker : LinearMap.ker g = A ⊓ LinearMap.ker f)
    {w : Bits (Marker X c)} (hw : Pair.Elementary (A.comap (load X c)) w)
    {x : Bits E} (match_x : Matches g w x) (red : Reduced X c g x)
    (nz : x ≠ 0) : Pair.Elementary A x := by
  have mem : load X c w ∈ A := hw.1
  refine ⟨(transfer ker mem match_x.total).1,nz,?_⟩
  intro u hu nu sub
  obtain ⟨t,le,match_u⟩ := restrict_word stage match_x red hu sub
  obtain ⟨nt,back⟩ := recover stage match_x red hu sub nu match_u
  have ht : load X c t ∈ A := (transfer ker hu match_u.total.symm).1
  have same : t = w := bits_equal (Set.Subset.antisymm le (hw.2.2 _ ht nt le))
  exact (back same).symm ▸ Set.Subset.rfl

end LocalLift

theorem markerPairs : MarkerPairs := by
  intro E C J M R _ _ _ _ _ A p g X c f stage comp ker mapping
  refine ⟨fun w hw ↦ mapping.1 _ hw,?_⟩
  intro w hw
  obtain ⟨x,match_x,red⟩ := LocalLift.realize stage comp w
  have eq : f x = f (load X c w) :=
    (LocalLift.transfer ker (show load X c w ∈ A from hw.1) match_x.total).2
  rw [LinearMap.comp_apply,← eq]
  by_cases nz : x = 0
  · simp [nz]
  exact mapping.2 _ (LocalLift.elementary stage ker hw match_x red nz)

end GroupOptimization.GeneralDeltaIP.Terminal
