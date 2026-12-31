import GeneralDeltaIP.FlowGlue.Quote

/-! # Soundness of the projected prices and two-table cuts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}
variable {r : ℕ} {x y : Pick T} {u v : E D → ℤ} {d : Fin n → ℤ}

variable {p : Setup A D} {t : Cert n D} {yes : Prop}

theorem local_opt (opt : Optimal p.graph (target A D d) (weights D) u yes) (hy : yes)
    (z : E D → ℤ) (hz : bits z) (h : flux (Moves.orient p.graph u) z = 0) :
    0 ≤ Moves.price (weights D) u ⬝ᵥ z := by
  obtain ⟨b,e⟩ := opt.1 hy
  have le := (opt.2 _ (Moves.toggle_bits u z hz) (by
    rw [Moves.flux_add _ _ _ b,e,h,add_zero])).2
  rw [Moves.cost_add _ _ _ b] at le
  omega

theorem flip_flux (hu : bits u) (he : flux p.graph u = flux p.graph v) :
    flux (Moves.orient p.graph u) (Moves.toggle u v) = 0 := by
  have eq := Moves.flux_add p.graph u (Moves.toggle u v) hu
  rw [Moves.toggle_twice,he] at eq
  exact (add_left_cancel (eq.symm.trans (add_zero _).symm))

theorem flip_cost (hu : bits u) :
    Moves.price (weights D) u ⬝ᵥ Moves.toggle u v = weights D ⬝ᵥ v - weights D ⬝ᵥ u := by
  have eq := Moves.cost_add (weights D) u (Moves.toggle u v) hu
  rw [Moves.toggle_twice] at eq
  omega

theorem cover (ok : Valid A T r) (good : ∀ i, (D i).Valid (T i))
    (h : t.Valid (Moves.orient p.graph u) (Moves.price (weights D) u))
    (base : Base D T u x) (feas : total A T x = d)
    (y : Pick T) (hy : total A T y = d)
    (small : (quote t).scale * (cost T y - cost T x) < 2 * (quote t).R) :
    ∃ j, (quote t).active j ∧ (splitTables A T x y ((quote t).shore j)).card ≤ 2 := by
  obtain ⟨v,hv,le⟩ := route good y
  have eq := ((base.valid.equations p ok).mpr feas).trans ((hv.equations p ok).mpr hy).symm
  have hu := base.valid.binary
  rcases h.cover _ (Moves.toggle_bits u _ hv.binary) (flip_flux hu eq) with large|⟨i,j,b,bound⟩
  · rw [flip_cost hu,edges D] at large
    exact (small.not_ge (large.trans (mul_le_mul_of_nonneg_left (base.compare le) h.pos.le))).elim
  have few : (splitTables A T x y (project (t.shore i j))).card ≤ 2 := by
    exact_mod_cast (split_bound p base.valid hv _).trans bound
  refine ⟨finProdFinEquiv (i,j),?_⟩
  simpa [quote] using And.intro b few

theorem success (ok : Valid A T r) (good : ∀ i, (D i).Valid (T i))
    (opt : Optimal p.graph (target A D d) (weights D) u yes) (hy : yes)
    (h : t.Valid (Moves.orient p.graph u) (Moves.price (weights D) u))
    (base : Base D T u x) : Quoted A T d x (quote t) := by
  have feas := (base.valid.equations p ok).mp (opt.1 hy).2
  refine ⟨feas,?_,h.pos,fun i ↦ sum_nonneg (s := univ) fun j _ ↦ h.nonneg (addr D i j),rfl,?_,?_,
    cover ok good h base feas⟩
  · intro y ey
    obtain ⟨v,hv,le⟩ := route good y
    have b := (opt.2 v hv.binary ((hv.equations p ok).mpr ey)).2
    have c := base.compare le
    omega
  · intro i j
    let y : Pick T := Function.update x i j
    obtain ⟨v,hv,le⟩ := route good y
    have e : y i = j := Function.update_self ..
    simpa only [e] using bound h ok base hv i (le i)
  intro j a
  obtain ⟨left,right⟩ := h.hard _ _ a
  exact ⟨fun c ↦ left (project_balanced _ _ c),fun c ↦ right
    (project_balanced _ _ (by rwa [project_compl]))⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue
