import GroupOptimization.Local.Isolation

/-!
# Section 6. Labels and penalties chosen at tables
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive GroupSFM Tables

/-- Lemma 6.3 (Isolation with tables). For an inclusion-minimal set supporting
an optimum of (6.3), at most h(m,d) requirements of each kind make S the
least minimizer of f alone. The tables satisfy (6.1) for −f as in Theorem 6.2. -/
theorem isolationWithTables :
  ∀ (G : Type) [AddCommGroup G] [Fintype G]
    (d : ℕ) (_hd : 1 ≤ d) (V : Type) [Fintype V] [DecidableEq V]
    (L : Finset (Finset V)) (_hL : RingFamily L) (labels : V → G) (offset r : G)
    {k : ℕ} (T : Fin k → Table V G ℚ d) (_tables : ∀ j, (T j).Valid L)
    (f : Finset V → ℚ) (_hf : SubmodularOn L f) (_hu : Uncross L T (-f))
    (S : Finset V) (_opt : Minimal (fun X ↦ ∃ w, Minimum L labels offset r T f X w) S),
    let h := depth (Fintype.card G) d
    ∃ P Q : Finset V, P ⊆ S ∧ Disjoint S Q ∧ P.card ≤ h ∧ Q.card ≤ h ∧
      Least (pin L P Q) f S := by
  intro G _ _ d hd V _ _ L hL g a r k T hv f hf hu S opt h
  obtain ⟨w, hw, best⟩ := opt.1
  let M := menu T g a (Rat.castHom ℝ).toAddMonoidHom
  let F := fun X ↦ (f X : ℝ)
  have valid : M.Valid L Finset.univ (-F) := by
    have hcast : -F = fun X ↦ (Rat.castHom ℝ).toAddMonoidHom ((-f) X) := by
      funext X
      exact (Rat.cast_neg (f X)).symm
    rw [hcast]
    exact valid_menu hv g a _ (fun _ _ ht ↦ Rat.cast_le.mpr ht) hu
  have hreal : SubmodularOn L F := by
    intro X Y hx hy
    unfold F
    exact_mod_cast hf hx hy
  have lift (X : Finset V) (b : Fin k → G) (q : Fin k → ℝ) (hx : X ∈ L)
      (hc : M.Choices Finset.univ X b q) (he : M.value Finset.univ X b = r) :
      ∃ u, Feasible L g a r T X u ∧ ((penalties u : ℚ) : ℝ) = ∑ j, q j := by
    choose t ht hq using fun j ↦ hc j (Finset.mem_univ _)
    refine ⟨fun j ↦ (b j, t j), ⟨hx, ht, he⟩, ?_⟩
    rw [penalties, Rat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hq i
  have hm : M.Minimal L Finset.univ F r S (fun j ↦ (w j).1) (fun j ↦ ((w j).2 : ℝ)) := by
    refine ⟨⟨hw.1, fun j _ ↦ ⟨_, hw.2.1 j, rfl⟩, hw.2.2, ?_⟩, ?_⟩
    · intro X hx b q hc he
      obtain ⟨u, huf, heq⟩ := lift X b q hx hc he
      rw [← heq]
      simpa only [F, penalties, Rat.cast_add, Rat.cast_sum] using
        (Rat.cast_le (K := ℝ)).mpr (best X u huf)
    · intro X hx b q hc he hsub hle
      obtain ⟨u, huf, heq⟩ := lift X b q hx hc he
      rw [← heq] at hle
      have hh : f X + penalties u ≤ f S + penalties w := by
        apply (Rat.cast_le (K := ℝ)).mp
        simpa only [F, Rat.cast_add, penalties, Rat.cast_sum] using hle
      exact opt.2 ⟨u, huf, fun Y v hy ↦ hh.trans (best Y v hy)⟩ hsub
  have hfin : M.FiniteOffers L Finset.univ := by
    intro X _ j _
    let prices := (T j).rows.flatMap fun row ↦
      (row.defaultLabel, (0 : ℚ)) :: row.others
    apply (prices.map (fun z ↦ (z.2 : ℝ))).finite_toSet.subset
    rintro p ⟨b, q, ⟨row, hr, _, ho⟩, rfl⟩
    exact List.mem_map.mpr ⟨(b,q), List.mem_flatMap.mpr ⟨row, hr, ho⟩, rfl⟩
  obtain ⟨P, Q, hp, hq, cp, cq, hl⟩ := hm.isolation hL.closed hreal valid hd hfin
  have hl' : LeastOptimizer (pin L P Q) f S := by
    simpa only [LeastOptimizer, AttainsMinimum, F, Rat.cast_le] using hl
  exact ⟨P, Q, hp, hq, cp, cq,
    ⟨hl'.1.1, fun X ↦ hl'.1.2 X⟩, fun X hx ↦ hl'.2 X hx.1 (hx.2 hl'.1.1)⟩

end GroupOptimization.CongruencySubmodular
