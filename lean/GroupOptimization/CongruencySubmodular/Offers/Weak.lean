import GroupOptimization.CongruencySubmodular.TransversalWithTables
import GroupOptimization.CongruencySubmodular.PrimePower
import GroupOptimization.CongruencySubmodular.Offers.Depth
import GroupOptimization.CongruencySubmodular.Offers.Solve

noncomputable section

namespace GroupOptimization.CongruencySubmodular.Offers.Weak

open GroupOptimization.Positive Local.Prime GroupSFM Tables Finset
open scoped Classical

variable {G V R : Type*} [AddCommGroup G] [DecidableEq V] [AddCommGroup R] [LE R]
    {k d : ℕ} {L : Finset (Finset V)} {T : Fin k → Table V G R d}

variable {p D : ℕ} [Fact p.Prime]

theorem cover {G : Type} [AddCommGroup G] [Fintype G] (H : Filtration p G D)
    (hd : 1 ≤ d) : TableDepth.Transversal G d (d*D) := by
  intro V _ _ L hL h0 g a k T h F hs hz Z hZ ht ha
  let M := menu T g a (AddMonoidHom.id ℝ)
  have hm : M.Admissible L Finset.univ := admissible h g a _ (fun _ _ he ↦ he)
  have he := empty_total h h0 g ht
  have safe : M.Safe L univ F Z := safe_menu ha
  apply transversalOfBudget (hm.degree H hd hL.closed h0) hL h0 hs hz he
  intro X hx pos zero
  have cheap : M.Choices univ X (fun j ↦ M.defaultLabel j X) (fun _ ↦ 0) :=
    fun j hj ↦ hm.defaults _ hj hx
  exact pos.not_ge (by simpa using safe X hx _ _ cheap (show M.total univ X ∈ Z by rwa [zero]))

theorem optimization {G : Type} [AddCommGroup G] [Fintype G] (H : Filtration p G D)
    (hd : 1 ≤ d) : TableDepth.Minimization G d (d*D) := by
  intro e
  obtain ⟨p,c,b,ok⟩ := solves e d (d*D)
  refine ⟨p,c,b,?_⟩
  intro n L hL g a r k T hv f hf
  suffices cov : Covered L g a r T f (d*D) from ⟨ok n L hL g a r k T hv f hf cov,cov⟩
  intro feasible
  obtain ⟨S,opt⟩ := minimum_exists e (f := f) feasible
  obtain ⟨w, hw, best⟩ := opt.1
  let M := menu T g a (Rat.castHom ℝ).toAddMonoidHom
  let F := fun X ↦ (f X : ℝ)
  have valid : M.Admissible L Finset.univ :=
    admissible hv g a _ (fun _ _ ht ↦ Rat.cast_le.mpr ht)
  have hreal : SubmodularOn L F := by
    intro X Y hx hy
    unfold F
    exact_mod_cast hf hx hy
  have lift (X : Finset (Fin n)) (b : Fin k → G) (q : Fin k → ℝ) (hx : X ∈ L)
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
  have hfin (X) (_ : X ∈ L) : (M.costs Finset.univ X).Finite := by
    apply Local.Menu.costs_finite
    intro j _
    let prices := (T j).rows.flatMap fun row ↦
      (row.defaultLabel, (0 : ℚ)) :: row.others
    apply (prices.map (fun z ↦ (z.2 : ℝ))).finite_toSet.subset
    rintro p ⟨b, q, ⟨row, hr, _, ho⟩, rfl⟩
    exact List.mem_map.mpr ⟨(b,q), List.mem_flatMap.mpr ⟨row, hr, ho⟩, rfl⟩
  obtain ⟨P, Q, hp, hq, cp, cq, hl⟩ := hm.prime_isolation H hd hL.closed hreal valid hfin
  have hl' : LeastOptimizer (pin L P Q) f S := by
    simpa only [LeastOptimizer, AttainsMinimum, F, Rat.cast_le] using hl
  exact ⟨S,w,⟨hw,best⟩,P,Q,hq.mono_left hp,cp,cq,
    ⟨hl'.1.1, fun X ↦ hl'.1.2 X⟩, fun X hx ↦ hl'.2 X hx.1 (hx.2 hl'.1.1)⟩

end GroupOptimization.CongruencySubmodular.Offers.Weak
