import GroupOptimization.CongruencySubmodular.PrimePower

noncomputable section
namespace GroupOptimization.CongruencySubmodular.Offers

open GroupOptimization.Positive Local.Prime Finset

variable {G K : Type} [AddCommGroup G] [AddCommGroup K]

private theorem transport (e : G ≃+ K) : transversalBounds G ⊆ transversalBounds K := by
  intro h good V _ _ L F g hL he hs hz ok
  apply good V L F (fun v ↦ e.symm (g v)) hL he hs hz
  intro X hx hzero
  apply ok X hx
  exact e.symm.injective (by rw [map_sum,hzero,map_zero])

private theorem structure_of_order [Fintype G] {p t : ℕ} (hp : p.Prime) (h : p^t = Fintype.card G) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℕ), Nonempty (Cyclic p a ≃+ G) := by
  classical
  obtain ⟨ι,hι,n,hn,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let : ∀ i, NeZero (n i) := fun i ↦ ⟨by have := hn i; omega⟩
  let f := e.trans (DirectSum.addEquivProd _)
  have prod : p^t = ∏ i, n i := by
    rw [h,Fintype.card_congr f.toEquiv,Fintype.card_pi]
    simp only [ZMod.card]
  have dv (i : ι) : n i ∣ p^t := prod.symm ▸ dvd_prod_of_mem n (mem_univ i)
  choose a _ ha using fun i ↦ (Nat.dvd_prime_pow hp).mp (dv i)
  refine ⟨ι,hι,a,?_⟩
  have eq : n = fun i ↦ p ^ a i := funext ha
  subst n; exact ⟨f.symm⟩

private def filtration {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (a : ι → ℕ) (e : Cyclic p a ≃+ G) : Filtration p G (weight p a) := by
  let u (i : ι) := e (unit p a i)
  refine generated a u (fun i ↦ ?_) (fun g ↦ ?_)
  · rw [show u i = e (unit p a i) from rfl, ← map_nsmul, unit_order, map_zero]
  obtain ⟨x,hx⟩ := unit_spans p a (e.symm g)
  refine ⟨x,?_⟩
  simpa only [map_sum,map_nsmul,AddEquiv.apply_symm_apply] using congrArg e hx

theorem primeData [Fintype G] (ord : IsPrimePow (Fintype.card G)) :
    let N := sInf (transversalBounds G)
    ∃ p : ℕ, p.Prime ∧ Nonempty (Filtration p G N) ∧ ∃ g : Fin N → G, ZeroFree univ g := by
  classical
  obtain ⟨p,t,hp,_,he⟩ := ord
  have : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  obtain ⟨ι,_,a,⟨e⟩⟩ := structure_of_order (Nat.prime_iff.mpr hp) he
  have eq : sInf (transversalBounds G) = weight p a := by
    rw [Set.Subset.antisymm (transport e.symm) (transport e)]
    exact (primePower p a).1.csInf_eq
  dsimp only
  rw [eq]
  let u := (Fintype.equivFinOfCardEq (copies_card p a)).symm
  refine ⟨p,Nat.prime_iff.mpr hp,⟨filtration p a e⟩,fun i ↦ e (copiesLabel p a (u i)),?_⟩
  intro B _ hn hz
  apply copies_nonzero p a (hn.image u)
  apply e.injective
  rw [sum_image u.injective.injOn,map_sum,hz,map_zero]

end GroupOptimization.CongruencySubmodular.Offers
