import GroupOptimization.CongruencySubmodular.Offers.Weak
import GroupOptimization.CongruencySubmodular.Offers.Prime
import GroupOptimization.CongruencySubmodular.Offers.Sharp

/-!
# Proposition C.3. Exact depth with tables
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open TableDepth

/-- Proposition C.3 (Exact depth with tables). For any finite abelian group G of
prime-power order, d · h*(G) suffices for the transversal bound of Theorem 6.1
and the enumeration depth of Theorem 6.2 without (6.1). Both bounds are attained
even with (6.1), taking Z = {0} for the transversal. -/
theorem primeTableDepth :
  ∀ (G : Type) [AddCommGroup G] [Fintype G]
    (_order : IsPrimePow (Fintype.card G)) (d : ℕ) (_hd : 1 ≤ d),
    let h := d * hStar G
    Transversal G d h ∧ Minimization G d h ∧ SharpTransversal G d h ∧ SharpEnumeration G d h := by
  intro G _ _ ord d hd h
  obtain ⟨p,hp,⟨H⟩,g,hg⟩ := Offers.primeData ord
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨Offers.Weak.cover H hd, Offers.Weak.optimization H hd, Offers.Blocks.sharp g hg d⟩

end GroupOptimization.CongruencySubmodular
