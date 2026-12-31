import GeneralDeltaChallenges.TransportSeries
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Replication.Read

/-! # Orthogonality for two systems with a shared boundary -/

namespace GroupOptimization.GeneralDeltaIP.Transport

open Relations Binary

variable {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]

/-- The sum of the local tests differs from the exterior test by the
pairing of the mismatch with the shared boundary coefficients. -/
private theorem balance (x : Bits (E ⊕ M)) (y : Bits (F ⊕ (M ⊕ N)))
    (a : Bits E) (b : Bits F) (c : Bits N) (t : Bits M) :
    x ⬝ᵥ Sum.elim a t + y ⬝ᵥ Sum.elim b (Sum.elim t c) =
      readOut E F M N (x,y) ⬝ᵥ Sum.elim (Sum.elim a b) c + glue E F M N (x,y) ⬝ᵥ t := by
  have sub (u v : ZMod 2) : u - v = u + v := by revert u v; decide
  simp [dotProduct,Fintype.sum_sum_type,readOut,glue,marks,phys,Replication.read_apply,
    sub,add_mul,Finset.sum_add_distrib]
  abel

theorem dualSeries_of_spec (spec : SeriesSpec) (desc : DescendDot) : DualSeries := by
  intro E F M N _ _ _ _ T Q
  ext z
  obtain ⟨a,b,c,rfl⟩ : ∃ (a : Bits E) (b : Bits F) (c : Bits N),
      z = Sum.elim (Sum.elim a b) c := by
    refine ⟨fun e ↦ z (.inl (.inl e)),fun f ↦ z (.inl (.inr f)),fun n ↦ z (.inr n),?_⟩
    funext i
    rcases i with (e|f)|n <;> rfl
  rw [spec]
  let w := Sum.elim (Sum.elim a b) c
  constructor
  · intro hw
    let φ := (dotProductBilin (ZMod 2) (ZMod 2) w).comp (readOut E F M N)
    have eval (v : Inputs E F M N) : φ v = readOut E F M N v ⬝ᵥ w := dotProduct_comm _ _
    have vanish (v) (hv : v ∈ T.prod Q) (zero : glue E F M N v = 0) : φ v = 0 := by
      rw [eval]
      exact mem_dual.mp hw _ ⟨v,⟨hv,LinearMap.mem_ker.mpr zero⟩,rfl⟩
    obtain ⟨t,rep⟩ := desc (T.prod Q) (glue E F M N) φ vanish
    have pair (x) (hx : x ∈ T) (y) (hy : y ∈ Q) :
        x ⬝ᵥ Sum.elim a t + y ⬝ᵥ Sum.elim b (Sum.elim t c) = 0 := by
      rw [balance,← rep (x,y) ⟨hx,hy⟩,eval]
      exact CharTwo.add_self_eq_zero _
    refine ⟨t,mem_dual.mpr ?_,mem_dual.mpr ?_⟩
    · intro x hx
      simpa only [zero_dotProduct,add_zero] using pair x hx 0 Q.zero_mem
    intro y hy
    simpa only [zero_dotProduct,zero_add] using pair 0 T.zero_mem y hy
  rintro ⟨t,ht,hq⟩
  apply mem_dual.mpr
  rintro _ ⟨⟨x,y⟩,⟨⟨hx,hy⟩,glued⟩,rfl⟩
  have eq := balance x y a b c t
  rw [mem_dual.mp ht x hx,mem_dual.mp hq y hy,LinearMap.mem_ker.mp glued,
    zero_dotProduct,add_zero,add_zero] at eq
  exact eq.symm

end GroupOptimization.GeneralDeltaIP.Transport
