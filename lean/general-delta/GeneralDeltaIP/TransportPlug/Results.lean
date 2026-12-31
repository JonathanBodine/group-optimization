import GeneralDeltaChallenges.TransportSeries
import GeneralDeltaIP.Binary.Duality

/-! # Boundary functionals and duality for plugging a relation -/

namespace GroupOptimization.GeneralDeltaIP.Transport

open Relations Binary
open scoped Classical

private theorem coordinate_dot {M : Type} [Fintype M]
    (g : Bits M →ₗ[ZMod 2] ZMod 2) (x : Bits M) :
    g x = x ⬝ᵥ (fun i ↦ g (Pi.single i 1)) := by
  have eq : ∑ i, x i • (Pi.single i 1 : Bits M) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [ne.symm]
    · simp
  calc
    g x = g (∑ i, x i • (Pi.single i 1 : Bits M)) := congrArg g eq.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,dotProduct]

/-- A functional killing the kernel on the specified subspace factors
through the observation map. Extend a linear lift from its image. -/
theorem descendDot : DescendDot := by
  intro V M _ _ _ U d f kill
  let r := d.comp U.subtype
  obtain ⟨p,hp⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q,hq⟩ := p.exists_extend
  let g := f.comp (U.subtype.comp q)
  refine ⟨fun i ↦ g (Pi.single i 1),?_⟩
  intro x hx
  let a : U := ⟨x,hx⟩
  have right : r (q (r a)) = r a := by
    have eq : q (r a) = p (r.rangeRestrict a) := DFunLike.congr_fun hq (r.rangeRestrict a)
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun hp (r.rangeRestrict a))
  have zero := kill ((q (r a)).val - x) (U.sub_mem (q (r a)).property hx)
    (by rw [map_sub]; exact sub_eq_zero.mpr right)
  rw [map_sub] at zero
  exact (sub_eq_zero.mp zero).symm.trans (coordinate_dot g (d x))

private theorem dot_split {M N : Type} [Fintype M] [Fintype N]
    (v : Bits (M ⊕ N)) (y : Bits M) (z : Bits N) :
    v ⬝ᵥ Sum.elim y z = phys M N v ⬝ᵥ y + marks M N v ⬝ᵥ z := by
  rw [dotProduct,Fintype.sum_sum_type]
  rfl

/-- The internal dual boundary is the functional accounting for the
mismatch of the two inputs. Evaluate it on each factor separately. -/
theorem dualPlug_of_spec (spec : PlugSpec) : DualPlug := by
  intro M N _ _ U V
  ext z
  rw [mem_dual,spec]
  constructor
  · intro ann
    let d : Bits M × Bits (M ⊕ N) →ₗ[ZMod 2] Bits M :=
      LinearMap.fst .. - (phys M N).comp (LinearMap.snd ..)
    let f : Bits M × Bits (M ⊕ N) →ₗ[ZMod 2] ZMod 2 :=
      (dotProductBilin (ZMod 2) (ZMod 2) z).comp ((marks M N).comp (LinearMap.snd ..))
    have kill : ∀ x ∈ U.prod V, d x = 0 → f x = 0 := by
      rintro ⟨u,v⟩ ⟨hu,hv⟩ eq
      have same : u = phys M N v := sub_eq_zero.mp eq
      change z ⬝ᵥ marks M N v = 0
      rw [dotProduct_comm]
      exact ann _ ⟨v,⟨hv,show phys M N v ∈ U from same ▸ hu⟩,rfl⟩
    obtain ⟨y,eval⟩ := descendDot (U.prod V) d f kill
    refine ⟨y,mem_dual.mpr ?_,mem_dual.mpr ?_⟩
    · intro u hu
      have eq := eval (u,0) ⟨hu,V.zero_mem⟩
      change z ⬝ᵥ marks M N 0 = (u - phys M N 0) ⬝ᵥ y at eq
      simpa using eq.symm
    intro v hv
    have eq := eval (0,v) ⟨U.zero_mem,hv⟩
    change z ⬝ᵥ marks M N v = (0 - phys M N v) ⬝ᵥ y at eq
    rw [dotProduct_comm,zero_sub,neg_dotProduct] at eq
    rw [dot_split,eq,add_neg_cancel]
  rintro ⟨y,hy,hv⟩ x hx
  obtain ⟨u,hu,hit⟩ := (spec U V x).mp hx
  have eq := mem_dual.mp hv _ hit
  rw [dot_split] at eq
  change u ⬝ᵥ y + x ⬝ᵥ z = 0 at eq
  rwa [mem_dual.mp hy _ hu,zero_add] at eq

end GroupOptimization.GeneralDeltaIP.Transport
