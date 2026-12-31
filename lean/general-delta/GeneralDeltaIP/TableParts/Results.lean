import GeneralDeltaChallenges.TableParts

/-! # From localized rows to localized physical summands -/

namespace GroupOptimization.GeneralDeltaIP.TableRegion

open Relations TableEdit Finset
open scoped Classical

variable {I E F V H : Type} [Fintype I]

private theorem expand (f : Chart I E) (x : Bits I) (e : E) :
    f x e = ∑ i, x i * entry f i e := by
  have sum : (∑ i, x i • (Pi.single i 1 : Bits I)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = f (∑ i, x i • (Pi.single i 1 : Bits I)) e := by rw [sum]
    _ = _ := by simp [map_sum,Finset.sum_apply,entry]

private theorem detect {p : I → F} {f : Chart I (F ⊕ V)} {t : F → H} {h : H} {v : V}
    (ident : Identity (Sum.inl ∘ p) f) (hit : meets (LinearMap.range f) t h v) :
    ∃ i, t (p i) = h ∧ entry f i (.inr v) ≠ 0 := by
  obtain ⟨_,⟨x,rfl⟩,off,live⟩ := hit
  by_contra! miss
  apply live
  rw [expand]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases eq : t (p i) = h
  · rw [miss i eq,mul_zero]
  have zero : x i = 0 := (ident x i).symm.trans (off _ eq)
  rw [zero,zero_mul]

theorem toParts : ToParts := by
  intro F V W I H _ own ok deep near B p f t ident loc
  constructor
  · rintro h _ ⟨x,rfl⟩
    let y := ((t ∘ p) ⁻¹' {h}).indicator x
    refine ⟨f y,⟨y,rfl⟩,?_⟩
    funext e
    change f y (.inl e) = _
    by_cases he : t e = h
    · rw [Set.indicator_of_mem (show e ∈ t ⁻¹' {h} from he)]
      change f y (.inl e) = f x (.inl e)
      rw [expand,expand f x]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases zero : entry f i (.inl e) = 0
      · simp [zero]
      have hi : i ∈ (t ∘ p) ⁻¹' {h} := (loc.1 i e zero).trans he
      rw [show y i = x i from Set.indicator_of_mem hi x]
    rw [Set.indicator_of_notMem (show e ∉ t ⁻¹' {h} from he),expand]
    refine sum_eq_zero fun i _ ↦ ?_
    by_cases zero : entry f i (.inl e) = 0
    · simp [zero]
    have hi : i ∉ (t ∘ p) ⁻¹' {h} := fun eq ↦ he ((loc.1 i e zero).symm.trans eq)
    rw [show y i = 0 from Set.indicator_of_notMem hi x,zero_mul]
  intro h u v hu bu hv bv a b
  obtain ⟨i,hi,live⟩ := detect ident a
  obtain ⟨j,hj,live'⟩ := detect ident b
  exact loc.2 i j u v (hi.trans hj.symm) hu bu hv bv live live'

end GroupOptimization.GeneralDeltaIP.TableRegion
