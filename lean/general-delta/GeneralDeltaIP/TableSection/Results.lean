import GeneralDeltaChallenges.TableEdit
import GeneralDeltaIP.Replication.Read

/-! # Extending a section of the marked projection one block at a time -/

namespace GroupOptimization.GeneralDeltaIP.TableEdit

open Relations Replication
open scoped Classical

private theorem inverse_exists {E I : Type} (W : Space E) (p : I → E) :
    ∃ b, Inverse W p b := by
  let r := (read (ZMod 2) p).comp W.subtype
  obtain ⟨lift,right⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q,agree⟩ := lift.exists_extend
  refine ⟨W.subtype.comp q,fun x ↦ (q x).property,?_⟩
  intro y hy
  let v : W := ⟨y,hy⟩
  change r (q (r v)) = r v
  have eq : q (r v) = lift (r.rangeRestrict v) := DFunLike.congr_fun agree (r.rangeRestrict v)
  rw [eq]
  exact congrArg Subtype.val (DFunLike.congr_fun right (r.rangeRestrict v))

theorem sectionMap : Section := by
  intro E I C _ W p t masked
  obtain ⟨b,mem,inv⟩ := inverse_exists W p
  let clip (c : C) : Chart I I := {
    toFun := ((t ∘ p) ⁻¹' {c}).indicator
    map_add' := by
      intro x y
      funext i
      by_cases h : t (p i) = c <;> simp [Set.indicator,h]
    map_smul' := by
      intro a x
      funext i
      by_cases h : t (p i) = c <;> simp [Set.indicator,h] }
  let g : Chart I E := {
    toFun := fun x e ↦ b (clip (t e) x) e
    map_add' := by intro x y; funext e; simp
    map_smul' := by intro a x; funext e; simp }
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro x
    have eq : g x = ∑ c, (t ⁻¹' {c}).indicator (b (clip c x)) := by
      funext e
      rw [Finset.sum_apply,Finset.sum_eq_single (t e)]
      · exact (Set.indicator_of_mem (show e ∈ t ⁻¹' {t e} from rfl) _).symm
      · intro c _ ne
        exact Set.indicator_of_notMem (show e ∉ t ⁻¹' {c} from Ne.symm ne) _
      · simp
    rw [eq]
    exact W.sum_mem fun c _ ↦ masked c _ (mem _)
  · intro y hy
    funext i
    let c := t (p i)
    let v := (t ⁻¹' {c}).indicator y
    have eq : clip c (read (ZMod 2) p y) = read (ZMod 2) p v := by
      funext j
      by_cases h : t (p j) = c <;> simp [clip,v,Set.indicator,h]
    change b (clip c (read (ZMod 2) p y)) (p i) = y (p i)
    rw [eq]
    exact (congrFun (inv v (masked c y hy)) i).trans
      (Set.indicator_of_mem (show p i ∈ t ⁻¹' {c} from rfl) y)
  intro i e ne
  have zero : clip (t e) (Pi.single i 1) = 0 := by
    funext j
    by_cases h : j = i
    · subst j
      simp [clip,Set.indicator,ne]
    simp [clip,Set.indicator,h]
  change b (clip (t e) (Pi.single i 1)) e = 0
  rw [zero,map_zero]
  rfl

end GroupOptimization.GeneralDeltaIP.TableEdit
