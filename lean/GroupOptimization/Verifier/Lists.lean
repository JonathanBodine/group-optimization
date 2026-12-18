import GroupOptimization.Minimization.Scans

/-!
# Flattening lists of variable-length records

During the scan the accumulated suffix consists exclusively of entries
from the input. Its word and width bounds are obtained from the complete
nested list, independently of the shape of the records.
-/

namespace GroupOptimization.GroupSFM.Machine

namespace Value

variable {α : Type*} {enc : α → Value}

theorem length_words (xs : List α) : xs.length ≤ (list enc xs).words := by
  simp only [list, words]
  omega

theorem flatten_bounds {xs ys : List (List α)} (h : ys.Sublist xs) :
    let v := list (list enc) xs
    (list enc ys.flatten).words ≤ v.words * v.words * v.words + v.words * v.words + 1 ∧
    (list enc ys.flatten).width ≤ v.width := by
  let v := list (list enc) xs
  have ha (a) (ha : a ∈ ys.flatten) : (enc a).words ≤ v.words ∧ (enc a).width ≤ v.width := by
    obtain ⟨t,ht,hm⟩ := List.mem_flatten.mp ha
    have hb := list_mem (enc := enc) hm
    have hc := list_mem (enc := list enc) (h.subset ht)
    exact ⟨hb.1.trans hc.1,hb.2.trans hc.2⟩
  refine ⟨(list_words fun a ht ↦ (ha a ht).1).trans ?_, list_width fun a ht ↦ (ha a ht).2⟩
  have hb : ys.flatten.length ≤ v.words * v.words := by
    rw [List.length_flatten]
    apply (List.sum_le_length_nsmul _ v.words ?_).trans
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (h.length_le.trans (length_words _))
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact (length_words s).trans (list_mem (enc := list enc) (h.subset hs)).1
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hb) hb) _

end Value

namespace Run

variable {Ω : Type*} {E : Env Ω} {α β : Ω → Type*}
  {enc : ∀ u, α u → Value} {src : ∀ u, β u → Value}

theorem flattenList {xs : ∀ u, List (List (α u))}
    (hx : SP E (fun u ↦ .list (.list (enc u)) (xs u))) :
    SP E (fun u ↦ .list (enc u) (xs u).flatten) := by
  refine hx.share fun D l h hw ↦ ?_
  have hs := h.words.mul h.words
  refine h.scan (g := fun u ys ↦ .list (enc u) ys.flatten)
    (nil D enc) ⟨?_, ?_⟩ ?_
  · exact ((((hs.mul h.words).add hs).add (.const 1)).pull Sigma.fst).mono
      fun _ ↦ (Value.flatten_bounds (List.drop_sublist ..)).1
  · exact ((hw.pull Sigma.fst).restrict fun _ _ t ↦ t.1).mono
      fun _ ↦ (Value.flatten_bounds (List.drop_sublist ..)).2
  intro _ _ _ _ ha hb
  exact ha.append hb

theorem flatList {xs : ∀ u, List (β u)} {f : ∀ u, β u → List (α u)}
    (hx : SP E (fun u ↦ .list (src u) (xs u)))
    (body : ∀ D : Env (Steps fun u ↦ (xs u).length), Lift D E Sigma.fst →
      SP D (fun i ↦ src i.1 ((xs i.1).get i.2)) →
      SP D (fun i ↦ .list (enc i.1) (f i.1 ((xs i.1).get i.2)))) :
    SP E (fun u ↦ .list (enc u) ((xs u).flatMap (f u))) := by
  have hy := hx.listMap (B := fun u ↦ List (α u)) (d := fun u ↦ .list (enc u))
    (f := f) body
  exact hy.flattenList.congr fun _ ↦ by rw [List.flatMap_def]

end Run
end GroupOptimization.GroupSFM.Machine
