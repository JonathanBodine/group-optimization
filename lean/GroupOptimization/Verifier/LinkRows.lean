import GroupOptimization.Verifier.Conditions
import GroupOptimization.Verifier.ProjectionRows

/-!
# Sparse tests on links

The eight possible signings of a triple are tested by prescribing the
label coordinates in a scaled system. Divisibility of potential
differences suffices to recover the primitive line.
-/

namespace GroupOptimization.Verifier

open StarRefinement

variable {T : SumTree} {l : Link}

def cutTest (T : SumTree) (l : Link) : Rows :=
  T.links.map fun k ↦ ([(label k.left,1),(label k.right,-1)], if k.id = l.id then 1 else 0)

theorem cut_iff : Consistent (cutTest T l) ↔ Cut T l := by
  have hh (q : ℕ) (w : Assignment) :
      Holds q w (cutTest T l) ↔
      ∀ k ∈ T.links, primal w k.left - primal w k.right =
        (q : ℤ) * (if k.id = l.id then 1 else 0) := by
    unfold Holds cutTest
    rw [List.forall_mem_map]
    simp [value,primal,sub_eq_add_neg]
  constructor
  · rintro ⟨q,hq,w,hw⟩
    exact ⟨q,hq,_,(hh q w).mp hw⟩
  rintro ⟨q,hq,x,hx⟩
  exact ⟨q,hq,realize x 0,(hh q _).mpr hx⟩

def ports (T : SumTree) := T.bags.flatMap (fun b ↦ List.ofFn b.label)

def fixRows (T : SumTree) (x : Vector) := (ports T).map fun a ↦ pin a (x a)

theorem fixed_iff (hb : (T.bags.map Bag.id).Nodup) (x : Vector) :
    Consistent (treeRows T ++ fixRows T x) ↔ Ker T x := by
  have hh (q : ℕ) (w : Assignment) : Holds q w (fixRows T x) ↔
      ∀ a ∈ ports T, primal w a = (q : ℤ) * x a := by
    rw [Holds,fixRows,List.forall_mem_map]
    exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ pin_eq ..
  simp only [Consistent, holds_append, hh]
  constructor
  · rintro ⟨q,hq,w,ht,hw⟩
    have hk := ker_of_rows ht
    apply Ker.divide (Int.natCast_ne_zero.mpr hq.ne')
    intro b h
    have he : coords b ((q : ℤ) • x) = coords b (primal w) := by
      funext i
      rw [coords, coords, hw _ (List.mem_flatMap.mpr ⟨b,h,List.mem_ofFn.mpr ⟨i,rfl⟩⟩)]
      rfl
    rw [he]
    exact hk b h
  intro hx
  obtain ⟨w,he,hw⟩ := rows_of_ker hb 1 hx
  exact ⟨1,by decide,w,hw,by simp [he]⟩

def key (l : Link) (i : ℕ) := l.keys[i]?.getD 0

def pattern (l : Link) (s t u : Bool) (a : ℕ) : ℤ :=
  if a ∈ l.keys then
    if a = key l 0 then signed s 1 else
    if a = key l 1 then signed t 1 else signed u 1
  else 0

theorem pattern_eq {x : Vector}
    (hp : ∀ a ∈ l.keys, x a = 1 ∨ x a = -1) (hz : ∀ a ∉ l.keys, x a = 0)
    (hk : l.keys.length ≤ 3) : ∃ s t u, pattern l s t u = x := by
  let f (i : ℕ) := decide (x (key l i) = -1)
  have hf (i) (a) (ha : a ∈ l.keys) (h : a = key l i) : signed (f i) 1 = x a := by
    subst a
    rcases hp _ ha with e | e <;> simp [signed,f,e]
  refine ⟨f 0,f 1,f 2,?_⟩
  funext a
  rw [pattern]
  split
  · next ha =>
    split
    · exact hf _ _ ha (by assumption)
    next h₀ =>
    split
    · exact hf _ _ ha (by assumption)
    next h₁ =>
    apply hf _ _ ha
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    have hi : l.keys.get i = key l i.val := by simp [key]
    have h : i.val = 2 := by
      have h₂ : i.val ≠ 0 := fun e ↦ h₀ (hi.trans (congrArg (key l) e))
      have h₃ : i.val ≠ 1 := fun e ↦ h₁ (hi.trans (congrArg (key l) e))
      omega
    exact hi.trans (congrArg (key l) h)
  exact (hz _ (by assumption)).symm

def lineTest (T : SumTree) (l : Link) : Prop :=
  ∃ s t u, Consistent (treeRows T ++ fixRows T (pattern l s t u))

theorem line_iff (hb : (T.bags.map Bag.id).Nodup) (hk : l.keys.length ≤ 3) :
    lineTest T l ↔ Line T l := by
  simp only [lineTest,fixed_iff hb]
  constructor
  · rintro ⟨s,t,u,h⟩
    refine ⟨_,h,fun a ha ↦ ?_,fun a ha ↦ by simp [pattern,ha]⟩
    simp only [pattern, ite_eq_left ha, signed]
    split_ifs <;> simp
  rintro ⟨x,hx,hp,hz⟩
  obtain ⟨s,t,u,rfl⟩ := pattern_eq hp hz hk
  exact ⟨s,t,u,hx⟩

end GroupOptimization.Verifier
