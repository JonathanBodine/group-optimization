import GeneralDeltaIP.Paper2.TUAlignment
import GeneralDeltaIP.Glue.Signing

/-! # Compatible row signs on all links of the tree -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Assembly

open Polyhedra StarRefinement Binary.Glue
open scoped Classical

def UnitSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private theorem ternary_iff (x : ℤ) : Ternary x ↔ -1 ≤ x ∧ x ≤ 1 := by
  unfold Ternary
  omega

private theorem three_signs {a b c d e f : ℤ}
    (ha : Ternary a) (hb : Ternary b) (hc : Ternary c) (hd : Ternary d)
    (he : Ternary e) (hf : Ternary f) (h : a + (b + c) = 0) (g : d + (e + f) = 0) :
    (Ternary (a+d) ∧ Ternary (b+e) ∧ Ternary (c+f)) ∨
    (Ternary (a-d) ∧ Ternary (b-e) ∧ Ternary (c-f)) := by
  simp only [ternary_iff] at *
  omega

private theorem plain_signs (L : List ℕ) (nd : L.Nodup)
    (arity : L.length ≤ 1 ∨ L.length = 3) (x y : ℕ → ℤ)
    (hx : ∀ a, Ternary (x a)) (hy : ∀ a, Ternary (y a))
    (zero : L.length = 3 → (∑ a ∈ L.toFinset, x a) = 0 ∧ (∑ a ∈ L.toFinset, y a) = 0) :
    ∃ s, UnitSign s ∧ ∀ a ∈ L, Ternary (x a + y a * s) := by
  match L with
  | [] => exact ⟨1,.inl rfl,by simp⟩
  | [a] =>
    by_cases h : Ternary (x a + y a)
    · exact ⟨1,.inl rfl,by simpa⟩
    have ha := hx a
    have hb := hy a
    refine ⟨-1,.inr rfl,?_⟩
    simp only [ternary_iff] at ha hb h
    simp [ternary_iff]
    omega
  | [a,b] => simp at arity
  | [a,b,c] =>
    obtain ⟨h,g⟩ := zero rfl
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
    simp [nd.1.1,nd.1.2,nd.2.1] at h g
    rcases three_signs (hx a) (hx b) (hx c) (hy a) (hy b) (hy c) h g with pos|neg
    · exact ⟨1,.inl rfl,by simpa⟩
    · exact ⟨-1,.inr rfl,by simpa [sub_eq_add_neg] using neg⟩
  | _::_::_::_::_ => simp at arity

/-- Shared nonzero signs give a common circuit line. Each local signed
activity is orthogonal to that line. -/
theorem pair_signs (L : List ℕ) (nd : L.Nodup)
    (arity : L.length ≤ 1 ∨ L.length = 3) (x y z : ℕ → ℤ)
    (hx : ∀ a, Ternary (x a)) (hy : ∀ a, Ternary (y a))
    (hz : ∀ a ∈ L, UnitSign (z a))
    (zero : L.length = 3 →
      (∑ a ∈ L.toFinset, x a * z a) = 0 ∧ (∑ a ∈ L.toFinset, y a * z a) = 0) :
    ∃ s, UnitSign s ∧ ∀ a ∈ L, Ternary (x a + y a * s) := by
  let w (a : ℕ) := if a ∈ L then z a else 1
  have hw (a : ℕ) : UnitSign (w a) := by
    unfold w
    split
    · exact hz a ‹_›
    · exact .inl rfl
  have hzero : L.length = 3 →
      (∑ a ∈ L.toFinset, x a * w a) = 0 ∧ (∑ a ∈ L.toFinset, y a * w a) = 0 := by
    intro len
    obtain ⟨h,g⟩ := zero len
    constructor
    · exact (Finset.sum_congr rfl (fun a ha ↦ by simp [w,List.mem_toFinset.mp ha])).trans h
    · exact (Finset.sum_congr rfl (fun a ha ↦ by simp [w,List.mem_toFinset.mp ha])).trans g
  obtain ⟨s,hs,bound⟩ := plain_signs L nd arity (fun a ↦ x a * w a) (fun a ↦ y a * w a)
    (fun a ↦ ternary_scale (hx a) (hw a)) (fun a ↦ ternary_scale (hy a) (hw a)) hzero
  refine ⟨s,hs,fun a ha ↦ ?_⟩
  have ha' := ternary_scale (bound a ha) (hw a)
  rcases hw a with e|e <;> simpa [e,add_comm] using ha'

theorem UnitSign.mul {a b : ℤ} (ha : UnitSign a) (hb : UnitSign b) : UnitSign (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> unfold UnitSign <;> decide

/-- Any prescribed edge signs on a tree are ratios of vertex signs.
To impose a new edge, flip the component at its right end if needed. -/
theorem synchronize {T : SumTree} (top : T.topology) (ρ : Link → ℤ)
    (unit : ∀ l ∈ T.links, UnitSign (ρ l)) :
    ∃ f : ℕ → ℤ, (∀ i, UnitSign (f i)) ∧ ∀ l ∈ T.links, f l.right = ρ l * f l.left := by
  suffices all : ∀ S : Finset Link, (∀ l ∈ S, l ∈ T.links) →
      ∃ f : ℕ → ℤ, (∀ i, UnitSign (f i)) ∧ ∀ l ∈ S, f l.right = ρ l * f l.left by
    simpa using all T.links.toFinset (fun _ ↦ List.mem_toFinset.mp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨fun _ ↦ 1,fun _ ↦ .inl rfl,by simp⟩
  | @insert l S hn ih =>
    intro sub
    have hl := sub l (Finset.mem_insert_self ..)
    obtain ⟨f,hf,eq⟩ := ih (fun k hk ↦ sub k (Finset.mem_insert_of_mem hk))
    let C := joined (T.links.filter fun k ↦ k.id != l.id) l.right
    let scale := ρ l * f l.left * f l.right
    let g (i : ℕ) := if C i then scale else 1
    refine ⟨fun i ↦ g i * f i,fun i ↦ UnitSign.mul ?_ (hf i),?_⟩
    · unfold g
      split
      · exact ((unit l hl).mul (hf _)).mul (hf _)
      · exact .inl rfl
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · have atR : C k.right := Relation.EqvGen.refl _
      have atL : ¬ C k.left := fun e ↦ (top.2.2.2.1 k hl).2.2 (Relation.EqvGen.symm _ _ e)
      rcases hf k.right with e|e <;> simp [g,atR,atL,scale,e]
    · have inT := sub k (Finset.mem_insert_of_mem hk)
      have ne : k.id ≠ l.id := fun e ↦ hn (List.inj_on_of_nodup_map top.2.2.1 inT hl e ▸ hk)
      have edge : joined (T.links.filter fun u ↦ u.id != l.id) k.left k.right :=
        .rel _ _ ⟨k,List.mem_filter.mpr ⟨inT,by simpa⟩,rfl,rfl⟩
      have same : C k.left ↔ C k.right :=
        ⟨fun e ↦ .trans _ _ _ e edge,fun e ↦ .trans _ _ _ e (.symm _ _ edge)⟩
      have hg : g k.left = g k.right := by simp only [g,same]
      dsimp only
      rw [hg,eq k hk]
      ring

end GroupOptimization.GeneralDeltaIP.Paper.S2.Assembly
