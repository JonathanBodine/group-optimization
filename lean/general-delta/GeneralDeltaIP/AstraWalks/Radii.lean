import GeneralDeltaChallenges.AstraWalksRadii
import GeneralDeltaIP.AstraWalks.Cells
import GeneralDeltaIP.FlowOrder.Average

/-! # Directed interval averaging and exact rounding to Rad -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

open Flow.Orders
variable {D : GainMultidigraph (Fin n) (Fin e) PUnit} {w : Fin e → ℚ}
    {d : Space n} {A : Mask n}

theorem choose_radius (h : 0 ≤ w) (b : Bool) (c : Fin n) {r : ℚ}
    (l : 1/8 ≤ r) (u : r ≤ 3/16) :
    ∃ t, Radius D w t ∧ 1/8 ≤ t ∧ t ≤ 3/16 ∧
      ∀ x, x ∈ ball (metric D w h) b c r ↔
        if b then Within D w c x t else Within D w x c t := by
  let d := metric D w h
  let L := (insert (1/8:ℚ) (univ.image (side d b c))).filter (· ≤ r)
  have init : 1/8 ∈ L := mem_filter.mpr ⟨mem_insert_self ..,l⟩
  let t := L.max' ⟨_,init⟩
  obtain ⟨m,k⟩ := mem_filter.mp (show t ∈ L from max'_mem ..)
  have lt : t < 1 := by linarith
  refine ⟨t,?_,le_max' _ _ init,k.trans u,fun x ↦ ?_⟩
  · rcases mem_insert.mp m with e|e
    · exact Or.inl e
    obtain ⟨x,_,g⟩ := mem_image.mp e
    have aux {i j} (p : distance D w i j = t) : Radius D w t := by
      obtain ⟨a,y,z,s,_⟩ := route D w h i j (p.trans_lt lt)
      have f : Follows D i a.arcs j := y ▸ z ▸ a.follows
      exact Or.inr ⟨i,j,_,f,le_antisymm (s.trans_eq p) (p.symm.trans_le (distance_le D w h i j f)),
        fun _ q ↦ p.symm.trans_le (distance_le D w h i j q)⟩
    cases b <;> exact aux g
  have e : side d b c x ≤ r ↔ side d b c x ≤ t :=
    ⟨fun a ↦ le_max' L _ (mem_filter.mpr ⟨mem_insert_of_mem
      (mem_image_of_mem _ (mem_univ x)),a⟩),fun a ↦ a.trans k⟩
  rw [ball,mem_filter,and_iff_right (mem_univ _)]
  change side d b c x ≤ r ↔ _
  rw [e]
  cases b <;> exact short lt h _ _

theorem weight (L : List (Fin e)) (v : Fin e → ℚ) :
    (∑ i, v (L.get i)) = (L.map v).sum := by
  rw [← Fin.sum_ofFn,← Function.comp_def,← List.map_ofFn,List.ofFn_get]

def paid (P : Fin e → Prop) (L : List (Fin e)) : ℕ := (L.map fun i ↦ if P i then 1 else 0).sum

theorem bill (P : Fin e → Prop) (L : List (Fin e)) :
    (univ.filter fun i ↦ P (L.get i)).card = paid P L := by
  unfold paid
  have a := congrArg (List.map (fun i ↦ if P i then (1 : ℕ) else 0)) (List.ofFn_get L)
  rw [← a,List.map_ofFn,Fin.sum_ofFn]
  simp

theorem crossings (W : List (Walk D)) (A : Mask n) (b : Bool) (P : Fin e → Prop)
    (h : ∀ i, (D.tail i ∈ A ↔ b = true) → (D.head i ∈ A ↔ b ≠ true) → P i) :
    hits D W A ≤ 2*paid P (W.flatMap Walk.arcs) + W.length := by
  let f (x : Fin n) : ℕ := if x ∈ A ↔ b = true then 1 else 0
  have single (x y : Fin n) (L : List (Fin e)) (p : Follows D x L y) :
      (L.filter fun i ↦ decide (crosses D A i)).length + f x ≤ 2*paid P L + f y := by
    induction L generalizing x with
    | nil => change x = y at p; simp [paid,p]
    | cons i L ih =>
      obtain ⟨rfl,g⟩ := p
      have k := ih _ g
      have step : (if crosses D A i then 1 else 0) + f (D.tail i) ≤
          2*(if P i then 1 else 0) + f (D.head i) := by
        have := h i
        unfold f crosses
        grind
      rw [List.filter_cons,show paid P (i::L) = (if P i then 1 else 0) + paid P L by simp [paid]]
      split <;> simp_all only [decide_eq_true_eq,List.length_cons] <;> grind
  induction W with
  | nil => simp [hits,paid]
  | cons p W ih =>
    have t := single _ _ _ p.follows
    have u : f p.finish ≤ 1 := by unfold f; split <;> omega
    simp only [hits,paid,List.flatMap_cons,List.filter_append,List.length_append,List.map_append,
      List.sum_append,List.length_cons] at *
    omega

theorem sparseCuts : SparseCuts := by
  intro n e D w h C W count hl c b
  let d := metric D w h
  let L := W.flatMap Walk.arcs
  let lo i := if b then d.dist c (D.tail i) else d.dist (D.head i) c
  let hi i := if b then d.dist c (D.head i) else d.dist (D.tail i) c
  have le (i) : hi i - lo i ≤ w i := by
    have k : d.dist (D.tail i) (D.head i) ≤ w i := by
      change distance D w _ _ ≤ _
      simpa using distance_le D w h (D.tail i) (D.head i) (l := [i]) ⟨rfl,rfl⟩
    cases b <;> simp only [hi,lo,Bool.false_eq_true,ite_false,ite_true] <;>
      linarith [d.tri c (D.tail i) (D.head i),d.tri (D.tail i) (D.head i) c]
  obtain ⟨r,a,t,u⟩ := average univ (lo ∘ L.get) (hi ∘ L.get) (w ∘ L.get) (16*C)
    (fun _ _ ↦ ⟨h _,le _⟩) (by
      simp only [Function.comp_apply,weight,Nat.cast_mul,Nat.cast_ofNat]
      change (L.map w).sum ≤ _ at hl
      linarith)
  obtain ⟨v,p,s,q,g⟩ := choose_radius (D := D) h b c a t
  let P i := lo i ≤ r ∧ r < hi i
  have ok : paid P L ≤ 16*C := by
    rw [← bill]
    refine (le_of_eq ?_).trans u
    congr! 3
  refine ⟨v,_,p,s,q,g,(crossings W _ b P ?_).trans (by unfold L at ok; omega)⟩
  intro i x y
  cases b <;> simp [P,hi,lo,d,ball] at x y ⊢ <;> exact ⟨by assumption,by assumption⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
