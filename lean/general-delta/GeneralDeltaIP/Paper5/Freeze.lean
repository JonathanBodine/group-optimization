import GeneralDeltaIP.Paper5.Small

/-! # Simultaneously fixing a family of values on a block of coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

variable {V K ι : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
variable {s b p : ℕ} [Fact p.Prime]

theorem freezeOne [Fintype ι] (f : ι → Finset V → ZMod p) (deg : ∀ i, Degree d (f i))
    (S : Finset V) (many : Fintype.card ι * ((p-1)*d) < S.card) :
    ∃ Y ⊆ S, Y.Nonempty ∧ ∀ i, f i Y = f i ∅ := by
  let a (i : ι) (X : Finset V) := if f i X = f i ∅ then (1 : ZMod p) else 0
  have h := cubeProd (s := univ) (a := a) (fun i _ ↦ cubeMatch (deg i) (f i ∅))
  obtain ⟨Y,sub,ne,t⟩ := another h (by simp [a]) S (by simpa using many)
  refine ⟨Y,sub,ne,?_⟩
  intro i
  by_contra bad
  exact t (prod_eq_zero (f := fun j ↦ a j Y) (mem_univ i) (by simp [a,bad]))

omit [DecidableEq V] in
theorem pools (many : s*b ≤ Fintype.card V) :
    ∃ U : Fin s → Finset V, (∀ i, (U i).card = b) ∧
      ∀ i j, ∀ v ∈ U i, v ∈ U j → i = j := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin s × Fin b) ≤ Fintype.card V by simpa using many)
  let f (i : Fin s) : Fin b ↪ V := ⟨fun j ↦ a (i,j),by
    intro x y h
    exact congrArg Prod.snd (a.injective h)⟩
  refine ⟨fun i ↦ univ.map (f i), fun _ ↦ by simp,?_⟩
  intro i j v vi vj
  obtain ⟨x,_,rfl⟩ := mem_map.mp vi
  obtain ⟨y,_,eq⟩ := mem_map.mp vj
  exact congrArg Prod.fst (a.injective eq.symm)

omit [Fintype V] in
theorem poolUnary {U : Fin s → Finset V} (dis : ∀ i j, ∀ v ∈ U i, v ∈ U j → i = j) :
    UnaryMap (fun (S : Finset (Fin s)) ↦ S.biUnion U) := by
  intro v
  by_cases hv : ∃ i, v ∈ U i
  · obtain ⟨i,hi⟩ := hv
    have eq (S : Finset (Fin s)) : v ∈ S.biUnion U ↔ i ∈ S := by
      constructor
      · intro m
        obtain ⟨j,hj,hv⟩ := mem_biUnion.mp m
        exact dis j i _ hv hi ▸ hj
      exact fun h ↦ mem_biUnion.mpr ⟨i,h,hi⟩
    exact ⟨{i},by simp,fun X Y h ↦ by rw [eq,eq,h i (by simp)]⟩
  push Not at hv
  exact ⟨∅,by simp,fun X Y _ ↦ by simp [hv]⟩

theorem freezeMore (f : Fin b → Finset V → ZMod p) (deg : ∀ i, Degree d (f i))
    (L : Fin s → Finset V) (U : Finset V)
    (many : 1 + (p-1)*b*d*(1+s)^d ≤ U.card) :
    ∃ Y ⊆ U, Y.Nonempty ∧ ∀ (i : Fin b) (T : Finset (Fin s)), T.card ≤ d →
      f i (T.biUnion L ∪ Y) = f i (T.biUnion L) := by
  let A := thin (Fin s) d
  let g (j : Fin b × A) (X : Finset V) := f j.1 (j.2.val.biUnion L ∪ X)
  have dg (j : Fin b × A) : Degree d (g j) := by
    apply substitution (f := f j.1) (u := fun X ↦ j.2.val.biUnion L ∪ X) (deg _)
    exact fun v ↦ ⟨{v},by simp,fun X Y h ↦ by simp [h v (by simp)]⟩
  have card : Fintype.card (Fin b × A) * ((p-1)*d) < U.card := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    have h : A.card ≤ (1+s)^d := by simpa [A] using thinCard (Fin s) d
    calc
      _ ≤ b * (1+s)^d * ((p-1)*d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = (p-1)*b*d*(1+s)^d := by ring
      _ < U.card := by omega
  obtain ⟨Y,sub,ne,r⟩ := freezeOne g dg U card
  refine ⟨Y,sub,ne,fun i T t ↦ ?_⟩
  simpa only [g,union_empty] using r (i,⟨T,mem_filter.mpr ⟨mem_univ _,t⟩⟩)

end GroupOptimization.GeneralDeltaIP.Paper.S5
