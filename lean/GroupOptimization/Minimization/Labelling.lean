import GroupOptimization.Minimization.OraclePrograms
import GroupOptimization.Minimization.Depth

/-!
# Shared input for optimization with one prescribed label

The group table and its identity, vertex labels and target are numbered in
the same arbitrary ordering. No operation on an abstract group is a primitive.
-/

namespace GroupOptimization.GroupSFM

open Machine

universe w

structure IndexedLabels (n : ℕ) where
  m : ℕ
  G : Type w
  add : AddCommGroup G
  e : Fin m ≃ G
  g : Fin n → G
  r : G

namespace IndexedLabels

attribute [instance] add

variable {n : ℕ} (L : IndexedLabels n)

instance instFintype : Fintype L.G := Fintype.ofEquiv _ L.e

instance instDecidableEq : DecidableEq L.G := L.e.symm.injective.decidableEq

theorem order : Fintype.card L.G = L.m := by
  rw [← Fintype.card_congr L.e, Fintype.card_fin]

theorem positive : 0 < L.m := (L.e.symm 0).pos

def input : Value :=
  .pair (.group L.e) (.pair (.labels L.e L.g) (.element L.e L.r))

@[simp] theorem width : L.input.width = 0 := by
  simp [input, Value.group, Value.labels, Value.element, Value.groupIndex, Value.width]

theorem words :
    L.input.words ≤
      (L.m + (L.m * (L.m * L.m + L.m + 1) + L.m + 1) + 1) +
        (n * L.m + n + 1 + L.m + 1) + 1 := by
  have hg : (Value.group L.e).words ≤ L.m + (L.m * (L.m * L.m + L.m + 1) + L.m + 1) + 1 := by
    simp only [Value.group, Value.words, Value.element]
    apply Nat.add_le_add_right
    refine Nat.add_le_add (L.e.symm 0).isLt ?_
    gcongr
    calc
      _ ≤ ∑ _i : Fin L.m, (L.m * L.m + L.m + 1) := by
        apply Finset.sum_le_sum
        intro i _
        gcongr
        calc
          _ ≤ ∑ _j : Fin L.m, L.m := Finset.sum_le_sum fun _ _ ↦ (L.e.symm _).isLt
          _ = _ := by simp
      _ = _ := by simp
  have hl : (Value.labels L.e L.g).words ≤ n * L.m + n + 1 := by
    simp only [Value.labels, Value.words, Value.groupIndex]
    gcongr
    calc
      _ ≤ ∑ _i : Fin n, L.m := Finset.sum_le_sum fun _ _ ↦ (L.e.symm _).isLt
      _ = _ := by simp
  rw [input, Value.words, Value.words]
  exact Nat.add_le_add_right (Nat.add_le_add hg
    (Nat.add_le_add_right (Nat.add_le_add hl (L.e.symm L.r).isLt) _)) _

end IndexedLabels

namespace Machine

variable {Ω : Type*} {E : Env Ω} {n N : Ω → ℕ} {L : ∀ u, IndexedLabels (n u)}

theorem Time.labelling (hn : Time N n) (hm : Time N (fun u ↦ (L u).m)) :
    Time N (fun u ↦ (L u).input.words) := by
  have hh := ((hm.mul hm).add hm).add (.const 1)
  have hg := (hm.add (((hm.mul hh).add hm).add (.const 1))).add (.const 1)
  have hl := ((((hn.mul hm).add hn).add (.const 1)).add hm).add (.const 1)
  exact ((hg.add hl).add (.const 1)).mono fun u ↦ (L u).words

theorem Run.depth (hl : SP E (fun u ↦ (L u).input)) :
    SP E (fun u ↦ .idx (GroupSFM.depth (L u).G)) := by
  refine ((const E 12).mul (hl.fst.snd.len.sub (.one E))).congr fun _ ↦ ?_
  rw [GroupSFM.depth, IndexedLabels.order]

theorem Implements.target {call : ∀ u, Ordinary (Fin (n u)) ℚ} (hc : Implements E call)
    (hl : SP E (fun u ↦ (L u).input))
    (size : Time E.N (fun u ↦ (n u+1) ^ GroupSFM.depth (L u).G)) :
    SP E (fun u ↦ .reply (best (matching (L u).g (L u).r)
      (candidates (List.finRange (n u)) (GroupSFM.depth (L u).G) (call u)))) :=
  hc.constrained hl.fst hl.snd.fst hl.snd.snd hl.depth size

end Machine

end GroupOptimization.GroupSFM
