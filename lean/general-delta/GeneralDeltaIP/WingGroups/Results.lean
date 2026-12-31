import GeneralDeltaChallenges.WingGroups

/-! # Concentrating marked wings

A maximal free family either gives enough linked marks or lies inside a
small cut Y of order below twice the target. Each remaining mark can be
included for one extra unit of order. Submodularity makes the maximal
such extensions disjoint outside Y.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset
open scoped Classical

namespace Concentration

variable {C : Type} [Fintype C] {r : Finset C → ℕ} {P : Finset C → Prop}
    {L : ℕ} {Q T Y : Finset C}

def Free (r : Finset C → ℕ) (P : Finset C → Prop) (L : ℕ) (Q : Finset C) : Prop :=
  ∀ S, r S ≤ L → P S → 2 * (Q ∩ S).card ≤ r S

theorem extend (G : Finset C → Prop) {S : Finset C} (good : G S) :
    ∃ T, S ⊆ T ∧ G T ∧ ∀ W, T ⊆ W → G W → W = T := by
  let F := univ.filter fun T ↦ S ⊆ T ∧ G T
  have ne : F.Nonempty := ⟨S,by simp [F,good]⟩
  obtain ⟨T,ht,best⟩ := F.exists_max_image card ne
  obtain ⟨sub,h⟩ := (mem_filter.mp ht).2
  refine ⟨T,sub,h,fun W tw hw ↦ ?_⟩
  exact (eq_of_subset_of_card_le tw
    (best W (mem_filter.mpr ⟨mem_univ _,sub.trans tw,hw⟩))).symm

theorem linked (h : Family r P L) (free : Free r P L Q) (sub : T ⊆ Q)
    (size : 2 * T.card ≤ L) : Linked r T := by
  intro S
  have bound (A : Finset C) (ha : r A ≤ L) (pa : P A) :
      2 * (T ∩ A).card ≤ r A := by
    have le : T ∩ A ⊆ Q ∩ A := fun _ hx ↦
      mem_inter.mpr ⟨sub (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
    exact (Nat.mul_le_mul_left _ (card_le_card le)).trans (free A ha pa)
  by_cases low : r S ≤ L
  · by_cases small : P S
    · have := bound S low small
      omega
    have other : P Sᶜ := by_contra fun no ↦ small ((h.orient S low).mpr no)
    have right := bound Sᶜ (by rw [h.comp]; exact low) other
    rw [h.comp,show T ∩ Sᶜ = T \ S by ext; simp] at right
    omega
  have := card_le_card (inter_subset_left (s₁ := T) (s₂ := S))
  omega

theorem small_union (h : Family r P L) (size : 2 * Q.card ≤ L) :
    P Q ∧ r Q ≤ 2 * Q.card := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨h.bot,by simp [h.empty]⟩
  | @insert c Q hc ih =>
    rw [card_insert_of_notMem hc] at size ⊢
    obtain ⟨small,order⟩ := ih (by omega)
    obtain ⟨one,pc⟩ := h.single c
    have sub := h.submod {c} Q
    rw [singleton_union] at sub
    refine ⟨?_,by omega⟩
    rw [← singleton_union]
    exact h.join _ _ (by omega) pc (by omega) small (by rw [singleton_union]; omega)

/-- A small cut is maximal when every strict small enlargement raises its order. -/
def MaxCut (r : Finset C → ℕ) (P : Finset C → Prop) (Y : Finset C) : Prop :=
  ∀ Z, Y ⊆ Z → P Z → r Z ≤ r Y → Z = Y

theorem maximize (S : Finset C) (t : ℕ) (small : P S) (order : r S ≤ t) :
    ∃ Y, S ⊆ Y ∧ P Y ∧ r Y ≤ t ∧ MaxCut r P Y := by
  obtain ⟨Y,sub,⟨hy,le⟩,best⟩ := extend (fun W ↦ P W ∧ r W ≤ t) (S := S) ⟨small,order⟩
  exact ⟨Y,sub,hy,le,fun Z sz pz rz ↦ best Z sz ⟨pz,rz.trans le⟩⟩

structure Extension (r : Finset C → ℕ) (P : Finset C → Prop) (Y A : Finset C) : Prop where
  sub : Y ⊆ A
  small : P A
  order : r A = r Y + 1
  maximal : MaxCut r P A

theorem enlarge (h : Family r P L) (free : Free r P L Q)
    (sub : Q ⊆ Y) (small : P Y) (le : r Y ≤ 2 * Q.card)
    (best : MaxCut r P Y) (budget : 4 * (Q.card + 1) ≤ L)
    {c : C} (out : c ∉ Y) (fail : ¬ Free r P L (insert c Q)) :
    ∃ A, Extension r P Y A ∧ c ∈ A := by
  unfold Free at fail
  push Not at fail
  obtain ⟨S,ls,ps,low⟩ := fail
  have cs : c ∈ S := by
    by_contra away
    rw [show insert c Q ∩ S = Q ∩ S by ext; simp; grind] at low
    exact (free S ls ps).not_gt low
  have cq : c ∉ Q := fun hc ↦ out (sub hc)
  rw [show insert c Q ∩ S = insert c (Q ∩ S) by ext; simp; grind,
    card_insert_of_notMem (by simp [cq])] at low
  have card := card_le_card (show Q ∩ S ⊆ Q from inter_subset_left)
  have sm := h.submod Y S
  have li : r (Y ∩ S) ≤ L := by omega
  have lu : r (Y ∪ S) ≤ L := by omega
  have pi := h.down Y _ (by omega) small inter_subset_left li
  have pu := h.join Y S (by omega) small ls ps lu
  have lower := free (Y ∩ S) li pi
  rw [← inter_assoc, inter_eq_left.mpr sub] at lower
  obtain ⟨A,sa,pa,ra,maxA⟩ := maximize (r := r) (Y ∪ S) (r Y + 1) pu (by omega)
  have ya := (subset_union_left (s₂ := S)).trans sa
  have ca : c ∈ A := sa (mem_union_right _ cs)
  have strict : ¬ r A ≤ r Y := fun no ↦ out ((best A ya pa no) ▸ ca)
  exact ⟨A,⟨ya,pa,by omega,maxA⟩,ca⟩

theorem overlap (h : Family r P L) (best : MaxCut r P Y) (budget : 2 * (r Y + 1) ≤ L)
    {A B : Finset C} (a : Extension r P Y A) (b : Extension r P Y B)
    {c : C} (ca : c ∈ A) (cb : c ∈ B) (out : c ∉ Y) : A = B := by
  have := a.order
  have := b.order
  have := h.submod A B
  have pi := h.down A (A ∩ B) (by omega) a.small inter_subset_left (by omega)
  have pu := h.join A B (by omega) a.small (by omega) b.small (by omega)
  have lower : ¬ r (A ∩ B) ≤ r Y := by
    intro low
    have eq := best _ (subset_inter a.sub b.sub) pi low
    exact out (eq ▸ mem_inter.mpr ⟨ca,cb⟩)
  have left := a.maximal _ subset_union_left pu (by omega)
  have right := b.maximal _ subset_union_right pu (by omega)
  exact left.symm.trans right

theorem groups {M : Finset C} (h : Family r P L) (small : P Y) (best : MaxCut r P Y)
    (budget : 2 * (r Y + 1) ≤ L)
    (cover : ∀ c ∈ M, c ∉ Y → ∃ A, Extension r P Y A ∧ c ∈ A) :
    ∃ F, Groups r P M Y F := by
  let F := (univ.filter (Extension r P Y)).image fun A ↦ A \ Y
  have mem (T : Finset C) : T ∈ F ↔ ∃ A, Extension r P Y A ∧ A \ Y = T := by
    simp [F]
  refine ⟨F,small,?_,?_,?_,?_⟩
  · intro T ht
    obtain ⟨A,_,rfl⟩ := (mem T).mp ht
    exact disjoint_left.mpr fun _ hy ha ↦ (mem_sdiff.mp ha).2 hy
  · intro T ht W hw diff
    obtain ⟨A,a,rfl⟩ := (mem T).mp ht
    obtain ⟨B,b,rfl⟩ := (mem W).mp hw
    refine disjoint_left.mpr fun c ct cw ↦ ?_
    obtain ⟨ca,out⟩ := mem_sdiff.mp ct
    exact diff (congrArg (fun S ↦ S \ Y) (overlap h best budget a b ca (mem_sdiff.mp cw).1 out))
  · intro T ht
    obtain ⟨A,a,rfl⟩ := (mem T).mp ht
    rw [union_sdiff_of_subset a.sub]
    exact ⟨a.small,a.order⟩
  intro c cm out
  obtain ⟨A,a,ca⟩ := cover c cm out
  exact ⟨A \ Y,(mem _).mpr ⟨A,a,rfl⟩,mem_sdiff.mpr ⟨ca,out⟩⟩

end Concentration

open Concentration

theorem concentrate : Concentrate := by
  intro C _ r P M n L _ large h
  have empty : Free r P L ∅ := by intro S _ _; simp
  obtain ⟨Q,_,⟨sub,free⟩,best⟩ := extend (fun T ↦ T ⊆ M ∧ Free r P L T)
    (S := ∅) ⟨empty_subset _,empty⟩
  by_cases enough : n ≤ Q.card
  · obtain ⟨T,ts,size⟩ := exists_subset_card_eq enough
    exact Or.inl ⟨T,ts.trans sub,size,linked h free ts (by omega)⟩
  obtain ⟨small,order⟩ := small_union (Q := Q) h (by omega)
  obtain ⟨Y,sy,py,ry,maxY⟩ := maximize Q _ small order
  have cover (c : C) (cm : c ∈ M) (out : c ∉ Y) : ∃ A, Extension r P Y A ∧ c ∈ A := by
    apply enlarge h free sy py ry maxY (by omega) out
    intro more
    have eq := best (insert c Q) (subset_insert _ _) ⟨insert_subset cm sub,more⟩
    exact out (sy (eq ▸ mem_insert_self c Q))
  obtain ⟨F,g⟩ := groups h py maxY (by omega) cover
  exact Or.inr ⟨Y,F,by omega,g⟩

end GroupOptimization.GeneralDeltaIP.Wing
