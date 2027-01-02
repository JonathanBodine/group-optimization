import GroupOptimization.DeltaModularIP.Shared.PathShift.PathSplit

/-! # Hitting a family of paths with four tree edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathHit

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

variable {r n m : ℕ} {Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {C : Fin r → Finset (Fin m)} {a c : Fin n → Fin m} {J : Finset (Fin n)}

def nested (C : Fin r → Finset (Fin m)) :=
  ∀ i j, C i ⊆ C j ∨ C j ⊆ C i ∨ Disjoint (C i) (C j)

def crosses (X : Finset (Fin m)) (a c : Fin m) :=
  (a ∈ X ∧ c ∉ X) ∨ (a ∉ X ∧ c ∈ X)

def draws (Y : Matrix (Fin r) (Fin n) (ZMod 2))
    (C : Fin r → Finset (Fin m)) (a c : Fin n → Fin m) :=
  ∀ i j, Y i j ≠ 0 ↔ crosses (C i) (a j) (c j)

def cuts (T : TreeEdges r) (i : Fin r) : Finset (Fin (r+1)) :=
  {v | ¬ T.joined {k | k ≠ i} 0 v}

def shared (C : Fin r → Finset (Fin m)) (u v : Fin m) : Finset (Fin r) :=
  {i | u ∈ C i ∧ v ∈ C i}

def touch (Y : Matrix (Fin r) (Fin n) (ZMod 2)) (j k : Fin n) :=
  ∃ i, Y i j ≠ 0 ∧ Y i k ≠ 0

def hits (Y : Matrix (Fin r) (Fin n) (ZMod 2)) (B : Finset (Fin r)) (j : Fin n) :=
  ∃ i ∈ B, Y i j ≠ 0

def triple (Y : Matrix (Fin r) (Fin n) (ZMod 2)) (J : Finset (Fin n)) :=
  ∃ f : Fin 3 → Fin n, (∀ i, f i ∈ J) ∧ ∀ i j, i ≠ j → ¬ touch Y (f i) (f j)

end GroupOptimization.DeltaModularIP.Shared.PathHit

end

/-! # Either three disjoint paths or a transversal of size at most four -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathHit

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

variable {r n m : ℕ} {Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {C : Fin r → Finset (Fin m)} {a c : Fin n → Fin m} {J : Finset (Fin n)}

theorem touch_symm {j k} (h : touch Y j k) : touch Y k j := by
  obtain ⟨i,a,b⟩ := h
  exact ⟨i,b,a⟩

theorem three {j k l : Fin n} (a : j ∈ J) (b : k ∈ J) (c : l ∈ J)
    (jk : ¬ touch Y j k) (jl : ¬ touch Y j l) (kl : ¬ touch Y k l) : triple Y J := by
  refine ⟨![j,k,l],fun i ↦ ?_,fun i t ne ↦ ?_⟩
  · fin_cases i <;> first | exact a | exact b | exact c
  have kj := mt touch_symm jk
  have lj := mt touch_symm jl
  have lk := mt touch_symm kl
  fin_cases i <;> fin_cases t <;> first
    | exact (ne rfl).elim
    | exact jk
    | exact jl
    | exact kl
    | exact kj
    | exact lj
    | exact lk

theorem four_of (cut : (
    ∀ {r n : ℕ} (T : TreeEdges r) (P : ColumnPairs r n), T.Tree →
      nested (cuts T) ∧ draws ((pathMatrix T P).map (Int.castRingHom (ZMod 2)))
        (cuts T) P.tail P.head)) (best : (
    ∀ {r n m : ℕ} (Y : Matrix (Fin r) (Fin n) (ZMod 2))
      (C : Fin r → Finset (Fin m)) (a c : Fin n → Fin m),
      nested C → draws Y C a c → ∀ J : Finset (Fin n), J.Nonempty →
      ∃ j ∈ J, ∃ B : Finset (Fin r), B.card ≤ 2 ∧ ∀ k ∈ J, touch Y j k → hits Y B k)) :
    ∀ {r n : ℕ} (Y : Matrix (Fin r) (Fin n) (ZMod 2)), IsPath Y →
      ∀ J : Finset (Fin n), triple Y J ∨
        ∃ B : Finset (Fin r), B.card ≤ 4 ∧ ∀ j ∈ J, hits Y B j := by
  rintro r n _ ⟨T,P,tree,rfl⟩ J
  let Y := (pathMatrix T P).map (Int.castRingHom (ZMod 2))
  obtain ⟨lam,draw⟩ := cut T P tree
  rcases J.eq_empty_or_nonempty with rfl | hj
  · exact Or.inr ⟨∅,by simp⟩
  obtain ⟨j,hj,B,b,hit⟩ := best Y _ _ _ lam draw J hj
  let K := J.filter fun k ↦ ¬ hits Y B k
  by_cases h : K.Nonempty
  · obtain ⟨k,hk,D,d,hit'⟩ := best Y _ _ _ lam draw K h
    obtain ⟨hkj,miss⟩ := mem_filter.mp hk
    by_cases all : ∀ l ∈ K, hits Y D l
    · refine Or.inr ⟨B ∪ D,(card_union_le ..).trans (Nat.add_le_add b d),?_⟩
      intro l hl
      by_cases found : hits Y B l
      · obtain ⟨i,hi,ne⟩ := found
        exact ⟨i,mem_union_left _ hi,ne⟩
      obtain ⟨i,hi,ne⟩ := all l (mem_filter.mpr ⟨hl,found⟩)
      exact ⟨i,mem_union_right _ hi,ne⟩
    push Not at all
    obtain ⟨l,hl,no⟩ := all
    obtain ⟨hlj,fails⟩ := mem_filter.mp hl
    exact Or.inl (three hj hkj hlj (mt (hit k hkj) miss) (mt (hit l hlj) fails)
      (mt (hit' l hl) no))
  exact Or.inr ⟨B,by omega,fun k hk ↦ by
    by_contra miss
    exact h ⟨k,mem_filter.mpr ⟨hk,miss⟩⟩⟩

end GroupOptimization.DeltaModularIP.Shared.PathHit

end

namespace GroupOptimization.DeltaModularIP.Shared.PathHit

open Finset TreePaths Polyhedra
open scoped Classical

variable {r : ℕ} {T : TreeEdges r}

private theorem constant_on (tree : T.Tree) (F : Fin (r+1) → Prop)
    (agree : ∀ i, F (T.tail i) ↔ F (T.head i)) {x y : Fin (r+1)} :
    F x ↔ F y := by
  have h := tree.2 x y
  induction h with
  | rel a b edge =>
    obtain ⟨i,_,rfl,rfl⟩ := edge
    exact agree i
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem edge_same (T : TreeEdges r) {i k : Fin r} (ne : k ≠ i) :
    T.tail k ∈ cuts T i ↔ T.head k ∈ cuts T i := by
  have h : T.joined {l | l ≠ i} (T.tail k) (T.head k) := .rel _ _ ⟨k,ne,rfl,rfl⟩
  simp only [cuts,mem_filter,mem_univ,true_and]
  exact not_congr ⟨fun a ↦ .trans _ _ _ a h,fun a ↦ .trans _ _ _ a (.symm _ _ h)⟩

private theorem root_out (T : TreeEdges r) (i : Fin r) : 0 ∉ cuts T i :=
  fun hi ↦ (mem_filter.mp hi).2 (.refl _)

private theorem inside (tree : T.Tree) {i j : Fin r} (ne : i ≠ j)
    (h : T.tail i ∈ cuts T j) : cuts T i ⊆ cuts T j := by
  by_cases other : T.tail j ∈ cuts T i
  · have all := constant_on tree (fun v ↦ v ∈ cuts T i ∨ v ∈ cuts T j) (by
      intro k
      by_cases a : k = i
      · subst k
        exact iff_of_true (.inr h) (.inr ((edge_same T ne).mp h))
      by_cases b : k = j
      · subst k
        exact iff_of_true (.inl other) (.inl ((edge_same T ne.symm).mp other))
      exact or_congr (edge_same T a) (edge_same T b)) (x := T.tail i) (y := 0)
    exact False.elim ((all.mp (.inr h)).elim (root_out T i) (root_out T j))
  intro v
  have all := constant_on tree (fun v ↦ v ∈ cuts T i → v ∈ cuts T j) (by
    intro k
    by_cases a : k = i
    · subst k
      exact iff_of_true (fun _ ↦ h) (fun _ ↦ (edge_same T ne).mp h)
    by_cases b : k = j
    · subst k
      exact iff_of_true (fun x ↦ (other x).elim)
        (fun x ↦ (other ((edge_same T ne.symm).mpr x)).elim)
    exact imp_congr (edge_same T a) (edge_same T b)) (x := 0) (y := v)
  exact all.mp (fun h0 ↦ (root_out T i h0).elim)

private theorem nesting (tree : T.Tree) : nested (cuts T) := by
  intro i j
  by_cases e : i = j
  · subst j
    exact .inl (Subset.refl _)
  by_cases a : T.tail i ∈ cuts T j
  · exact .inl (inside tree e a)
  by_cases b : T.tail j ∈ cuts T i
  · exact .inr (.inl (inside tree (Ne.symm e) b))
  refine .inr (.inr (Finset.disjoint_left.mpr ?_))
  intro v vi vj
  apply root_out T i
  have all := constant_on tree (fun x ↦ x ∈ cuts T i ∧ x ∈ cuts T j) (by
    intro k
    by_cases u : k = i
    · subst k
      exact iff_of_false (fun h ↦ a h.2) (fun h ↦ a ((edge_same T e).mpr h.2))
    by_cases w : k = j
    · subst k
      exact iff_of_false (fun h ↦ b h.1) (fun h ↦ b ((edge_same T (Ne.symm e)).mpr h.1))
    exact and_congr (edge_same T u) (edge_same T w)) (x := v) (y := 0)
  exact (all.mp ⟨vi,vj⟩).1

private theorem away (tree : T.Tree) (i : Fin r) (v : Fin (r+1)) :
    v ∈ cuts T i ↔ ¬ (T.joined {k | k ≠ i} (T.head i) 0 ↔
      T.joined {k | k ≠ i} (T.head i) v) := by
  let P : ColumnPairs r 1 := ⟨fun _ ↦ 0,fun _ ↦ v⟩
  simp only [cuts,mem_filter,mem_univ,true_and]
  apply not_congr
  change T.joined {k | k ≠ i} (P.tail 0) (P.head 0) ↔ _
  rw [joined_iff_path_support T P tree]
  simp only [Set.mem_ofPred_eq,ne_eq,not_not,forall_eq]
  change ((if T.joined {k | k ≠ i} (T.head i) v then (1 : ℤ) else 0) -
    (if T.joined {k | k ≠ i} (T.head i) 0 then 1 else 0) = 0) ↔ _
  split_ifs <;> simp_all

theorem laminar :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest in
    ∀ {r n : ℕ} (T : TreeEdges r) (P : ColumnPairs r n), T.Tree →
      nested (cuts T) ∧ draws ((pathMatrix T P).map (Int.castRingHom (ZMod 2)))
        (cuts T) P.tail P.head := by
  intro r n T P tree
  refine ⟨nesting tree,?_⟩
  intro i j
  simp only [Matrix.map_apply,Int.coe_castRingHom,pathMatrix,crosses,away tree]
  by_cases h : T.joined {k | k ≠ i} (T.head i) (P.head j) <;>
    by_cases t : T.joined {k | k ≠ i} (T.head i) (P.tail j) <;>
    by_cases z : T.joined {k | k ≠ i} (T.head i) 0 <;> simp [h,t,z]

end GroupOptimization.DeltaModularIP.Shared.PathHit

/-! # Two cuts meeting every path that touches a deepest path -/

namespace GroupOptimization.DeltaModularIP.Shared.PathHit

open Finset Matrix
open scoped Classical

variable {r n m : ℕ} {Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {C : Fin r → Finset (Fin m)} {a c : Fin n → Fin m} {J : Finset (Fin n)}

private theorem dominates (lam : nested C) {u v : Fin m} {p : Fin r}
    (hu : u ∈ C p) (hv : v ∉ C p) {x y : Fin m}
    (depth : (shared C x y).card ≤ (shared C u v).card) :
    ¬ (x ∈ C p ∧ y ∈ C p) := by
  rintro ⟨hx,hy⟩
  have sub : shared C u v ⊆ shared C x y := by
    intro i hi
    obtain ⟨ui, vi⟩ := (mem_filter.mp hi).2
    have le : C p ⊆ C i := by
      rcases lam p i with h | h | h
      · exact h
      · exact (hv (h vi)).elim
      exact (disjoint_left.mp h hu ui).elim
    exact mem_filter.mpr ⟨mem_univ _, le hx, le hy⟩
  have eq := eq_of_subset_of_card_le sub depth
  have hp : p ∈ shared C x y := mem_filter.mpr ⟨mem_univ _,hx,hy⟩
  rw [← eq] at hp
  exact hv (mem_filter.mp hp).2.2

private theorem side (lam : nested C) (draw : draws Y C a c) (u v : Fin m)
    (depth : ∀ k ∈ J, (shared C (a k) (c k)).card ≤ (shared C u v).card) :
    ∃ B : Finset (Fin r), B.card ≤ 1 ∧
      ∀ k ∈ J, ∀ i, u ∈ C i → v ∉ C i → Y i k ≠ 0 → hits Y B k := by
  let L := univ.filter fun i ↦ u ∈ C i ∧ v ∉ C i
  by_cases ne : L.Nonempty
  · obtain ⟨p, hp, max⟩ := exists_max_image L (fun i ↦ (C i).card) ne
    obtain ⟨hu, hv⟩ := (mem_filter.mp hp).2
    refine ⟨{p}, by simp, ?_⟩
    intro k hk i ui vi nz
    have le : C i ⊆ C p := by
      rcases lam i p with h | h | h
      · exact h
      · have hi : i ∈ L := mem_filter.mpr ⟨mem_univ _,ui,vi⟩
        exact (eq_of_subset_of_card_le h (max i hi)).symm.subset
      exact (disjoint_left.mp h ui hu).elim
    have out := dominates lam hu hv (depth k hk)
    refine ⟨p, mem_singleton_self _, (draw p k).mpr ?_⟩
    rcases (draw i k).mp nz with ⟨h,_⟩ | ⟨_,h⟩
    · exact Or.inl ⟨le h, fun e ↦ out ⟨le h,e⟩⟩
    exact Or.inr ⟨fun e ↦ out ⟨e,le h⟩,le h⟩
  exact ⟨∅, by simp, fun _ _ i ui vi _ ↦
    (ne ⟨i,mem_filter.mpr ⟨mem_univ _,ui,vi⟩⟩).elim⟩

theorem deepest :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra in
    ∀ {r n m : ℕ} (Y : Matrix (Fin r) (Fin n) (ZMod 2))
      (C : Fin r → Finset (Fin m)) (a c : Fin n → Fin m),
      nested C → draws Y C a c → ∀ J : Finset (Fin n), J.Nonempty →
      ∃ j ∈ J, ∃ B : Finset (Fin r), B.card ≤ 2 ∧ ∀ k ∈ J, touch Y j k → hits Y B k := by
  intro r n m Y C a c lam draw J ne
  obtain ⟨j, hj, depth⟩ := exists_max_image J (fun k ↦ (shared C (a k) (c k)).card) ne
  obtain ⟨L, left, lhit⟩ := side lam draw (a j) (c j) depth
  have flip : shared C (c j) (a j) = shared C (a j) (c j) := by
    ext i
    simp [shared, and_comm]
  obtain ⟨R, right, rhit⟩ := side (J := J) lam draw (c j) (a j) (by rw [flip]; exact depth)
  refine ⟨j, hj, L ∪ R, (card_union_le _ _).trans (Nat.add_le_add left right), ?_⟩
  rintro k hk ⟨i, first, second⟩
  rcases (draw i j).mp first with ⟨ha,hc⟩ | ⟨ha,hc⟩
  · obtain ⟨p,hp,nz⟩ := lhit k hk i ha hc second
    exact ⟨p,mem_union_left _ hp,nz⟩
  obtain ⟨p,hp,nz⟩ := rhit k hk i hc ha second
  exact ⟨p,mem_union_right _ hp,nz⟩

end GroupOptimization.DeltaModularIP.Shared.PathHit

/-! # A transversal for paths of one correction class -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathHit

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

theorem four :
    ∀ {r n : ℕ} (Y : Matrix (Fin r) (Fin n) (ZMod 2)), IsPath Y →
      ∀ J : Finset (Fin n), triple Y J ∨
        ∃ B : Finset (Fin r), B.card ≤ 4 ∧ ∀ j ∈ J, hits Y B j := four_of laminar deepest

end GroupOptimization.DeltaModularIP.Shared.PathHit

end
