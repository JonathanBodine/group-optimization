import GroupOptimization.DeltaModularIP.Shared.PathHit.PathLaminar

/-! # Vertex profiles of a tree with labelled edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

variable {r n : ℕ} {X Z : Finset (Fin r → ZMod 2)}
    {A B S : Finset (Fin r)} {x y u v : Fin r → ZMod 2}

abbrev Bits (r : ℕ) := Fin r → ZMod 2

def oneBit (i : Fin r) : Bits r := fun j ↦ if j = i then 1 else 0

def keep (S : Finset (Fin r)) (x : Bits r) : Bits r := fun i ↦ if i ∈ S then x i else 0

def supported (S : Finset (Fin r)) (x : Bits r) := ∀ i, i ∉ S → x i = 0

def link (X : Finset (Bits r)) (z : Bits r) :=
  ∃ x ∈ X, ∃ y ∈ X, y - x = z

def axes (S : Finset (Fin r)) (X : Finset (Bits r)) :=
  ∀ i ∈ S, link X (oneBit i)

structure Shape (S : Finset (Fin r)) (X : Finset (Bits r)) : Prop where
  root : (0 : Bits r) ∈ X
  bounds : ∀ x ∈ X, supported S x
  steps : axes S X
  size : X.card ≤ S.card + 1

end GroupOptimization.DeltaModularIP.Shared.PathCube

end

/-! # Projected positions of disjoint blocks of tree edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

variable {r n : ℕ} {X Z : Finset (Fin r → ZMod 2)}
    {A B S : Finset (Fin r)} {x y u v : Fin r → ZMod 2}

def atFace (X : Finset (Bits r)) (A B : Finset (Fin r)) (p : Bits r) :=
  ∀ i ∈ A, ∃ x ∈ X, ∃ y ∈ X, y - x = oneBit i ∧ keep B x = p

def projects (X : Finset (Bits r)) (A : Finset (Fin r)) := X.image (keep A)

def attach (X Z : Finset (Bits r)) (u : Bits r) :=
  X ∪ Z.image (fun v ↦ v + u)

end GroupOptimization.DeltaModularIP.Shared.PathCube

end

/-! # Reading binary vertex profiles directly from a recognized tree -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

def position {r : ℕ} (T : TreeEdges r) (v : Fin (r+1)) : Bits r :=
  fun i ↦ if v ∈ PathHit.cuts T i then 1 else 0

def nodes {r : ℕ} (T : TreeEdges r) := univ.image (position T)

end GroupOptimization.DeltaModularIP.Shared.PathCube

end

/-! # The rooted cut profiles realize all columns of the path matrix -/

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset Matrix TreePaths Polyhedra

private theorem read_pair {r n : ℕ} (T : TreeEdges r) (P : ColumnPairs r n) (tree : T.Tree)
    (j : Fin n) : position T (P.head j) - position T (P.tail j) =
      ((pathMatrix T P).map (Int.castRingHom (ZMod 2))).col j := by
  funext i
  apply (by decide : ∀ x y : ZMod 2, (x ≠ 0 ↔ y ≠ 0) → x = y)
  rw [Matrix.col_apply,(PathHit.laminar T P tree).2 i j]
  by_cases tail : P.tail j ∈ PathHit.cuts T i <;>
    by_cases head : P.head j ∈ PathHit.cuts T i <;>
    simp [position,PathHit.crosses,tail,head]

theorem positions :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest in
    open scoped Classical in
    ∀ {r n : ℕ} (T : TreeEdges r) (P : ColumnPairs r n), T.Tree →
      Shape univ (nodes T) ∧
      (∀ i, position T (T.head i) - position T (T.tail i) = oneBit i) ∧
      ∀ j, position T (P.head j) - position T (P.tail j) =
        ((pathMatrix T P).map (Int.castRingHom (ZMod 2))).col j := by
  classical
  intro r n T P tree
  have self : pathMatrix T T = 1 := by
    rw [← cut_mul_forest tree.1]
    ext i j
    simp [Matrix.mul_apply,Digraph.incidence,mul_sub,sum_sub_distrib,mul_ite,pathMatrix,cutMatrix]
  have axis (i : Fin r) : position T (T.head i) - position T (T.tail i) = oneBit i := by
    rw [read_pair T T tree i,self]
    funext j
    simp [oneBit,Matrix.one_apply]
  have mem (v) : position T v ∈ nodes T := mem_image_of_mem _ (mem_univ v)
  refine ⟨⟨?_,fun _ _ i hi ↦ (hi (mem_univ i)).elim,?_,?_⟩,axis,read_pair T P tree⟩
  · have zero : position T 0 = 0 := by
      funext i
      have outside : 0 ∉ PathHit.cuts T i := fun hi ↦ (mem_filter.mp hi).2 (.refl _)
      simp [position,outside]
    exact zero ▸ mem 0
  · exact fun i _ ↦ ⟨_,mem _,_,mem _,axis i⟩
  simpa [nodes] using (card_image_le : (nodes T).card ≤ (univ : Finset (Fin (r+1))).card)

end GroupOptimization.DeltaModularIP.Shared.PathCube

/-! # Forcing a common endpoint with a single extra tree edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

variable {r n : ℕ} {X Z : Finset (Fin r → ZMod 2)}
    {A B S : Finset (Fin r)} {x y u v : Fin r → ZMod 2}

def grow (x : Bits r) (d : ℕ) : Bits (r+d) := Fin.append x 0

def cut {d : ℕ} (x : Bits (r+d)) : Bits r := fun i ↦ x (i.castAdd d)

def old (r d : ℕ) : Finset (Fin (r+d)) := univ.image (Fin.castAdd d : Fin r → _)

end GroupOptimization.DeltaModularIP.Shared.PathCube

end

/-! # Counting the vertices lost when forgetting labelled axes -/

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset
open scoped Classical

variable {r : ℕ} {S T B : Finset (Fin r)} {X : Finset (Bits r)}

private theorem projected_axes (h : axes S X) (sub : T ⊆ S) (kept : T ⊆ B) :
    axes T (X.image (keep B)) := by
  intro i hi
  obtain ⟨x,hx,y,hy,eq⟩ := h i (sub hi)
  refine ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,?_⟩
  funext j
  by_cases hj : j ∈ B
  · simpa only [Pi.sub_apply,keep,ite_eq_left hj] using congrFun eq j
  have ne : j ≠ i := fun e ↦ hj (e.symm ▸ kept hi)
  simp [keep,oneBit,hj,ne]

private theorem lost {i : Fin r} (edge : link X (oneBit i)) (off : i ∉ B) :
    (X.image (keep B)).card < X.card := by
  obtain ⟨x,hx,y,hy,eq⟩ := edge
  have same : keep B y = keep B x := by
    funext j
    by_cases hj : j ∈ B
    · have ne : j ≠ i := fun e ↦ off (e ▸ hj)
      have he : y j - x j = 0 := by simpa [oneBit,ne] using congrFun eq j
      simp [keep,hj,sub_eq_zero.mp he]
    simp [keep,hj]
  apply lt_of_le_of_ne card_image_le
  intro he
  have id := card_image_iff.mp he hy hx same
  have := congrFun eq i
  simp [id,oneBit] at this

private theorem losses (h : axes T X) (dis : Disjoint T B) :
    (X.image (keep B)).card + T.card ≤ X.card := by
  induction T using Finset.induction_on generalizing X with
  | empty => simpa using (card_image_le (s := X) (f := keep B))
  | @insert i T hi ih =>
    have out : i ∉ B := disjoint_left.mp dis (mem_insert_self _ _)
    have rest : Disjoint T B := disjoint_left.mpr fun _ ht ↦
      disjoint_left.mp dis (mem_insert_of_mem ht)
    have drop := lost (B := T ∪ B) (h i (mem_insert_self _ _))
      (fun e ↦ (mem_union.mp e).elim hi out)
    have bound := ih (projected_axes h (subset_insert _ _) (subset_union_left (s₂ := B))) rest
    have comp : keep B ∘ keep (T ∪ B) = keep B := by
      funext x j
      by_cases hj : j ∈ B <;> simp [keep,hj]
    rw [image_image,comp] at bound
    rw [card_insert_of_notMem hi]
    omega

theorem size :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra in
    ∀ {r : ℕ} (S : Finset (Fin r)) (X : Finset (Bits r)),
      X.Nonempty → axes S X → S.card + 1 ≤ X.card := by
  intro r S X ne h
  have lower := losses h (B := ∅) (by simp)
  have pos := card_pos.mpr (ne.image (keep ∅))
  omega

theorem project :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra in
    ∀ {r : ℕ} {S : Finset (Fin r)} {X : Finset (Bits r)}, Shape S X →
      ∀ B : Finset (Fin r), B ⊆ S → Shape B (X.image (keep B)) := by
  intro r S X h B sub
  refine ⟨mem_image.mpr ⟨0,h.root,?_⟩,?_,projected_axes h.steps sub (Subset.refl _),?_⟩
  · funext j
    simp [keep]
  · intro x hx i hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    simp [keep,hi]
  have rem : axes (S \ B) X := fun i hi ↦ h.steps i (mem_sdiff.mp hi).1
  have drop := losses rem (B := B) (disjoint_left.mpr fun _ hi ↦ (mem_sdiff.mp hi).2)
  have := card_sdiff_add_card_eq_card sub
  have := h.size
  omega

end GroupOptimization.DeltaModularIP.Shared.PathCube

/-! # Uniqueness of a nontrivial fiber when adding one coordinate -/

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset

private theorem collision {α β : Type} [DecidableEq α] [DecidableEq β]
    (Z : Finset α) (f : α → β) (bound : Z.card ≤ (Z.image f).card + 1)
    {x y u v : α} (hx : x ∈ Z) (hy : y ∈ Z) (hu : u ∈ Z) (hv : v ∈ Z)
    (xy : x ≠ y) (same : f x = f y) (uv : u ≠ v) (also : f u = f v) :
    f x = f u := by
  by_contra diff
  have ux : u ≠ x := fun h ↦ diff (congrArg f h.symm)
  have yu : y ≠ u := fun h ↦ diff (same.trans (congrArg f h))
  have vx : v ≠ x := fun h ↦ diff ((also.trans (congrArg f h)).symm)
  have cover : Z.image f ⊆ ((Z.erase x).erase u).image f := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    apply mem_image.mpr
    by_cases ax : a = x
    · exact ⟨y,mem_erase.mpr ⟨yu,mem_erase.mpr ⟨xy.symm,hy⟩⟩,
        same.symm.trans (congrArg f ax.symm)⟩
    by_cases au : a = u
    · exact ⟨v,mem_erase.mpr ⟨uv.symm,mem_erase.mpr ⟨vx,hv⟩⟩,
        also.symm.trans (congrArg f au.symm)⟩
    exact ⟨a,mem_erase.mpr ⟨au,mem_erase.mpr ⟨ax,ha⟩⟩,rfl⟩
  have lower := (card_le_card cover).trans card_image_le
  have first := card_erase_add_one hx
  have second := card_erase_add_one (mem_erase.mpr ⟨ux,hu⟩)
  omega

theorem singleFiber :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra in
    open scoped Classical in
    ∀ {r : ℕ} {S : Finset (Fin r)} {X : Finset (Bits r)}, Shape S X →
      ∀ (B : Finset (Fin r)) (i : Fin r), i ∈ S → i ∉ B →
      ∀ x ∈ X, ∀ y ∈ X, ∀ u ∈ X, ∀ v ∈ X,
        x i ≠ y i → keep B x = keep B y → u i ≠ v i → keep B u = keep B v →
        keep B x = keep B u := by
  intro r S X shape B i hi off x hx y hy u hu v hv xy same uv also
  let A := B ∩ S
  let D := insert i A
  let Z := X.image (keep D)
  have sub : A ⊆ S := inter_subset_right
  have small : Shape D Z := project shape D (insert_subset hi sub)
  have base := project shape A sub
  have low := size _ _ ⟨0,base.root⟩ base.steps
  have read (w : Bits r) (hw : w ∈ X) : keep B (keep D w) = keep B w := by
    funext j
    by_cases hj : j ∈ S
    · by_cases h : j ∈ B <;> simp [keep,A,D,h,hj]
    simp [keep,A,D,hj,shape.bounds w hw j hj]
  have cover : X.image (keep A) ⊆ Z.image (keep B) := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨_,mem_image_of_mem _ ha,?_⟩
    rw [read a ha]
    funext j
    by_cases hj : j ∈ S
    · simp [keep,A,hj]
    simp [keep,A,hj,shape.bounds a ha j hj]
  have bound : Z.card ≤ (Z.image (keep B)).card + 1 := by
    have high := small.size
    rw [show D = insert i A from rfl,card_insert_of_notMem
      (show i ∉ A from fun h ↦ off (mem_inter.mp h).1)] at high
    have := card_le_card cover
    omega
  have ne {p q : Bits r} (h : p i ≠ q i) : keep D p ≠ keep D q := by
    intro eq
    exact h (by simpa [keep,D] using congrFun eq i)
  rw [← read x hx,← read u hu]
  refine collision Z (keep B) bound (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) (ne xy) ?_ (ne uv) ?_
  · rw [read x hx,read y hy,same]
  rw [read u hu,read v hv,also]

end GroupOptimization.DeltaModularIP.Shared.PathCube

/-! # Attaching two disjoint trees at one chosen vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

variable {r n : ℕ} {X Z : Finset (Fin r → ZMod 2)}
    {A B S : Finset (Fin r)} {x y u v : Fin r → ZMod 2}

@[simp] theorem keep_zero (S : Finset (Fin r)) : keep S 0 = 0 := by
  funext i
  simp [keep]

@[simp] theorem keep_univ (x : Bits r) : keep univ x = x := by
  funext i
  simp [keep]

theorem keep_congr {A : Finset (Fin r)} : keep A x = keep A y ↔ ∀ j ∈ A, x j = y j := by
  constructor
  · intro h i hi
    simpa [keep,hi] using congrFun h i
  intro h
  funext j
  by_cases hj : j ∈ A
  · simp [keep,hj,h j hj]
  simp [keep,hj]

theorem keep_sub (A : Finset (Fin r)) (x y : Bits r) :
    keep A (x - y) = keep A x - keep A y := by
  funext j
  by_cases hj : j ∈ A <;> simp [keep,hj]

theorem keep_add (A : Finset (Fin r)) (x y : Bits r) :
    keep A (x + y) = keep A x + keep A y := by
  funext j
  by_cases hj : j ∈ A <;> simp [keep,hj]

theorem keep_self (h : supported A x) : keep A x = x := by
  funext i
  by_cases hi : i ∈ A
  · simp [keep,hi]
  simp [keep,hi,h i hi]

theorem keep_disjoint (d : Disjoint A B) (h : supported B x) : keep A x = 0 := by
  rw [← keep_zero A,keep_congr]
  exact fun i hi ↦ h i (disjoint_left.mp d hi)

theorem keep_twice (h : A ⊆ B) (x : Bits r) : keep A (keep B x) = keep A x :=
  keep_congr.mpr fun i hi ↦ by simp [keep,h hi]

theorem link_project (h : link X x) (B : Finset (Fin r)) :
    link (projects X B) (keep B x) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  exact ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hv,(keep_sub ..).symm⟩

theorem link_zero (h : X.Nonempty) : link X 0 := by
  obtain ⟨a,ha⟩ := h
  exact ⟨_,ha,_,ha,sub_self _⟩

theorem minus (x : Bits r) : -x = x := by
  funext i
  exact (show ∀ t : ZMod 2, -t = t from by decide) (x i)

theorem attach_ok :
    ∀ {r : ℕ} {A B : Finset (Fin r)} {X Z : Finset (Bits r)},
      Shape A X → Shape B Z → Disjoint A B → ∀ u ∈ X,
        Shape (A ∪ B) (attach X Z u) ∧
        (∀ z, link X z ∨ link Z z → link (attach X Z u) z) := by
  intro r A B X Z left right dis u hu
  have same (z) (h : link X z ∨ link Z z) : link (PathCube.attach X Z u) z := by
    rcases h with ⟨x,hx,y,hy,rfl⟩ | ⟨x,hx,y,hy,rfl⟩
    · exact ⟨_,mem_union_left _ hx,_,mem_union_left _ hy,rfl⟩
    exact ⟨_,mem_union_right _ (mem_image_of_mem _ hx),_,
      mem_union_right _ (mem_image_of_mem _ hy),by abel⟩
  refine ⟨⟨mem_union_left _ left.root,?_,?_,?_⟩,same⟩
  · intro x hx i hi
    rw [mem_union,not_or] at hi
    rcases mem_union.mp hx with hx|hx
    · exact left.bounds _ hx i hi.1
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    simp only [Pi.add_apply,right.bounds _ hv i hi.2,left.bounds _ hu i hi.1,add_zero]
  · intro i hi
    exact same _ ((mem_union.mp hi).imp (left.steps _) (right.steps _))
  let Y := Z.image (fun v ↦ v + u)
  have both : u ∈ X ∩ Y := mem_inter.mpr ⟨hu,mem_image.mpr ⟨0,right.root,zero_add _⟩⟩
  have lower := card_pos.mpr (show (X ∩ Y).Nonempty from ⟨u,both⟩)
  have := card_union_add_card_inter X Y
  have := left.size
  have := right.size
  have upper : Y.card ≤ Z.card := card_image_le
  rw [card_union_of_disjoint dis]
  change (X ∪ Y).card ≤ _
  omega

end GroupOptimization.DeltaModularIP.Shared.PathCube

end

/-! # Determining both endpoints of a nonzero difference -/

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

private theorem keep_one {r : ℕ} {x y : Bits r} {i : Fin r} (eq : x i = y i) :
    keep {i} x = keep {i} y := by
  funext j
  by_cases h : j = i <;> simp [keep,h,eq]

private theorem ordered {r : ℕ} {S : Finset (Fin r)} {X : Finset (Bits r)}
    (shape : Shape S X) {x y u v : Bits r} (hx : x ∈ X) (hy : y ∈ X)
    (hu : u ∈ X) (hv : v ∈ X) (eq : y - x = v - u)
    {i : Fin r} (ne : x i ≠ y i) (same : x i = u i) : x = u ∧ y = v := by
  have other : y i = v i := by
    simpa only [Pi.sub_apply,same,sub_left_inj] using congrFun eq i
  have xu : x = u := by
    funext j
    by_contra diff
    have js : j ∈ S := by
      by_contra out
      exact diff ((shape.bounds _ hx j out).trans (shape.bounds _ hu j out).symm)
    have off : j ∉ ({i} : Finset (Fin r)) :=
      fun h ↦ diff ((Finset.mem_singleton.mp h).symm ▸ same)
    have yv : y j ≠ v j := by
      intro e
      exact diff (by simpa only [Pi.sub_apply,e,sub_right_inj] using congrFun eq j)
    have clash := singleFiber shape {i} j js off x hx u hu y hy v hv
      diff (keep_one same) yv (keep_one other)
    exact ne (by simpa [keep] using congrFun clash i)
  exact ⟨xu,by simpa only [xu,sub_left_inj] using eq⟩

private theorem binary : ∀ a b c d : ZMod 2, a ≠ b → b - a = d - c → a = c ∨ a = d := by
  decide

theorem uniquePair :
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra in
    open scoped Classical in
    ∀ {r : ℕ} {S : Finset (Fin r)} {X : Finset (Bits r)}, Shape S X →
      ∀ x ∈ X, ∀ y ∈ X, ∀ u ∈ X, ∀ v ∈ X, y - x = v - u → x ≠ y →
        (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  intro r S X shape x hx y hy u hu v hv eq ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  rcases binary _ _ _ _ hi (show y i - x i = v i - u i from congrFun eq i) with h | h
  · exact Or.inl (ordered shape hx hy hu hv eq hi h)
  have rev : y - x = u - v := by
    rw [eq]
    funext j
    simp only [Pi.sub_apply,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  exact Or.inr (ordered shape hx hy hv hu rev hi h)

end GroupOptimization.DeltaModularIP.Shared.PathCube

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset Matrix PathTest TreePaths Polyhedra
open scoped Classical

variable {r n : ℕ}

private theorem profiles (T : TreeEdges r) (P : ColumnPairs r n) (tree : T.Tree) :
    ∃ X : Finset (Bits r), Shape univ X ∧
      ∀ j, link X (((pathMatrix T P).map (Int.castRingHom (ZMod 2))).col j) := by
  let f : Fin (r+1) → Bits r := fun v i ↦
    (cutMatrix T i v : ZMod 2) - (cutMatrix T i 0 : ZMod 2)
  let X := univ.image f
  have mem (v) : f v ∈ X := mem_image_of_mem _ (mem_univ v)
  have path {s : ℕ} (G : ColumnPairs r s) (j : Fin s) :
      link X (((pathMatrix T G).map (Int.castRingHom (ZMod 2))).col j) := by
    refine ⟨f (G.tail j),mem _,f (G.head j),mem _,?_⟩
    funext i
    change (_ - _) - (_ - _) = ((cutMatrix T i (G.head j) - cutMatrix T i (G.tail j) : ℤ) : ZMod 2)
    rw [Int.cast_sub]
    abel
  have self : pathMatrix T T = 1 := by
    rw [← cut_mul_forest tree.1]
    ext i j
    simp [Matrix.mul_apply,Digraph.incidence,mul_sub,sum_sub_distrib,mul_ite,pathMatrix,cutMatrix]
  refine ⟨X,⟨?_,fun _ _ i hi ↦ (hi (mem_univ i)).elim,?_,?_⟩,path P⟩
  · have zero : f 0 = 0 := by funext i; simp [f]
    rw [← zero]
    exact mem 0
  · intro i _
    have step := path T i
    rw [self] at step
    convert step using 1
    funext j
    simp [oneBit,Matrix.one_apply]
  · simpa using (card_image_le : X.card ≤ (univ : Finset (Fin (r+1))).card)

private theorem witness (Y : Matrix (Fin r) (Fin n) (ZMod 2))
    (X : Finset (Bits r)) (shape : Shape univ X) (edges : ∀ j, link X (Y.col j)) :
    IsPath Y := by
  have count : Fintype.card (Fin (r+1)) = Fintype.card ↥X := by
    rw [Fintype.card_fin,Fintype.card_coe]
    simpa using ((size univ X ⟨0,shape.root⟩ shape.steps).antisymm shape.size)
  let e := Fintype.equivOfCardEq count
  let M : Matrix (Fin r) (Fin (r+1)) (ZMod 2) := Matrix.of fun i v ↦ (e v).val i
  let o := e.symm ⟨0,shape.root⟩
  have zero (i) : M i o = 0 := by simp [M,o]
  have realize {s : ℕ} (Y' : Matrix (Fin r) (Fin s) (ZMod 2)) (mem : ∀ j, link X (Y'.col j)) :
      ∃ G : ColumnPairs r s, M * G.incidence.map (Int.castRingHom (ZMod 2)) = Y' := by
    unfold link at mem
    choose x hx y hy eq using mem
    let G : ColumnPairs r s :=
      ⟨fun j ↦ e.symm ⟨x j,hx j⟩,fun j ↦ e.symm ⟨y j,hy j⟩⟩
    refine ⟨G,?_⟩
    ext i j
    simpa [Matrix.mul_apply,Digraph.incidence,mul_sub,sum_sub_distrib,mul_ite,M,G]
      using congrFun (eq j) i
  obtain ⟨T,axis⟩ := realize (1 : Matrix (Fin r) (Fin r) (ZMod 2)) (by
    intro i
    have h : (1 : Matrix (Fin r) (Fin r) (ZMod 2)).col i = oneBit i := by
      funext j
      simp [oneBit,Matrix.one_apply]
    rw [h]
    exact shape.steps i (mem_univ _))
  obtain ⟨P,read⟩ := realize Y edges
  have tree : T.Tree := by
    apply (reduced_det_iff_tree T o).mp
    have inv : M.submatrix id o.succAbove *
        (T.reducedIncidence o).map (Int.castRingHom (ZMod 2)) = 1 := by
      rw [← axis]
      ext i j
      rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_succAbove
        (fun v ↦ M i v * (T.incidence.map (Int.castRingHom (ZMod 2))) v j) o]
      simp [zero,Digraph.reducedIncidence]
    have unit := congrArg Matrix.det inv
    rw [det_mul,det_one] at unit
    intro bad
    have z : ((T.reducedIncidence o).det : ZMod 2) = 0 := by rw [bad,Int.cast_zero]
    rw [Int.cast_det] at z
    change ((T.reducedIncidence o).map (Int.castRingHom (ZMod 2))).det = 0 at z
    rw [z,mul_zero] at unit
    exact zero_ne_one unit
  refine ⟨T,P,tree,?_⟩
  rw [← read,← incidence_mul_path (T := T) (G := P) ⟨tree.1,fun _ ↦ tree.2 _ _⟩,
    Matrix.map_mul,← Matrix.mul_assoc,axis,Matrix.one_mul]

theorem realization :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode in
    ∀ {r n : ℕ} (Y : Matrix (Fin r) (Fin n) (ZMod 2)), IsPath Y ↔
      ∃ X : Finset (Bits r), Shape univ X ∧ ∀ j, link X (Y.col j) := by
  intro r n Y
  constructor
  · rintro ⟨T,P,tree,rfl⟩
    exact profiles T P tree
  · rintro ⟨X,shape,edges⟩
    exact witness Y X shape edges

end GroupOptimization.DeltaModularIP.Shared.PathCube

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset
open scoped Classical

variable {r d : ℕ}

theorem grow_sub (x y : Bits r) (d : ℕ) : grow (x-y) d = grow x d - grow y d := by
  funext i
  cases i using Fin.addCases <;> simp [grow]

theorem cut_grow (x : Bits r) (d : ℕ) : cut (grow x d) = x := by
  funext i
  exact Fin.append_left ..

theorem grow_supported (x : Bits r) (d : ℕ) : supported (old r d) (grow x d) := by
  intro i hi
  cases i using Fin.addCases with
  | left i => exact (hi (mem_image_of_mem _ (mem_univ i))).elim
  | right i => exact Fin.append_right ..

private theorem separate (i : Fin r) (k : Fin d) : i.castAdd d ≠ k.natAdd r := by
  intro h
  have eq : i.val = r + k.val := congrArg Fin.val h
  omega

theorem keep_old (x : Bits (r+d)) : keep (old r d) x = grow (cut x) d := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    have mem : i.castAdd d ∈ old r d := mem_image_of_mem _ (mem_univ i)
    simp [keep,mem,grow,cut]
  | right k =>
    have off : k.natAdd r ∉ old r d := by
      intro h
      obtain ⟨i,_,eq⟩ := mem_image.mp h
      exact separate i k eq
    simp [keep,off,grow]

private theorem grow_one (i : Fin r) (d : ℕ) :
    grow (oneBit i) d = oneBit (i.castAdd d) := by
  funext j
  cases j using Fin.addCases with
  | left j => simp [oneBit,grow]
  | right j => simp [oneBit,grow,Ne.symm (separate i j)]

theorem grow_ok :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra in
    ∀ {r d : ℕ} {X : Finset (Bits r)}, Shape univ X → ∀ v : Fin d → Bits r, (∀ i, v i ∈ X) →
      ∃ Z : Finset (Bits (r+d)), Shape univ Z ∧
        (∀ x ∈ X, grow x d ∈ Z) ∧
        (∀ i, grow (v i) d + oneBit (i.natAdd r) ∈ Z) := by
  intro r d X shape v mem
  let f := fun x : Bits r ↦ grow x d
  let g := fun i : Fin d ↦ grow (v i) d + oneBit (i.natAdd r)
  let Z := X.image f ∪ univ.image g
  have left (x) (hx : x ∈ X) : grow x d ∈ Z :=
    mem_union_left _ (mem_image_of_mem f hx)
  have right (i) : g i ∈ Z :=
    mem_union_right _ (mem_image_of_mem g (mem_univ i))
  refine ⟨Z,⟨?_,fun _ _ i hi ↦ (hi (mem_univ i)).elim,?_,?_⟩,left,right⟩
  · have zero : grow (0 : Bits r) d = 0 := by
      funext i
      cases i using Fin.addCases <;> simp [grow]
    rw [← zero]
    exact left _ shape.root
  · intro i _
    cases i using Fin.addCases with
    | left i =>
      obtain ⟨a,ha,b,hb,eq⟩ := shape.steps i (mem_univ i)
      exact ⟨_,left a ha,_,left b hb,by rw [← grow_sub,eq,grow_one]⟩
    | right i =>
      exact ⟨_,left _ (mem i),_,right i,add_sub_cancel_left ..⟩
  · have bound : Z.card ≤ X.card + (univ : Finset (Fin d)).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have size := shape.size
    simp only [card_univ,Fintype.card_fin] at bound size ⊢
    omega

end GroupOptimization.DeltaModularIP.Shared.PathCube

/-! # The attachment point forced by two links differing by one bit -/

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset

theorem common :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra in
    open scoped Classical in
    ∀ {r : ℕ} {S B : Finset (Fin r)} {X : Finset (Bits r)}, Shape S X → B ⊆ S →
      ∀ i ∈ S, i ∉ B → ∀ u ∈ X, ∀ v ∈ X, v - u = oneBit i →
      ∀ z : Bits r, supported B z → link X z → link X (z + oneBit i) →
        keep B u + z ∈ projects X B := by
  intro r S B X shape sub i hi off u hu v hv edge z supp linkZ linkI
  by_cases zero : z = 0
  · rw [zero,add_zero]
    exact mem_image_of_mem _ hu
  obtain ⟨x,hx,y,hy,xy⟩ := linkZ
  obtain ⟨a,ha,b,hb,ab⟩ := linkI
  have unit : keep B (oneBit i) = 0 := by
    rw [← keep_zero B,keep_congr]
    intro j hj
    have ne : j ≠ i := fun eq ↦ off (eq ▸ hj)
    simp [oneBit,ne]
  have uv : keep B u = keep B v := by
    rw [eq_comm,← sub_eq_zero,← keep_sub,edge,unit]
  have diff : u i ≠ v i := by
    intro eq
    have e := congrFun edge i
    simp [oneBit,eq] at e
  have read : keep B y - keep B x = z := by rw [← keep_sub,xy,keep_self supp]
  have read' : keep B b - keep B a = z := by
    rw [← keep_sub,ab,keep_add,keep_self supp,unit,add_zero]
  have nonzero : keep B x ≠ keep B y := by
    intro eq
    exact zero (by rw [← read,eq,sub_self])
  have same : x i = y i := by
    apply Eq.symm
    apply sub_eq_zero.mp
    exact (congrFun xy i).trans (supp i off)
  have changeBit : a i ≠ b i := by
    intro eq
    have e := congrFun ab i
    simp [oneBit,eq,supp i off] at e
  have aligned {p q : Bits r} (hp : p ∈ X) (hq : q ∈ X) (ne : p i ≠ q i)
      (left : keep B x = keep B p) (right : keep B y = keep B q) :
      keep B u + z ∈ projects X B := by
    by_cases hit : x i = p i
    · have other : y i ≠ q i := fun e ↦ ne (hit.symm.trans (same.trans e))
      have pos := singleFiber shape B i hi off u hu v hv y hy q hq diff uv other right
      have rev : keep B x - keep B y = z := by rw [← neg_sub,read,minus]
      rw [pos,← rev,add_sub_cancel]
      exact mem_image_of_mem _ hx
    have pos := singleFiber shape B i hi off u hu v hv x hx p hp diff uv hit left
    rw [pos,← read,add_sub_cancel]
    exact mem_image_of_mem _ hy
  rcases uniquePair (project shape B sub) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
      _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) (read.trans read'.symm) nonzero with
      ⟨left,right⟩ | ⟨left,right⟩
  · exact aligned ha hb changeBit left right
  exact aligned hb ha changeBit.symm left right

end GroupOptimization.DeltaModularIP.Shared.PathCube

/-! # Restricting to the original axes and extending over unused axes -/

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset

theorem trim_ok :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra in
    open scoped Classical in
    ∀ {r d : ℕ} {Z : Finset (Bits (r+d))}, Shape univ Z →
      Shape univ (Z.image (cut (r := r) (d := d))) := by
  intro r d Z shape
  refine ⟨mem_image.mpr ⟨0,shape.root,rfl⟩,fun _ _ i hi ↦ (hi (mem_univ i)).elim,?_,?_⟩
  · intro i _
    obtain ⟨x,hx,y,hy,step⟩ := shape.steps (i.castAdd d) (mem_univ _)
    refine ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,?_⟩
    funext j
    change (y - x) (j.castAdd d) = _
    rw [step]
    simp [oneBit]
  have projected := project shape (old r d) (subset_univ _)
  have same : cut (r := r) (d := d) ∘ keep (old r d) = cut := by
    funext x i
    have hi : i.castAdd d ∈ old r d := mem_image_of_mem _ (mem_univ i)
    simp [cut,keep,hi]
  have bound := card_image_le (s := Z.image (keep (old r d))) (f := cut (r := r) (d := d))
  rw [image_image,same] at bound
  exact (bound.trans projected.size).trans (Nat.add_le_add_right (card_image_le (f := Fin.castAdd d)) 1)

theorem extendAxes :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra in
    open scoped Classical in
    ∀ {r : ℕ} {S : Finset (Fin r)} {X : Finset (Bits r)}, Shape S X →
      ∃ Z, Shape univ Z ∧ X ⊆ Z := by
  intro r S X shape
  let Z := X ∪ (Sᶜ).image oneBit
  have sub : X ⊆ Z := subset_union_left
  refine ⟨Z,⟨sub shape.root,fun _ _ i hi ↦ (hi (mem_univ i)).elim,?_,?_⟩,sub⟩
  · intro i _
    by_cases inside : i ∈ S
    · obtain ⟨x,hx,y,hy,step⟩ := shape.steps i inside
      exact ⟨x,sub hx,y,sub hy,step⟩
    exact ⟨0,sub shape.root,oneBit i,mem_union.mpr (.inr
      (mem_image_of_mem _ (mem_compl.mpr inside))),sub_zero _⟩
  refine (card_union_le _ _).trans ((Nat.add_le_add shape.size card_image_le).trans ?_)
  rw [card_univ]
  have := card_add_card_compl S
  omega

end GroupOptimization.DeltaModularIP.Shared.PathCube

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset GroupSFM GroupSFM.Machine Stable PathTest TreePaths
open scoped Classical

private def steps {r : ℕ} (T : TreeEdges r) (i : Fin r) :
    Finset (Fin (r+1) × Fin (r+1)) :=
  {e | ∃ k, k ≠ i ∧ ((T.tail k = e.1 ∧ T.head k = e.2) ∨
    (T.tail k = e.2 ∧ T.head k = e.1))}

private theorem connected {r : ℕ} (T : TreeEdges r) (i : Fin r) (x y : Fin (r+1)) :
    CanReach (steps T i) x y ↔ T.joined {k | k ≠ i} x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ edge ih =>
      refine .trans _ _ _ ih ?_
      obtain ⟨k,ne,eq⟩ := (mem_filter.mp edge).2
      rcases eq with ⟨a,b⟩ | ⟨a,b⟩
      · exact .rel _ _ ⟨k,ne,a,b⟩
      · exact .symm _ _ (.rel _ _ ⟨k,ne,a,b⟩)
  · intro h
    suffices CanReach (steps T i) x y ∧ CanReach (steps T i) y x from this.1
    unfold CanReach
    induction h with
    | refl => exact ⟨.refl,.refl⟩
    | rel u v edge =>
      obtain ⟨k,ne,rfl,rfl⟩ := edge
      exact ⟨.single (mem_filter.mpr ⟨mem_univ _,k,ne,.inl ⟨rfl,rfl⟩⟩),
        .single (mem_filter.mpr ⟨mem_univ _,k,ne,.inr ⟨rfl,rfl⟩⟩)⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ left right =>
      exact ⟨left.1.trans right.1,right.2.trans left.2⟩

variable {Ω : Type} {E : Env Ω} {r : Ω → ℕ} {T : ∀ i, TreeEdges (r i)}
    {d : ∀ i, Fin (r i)} {x y : ∀ i, Fin (r i+1)}

private theorem adjacentCode (data : SP E (fun i ↦ .pair (points (T i).tail) (points (T i).head)))
    (row : SP E (fun i ↦ .idx (d i).val)) (first : SP E (fun i ↦ .idx (x i).val))
    (last : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide ((x i,y i) ∈ steps (T i) (d i)))) := by
  refine (data.fst.len.any (R := fun i k ↦ k ≠ d i ∧
    (((T i).tail k = x i ∧ (T i).head k = y i) ∨
      ((T i).tail k = y i ∧ (T i).head k = x i))) ?_).iff fun i ↦ by simp [steps]
  intro _ l k
  have a := (data.fst.pull l).get (i := fun i ↦ i.2) k
  have b := (data.snd.pull l).get (i := fun i ↦ i.2) k
  have u := first.pull l
  have v := last.pull l
  exact (k.eqFin (row.pull l)).neg.conj
    (((a.eqFin u).conj (b.eqFin v)).disj ((a.eqFin v).conj (b.eqFin u)))

private theorem stepsCode (data : SP E (fun i ↦ .pair (points (T i).tail) (points (T i).head)))
    (row : SP E (fun i ↦ .idx (d i).val)) :
    SP E (fun i ↦ (Numbering.fin (r i+1)).edges (steps (T i) (d i))) := by
  have count := data.fst.len.add (Run.one E)
  unfold Numbering.edges Numbering.table Numbering.fin
  refine count.vec fun _ l u ↦ ?_
  refine (count.pull l).vec fun F m v ↦ ?_
  have edge := adjacentCode (E := F) (T := fun i ↦ T i.1.1) (d := fun i ↦ d i.1.1)
    (x := fun i ↦ i.1.2) (y := fun i ↦ i.2)
    (data.pull (m.trans l)) (row.pull (m.trans l)) (u.pull m) v
  exact edge.congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

private theorem positionEntry (data : SP E (fun i ↦ .pair (points (T i).tail) (points (T i).head)))
    (row : SP E (fun i ↦ .idx (d i).val)) (vertex : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .bit (decide (position (T i) (x i) (d i) ≠ 0))) := by
  have reach := Numbering.canReachCode (L := fun i ↦ Numbering.fin (r i+1))
    (s := fun _ ↦ 0) (t := x) (stepsCode (d := d) data row) (Run.zero E) vertex
  exact reach.neg.iff fun _ ↦ by simp [position,PathHit.cuts,connected]

theorem positionCode :
    open Matrix Module Function in
    open GroupConstrainedIP Subdivision BinaryCode Polyhedra in
    ∀ {Ω : Type} {E : Env Ω} {r : Ω → ℕ} {T : ∀ i, TreeEdges (r i)},
      SP E (fun i ↦ .pair (points (T i).tail) (points (T i).head)) →
      SP E (fun i ↦ .vec (r i+1) fun j ↦ BinaryCode.vector (position (T i) j)) := by
  intro Ω E r T data
  refine (data.fst.len.add (Run.one E)).vec fun _ l v ↦ ?_
  refine (data.fst.len.pull l).vec fun F m j ↦ ?_
  exact positionEntry (E := F) (T := fun i ↦ T i.1.1) (x := fun i ↦ i.1.2)
    (d := fun i ↦ i.2) (data.pull (m.trans l)) j (v.pull m)

end GroupOptimization.DeltaModularIP.Shared.PathCube
