import GroupOptimization.DeltaModularIP.Shared.PathSlots.SlotUniform

/-! # Prescribed paths within parts and prescribed differences between parts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}

structure Plan (n k p : ℕ) where
  inner : Finset (Fin n)
  group : Fin n → Fin k
  left : Fin k → Fin p
  right : Fin k → Fin p

variable {P : Plan n k p}

def Plan.same (P : Plan n k p) (j l : Fin n) :=
  j ∉ P.inner ∧ l ∉ P.inner ∧ P.group j = P.group l

def Part (f : Fin r → Fin p) (e : Fin p) : Finset (Fin r) := {i | f i = e}

structure Draws (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p)
    (X : Finset (Bits r)) (a c : Fin n → Bits r) (f : Fin r → Fin p) : Prop where
  shape : Shape univ X
  start : ∀ j, a j ∈ X
  finish : ∀ j, c j ∈ X
  inner : ∀ j ∈ P.inner, c j - a j = D.col j ∧ ∃ e, supported (Part f e) (D.col j)
  distinct : ∀ j ∉ P.inner, P.left (P.group j) ≠ P.right (P.group j)
  crossing : ∀ j l, P.same j l →
    supported (Part f (P.left (P.group j))) (a j - a l) ∧
    supported (Part f (P.right (P.group j))) (c j - c l) ∧
    (c j - a j) - (c l - a l) = D.col j - D.col l

def possible (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :=
  ∃ X a c f, Draws D P X a c f

def solution (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p)
    (Y : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  IsPath Y ∧ (∀ j ∈ P.inner, Y.col j = D.col j) ∧
    ∀ j l, P.same j l → Y.col j - Y.col l = D.col j - D.col l

def good (F D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :=
  ∀ j l, P.group j = P.group l → (j ∈ P.inner ↔ l ∈ P.inner) ∧
    F.col j - F.col l = D.col j - D.col l

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

end

/-! # The finite search for compatible placements -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}

def tagList {n k : ℕ} (g : Fin n → Fin k) := Value.vec n fun j ↦ .idx (g j).val

def Plan.encode (P : Plan n k p) :=
  Value.pair (.pair (.mask P.inner) (tagList P.group)) (.pair (tagList P.left) (tagList P.right))

def input (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :=
  Value.pair (SignTable.source D) P.encode

def reply (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (y : Value) :=
  (¬ possible D P ∧ y = noResult) ∨
    ∃ Y, solution D P Y ∧ y = withResult (matrix Y)

def Solve (k p : ℕ) :=
  ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p),
      Runs q d e (r+n) (input D P) (reply D P)

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

end

/-! # The partition induced by the prescribed internal paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {u v : Fin r}

def adjacency (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :
    Finset (Fin r × Fin r) :=
  {e | ∃ j ∈ P.inner, D e.1 j ≠ 0 ∧ D e.2 j ≠ 0}

def block (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (u : Fin r) :
    Finset (Fin r) :=
  {v | Stable.CanReach (adjacency D P) u v}

def blocks (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :=
  univ.image (block D P)

def linked (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :=
  ∀ j ∈ P.inner, D.col j = 0 ∨ ∃ A ∈ blocks D P, supported A (D.col j)

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

end

/-! # Connected blocks of internal path supports -/

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset Matrix

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
    {u v : Fin r}

theorem mem_block : v ∈ block D P u ↔ Stable.CanReach (adjacency D P) u v := by
  simp [block]

theorem mem_adjacency : (u,v) ∈ adjacency D P ↔
    ∃ j ∈ P.inner, D u j ≠ 0 ∧ D v j ≠ 0 := by
  simp [adjacency]

theorem block_const {α : Sort*} {f : Fin r → α}
    (step : ∀ i j, (i,j) ∈ adjacency D P → f i = f j) (h : v ∈ block D P u) :
    f u = f v := by
  rw [mem_block] at h
  induction h with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (step _ _ edge)

private theorem edge_subset (edge : (u,v) ∈ adjacency D P) : block D P v ⊆ block D P u := by
  intro x hx
  exact mem_block.mpr (Relation.ReflTransGen.head edge (mem_block.mp hx))

private theorem edge_eq (edge : (u,v) ∈ adjacency D P) : block D P u = block D P v := by
  obtain ⟨j,hj,a,b⟩ := mem_adjacency.mp edge
  exact Subset.antisymm (edge_subset (mem_adjacency.mpr ⟨j,hj,b,a⟩)) (edge_subset edge)

theorem partition :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode in
    open scoped Classical in
    ∀ {r n k p : ℕ} (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p),
      (∀ i, i ∈ block D P i) ∧
      (∀ i j, j ∈ block D P i ↔ block D P i = block D P j) ∧
      (∀ A ∈ blocks D P, A.Nonempty) ∧
      (∀ A ∈ blocks D P, ∀ B ∈ blocks D P, A ≠ B → Disjoint A B) ∧
      (blocks D P).biUnion id = univ ∧ linked D P := by
  intro r n k p D P
  have self (i) : i ∈ block D P i := mem_block.mpr .refl
  have same (i j) : j ∈ block D P i ↔ block D P i = block D P j :=
    ⟨block_const (fun _ _ h ↦ edge_eq h),fun h ↦ h.symm ▸ self j⟩
  have member (i) : block D P i ∈ blocks D P := mem_image_of_mem _ (mem_univ i)
  refine ⟨self,same,?_,?_,?_,?_⟩
  · intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact ⟨i,self i⟩
  · intro A hA B hB ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    exact disjoint_left.mpr fun x hi hj ↦ ne (((same i x).mp hi).trans ((same j x).mp hj).symm)
  · exact eq_univ_of_forall fun i ↦ mem_biUnion.mpr ⟨_,member i,self i⟩
  intro j hj
  by_cases zero : D.col j = 0
  · exact Or.inl zero
  obtain ⟨i,hi⟩ := Function.ne_iff.mp zero
  refine Or.inr ⟨_,member i,?_⟩
  intro x off
  by_contra nz
  exact off (mem_block.mpr (.single (mem_adjacency.mpr ⟨j,hj,hi,nz⟩)))

theorem contained :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode in
    open scoped Classical in
    ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
      {X : Finset (Bits r)} {a c : Fin n → Bits r} {f : Fin r → Fin p},
      Draws D P X a c f → ∀ A ∈ blocks D P, ∃ e, A ⊆ Part f e := by
  intro r n k p D P X a c f draw A hA
  obtain ⟨i,_,rfl⟩ := mem_image.mp hA
  have step (u v) (edge : (u,v) ∈ adjacency D P) : f u = f v := by
    obtain ⟨j,hj,hu,hv⟩ := mem_adjacency.mp edge
    obtain ⟨e,support⟩ := (draw.inner j hj).2
    have same (x) (h : D x j ≠ 0) : f x = e :=
      (mem_filter.mp (show x ∈ Part f e from by_contra fun off ↦ h (support x off))).2
    exact (same u hu).trans (same v hv).symm
  exact ⟨f i,fun x hx ↦ mem_filter.mpr ⟨mem_univ _,(block_const step hx).symm⟩⟩

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

/-! # One trial for each possible endpoint part of a block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {A : Finset (Fin r)}
    {b : Fin r → Bool} {x : Fin r → Fin (1+(n+n)) → Bits r}

def start (j : Fin n) : Fin (1+(n+n)) := (j.castAdd n).natAdd 1
def finish (j : Fin n) : Fin (1+(n+n)) := (j.natAdd n).natAdd 1

def marks {α : Type} (o : α) (a c : Fin n → α) :=
  Fin.append (fun _ : Fin 1 ↦ o) (Fin.append a c)

def groups (P : Plan n k p) : Fin (1+(n+n)) → Fin (1+(k+k)) :=
  marks 0 (fun j ↦ if j ∈ P.inner then 0 else start (P.group j))
    (fun j ↦ if j ∈ P.inner then 0 else finish (P.group j))

def cell (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (i : Fin r) :=
  if ∀ j ∈ block D P i, i ≤ j then block D P i else ∅

def inside (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (A : Finset (Fin r)) :=
  (Matrix.of (fun j ↦ if j ∈ P.inner then keep A (D.col j) else 0))ᵀ

def changing (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (A : Finset (Fin r)) :=
  (univ.filter fun j ↦ ∃ l, P.same j l ∧ keep A (D.col j) ≠ keep A (D.col l))

def endpoint (P : Plan n k p) (b : Bool) := if b then P.right else P.left

def sends (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (A : Finset (Fin r))
    (b s : Bool) (j : Fin n) :=
  j ∉ P.inner ∧ ∃ h : (changing D P A).Nonempty,
    endpoint P s (P.group j) = endpoint P b (P.group ((changing D P A).min' h))

def shifts (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (A : Finset (Fin r))
    (b : Bool) :=
  marks (0 : Bits r) (fun j ↦ if sends D P A b false j then keep A (D.col j) else 0)
    (fun j ↦ if sends D P A b true j then keep A (D.col j) else 0)

def segment (x : Fin (1+(n+n)) → Bits r) (j : Fin n) := x (finish j) - x (start j)

def check (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (A : Finset (Fin r))
    (z : Fin (1+(n+n)) → Bits r) :=
  ∀ j l, P.same j l → segment z j - segment z l = keep A (D.col j - D.col l)

def tests (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :
    PathSlots.Task r r n (1+(n+n)) :=
  fun i b ↦ let A := cell D P i
            let z := shifts D P A b
            ⟨check D P A z,inside D P A,z⟩

def hidden (P : Plan n k p) (a c : Fin n → Bits r) :=
  marks (0 : Bits r) (fun j ↦ if j ∈ P.inner then 0 else a j)
    (fun j ↦ if j ∈ P.inner then 0 else c j)

def paint (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p)
    (x : Fin r → Fin (1+(n+n)) → Bits r) : Matrix (Fin r) (Fin n) (ZMod 2) :=
  (Matrix.of (fun j ↦ if j ∈ P.inner then D.col j else
    ∑ i, keep (cell D P i) (segment (x i) j)))ᵀ

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

end

/-! # Which endpoint moves within a block -/

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset PathCube
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {A : Finset (Fin r)} {b : Bool}
    {j l : Fin n}

private theorem projection (draw : Draws D P X a c f) (same : P.same j l)
    {e : Fin p} (sub : A ⊆ Part f e) :
    keep A (a j - a l) =
      (if P.left (P.group j) = e then keep A (D.col j - D.col l) else 0) ∧
    keep A (c j - c l) =
      (if P.right (P.group j) = e then keep A (D.col j - D.col l) else 0) := by
  obtain ⟨ha,hc,he⟩ := draw.crossing j l same
  have diff : keep A (D.col j - D.col l) = keep A (c j - c l) - keep A (a j - a l) := by
    rw [← he,← keep_sub]
    congr 1
    abel
  have separate {u : Fin p} (ne : u ≠ e) : Disjoint A (Part f u) := by
    refine disjoint_left.mpr fun i hi hu ↦ ?_
    exact ne ((mem_filter.mp hu).2.symm.trans (mem_filter.mp (sub hi)).2)
  have ne := draw.distinct j same.1
  constructor
  · split
    · rename_i left
      have off := keep_disjoint (separate (fun h ↦ ne (left.trans h.symm))) hc
      rw [diff,off,zero_sub,minus]
    exact keep_disjoint (separate (by assumption)) ha
  split
  · rename_i right
    have off := keep_disjoint (separate (fun h ↦ ne (h.trans right.symm))) ha
    rw [diff,off,sub_zero]
  exact keep_disjoint (separate (by assumption)) hc

private theorem chooseSide (draw : Draws D P X a c f) (hA : A = ∅ ∨ A ∈ blocks D P) :
    ∃ b, ∀ h : (changing D P A).Nonempty,
      A ⊆ Part f (endpoint P b (P.group ((changing D P A).min' h))) := by
  rcases hA with rfl | hA
  · exact ⟨false,fun _ ↦ empty_subset _⟩
  obtain ⟨e,sub⟩ := contained draw A hA
  by_cases h : (changing D P A).Nonempty
  · let j := (changing D P A).min' h
    obtain ⟨l,same,ne⟩ := (mem_filter.mp ((changing D P A).min'_mem h)).2
    by_cases left : P.left (P.group j) = e
    · exact ⟨false,fun _ ↦ by simpa only [endpoint,Bool.false_eq_true,ite_false,left,j] using sub⟩
    by_cases right : P.right (P.group j) = e
    · exact ⟨true,fun _ ↦ by simpa only [endpoint,ite_true,right,j] using sub⟩
    obtain ⟨ha,hc⟩ := projection draw same sub
    rw [ite_eq_right left] at ha
    rw [ite_eq_right right] at hc
    apply (ne _).elim
    rw [← sub_eq_zero,← keep_sub,← (draw.crossing _ _ same).2.2]
    rw [show (c j - a j) - (c l - a l) = (c j - c l) - (a j - a l) by abel,
      keep_sub,hc,ha,sub_zero]
  exact ⟨false,fun h' ↦ (h h').elim⟩

theorem optionDifferences (draw : Draws D P X a c f) (hA : A = ∅ ∨ A ∈ blocks D P) :
    ∃ b, ∀ j l, P.same j l →
      keep A (a j) - keep A (a l) = shifts D P A b (start j) - shifts D P A b (start l) ∧
      keep A (c j) - keep A (c l) = shifts D P A b (finish j) - shifts D P A b (finish l) := by
  obtain ⟨b,hb⟩ := chooseSide draw hA
  refine ⟨b,?_⟩
  intro j l same
  have step (s : Bool) :
      (if sends D P A b s j then keep A (D.col j) else 0) -
        (if sends D P A b s l then keep A (D.col l) else 0) =
      if sends D P A b s j then keep A (D.col j - D.col l) else 0 := by
    have iff : sends D P A b s j ↔ sends D P A b s l := by
      simp only [sends,same.1,same.2.1,same.2.2]
    simp only [iff,keep_sub]
    split <;> simp
  simp only [shifts,marks,start,finish,Fin.append_left,Fin.append_right,step,← keep_sub]
  by_cases h : (changing D P A).Nonempty
  · have eq (s : Bool) : sends D P A b s j ↔
        endpoint P s (P.group j) = endpoint P b (P.group ((changing D P A).min' h)) :=
      ⟨fun ⟨_,_,he⟩ ↦ he,fun he ↦ ⟨same.1,h,he⟩⟩
    simp only [eq]
    exact projection draw same (hb h)
  have eq : keep A (D.col j - D.col l) = 0 := by
    rw [keep_sub,sub_eq_zero]
    exact by_contra fun ne ↦ h ⟨j,mem_filter.mpr ⟨mem_univ _,l,same,ne⟩⟩
  obtain ⟨e,sub⟩ : ∃ e, A ⊆ Part f e := by
    rcases hA with rfl|mem
    · exact ⟨P.left (P.group j),empty_subset _⟩
    exact contained draw A mem
  simpa [eq] using projection draw same sub

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

/-! # The chosen option satisfies the trial and the hidden marks -/

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset PathCube
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {A : Finset (Fin r)} {b : Bool}
    {j l : Fin n}

private theorem classify (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p)
    (A : Finset (Fin r)) (a c : Fin n → Bits r) (b : Bool) (i : Fin (1+(n+n))) :
    (groups P i = 0 ∧ hidden P a c i = 0 ∧ shifts D P A b i = 0) ∨
    (∃ j ∉ P.inner, groups P i = start (P.group j) ∧ hidden P a c i = a j ∧ i = start j) ∨
    (∃ j ∉ P.inner, groups P i = finish (P.group j) ∧ hidden P a c i = c j ∧ i = finish j) := by
  cases i using Fin.addCases with
  | left i => exact Or.inl (by simp [groups,hidden,shifts,marks])
  | right i =>
    cases i using Fin.addCases with
    | left j =>
      by_cases hj : j ∈ P.inner
      · exact Or.inl (by simp [groups,hidden,shifts,marks,sends,hj])
      exact Or.inr (Or.inl ⟨j,hj,by simp [groups,hidden,marks,hj,start]⟩)
    | right j =>
      by_cases hj : j ∈ P.inner
      · exact Or.inl (by
          simp only [groups,hidden,shifts,marks,Fin.append_right]
          simp [sends,hj])
      exact Or.inr (Or.inr ⟨j,hj,by
        simp only [groups,hidden,marks,Fin.append_right]
        simp [hj,finish]⟩)

private theorem agrees_of
    (diff : ∀ j l, P.same j l →
      keep A (a j) - keep A (a l) = shifts D P A b (start j) - shifts D P A b (start l) ∧
      keep A (c j) - keep A (c l) = shifts D P A b (finish j) - shifts D P A b (finish l)) :
    PathSlots.agrees (groups P) (shifts D P A b) (keep A ∘ hidden P a c) := by
  intro u v same
  simp only [Function.comp_apply]
  rcases classify D P A a c b u with ⟨gu,hu,su⟩|⟨j,hj,gu,hu,rfl⟩|⟨j,hj,gu,hu,rfl⟩ <;>
    rcases classify D P A a c b v with ⟨gv,hv,sv⟩|⟨l,hl,gv,hv,rfl⟩|⟨l,hl,gv,hv,rfl⟩ <;>
    rw [gu,gv] at same <;> rw [hu,hv] <;>
    simp only [start,finish,Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd,Fin.val_zero] at same
  · rw [su,sv,keep_zero]
  all_goals try omega
  · exact (diff j l ⟨hj,hl,Fin.ext (by omega)⟩).1
  exact (diff j l ⟨hj,hl,Fin.ext (by omega)⟩).2

theorem options :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
      {X : Finset (Bits r)} {a c : Fin n → Bits r} {f : Fin r → Fin p},
      Draws D P X a c f → ∀ A : Finset (Fin r), (A = ∅ ∨ A ∈ blocks D P) →
        ∃ b, check D P A (shifts D P A b) ∧
          PathSlots.agrees (groups P) (shifts D P A b) (keep A ∘ hidden P a c) := by
  intro r n k p D P X a c f draw A hA
  obtain ⟨b,diff⟩ := optionDifferences draw hA
  refine ⟨b,?_,agrees_of diff⟩
  intro j l same
  obtain ⟨left,right⟩ := diff j l same
  rw [← (draw.crossing j l same).2.2,keep_sub,keep_sub,keep_sub]
  unfold segment
  calc
    _ = (shifts D P A b (finish j) - shifts D P A b (finish l)) -
        (shifts D P A b (start j) - shifts D P A b (start l)) := by abel
    _ = _ := by rw [← left,← right]; abel

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

/-! # The remaining realization problem for graphic recovery -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

/-- Each number of groups and number of parts is fixed independently
of the number of rows and the number of columns. -/
def Program : Prop := ∀ k p, Solve k p

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

end

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement.Tests

open Matrix Finset GroupSFM GroupSFM.Machine BinaryCode PathCube
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
    {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {P : ∀ i, Plan (n i) (k i) (p i)}
    {A : ∀ i, Finset (Fin (r i))} {j l : ∀ i, Fin (n i)}

theorem equal {x y : ∀ i, Bits (r i)}
    (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  have d := difference a b
  refine (d.len.all (R := fun i j ↦ ¬ (x i - y i) j ≠ 0)
    (fun _ l j ↦ ((d.pull l).get (i := fun i ↦ i.2) j).neg)).iff fun i ↦ ?_
  simp [funext_iff,sub_eq_zero]

theorem kept (data : SP E (fun i ↦ input (D i) (P i))) (mask : SP E (fun i ↦ .mask (A i)))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ vector (keep (A i) ((D i).col (j i)))) := by
  have cols := transposeCode data.fst.snd.snd data.fst.snd.fst
  have x := cols.get (i := j) idx
  refine mask.len.vec fun _ l h ↦ ?_
  refine (((mask.pull l).mem h).conj ((x.pull l).get (i := fun i ↦ i.2) h)).iff fun i ↦ ?_
  simp [keep]

theorem same (data : SP E (fun i ↦ (P i).encode))
    (a : SP E (fun i ↦ .idx (j i).val)) (b : SP E (fun i ↦ .idx (l i).val)) :
    SP E (fun i ↦ .bit (decide ((P i).same (j i) (l i)))) := by
  have ids := data.fst.snd
  exact ((data.fst.fst.mem a).neg.conj ((data.fst.fst.mem b).neg.conj
    ((ids.get (i := j) a).eqFin (ids.get (i := l) b)))).iff fun _ ↦ Iff.rfl

theorem changed (data : SP E (fun i ↦ input (D i) (P i))) (mask : SP E (fun i ↦ .mask (A i)))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (j i ∈ changing (D i) (P i) (A i)))) := by
  have first := kept data mask idx
  refine (data.fst.snd.fst.any (R := fun i l ↦ (P i).same (j i) l ∧
    keep (A i) ((D i).col (j i)) ≠ keep (A i) ((D i).col l)) ?_).iff fun i ↦ ?_
  · intro _ q l
    have second := kept (j := fun i ↦ i.2) (data.pull q) (mask.pull q) l
    exact (same (l := fun i ↦ i.2) (data.snd.pull q) (idx.pull q) l).conj
      (equal (first.pull q) second).neg
  · simp [changing]

theorem changingMask (data : SP E (fun i ↦ input (D i) (P i))) (mask : SP E (fun i ↦ .mask (A i))) :
    SP E (fun i ↦ .mask (changing (D i) (P i) (A i))) := by
  refine data.fst.snd.fst.mask fun _ q j ↦ ?_
  exact changed (j := fun i ↦ i.2) (data.pull q) (mask.pull q) j

theorem ends (b : Bool) (data : SP E (fun i ↦ (P i).encode))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (endpoint (P i) b ((P i).group (j i))).val) := by
  have id := data.fst.snd.get (i := j) idx
  cases b
  · exact data.snd.fst.get (i := fun i ↦ (P i).group (j i)) id
  · exact data.snd.snd.get (i := fun i ↦ (P i).group (j i)) id

private theorem testMin {C : ∀ i, Finset (Fin (n i))}
    (mask : SP E (fun i ↦ .mask (C i))) (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (j i ∈ C i ∧ ∀ l ∈ C i, j i ≤ l))) := by
  refine (mask.mem idx).conj (Q := fun _ _ ↦ True) ?_
  refine mask.len.all (R := fun i l ↦ l ∈ C i → j i ≤ l) fun _ q l ↦ ?_
  exact ((mask.pull q).mem l).imp ((idx.pull q).le l)

theorem send (b s : Bool) (data : SP E (fun i ↦ input (D i) (P i)))
    (mask : SP E (fun i ↦ .mask (A i))) (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (sends (D i) (P i) (A i) b s (j i)))) := by
  let C := fun i ↦ changing (D i) (P i) (A i)
  let dest := fun i t (v : Fin (n i)) ↦ endpoint (P i) t ((P i).group v)
  have active : SP E (fun i ↦ .mask (C i)) := changingMask data mask
  have target := ends s data.snd idx
  have matched : SP E (fun i ↦ .bit (decide (∃ v, (v ∈ C i ∧ ∀ l ∈ C i, v ≤ l) ∧
      dest i s (j i) = dest i b v))) := by
    refine active.len.any fun _ q v ↦ ?_
    have minimal := testMin (j := fun i ↦ i.2) (active.pull q) v
    have cand := ends b (j := fun i ↦ i.2) (data.snd.pull q) v
    exact minimal.conj ((target.pull q).eqFin cand)
  refine ((data.snd.fst.fst.mem idx).neg.conj matched).iff fun i ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨v,⟨hv,least⟩,eq⟩
    have ne : (C i).Nonempty := ⟨v,hv⟩
    have sameV : v = (C i).min' ne := le_antisymm (least _ (min'_mem _ _)) (min'_le _ _ hv)
    exact ⟨ne,sameV ▸ eq⟩
  · rintro ⟨ne,eq⟩
    exact ⟨(C i).min' ne,⟨min'_mem _ _,fun _ h ↦ min'_le _ _ h⟩,eq⟩

end GroupOptimization.DeltaModularIP.Shared.PathPlacement.Tests

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement.Tests

open Matrix Finset GroupSFM GroupSFM.Machine BinaryCode PathCube PathTest
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
    {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {P : ∀ i, Plan (n i) (k i) (p i)}
    {A : ∀ i, Finset (Fin (r i))} {j : ∀ i, Fin (n i)}

private theorem marksCode {U : Ω → Type} (enc : ∀ i, U i → Value)
    (o : ∀ i, U i) (a c : ∀ i, Fin (n i) → U i)
    (base : SP E (fun i ↦ enc i (o i)))
    (left : SP E (fun i ↦ .vec (n i) fun j ↦ enc i (a i j)))
    (right : SP E (fun i ↦ .vec (n i) fun j ↦ enc i (c i j))) :
    SP E (fun i ↦ .vec (1+(n i+n i)) fun j ↦ enc i (marks (o i) (a i) (c i) j)) := by
  have pair := Run.concat (U := U) (encode := enc) (x := a) (y := c) left right
  exact Run.concat (U := U) (encode := enc) (x := fun i (_ : Fin 1) ↦ o i)
    (y := fun i ↦ Fin.append (a i) (c i)) ((Run.one E).vec fun _ l _ ↦ base.pull l) pair

theorem startIdx (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (start (j i)).val) :=
  (Run.one E).add idx

theorem finishIdx (size : SP E (fun i ↦ .idx (n i)))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (finish (j i)).val) :=
  (Run.one E).add (size.add idx)

theorem groupsCode (plan : SP E (fun i ↦ (P i).encode)) :
    SP E (fun i ↦ points (groups (P i))) := by
  refine marksCode (U := fun i ↦ Fin (1+(k i+k i))) (fun _ j ↦ .idx j.val)
    (fun _ ↦ 0) (fun i j ↦ if j ∈ (P i).inner then 0 else start ((P i).group j))
    (fun i j ↦ if j ∈ (P i).inner then 0 else finish ((P i).group j))
    (Run.zero E) ?_ ?_
  · refine plan.fst.fst.len.vec fun F l j ↦ ?_
    have grp := (plan.fst.snd.pull l).get (i := fun i ↦ i.2) j
    have val := startIdx (E := F) (j := fun i ↦ (P i.1).group i.2) grp
    refine (((plan.fst.fst.pull l).mem j).ite (Run.zero F) val).congr fun i ↦ ?_
    split <;> rfl
  · refine plan.fst.fst.len.vec fun F l j ↦ ?_
    have grp := (plan.fst.snd.pull l).get (i := fun i ↦ i.2) j
    have val := finishIdx (E := F) (j := fun i ↦ (P i.1).group i.2) (plan.snd.fst.len.pull l) grp
    refine (((plan.fst.fst.pull l).mem j).ite (Run.zero F) val).congr fun i ↦ ?_
    split <;> rfl

private theorem zeroCode (mask : SP E (fun i ↦ .mask (A i))) :
    SP E (fun i ↦ vector (0 : Bits (r i))) := by
  refine mask.len.vec fun F _ _ ↦ ?_
  exact (Run.no F).congr fun _ ↦ by simp

private theorem filterCode (data : SP E (fun i ↦ input (D i) (P i)))
    (mask : SP E (fun i ↦ .mask (A i))) (R : ∀ i, Fin (n i) → Prop)
    [∀ i j, Decidable (R i j)]
    (test : SP E (fun i ↦ .vec (n i) fun j ↦ .bit (decide (R i j)))) :
    SP E (fun i ↦ matrix (Matrix.of fun j ↦
      if R i j then keep (A i) ((D i).col j) else 0)) := by
  refine test.len.vec fun _ l j ↦ ?_
  have x := kept (j := fun i ↦ i.2) (data.pull l) (mask.pull l) j
  refine (((test.pull l).get (i := fun i ↦ i.2) j).ite x ((zeroCode mask).pull l)).congr
    fun i ↦ ?_
  change _ = vector (if R i.1 i.2 then keep (A i.1) ((D i.1).col i.2) else 0)
  split <;> rfl

theorem insideCode (data : SP E (fun i ↦ input (D i) (P i)))
    (mask : SP E (fun i ↦ .mask (A i))) :
    SP E (fun i ↦ matrix (inside (D i) (P i) (A i))) :=
  transposeCode (filterCode data mask (fun i j ↦ j ∈ (P i).inner) data.snd.fst.fst) mask.len

theorem shiftsCode (b : Bool) (data : SP E (fun i ↦ input (D i) (P i)))
    (mask : SP E (fun i ↦ .mask (A i))) :
    SP E (fun i ↦ matrix (Matrix.of (shifts (D i) (P i) (A i) b))) := by
  let side := fun (s : Bool) i j ↦ if sends (D i) (P i) (A i) b s j
    then keep (A i) ((D i).col j) else 0
  have vals (s) : SP E (fun i ↦ matrix (Matrix.of (side s i))) := by
    refine filterCode data mask (fun i j ↦ sends (D i) (P i) (A i) b s j) ?_
    refine data.fst.snd.fst.vec fun _ l j ↦ ?_
    exact send b s (j := fun i ↦ i.2) (data.pull l) (mask.pull l) j
  exact marksCode (U := fun i ↦ Bits (r i)) (fun _ ↦ vector) (fun _ ↦ 0)
    (side false) (side true) (zeroCode mask) (vals false) (vals true)

end GroupOptimization.DeltaModularIP.Shared.PathPlacement.Tests

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Matrix Finset GroupSFM GroupSFM.Machine BinaryCode PathCube
open scoped Classical

namespace Tests

variable {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
    {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {P : ∀ i, Plan (n i) (k i) (p i)}
    {A : ∀ i, Finset (Fin (r i))} {j l : ∀ i, Fin (n i)}
    {z : ∀ i, Fin (1+(n i+n i)) → Bits (r i)}

theorem segmentCode (size : SP E (fun i ↦ .idx (n i)))
    (vals : SP E (fun i ↦ matrix (Matrix.of (z i)))) (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ vector (segment (z i) (j i))) :=
  difference (vals.get (i := fun i ↦ finish (j i)) (finishIdx size idx))
    (vals.get (i := fun i ↦ start (j i)) (startIdx idx))

private theorem compare (src : SP E (fun i ↦ input (D i) (P i)))
    (mask : SP E (fun i ↦ .mask (A i))) (vals : SP E (fun i ↦ matrix (Matrix.of (z i))))
    (a : SP E (fun i ↦ .idx (j i).val)) (b : SP E (fun i ↦ .idx (l i).val)) :
    SP E (fun i ↦ .bit (decide ((P i).same (j i) (l i) →
      segment (z i) (j i) - segment (z i) (l i) =
        keep (A i) ((D i).col (j i) - (D i).col (l i))))) := by
  have size := src.fst.snd.fst
  have left := difference (segmentCode size vals a) (segmentCode size vals b)
  have right := difference (kept src mask a) (kept src mask b)
  exact ((same src.snd a b).imp (equal left right)).iff fun _ ↦ by rw [keep_sub]

theorem checkCode (src : SP E (fun i ↦ input (D i) (P i)))
    (mask : SP E (fun i ↦ .mask (A i))) (vals : SP E (fun i ↦ matrix (Matrix.of (z i)))) :
    SP E (fun i ↦ .bit (decide (check (D i) (P i) (A i) (z i)))) := by
  have size := src.fst.snd.fst
  refine (size.all (R := fun i j ↦ ∀ l, (P i).same j l → segment (z i) j - segment (z i) l =
    keep (A i) ((D i).col j - (D i).col l)) ?_).iff fun _ ↦ Iff.rfl
  intro _ u j
  refine (size.pull u).all fun F v l ↦ ?_
  exact compare (E := F) (j := fun i ↦ i.1.2) (l := fun i ↦ i.2)
    (src.pull (v.trans u)) (mask.pull (v.trans u)) (vals.pull (v.trans u)) (j.pull v) l

theorem batch (b : Bool) (src : SP E (fun i ↦ input (D i) (P i)))
    (masks : SP E (fun i ↦ .vec (r i) fun j ↦ .mask (cell (D i) (P i) j))) :
    SP E (fun i ↦ PathSlots.data (tests (D i) (P i)) b) := by
  refine masks.len.vec fun _ u j ↦ ?_
  have mask := (masks.pull u).get (i := fun i ↦ i.2) j
  have data := src.pull u
  have shifts := shiftsCode b data mask
  exact (checkCode data mask shifts).both ((insideCode data mask).both shifts)

end Tests

theorem testsCode_of (cells : (
    open Module Function in
    open GroupConstrainedIP PathTest in
    ∀ {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
      {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {P : ∀ i, Plan (n i) (k i) (p i)},
      SP E (fun i ↦ input (D i) (P i)) →
      SP E (fun i ↦ .vec (r i) fun j ↦ .mask (cell (D i) (P i) j)))) :
    open Module Function in
    open GroupConstrainedIP PathTest in
    ∀ {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
      {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {P : ∀ i, Plan (n i) (k i) (p i)},
      SP E (fun i ↦ input (D i) (P i)) →
      SP E (fun i ↦ PathSlots.input (groups (P i)) (tests (D i) (P i))) := by
  intro Ω E r n k p D P data
  have masks := cells data
  have tasks := (Tests.batch false data masks).both (Tests.batch true data masks)
  exact data.fst.fst.both ((masks.len.both data.fst.snd.fst).both
    ((Tests.groupsCode data.snd).both tasks))

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

/-! # A single row index for each nonempty block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

theorem cells :
    ∀ {r n k p : ℕ} (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p),
      (∀ i, cell D P i = ∅ ∨ cell D P i ∈ blocks D P) ∧
      (∀ i j, i ≠ j → Disjoint (cell D P i) (cell D P j)) ∧
      univ.biUnion (cell D P) = univ ∧
      (∀ A ∈ blocks D P, ∃ i, cell D P i = A) ∧
      ∀ z : Bits r, ∑ i, keep (cell D P i) z = z := by
  intro r n k p D P
  obtain ⟨self,same,nonempty,_,_,_⟩ := partition D P
  have dis (i j) (ne : i ≠ j) : Disjoint (cell D P i) (cell D P j) := by
    refine disjoint_left.mpr fun a hi hj ↦ ?_
    unfold cell at hi hj
    split at hi
    · rename_i mi
      split at hj
      · rename_i mj
        have eq := ((same i a).mp hi).trans ((same j a).mp hj).symm
        exact ne (le_antisymm (mi _ ((same i j).mpr eq)) (mj _ ((same j i).mpr eq.symm)))
      simp at hj
    simp at hi
  have onto (A) (h : A ∈ blocks D P) : ∃ i, cell D P i = A := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    let i := (block D P j).min' (nonempty _ h)
    have eq : block D P i = block D P j :=
      ((same _ _).mp (min'_mem _ _)).symm
    refine ⟨i,?_⟩
    rw [cell,eq,ite_eq_left (fun _ ha ↦ min'_le _ _ ha)]
  have covered (i) : ∃ j, i ∈ cell D P j := by
    obtain ⟨j,hj⟩ := onto _ (mem_image_of_mem (block D P) (mem_univ i))
    exact ⟨j,by rw [hj]; exact self i⟩
  refine ⟨?_,dis,eq_univ_of_forall (fun i ↦ ?_),onto,?_⟩
  · intro i
    unfold cell
    split
    · exact Or.inr (mem_image_of_mem _ (mem_univ i))
    exact Or.inl rfl
  · obtain ⟨j,hj⟩ := covered i
    exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
  intro z
  funext i
  obtain ⟨j,hj⟩ := covered i
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (mem_univ _)]
  · simp [keep,hj]
  intro a _ ne
  simp [keep,disjoint_left.mp (dis j a ne.symm) hj]

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

end

/-! # All axes in one inner block have the same exterior position -/

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset PathCube
open scoped Classical

theorem face :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
      {X : Finset (Bits r)} {a c : Fin n → Bits r} {f : Fin r → Fin p},
      Draws D P X a c f → ∀ A ∈ blocks D P, ∀ B : Finset (Fin r), Disjoint A B →
      ∃ z, atFace X A B z := by
  intro r n k p D P X a c f draw A hA B dis
  obtain ⟨u,_,rfl⟩ := mem_image.mp hA
  choose x hx y hy edge using fun i ↦ draw.shape.steps i (mem_univ i)
  have mem {i} (h : Stable.CanReach (adjacency D P) u i) : i ∈ block D P u :=
    mem_filter.mpr ⟨mem_univ _,h⟩
  have via {j} (hj : j ∈ P.inner) {i} (hi : Stable.CanReach (adjacency D P) u i)
      (nz : D i j ≠ 0) : keep B (x i) = keep B (a j) := by
    have off := disjoint_left.mp dis (mem hi)
    have value := (draw.inner j hj).1
    refine singleFiber draw.shape B i (mem_univ _) off _ (hx i) _ (hy i)
      _ (draw.start j) _ (draw.finish j) ?_ ?_ ?_ ?_
    · intro eq
      have e := congrFun (edge i) i
      simp [oneBit,eq] at e
    · apply keep_congr.mpr
      intro l hl
      have ne : l ≠ i := fun e ↦ off (e ▸ hl)
      apply Eq.symm
      apply sub_eq_zero.mp
      simpa [oneBit,ne] using congrFun (edge i) l
    · intro eq
      apply nz
      change D.col j i = _
      rw [← value,Pi.sub_apply,eq,sub_self]
    apply keep_congr.mpr
    intro l hl
    by_contra diff
    have ne : D l j ≠ 0 := by
      change D.col j l ≠ _
      rw [← value,Pi.sub_apply]
      exact sub_ne_zero.mpr (Ne.symm diff)
    have adj : (i,l) ∈ adjacency D P := mem_filter.mpr ⟨mem_univ _,j,hj,nz,ne⟩
    exact disjoint_left.mp dis (mem (hi.tail adj)) hl
  refine ⟨keep B (x u),fun i hi ↦ ⟨_,hx i,_,hy i,edge i,?_⟩⟩
  have reach : Stable.CanReach (adjacency D P) u i := (mem_filter.mp hi).2
  clear hi
  induction reach with
  | refl => rfl
  | tail prev step ih =>
    obtain ⟨j,hj,left,right⟩ := (mem_filter.mp step).2
    exact (via hj (prev.tail step) right).trans ((via hj prev left).symm.trans ih)

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset GroupSFM GroupSFM.Machine Stable
open scoped Classical

theorem blockCode :
    open Matrix Module Function in
    open GroupConstrainedIP PathCube PathTest BinaryCode in
    ∀ {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
      {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
      {P : ∀ i, Plan (n i) (k i) (p i)},
      SP E (fun i ↦ input (D i) (P i)) →
      SP E (fun i ↦ .vec (r i) fun j ↦ .mask (block (D i) (P i) j)) := by
  intro Ω E r n k p D P data
  have mat := data.fst.snd.snd
  have inner := data.snd.fst.fst
  have edges : SP E (fun i ↦ (Numbering.fin (r i)).edges (adjacency (D i) (P i))) := by
    unfold Numbering.edges Numbering.table Numbering.fin
    refine mat.len.vec fun _ l u ↦ ?_
    have first := (mat.pull l).get (i := fun i ↦ i.2) u
    refine (mat.len.pull l).vec fun _ m v ↦ ?_
    have last := (mat.pull (m.trans l)).get (i := fun i ↦ i.2) v
    have mask := inner.pull (m.trans l)
    refine (mask.len.any (R := fun (i : Steps (fun u : Steps r ↦ r u.1)) j ↦ j ∈ (P i.1.1).inner ∧
      D i.1.1 i.1.2 j ≠ 0 ∧ D i.1.1 i.2 j ≠ 0) ?_).congr fun i ↦ ?_
    · intro _ t j
      have a := (first.pull (t.trans m)).get (i := fun i ↦ i.2) j
      have b := (last.pull t).get (i := fun i ↦ i.2) j
      exact ((mask.pull t).mem j).conj (a.conj b)
    · exact congrArg Value.bit (decide_eq_decide.mpr (by simp [adjacency]))
  refine mat.len.vec fun _ l u ↦ ?_
  refine (mat.len.pull l).mask fun F m v ↦ ?_
  have reach := Numbering.canReachCode (E := F)
    (L := fun i ↦ Numbering.fin (r i.1.1))
    (D := fun i ↦ adjacency (D i.1.1) (P i.1.1))
    (s := fun i ↦ i.1.2) (t := fun i ↦ i.2)
    (edges.pull (m.trans l)) (u.pull m) v
  exact reach.iff fun _ ↦ by simp [block]

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

/-! # The cost of a placement with prescribed differences -/

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Matrix Module BinaryCode
open scoped Classical

private theorem row_cost {r n : ℕ} (F Y : Matrix (Fin r) (Fin n) (ZMod 2)) :
    Binary.codimSum (space F) (space Y) ≤ 2 * (F - Y).rank := by
  have mem (M : Matrix (Fin r) (Fin n) (ZMod 2)) (i : Fin r) :
      M.row i ∈ space M := Submodule.subset_span ⟨i,rfl⟩
  have first : space F ≤ space Y ⊔ space (F - Y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have eq : F.row i = Y.row i + (F - Y).row i := by
      change _ = Y.row i + (F.row i - Y.row i)
      abel
    rw [eq]
    exact Submodule.mem_sup.mpr ⟨_,mem Y i,_,mem (F - Y) i,rfl⟩
  have second : space Y ≤ space F ⊔ space (F - Y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have eq : Y.row i = F.row i - (F - Y).row i := by
      change _ = F.row i - (F.row i - Y.row i)
      abel
    rw [eq]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (mem F i))
      (Submodule.mem_sup_right (mem (F - Y) i))
  have := Submodule.finrank_mono (sup_le first (le_sup_left : space Y ≤ space Y ⊔ space (F - Y)))
  have := Submodule.finrank_mono (sup_le (le_sup_left : space F ≤ space F ⊔ space (F - Y)) second)
  have := Binary.codimSum_add_twice_finrank_inf (space F) (space Y)
  have := Submodule.finrank_sup_add_finrank_inf_eq (space F) (space Y)
  have := Submodule.finrank_sup_add_finrank_inf_eq (space F) (space (F - Y))
  have := Submodule.finrank_sup_add_finrank_inf_eq (space Y) (space (F - Y))
  rw [rank_eq_finrank_span_row]
  change _ ≤ 2 * finrank (ZMod 2) (space (F - Y))
  omega

theorem error_ok :
    open Finset Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest in
    ∀ {r n k p : ℕ} (F D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p),
      good F D P → ∀ Y, solution D P Y →
        (F - Y).rank ≤ k ∧ Binary.codimSum (space F) (space Y) ≤ 2*k := by
  intro r n k p F D P ok Y sol
  have same (j l) (group : P.group j = P.group l) : (F - Y).col j = (F - Y).col l := by
    obtain ⟨iff', eq⟩ := ok j l group
    have eq' : Y.col j - Y.col l = D.col j - D.col l := by
      by_cases inner : j ∈ P.inner
      · rw [sol.2.1 j inner,sol.2.1 l (iff'.mp inner)]
      exact sol.2.2 j l ⟨inner,mt iff'.mpr inner,group⟩
    change F.col j - Y.col j = F.col l - Y.col l
    calc
      _ = (F.col j - F.col l) - (Y.col j - Y.col l) + (F.col l - Y.col l) := by abel
      _ = _ := by rw [eq,eq',sub_self,zero_add]
  have bound : (F - Y).rank ≤ k := by
    rw [rank_eq_finrank_span_cols]
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans ?_
    choose rep eq using fun v : ↥(Set.range (F - Y).col) ↦
      (show ∃ j, (F - Y).col j = v.val from v.property)
    have inj : Function.Injective (P.group ∘ rep) := by
      intro v w h
      apply Subtype.ext
      rw [← eq v, ← eq w]
      exact same _ _ h
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  exact ⟨bound, (row_cost F Y).trans (Nat.mul_le_mul_left 2 bound)⟩

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

/-! # Assembling a path matrix from accepted cell trials -/

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset Matrix PathCube
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}

private theorem rooted_projection {X : Finset (Bits r)} (tree : Shape univ X)
    (A : Finset (Fin r)) {o : Bits r} (ho : o ∈ X) :
    ∃ Y, Shape A Y ∧ (∀ m ∈ X, keep A m - keep A o ∈ Y) ∧
      ∀ v, link X v → link Y (keep A v) := by
  let W := X.image (keep A)
  let Y := W.image (fun u ↦ u - keep A o)
  have h : Shape A W := PathCube.project tree A (subset_univ _)
  have shifted {v} (l : link W v) : link Y v := by
    obtain ⟨a,ha,c,hc,e⟩ := l
    exact ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hc,by rw [sub_sub_sub_cancel_right,e]⟩
  have mem (m) (hm : m ∈ X) : keep A m - keep A o ∈ Y :=
    mem_image_of_mem _ (mem_image_of_mem _ hm)
  refine ⟨Y,⟨?_,?_,fun i hi ↦ shifted (h.steps i hi),card_image_le.trans h.size⟩,mem,
    fun _ hv ↦ shifted (link_project hv A)⟩
  · simpa only [sub_self] using mem o ho
  intro w hw i hi
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  simp [h.bounds u hu i hi,keep,hi]

private theorem checked_segments {A : Finset (Fin r)} {z u : Fin (1+(n+n)) → Bits r}
    (allowed : check D P A z) (agree : PathSlots.agrees (groups P) z u)
    (j l : Fin n) (same : P.same j l) :
    segment u j - segment u l = keep A (D.col j - D.col l) := by
  have s : groups P (start j) = groups P (start l) := by
    simp only [groups,marks,start,Fin.append_right,Fin.append_left,
      ite_eq_right same.1,ite_eq_right same.2.1,same.2.2]
  have f : groups P (finish j) = groups P (finish l) := by
    simp only [groups,marks,finish,Fin.append_right,ite_eq_right same.1,
      ite_eq_right same.2.1,same.2.2]
  rw [← allowed j l same]
  unfold segment
  rw [sub_sub_sub_comm,agree _ _ f,agree _ _ s,sub_sub_sub_comm]

theorem assemble_of (cells : (
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {r n k p : ℕ} (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p),
      (∀ i, cell D P i = ∅ ∨ cell D P i ∈ blocks D P) ∧
      (∀ i j, i ≠ j → Disjoint (cell D P i) (cell D P j)) ∧
      univ.biUnion (cell D P) = univ ∧
      (∀ A ∈ blocks D P, ∃ i, cell D P i = A) ∧
      ∀ z : Bits r, ∑ i, keep (cell D P i) z = z)) :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
      {b : Fin r → Bool} {x : Fin r → Fin (1+(n+n)) → Bits r},
      PathSlots.accepts (groups P) (tests D P) b x → solution D P (paint D P x) := by
  intro r n k p D P b x accepted
  let C := cell D P
  let y := fun i m ↦ keep (C i) (x i m) - keep (C i) (x i 0)
  have localData (i : Fin r) : ∃ Y, Shape (C i) Y ∧ (∀ m, y i m ∈ Y) ∧
      ∀ j ∈ P.inner, supported (C i) (D.col j) → link Y (D.col j) := by
    obtain ⟨X,sh,links,marks⟩ := (accepted.1 i).2.2
    obtain ⟨Y,shY,mem,keepLink⟩ := rooted_projection sh (C i) (marks 0)
    refine ⟨Y,shY,fun m ↦ mem _ (marks m),fun j hj sup ↦ ?_⟩
    have l := links j
    change link X (if j ∈ P.inner then keep (C i) (D.col j) else 0) at l
    rw [ite_eq_left hj,keep_self sup] at l
    simpa only [keep_self sup] using keepLink _ l
  choose Y shape member inner using localData
  have compatible : PathMarks.compatible univ y := by
    intro i hi j hj ne
    obtain ⟨a,c,ac⟩ := accepted.2 i hi j hj ne
    exact ⟨keep (C i) a - keep (C i) (x i 0),keep (C j) c - keep (C j) (x j 0),
      fun m ↦ (ac m).imp (fun h ↦ by simp only [y,h]) (fun h ↦ by simp only [y,h])⟩
  obtain ⟨_,dis,whole,each,total⟩ := cells D P
  obtain ⟨Z,shapeZ,links,positions⟩ := PathMarks.join_ok univ C Y y 0
    (fun i _ j _ ↦ dis i j) (fun i _ ↦ shape i) (fun i _ ↦ member i)
    (fun _ _ ↦ sub_self _) compatible
  rw [show univ.biUnion C = univ from whole] at shapeZ
  have inn (j) (hj : j ∈ P.inner) : (paint D P x).col j = D.col j := by
    change (if j ∈ P.inner then D.col j else ∑ i, keep (C i) (segment (x i) j)) = _
    rw [ite_eq_left hj]
  have out (j) (hj : j ∉ P.inner) :
      (paint D P x).col j = ∑ i, keep (C i) (segment (x i) j) := by
    change (if j ∈ P.inner then D.col j else ∑ i, keep (C i) (segment (x i) j)) = _
    rw [ite_eq_right hj]
  refine ⟨(PathCube.realization _).mpr ⟨Z,shapeZ,?_⟩,inn,?_⟩
  · intro j
    by_cases hj : j ∈ P.inner
    · rw [inn j hj]
      obtain ⟨_,_,_,_,_,linked⟩ := partition D P
      rcases linked j hj with eq | ⟨A,hA,sup⟩
      · rw [eq]
        exact link_zero ⟨_,shapeZ.root⟩
      obtain ⟨i,rfl⟩ := each A hA
      exact links i (mem_univ _) _ (inner i j hj sup)
    rw [out j hj]
    refine ⟨_,positions (start j),_,positions (finish j),?_⟩
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by simp only [y,sub_sub_sub_cancel_right,segment,keep_sub]
  intro j l same
  rw [out j same.1,out l same.2.1,← sum_sub_distrib]
  refine (sum_congr rfl ?_).trans (total _)
  intro i _
  have chk : check D P (C i) (shifts D P (C i) (b i)) := (accepted.1 i).1
  rw [← keep_sub,checked_segments chk (accepted.1 i).2.1 j l same]
  exact keep_twice (Subset.refl _) _

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

/-! # Computing the assembled binary path matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

theorem cellsCode :
    ∀ {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
      {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {P : ∀ i, Plan (n i) (k i) (p i)},
      SP E (fun i ↦ input (D i) (P i)) →
      SP E (fun i ↦ .vec (r i) fun j ↦ .mask (cell (D i) (P i) j)) := by
  intro Ω E r n k p D P arg
  have masks := blockCode arg
  refine masks.len.vec fun _ l i ↦ ?_
  have current := (masks.pull l).get (i := fun i ↦ i.2) i
  have least := current.len.all (R := fun (u : Steps r) j ↦
    j ∈ block (D u.1) (P u.1) u.2 → u.2 ≤ j) (by
    intro _ t j
    exact ((current.pull t).mem j).imp (((i.pull t).le j).iff fun _ ↦ Iff.rfl))
  refine current.len.mask fun _ t j ↦ ?_
  refine ((least.pull t).conj ((current.pull t).mem j)).iff fun w ↦ ?_
  unfold cell
  split
  · rename_i h
    exact ⟨And.right,fun hj ↦ ⟨h,hj⟩⟩
  · rename_i h
    exact ⟨fun z ↦ (h z.1).elim,fun z ↦ (notMem_empty _ z).elim⟩

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {A : Finset (Fin r)}
    {b : Fin r → Bool} {x : Fin r → Fin (1+(n+n)) → Bits r}

theorem sum_bit (i : Fin r) (z : Fin r → Bits r) :
    (∑ j, keep (cell D P j) (z j)) i ≠ 0 ↔ ∃ j, i ∈ cell D P j ∧ z j i ≠ 0 := by
  obtain ⟨_,dis,cov,_⟩ := cells D P
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp
    (show i ∈ univ.biUnion (cell D P) by rw [cov]; exact mem_univ _)
  have uniq (a) (ha : i ∈ cell D P a) : a = j := by
    by_contra ne
    exact disjoint_left.mp (dis _ _ ne) ha hj
  rw [Finset.sum_apply,sum_eq_single_of_mem j (mem_univ _)]
  · simp only [keep,hj,↓reduceIte]
    refine ⟨fun h ↦ ⟨j,hj,h⟩,?_⟩
    rintro ⟨a,ha,h⟩
    rwa [← uniq a ha]
  intro a _ ne
  simp [keep,mt (uniq a) ne]

section

variable {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
    {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {P : ∀ i, Plan (n i) (k i) (p i)}
    {x : ∀ i, Fin (r i) → Fin (1+(n i+n i)) → Bits (r i)} {u : ∀ i, Fin (r i)} {j : ∀ i, Fin (n i)}

private theorem externalCode (src : SP E (fun i ↦ input (D i) (P i)))
    (pos : SP E (fun i ↦ PathSlots.positions (x i)))
    (row : SP E (fun i ↦ .idx (u i).val)) (col : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide ((∑ a, keep (cell (D i) (P i) a) (segment (x i a) (j i)))
      (u i) ≠ 0))) := by
  have masks := cellsCode src
  refine (masks.len.any (R := fun i a ↦ u i ∈ cell (D i) (P i) a ∧
    segment (x i a) (j i) (u i) ≠ 0) ?_).iff fun _ ↦ (sum_bit ..).symm
  intro F t a
  have seq := (pos.pull t).get (i := fun i ↦ i.2) a
  have left := seq.get (i := fun i ↦ start (j i.1)) ((Run.one F).add (col.pull t))
  have right := seq.get (i := fun i ↦ finish (j i.1))
    ((Run.one F).add ((src.fst.snd.fst.pull t).add (col.pull t)))
  exact (((masks.pull t).get (i := fun i ↦ i.2) a).mem (i := fun i ↦ u i.1) (row.pull t)).conj
    ((difference right left).get (i := fun i ↦ u i.1) (row.pull t))

theorem paintCode :
    ∀ {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
      {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {P : ∀ i, Plan (n i) (k i) (p i)}
      {x : ∀ i, Fin (r i) → Fin (1+(n i+n i)) → Bits (r i)},
      SP E (fun i ↦ input (D i) (P i)) → SP E (fun i ↦ PathSlots.positions (x i)) →
      SP E (fun i ↦ BinaryCode.matrix (paint (D i) (P i) (x i))) := by
  intro Ω E r n k p D P x src pos
  have mat := src.fst.snd.snd
  refine mat.len.vec fun _ t u ↦ ?_
  have old := (mat.pull t).get (i := fun i ↦ i.2) u
  refine old.len.vec fun F l j ↦ ?_
  have bit := externalCode (E := F) (u := fun i ↦ i.1.2) (j := fun i ↦ i.2)
    (src.pull (l.trans t)) (pos.pull (l.trans t)) (u.pull l) j
  have inside := (src.snd.fst.fst.pull (l.trans t)).mem j
  refine (inside.ite ((old.pull l).get (i := fun i ↦ i.2) j) bit).congr fun i ↦ ?_
  simp only [paint,Matrix.of_apply,transpose_apply]
  split <;> rfl

end

end GroupOptimization.DeltaModularIP.Shared.PathPlacement

end
