import GroupOptimization.DeltaModularIP.Shared.PathCube.PathAttach

/-! # A path test with prescribed differences from several unknown base vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathBundle

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra PathCube
open scoped Classical

variable {r n m d : ℕ} {U : Matrix (Fin r) (Fin n) (ZMod 2)}
    {Z : Matrix (Fin r) (Fin m) (ZMod 2)} {c : Fin m → Fin d}
    {v : Fin d → Bits r} {X : Finset (Bits r)}

structure Places (U : Matrix (Fin r) (Fin n) (ZMod 2)) (Z : Matrix (Fin r) (Fin m) (ZMod 2))
    (c : Fin m → Fin d) (v : Fin d → Bits r) (X : Finset (Bits r)) : Prop where
  shape : Shape univ X
  paths : ∀ j, link X (U.col j)
  base : ∀ i, v i ∈ X
  offset : ∀ j, v (c j) + Z.col j ∈ X

def valid (U : Matrix (Fin r) (Fin n) (ZMod 2)) (Z : Matrix (Fin r) (Fin m) (ZMod 2))
    (c : Fin m → Fin d) := ∃ v X, Places U Z c v X

def combined (U : Matrix (Fin r) (Fin n) (ZMod 2)) (Z : Matrix (Fin r) (Fin m) (ZMod 2))
    (c : Fin m → Fin d) : Matrix (Fin (r+d)) (Fin (n+(m+m))) (ZMod 2) :=
  (Matrix.of (Fin.append (fun j ↦ grow (U.col j) d) (Fin.append (fun j ↦ grow (Z.col j) d)
    (fun j ↦ grow (Z.col j) d + oneBit ((c j).natAdd r)))))ᵀ

def anchors (r d : ℕ) (T : TreeEdges (r+d)) (i : Fin d) : Bits r :=
  cut (position T (T.tail (i.natAdd r)))

end GroupOptimization.DeltaModularIP.Shared.PathBundle

end

/-! # Computing several unknown base vertices in a path representation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathBundle

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra PathCube
open scoped Classical

variable {r n m d : ℕ} {U : Matrix (Fin r) (Fin n) (ZMod 2)}
    {Z : Matrix (Fin r) (Fin m) (ZMod 2)} {c : Fin m → Fin d}
    {v : Fin d → Bits r} {X : Finset (Bits r)}

def input (U : Matrix (Fin r) (Fin n) (ZMod 2)) (Z : Matrix (Fin r) (Fin m) (ZMod 2))
    (c : Fin m → Fin d) :=
  Value.pair (SignTable.source U)
    (.pair (.pair (.idx m) (.idx d)) (.pair (BinaryCode.matrix Z) (points c)))

def reply (U : Matrix (Fin r) (Fin n) (ZMod 2)) (Z : Matrix (Fin r) (Fin m) (ZMod 2))
    (c : Fin m → Fin d) (y : Value) :=
  (¬ PathBundle.valid U Z c ∧ y = noResult) ∨
    ∃ v X, Places U Z c v X ∧ y = withResult (BinaryCode.matrix (Matrix.of v))

end GroupOptimization.DeltaModularIP.Shared.PathBundle

end

/-! # Recovering the common endpoints from the extra tree edges -/

namespace GroupOptimization.DeltaModularIP.Shared.PathBundle

open Finset PathCube

theorem decode :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra in
    open scoped Classical in
    ∀ {r n m d : ℕ} (U : Matrix (Fin r) (Fin n) (ZMod 2))
      (Z : Matrix (Fin r) (Fin m) (ZMod 2)) (c : Fin m → Fin d)
      (T : TreeEdges (r+d)) (P : ColumnPairs (r+d) (n+(m+m))),
      T.Tree → (pathMatrix T P).map (Int.castRingHom (ZMod 2)) = combined U Z c →
      ∃ X, Places U Z c (anchors r d T) X := by
  intro r n m d U Z c T P tree eq
  obtain ⟨shape,edges,cols⟩ := positions T P tree
  rw [eq] at cols
  have mem (v) : position T v ∈ nodes T := mem_image_of_mem _ (mem_univ v)
  have links (j) : link (nodes T) ((combined U Z c).col j) :=
    ⟨_,mem _,_,mem _,cols j⟩
  change ∀ j, link (nodes T) (Fin.append (fun j ↦ grow (U.col j) d)
    (Fin.append (fun j ↦ grow (Z.col j) d)
      (fun j ↦ grow (Z.col j) d + oneBit ((c j).natAdd r))) j) at links
  refine ⟨(nodes T).image (cut (r := r) (d := d)),trim_ok shape,?_,?_,?_⟩
  · intro j
    have h := links (j.castAdd (m+m))
    rw [Fin.append_left] at h
    obtain ⟨x,hx,y,hy,hxy⟩ := h
    refine ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,?_⟩
    change cut (r := r) (d := d) (y-x) = _
    rw [hxy,cut_grow]
  · exact fun i ↦ mem_image_of_mem _ (mem (T.tail (i.natAdd r)))
  intro j
  have first := links ((j.castAdd m).natAdd n)
  have second := links ((j.natAdd m).natAdd n)
  rw [Fin.append_right,Fin.append_left] at first
  rw [Fin.append_right,Fin.append_right] at second
  have off : (c j).natAdd r ∉ old r d := by
    intro h
    obtain ⟨i,_,bad⟩ := mem_image.mp h
    have e : i.val = r + (c j).val := congrArg Fin.val bad
    omega
  have atBase := common shape (subset_univ (old r d)) _ (mem_univ _) off
    _ (mem _) _ (mem _) (edges _) _ (grow_supported (Z.col j) d) first second
  obtain ⟨x,hx,proj⟩ := mem_image.mp atBase
  refine mem_image.mpr ⟨x,hx,?_⟩
  rw [keep_old,keep_old] at proj
  have h := congrArg (cut (r := r) (d := d)) proj
  rw [cut_grow] at h
  rw [h,anchors]
  change cut (r := r) (d := d) (grow _ d) + cut (r := r) (d := d) (grow _ d) = _
  rw [cut_grow,cut_grow]

end GroupOptimization.DeltaModularIP.Shared.PathBundle

namespace GroupOptimization.DeltaModularIP.Shared.PathBundle

open Matrix GroupSFM GroupSFM.Machine PathCube BinaryCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n m d : Ω → ℕ}

private theorem appendCode {x : ∀ i, Bits (r i)} {y : ∀ i, Bits (d i)}
    (hx : SP E (fun i ↦ vector (x i))) (hy : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ vector (Fin.append (x i) (y i))) :=
  Run.concat (U := fun _ ↦ ZMod 2) (encode := fun _ z ↦ .bit (decide (z ≠ 0)))
    (x := x) (y := y) hx hy

private theorem joinCode {x : ∀ i, Fin (n i) → Bits (r i)}
    {y : ∀ i, Fin (m i) → Bits (r i)}
    (hx : SP E (fun i ↦ matrix (Matrix.of (x i))))
    (hy : SP E (fun i ↦ matrix (Matrix.of (y i)))) :
    SP E (fun i ↦ matrix (Matrix.of (Fin.append (x i) (y i)))) :=
  Run.concat (U := fun i ↦ Bits (r i)) (encode := fun _ ↦ BinaryCode.vector)
    (x := x) (y := y) hx hy

private theorem growCode {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    (a : SP E (fun i ↦ matrix (A i)ᵀ)) (width : SP E (fun i ↦ .idx (d i))) :
    SP E (fun i ↦ matrix (Matrix.of fun j ↦ grow ((A i).col j) (d i))) := by
  have zero : SP E (fun i ↦ vector (0 : Bits (d i))) := by
    refine width.vec fun D _ _ ↦ ?_
    exact (Run.no D).congr fun _ ↦ by simp
  refine a.len.vec fun D l j ↦ ?_
  exact appendCode (E := D) (x := fun i ↦ (A i.1).col i.2)
    (y := fun i ↦ (0 : Bits (d i.1))) ((a.pull l).get (i := fun i ↦ i.2) j) (zero.pull l)

private theorem one_append {r d : ℕ} (x : Bits r) (j : Fin d) :
    Fin.append x (oneBit j) = grow x d + oneBit (j.natAdd r) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    have ne : i.castAdd d ≠ j.natAdd r := by
      intro eq
      have : i.val = r + j.val := congrArg Fin.val eq
      omega
    simp [grow,oneBit,ne]
  | right i => simp [grow,oneBit]

private theorem addCode {x : ∀ i, Bits (r i)} {j : ∀ i, Fin (d i)}
    (hx : SP E (fun i ↦ vector (x i))) (width : SP E (fun i ↦ .idx (d i)))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ vector (grow (x i) (d i) + oneBit ((j i).natAdd (r i)))) := by
  have unit : SP E (fun i ↦ vector (oneBit (j i))) := by
    refine width.vec fun _ l k ↦ ?_
    exact (k.eqFin (idx.pull l)).iff fun _ ↦ by simp [oneBit]
  exact (appendCode hx unit).congr fun i ↦ congrArg BinaryCode.vector (one_append _ _)

theorem combineCode :
    open Finset Module Function in
    open GroupConstrainedIP Subdivision PathTest TreePaths Polyhedra in
    ∀ {Ω : Type} {E : Env Ω} {r n m d : Ω → ℕ}
      {U : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
      {Z : ∀ i, Matrix (Fin (r i)) (Fin (m i)) (ZMod 2)}
      {c : ∀ i, Fin (m i) → Fin (d i)},
      SP E (fun i ↦ input (U i) (Z i) (c i)) →
      SP E (fun i ↦ SignTable.source (combined (U i) (Z i) (c i))) := by
  intro Ω E r n m d U Z c data
  have cols := data.fst.snd.fst
  have extra := data.snd.fst.fst
  have width := data.snd.fst.snd
  have u := transposeCode data.fst.snd.snd cols
  have z := transposeCode data.snd.snd.fst extra
  have third : SP E (fun i ↦ matrix (Matrix.of fun j ↦
      grow ((Z i).col j) (d i) + oneBit ((c i j).natAdd (r i)))) := by
    refine extra.vec fun D l j ↦ ?_
    exact addCode (E := D) (x := fun i ↦ (Z i.1).col i.2) (j := fun i ↦ c i.1 i.2)
      ((z.pull l).get (i := fun i ↦ i.2) j) (width.pull l)
      ((data.snd.snd.snd.pull l).get (i := fun i ↦ i.2) j)
  have all := joinCode (growCode u width) (joinCode (growCode z width) third)
  exact data.fst.fst.both ((cols.add (extra.add extra)).both
    (transposeCode all (data.fst.snd.snd.len.add width)))

end GroupOptimization.DeltaModularIP.Shared.PathBundle

/-! # Realizing several offsets at each prescribed base by a new leaf -/

namespace GroupOptimization.DeltaModularIP.Shared.PathBundle

open Matrix PathCube

theorem witness :
    open Finset Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra in
    open scoped Classical in
    ∀ {r n m d : ℕ} (U : Matrix (Fin r) (Fin n) (ZMod 2))
      (Z : Matrix (Fin r) (Fin m) (ZMod 2)) (c : Fin m → Fin d),
      valid U Z c → IsPath (combined U Z c) := by
  rintro r n m d U Z c ⟨v,X,place⟩
  obtain ⟨Y,shape,old,leaf⟩ := grow_ok place.shape v place.base
  refine (realization _).mpr ⟨Y,shape,fun j ↦ ?_⟩
  have offset (l : Fin m) :
      grow (v (c l) + Z.col l) d - grow (v (c l)) d = grow (Z.col l) d := by
    rw [← grow_sub,add_sub_cancel_left]
  change link Y (Fin.append (fun l ↦ grow (U.col l) d) (Fin.append (fun l ↦ grow (Z.col l) d)
    (fun l ↦ grow (Z.col l) d + oneBit ((c l).natAdd r))) j)
  cases j using Fin.addCases with
  | left j =>
    obtain ⟨x,hx,y,hy,eq⟩ := place.paths j
    rw [Fin.append_left]
    exact ⟨_,old x hx,_,old y hy,by rw [← grow_sub,eq]⟩
  | right l =>
    rw [Fin.append_right]
    cases l using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact ⟨_,old _ (place.base (c j)),_,old _ (place.offset j),offset j⟩
    | right j =>
      rw [Fin.append_right]
      refine ⟨_,leaf (c j),_,old _ (place.offset j),?_⟩
      rw [← sub_sub,offset]
      funext i
      simp [sub_eq_add_neg,CharTwo.neg_eq]

end GroupOptimization.DeltaModularIP.Shared.PathBundle

/-! # Reading the old coordinates at the tails of the added edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathBundle

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra PathCube
open scoped Classical

theorem anchorsCode :
    ∀ {Ω : Type} {E : Env Ω} {r d : Ω → ℕ} {T : ∀ i, TreeEdges (r i+d i)},
      SP E (fun i ↦ .idx (r i)) → SP E (fun i ↦ .idx (d i)) →
      SP E (fun i ↦ .pair (points (T i).tail) (points (T i).head)) →
      SP E (fun i ↦ BinaryCode.matrix (Matrix.of (anchors (r i) (d i) (T i)))) := by
  intro Ω E r d T rows extra data
  have all := positionCode (T := T) data
  refine extra.vec fun _ l j ↦ ?_
  have t := (data.fst.pull l).get (i := fun i ↦ i.2.natAdd (r i.1)) ((rows.pull l).add j)
  have v := (all.pull l).get (i := fun i ↦ (T i.1).tail (i.2.natAdd (r i.1))) t
  refine (rows.pull l).vec fun _ m k ↦ ?_
  exact (v.pull m).get (i := fun i ↦ i.2.castAdd (d i.1.1)) k

end GroupOptimization.DeltaModularIP.Shared.PathBundle

end

/-! # Recognizing simultaneous positions by adding one new edge per base -/

