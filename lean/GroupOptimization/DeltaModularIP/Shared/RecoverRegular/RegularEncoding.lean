import GroupOptimization.DeltaModularIP.Shared.PathSize.Properties
import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin

/-! # Replacing one side of a cut by its boundary readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}
variable {F : Box n p} {R : Space (Sᶜ.card + p)}

def keepOn (S : Finset (Fin n)) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun := PathCube.keep S
  map_add' x y := by ext i; simp [PathCube.keep]; split <;> simp
  map_smul' a x := by ext i; simp [PathCube.keep]

def signal (S : Finset (Fin n)) (F : Box n p) := F.vecMulLinear.comp (keepOn S)

def portsMap (S : Finset (Fin n)) (F : Box n p) (j : Fin p) :=
  (LinearMap.proj j).comp (signal S F)

def send (S : Finset (Fin n)) (F : Box n p) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (Sᶜ.card + p) → ZMod 2) where
  toFun x := Fin.append (x ∘ Sᶜ.orderEmbOfFin rfl) (signal S F x)
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  map_smul' a x := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

def allowedWords (U : Space n) (S : Finset (Fin n)) :=
  (upper U S).comap (keepOn S)

def expand (U : Space n) (S : Finset (Fin n)) (F : Box n p) (R : Space (Sᶜ.card + p)) :=
  allowedWords U S ⊓ R.comap (send S F)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Computing a compressed presentation and its expansion relation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset GroupSFM GroupSFM.Machine BinaryCode Binary
open scoped Classical

variable {n p k : ℕ}

namespace RelationMatrix

def pairMaps (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin p → ZMod 2))
    (g : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (p+k) → ZMod 2) where
  toFun x := Fin.append (f x) (g x)
  map_add' x y := by
    funext i
    cases i using Fin.addCases <;> simp
  map_smul' a x := by
    funext i
    cases i using Fin.addCases <;> simp

def transform (A : Mat n) (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin p → ZMod 2)) : Mat p :=
  table (Matrix.of fun i ↦ f (A i))

def domainRows (A : Mat n) (S : Finset (Fin n)) : Mat n :=
  combine (up A S) (up 1 Sᶜ)

end RelationMatrix

open RelationMatrix

def forward (A : Mat n) (S : Finset (Fin n)) (F : Box n p) : Mat (Sᶜ.card+p) :=
  transform A (send S F)

def graphLink (A : Mat n) (S : Finset (Fin n)) (F : Box n p) : Mat (n+(Sᶜ.card+p)) :=
  transform (domainRows A S) (pairMaps LinearMap.id (send S F))

def extended (A : Mat n) (S : Finset (Fin n)) (F : Box n p) : Mat (n+p) :=
  transform A (pairMaps (keepOn S) (signal S F))

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # The spaces represented by the compression matrices -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open BinaryCode Binary RelationMatrix Replication
open scoped Classical

variable {n p : ℕ}

theorem RelationMatrix.space_transform (A : Mat n)
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin p → ZMod 2)) :
    space (transform A f) = (space A).map f := by
  rw [transform,(sweep _).2,space,space,Submodule.map_span,← Set.range_comp]
  rfl

theorem forward_ok :
    open Finset GroupSFM GroupSFM.Machine in
    ∀ {n p : ℕ} (A : Mat n) (S : Finset (Fin n)) (F : Box n p),
      space (forward A S F) = (space A).map (send S F) := fun A S F ↦ space_transform A (send S F)

theorem RelationMatrix.space_domain (A : Mat n) (S : Finset (Fin n)) :
    space (domainRows A S) = allowedWords (space A) S := by
  rw [domainRows,combine_ok,(shoreMatrices _ _).1,(shoreMatrices _ _).1]
  ext x
  rw [Submodule.mem_sup,allowedWords,Submodule.mem_comap]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨u,_,rfl⟩ := mem_upper.mp hb
    have eq : keepOn S (a + PathCube.keep Sᶜ u) = a := by
      have zero := (shores (space A) S).1 a ha
      funext j
      change PathCube.keep S (a + PathCube.keep Sᶜ u) j = a j
      by_cases hj : j ∈ S
      · simp [PathCube.keep,hj]
      simp [PathCube.keep,hj,zero j hj]
    exact eq.symm ▸ ha
  intro hx
  have one : x ∈ space (1 : Mat n) := (mem_space_iff _ _).mpr ⟨x,Matrix.vecMul_one _⟩
  refine ⟨_,hx,_,mem_upper.mpr ⟨x,one,rfl⟩,?_⟩
  change PathCube.keep S x + PathCube.keep Sᶜ x = x
  funext j
  by_cases hj : j ∈ S <;> simp [PathCube.keep,hj]

theorem graphLink_ok :
    open Finset GroupSFM GroupSFM.Machine in
    ∀ {n p : ℕ} (A : Mat n) (S : Finset (Fin n)) (F : Box n p)
      (x : Fin n → ZMod 2) (y : Fin (Sᶜ.card + p) → ZMod 2),
      link (graphLink A S F) x y ↔ x ∈ allowedWords (space A) S ∧ send S F x = y := by
  intro n p A S F x y
  rw [link,graphLink,space_transform,space_domain,Submodule.mem_map]
  constructor
  · rintro ⟨u,hu,eq⟩
    change Fin.append u (send S F u) = Fin.append x y at eq
    have first : u = x := funext fun j ↦ by
      simpa using congrFun eq (j.castAdd (Sᶜ.card+p))
    subst u
    exact ⟨hu,funext fun j ↦ by simpa using congrFun eq (j.natAdd n)⟩
  rintro ⟨hx,rfl⟩
  exact ⟨_,hx,rfl⟩

private theorem dropZeros (U : Space n) (S : Finset (Fin n)) (F : Box n p) :
    ∃ f : (↥S ⊕ Fin p) → Fin (n+p),
      copies (U.map (pairMaps (keepOn S) (signal S F))) f =
        U.map (marking S (portsMap S F)) := by
  let f : (↥S ⊕ Fin p) → Fin (n+p) :=
    Sum.elim (fun i : ↥S ↦ i.val.castAdd p) (Fin.natAdd n)
  refine ⟨f,?_⟩
  rw [copies,← Submodule.map_comp]
  apply congrArg (Submodule.map · U)
  apply LinearMap.ext
  intro x
  funext j
  change Fin.append (PathCube.keep S x) (signal S F x) (f j) =
    Sum.elim (fun i : ↥S ↦ x i.val) (fun i ↦ signal S F x i) j
  cases j with
  | inl i => exact (Fin.append_left ..).trans (ite_eq_left i.property)
  | inr i => exact Fin.append_right ..

private theorem addZeros (U : Space n) (S : Finset (Fin n)) (F : Box n p) :
    ∃ f : Fin (n+p) → ((↥S ⊕ Fin p) ⊕ Unit),
      copies (directSum (U.map (marking S (portsMap S F))) ⊥) f =
        U.map (pairMaps (keepOn S) (signal S F)) := by
  let f : Fin (n+p) → ((↥S ⊕ Fin p) ⊕ Unit) := Fin.append
    (fun i : Fin n ↦ if h : i ∈ S then Sum.inl (Sum.inl ⟨i,h⟩) else Sum.inr ())
    (fun j : Fin p ↦ Sum.inl (Sum.inr j))
  have readEq (v : ((↥S ⊕ Fin p) ⊕ Unit) → ZMod 2) (x : Fin n → ZMod 2)
      (hx : marking S (portsMap S F) x = v ∘ Sum.inl) (hz : v (.inr ()) = 0) :
      read (ZMod 2) f v = pairMaps (keepOn S) (signal S F) x := by
    funext j
    change v (f j) = Fin.append (PathCube.keep S x) (signal S F x) j
    cases j using Fin.addCases with
    | left i =>
      simp only [f,Fin.append_left]
      by_cases h : i ∈ S
      · rw [dite_eq_left h]
        exact (congrFun hx (.inl ⟨i,h⟩)).symm.trans (ite_eq_left h).symm
      rw [dite_eq_right h]
      exact hz.trans (ite_eq_right h).symm
    | right i =>
      simp only [f,Fin.append_right]
      exact (congrFun hx (.inr i)).symm
  refine ⟨f,?_⟩
  ext y
  rw [mem_copies]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨⟨x,hu,hx⟩,hz⟩ := mem_directSum.mp hv
    rw [Submodule.mem_bot] at hz
    exact ⟨x,hu,(readEq v x hx (congrFun hz ())).symm⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨Sum.elim (marking S (portsMap S F) x) 0,
    mem_directSum.mpr ⟨⟨x,hx,rfl⟩,(⊥ : Submodule (ZMod 2) (Unit → ZMod 2)).zero_mem⟩,
    readEq _ x rfl rfl⟩

theorem extended_ok :
    open Finset GroupSFM GroupSFM.Machine in
    ∀ {n p : ℕ} (A : Mat n) (S : Finset (Fin n)) (F : Box n p),
      Regular (space (extended A S F)) ↔ Regular ((space A).map (marking S (portsMap S F))) := by
  intro n p A S F
  rw [extended,space_transform]
  constructor
  · intro h
    obtain ⟨f,eq⟩ := dropZeros (space A) S F
    rw [← eq]
    exact regular f h
  intro h
  obtain ⟨f,eq⟩ := addZeros (space A) S F
  rw [← eq]
  exact regular f (h.directSum regular_bot)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Computing the presentation and the expansion relation row by row -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open GroupSFM GroupSFM.Machine BinaryCode RelationMatrix
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n p : Ω → ℕ}
    {S : ∀ i, Finset (Fin (n i))} {F : ∀ i, Box (n i) (p i)}
    {x : ∀ i, Fin (n i) → ZMod 2} {y : ∀ i, Fin (p i) → ZMod 2}

private theorem appendCode (hx : SP E (fun i ↦ vector (x i)))
    (hy : SP E (fun i ↦ vector (y i))) : SP E (fun i ↦ vector (Fin.append (x i) (y i))) :=
  Run.concat (U := fun _ ↦ ZMod 2) (encode := fun _ z ↦ .bit (decide (z ≠ 0)))
    (x := x) (y := y) hx hy

private theorem outsideCode (mask : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .mask (S i)ᶜ) :=
  mask.len.mask fun _ l j ↦ ((mask.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm

private theorem keepCode (mask : SP E (fun i ↦ .mask (S i)))
    (hx : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ vector (keepOn (S i) (x i))) := by
  refine mask.len.vec fun _ l j ↦ ?_
  have bit := (hx.pull l).get (i := fun i ↦ i.2) j
  refine (((mask.pull l).mem j).conj bit).iff fun i ↦ ?_
  simp [keepOn,PathCube.keep]

private theorem sendCode (mask : SP E (fun i ↦ .mask (S i)))
    (cols : SP E (fun i ↦ .idx (p i))) (mat : SP E (fun i ↦ matrix (F i)))
    (hx : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ vector (send (S i) (F i) (x i))) := by
  have comp := outsideCode mask
  have ids := comp.orderedIndices (r := fun i ↦ (S i)ᶜ.card) fun _ ↦ rfl
  have rest : SP E (fun i ↦ vector (x i ∘ (S i)ᶜ.orderEmbOfFin rfl)) := by
    refine comp.card.vec fun _ l j ↦ ?_
    have idx := (ids.pull l).get (i := fun i ↦ i.2) j
    exact (hx.pull l).get (i := fun i ↦ (S i.1)ᶜ.orderEmbOfFin rfl i.2) idx
  exact appendCode rest (imageCode mat cols (keepCode mask hx))

theorem forwardCode :
    open Finset Binary in
    ∀ {Ω : Type} {E : Env Ω} {n p : Ω → ℕ} {A : ∀ i, Mat (n i)}
      {S : ∀ i, Finset (Fin (n i))} {F : ∀ i, Box (n i) (p i)},
      SP E (fun i ↦ SignTable.source (A i)) → SP E (fun i ↦ .mask (S i)) →
      SP E (fun i ↦ .idx (p i)) → SP E (fun i ↦ matrix (F i)) →
      SP E (fun i ↦ matrix (forward (A i) (S i) (F i))) := by
  intro Ω E n p A S F arg mask cols mat
  refine tableCode (A := fun i ↦ Matrix.of fun j ↦ send (S i) (F i) (A i j))
    ((outsideCode mask).card.add cols) ?_
  refine arg.snd.fst.vec fun _ l j ↦ ?_
  exact sendCode (mask.pull l) (cols.pull l) (mat.pull l)
    ((arg.snd.snd.pull l).get (i := fun i ↦ i.2) j)

theorem graphLinkCode :
    open Finset Binary in
    ∀ {Ω : Type} {E : Env Ω} {n p : Ω → ℕ} {A : ∀ i, Mat (n i)}
      {S : ∀ i, Finset (Fin (n i))} {F : ∀ i, Box (n i) (p i)},
      SP E (fun i ↦ SignTable.source (A i)) → SP E (fun i ↦ .mask (S i)) →
      SP E (fun i ↦ .idx (p i)) → SP E (fun i ↦ matrix (F i)) →
      SP E (fun i ↦ matrix (graphLink (A i) (S i) (F i))) := by
  intro Ω E n p A S F arg mask cols mat
  have dim := arg.snd.fst
  have domain := combineCode (shoreCode arg.snd.snd mask).1
    (shoreCode (identityCode dim) (outsideCode mask)).1
  refine tableCode (A := fun i ↦ Matrix.of fun j ↦
    pairMaps LinearMap.id (send (S i) (F i)) (domainRows (A i) (S i) j))
    (dim.add ((outsideCode mask).card.add cols)) ?_
  refine dim.vec fun _ l j ↦ ?_
  have row := (domain.pull l).get (i := fun i ↦ i.2) j
  exact appendCode row (sendCode (mask.pull l) (cols.pull l) (mat.pull l) row)

theorem extendedCode :
    open Finset Binary in
    ∀ {Ω : Type} {E : Env Ω} {n p : Ω → ℕ} {A : ∀ i, Mat (n i)}
      {S : ∀ i, Finset (Fin (n i))} {F : ∀ i, Box (n i) (p i)},
      SP E (fun i ↦ SignTable.source (A i)) → SP E (fun i ↦ .mask (S i)) →
      SP E (fun i ↦ .idx (p i)) → SP E (fun i ↦ matrix (F i)) →
      SP E (fun i ↦ matrix (extended (A i) (S i) (F i))) := by
  intro Ω E n p A S F arg mask cols mat
  refine tableCode (A := fun i ↦ Matrix.of fun j ↦
    pairMaps (keepOn (S i)) (signal (S i) (F i)) (A i j)) (arg.snd.fst.add cols) ?_
  refine arg.snd.fst.vec fun _ l j ↦ ?_
  have row := keepCode (mask.pull l) ((arg.snd.snd.pull l).get (i := fun i ↦ i.2) j)
  exact appendCode row (imageCode (mat.pull l) (cols.pull l) row)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Iterating compressions without accumulating errors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n : ℕ}

def saved (U : Space n) (h : ℕ) (D : Mat n) :=
  close U h D ∧ Covers 3 U (space D)

def lifts {n p : ℕ} (U : Space n) (b : ℕ) (B : Mat p) (M : Mat (n+p)) :=
  (regularCost U ≤ b → regularCost (space B) ≤ b) ∧
  ∀ (h : ℕ) (D : Mat p), saved (space B) h D → saved U h (back (n := n) M D)

def restored (U : Space n) (b h : ℕ) (v : Value) :=
  (¬ regularCost U ≤ b+1 ∧ v = noResult) ∨
    ∃ D, saved U (4*terminal (b+1) h) D ∧ v = withResult (matrix D)

def hop (U : Space n) (b h : ℕ) (y : Value) :=
  (∃ v, restored U b h v ∧ y = .pair (.bit true) v) ∨
  ∃ p < n, ∃ (B : Mat p) (M : Mat (n+p)), lifts U (b+1) B M ∧
    y = .pair (.bit false) (.pair (SignTable.source B) (matrix M))

def Hop (b h : ℕ) := ∃ (q : ICode) (d e : ℕ), ∀ {n : ℕ} (A : Mat n),
  Runs q d e n (SignTable.source A) (hop (space A) b h)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Reading the original labels after matching boundary ports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Binary Replication Matrix
open scoped Classical

variable {n p : ℕ} {U : Space n} {S : Finset (Fin n)} {F : Box n p}
    {R : Space (Sᶜ.card+p)}

private theorem relation {F : Box n 3} (ports : Ports U S F)
    (x : Fin n → ZMod 2) (hx : x ∈ U) :
    signal S F x 2 = signal S F x 0 + signal S F x 1 :=
  ((ports.image (signal S F x)).mp ⟨keepOn S x,mem_upper.mpr ⟨x,hx,rfl⟩,rfl⟩) rfl

private theorem triangle {F : Box n 3} (ports : Ports U S F) :
    Triangle (U.map (marking S (portsMap S F))) Sum.inr := by
  refine ⟨Sum.inr_injective,?_⟩
  intro x y z
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl,rfl,rfl⟩
    exact relation ports w hw
  intro h
  have hp : parity ![x,y,z] := by
    intro h3
    exact h
  obtain ⟨v,hv,eq⟩ := (ports.image ![x,y,z]).mpr hp
  obtain ⟨w,hw,rfl⟩ := mem_upper.mp hv
  refine ⟨_,⟨w,hw,rfl⟩,congrFun eq 0,congrFun eq 1,congrFun eq 2⟩

private theorem joined (low : order U S ≤ 2) (ports : Ports U S F)
    (left : Regular (U.map (marking S (portsMap S F)))) (right : Regular R)
    (cov : Covers 3 (U.map (send S F)) R) :
    Regular (matching (U.map (marking S (portsMap S F))) R Sum.inr (Fin.natAdd Sᶜ.card)) := by
  have count : p = 0 ∨ p = 1 ∨ p = 3 := by
    rw [ports.count]
    interval_cases order U S <;> decide
  rcases count with rfl | rfl | rfl
  · convert left.directSum right using 1
    ext x
    simp [mem_matching]
  · convert left.matching_edge right (Sum.inr 0) (Fin.natAdd Sᶜ.card 0) using 1
    ext x
    simp [mem_matching,Fin.forall_fin_one]
  apply left.matching_triangle_of_covers right cov (triangle ports)
  rintro _ ⟨x,hx,rfl⟩
  simpa only [send,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right] using relation ports x hx

private def label (S : Finset (Fin n)) (p : ℕ) (i : Fin n) :
    (↥S ⊕ Fin p) ⊕ Fin (Sᶜ.card+p) :=
  if h : i ∈ S then .inl (.inl ⟨i,h⟩)
  else .inr (((Sᶜ.orderIsoOfFin rfl).symm ⟨i,Finset.mem_compl.mpr h⟩).castAdd p)

private theorem label_left (i : ↥S) :
    label S p i = .inl (.inl i) := dite_eq_left i.property

private theorem label_right (i : Fin Sᶜ.card) :
    label S p (Sᶜ.orderEmbOfFin rfl i) = .inr (i.castAdd p) := by
  let e := Sᶜ.orderIsoOfFin rfl
  change label S p (e i).val = _
  rw [label,dite_eq_right (Finset.mem_compl.mp (e i).property)]
  exact congrArg (fun k : Fin Sᶜ.card ↦ Sum.inr (k.castAdd p)) (e.symm_apply_apply i)

private theorem readJoined (U : Space n) (S : Finset (Fin n)) (F : Box n p)
    (R : Space (Sᶜ.card+p)) :
    expand U S F R = copies
      (matching (U.map (marking S (portsMap S F))) R Sum.inr (Fin.natAdd Sᶜ.card)) (label S p) := by
  ext x
  rw [mem_copies]
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := mem_upper.mp (show keepOn S x ∈ upper U S from hx.1)
    have sig : signal S F y = signal S F x :=
      congrArg F.vecMulLinear eq.symm
    refine ⟨Sum.elim (marking S (portsMap S F) y) (send S F x),
      mem_matching_elim.mpr ⟨⟨y,hy,rfl⟩,hx.2,?_⟩,?_⟩
    · intro j
      change signal S F y j = Fin.append _ _ (Fin.natAdd _ j)
      rw [Fin.append_right,sig]
    funext i
    rw [read_apply]
    by_cases hi : i ∈ S
    · rw [label,dite_eq_left hi]
      change y i = x i
      simpa [keepOn,PathCube.keep,hi] using congrFun eq.symm i
    obtain ⟨j,hj⟩ := (Sᶜ.orderIsoOfFin rfl).surjective ⟨i,Finset.mem_compl.mpr hi⟩
    have e : Sᶜ.orderEmbOfFin rfl j = i := congrArg Subtype.val hj
    rw [← e,label_right]
    exact Fin.append_left ..
  rintro ⟨v,hv,rfl⟩
  obtain ⟨pair,matchP⟩ := mem_matching.mp hv
  obtain ⟨⟨y,hy,eq⟩,right⟩ := mem_directSum.mp pair
  let z := read (ZMod 2) (label S p) v
  have kept : keepOn S z = keepOn S y := by
    funext i
    change (if i ∈ S then z i else 0) = (if i ∈ S then y i else 0)
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi,ite_eq_left hi]
      change v (label S p (⟨i,hi⟩ : ↥S)) = y i
      rw [label_left]
      exact (congrFun eq (.inl ⟨i,hi⟩)).symm
    rw [ite_eq_right hi,ite_eq_right hi]
  have sent : send S F z = v ∘ Sum.inr := by
    funext i
    change Fin.append (z ∘ Sᶜ.orderEmbOfFin rfl) (signal S F z) i = v (.inr i)
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left,Function.comp_apply]
      exact congrArg v (label_right j)
    rw [Fin.append_right,show signal S F z = signal S F y from congrArg F.vecMulLinear kept]
    exact (congrFun eq (.inr j)).trans (matchP j)
  refine ⟨mem_upper.mpr ⟨y,hy,kept⟩,?_⟩
  change send S F z ∈ R
  rwa [sent]

theorem expandRegular :
    ∀ {n p : ℕ} {U : Space n} {S : Finset (Fin n)} {F : Box n p} {R : Space (Sᶜ.card+p)},
      order U S ≤ 2 → Ports U S F → Regular (U.map (marking S (portsMap S F))) →
      Regular R → Covers 3 (U.map (send S F)) R → Regular (expand U S F R) := by
  intro n p U S F R low ports left right cov
  rw [readJoined]
  exact Replication.regular _ (joined low ports left right cov)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Carrying sparse equations through a boundary compression

On the projected shore, an equation of the original space reads at most
one boundary coordinate. Its other terms keep their original labels.
-/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Binary BinaryCode Finset Matrix
open scoped Classical

variable {n p : ℕ} {U : Space n} {S T : Finset (Fin n)} {F : Box n p}
    {f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2}

private theorem portShape (low : order U S ≤ 2) (ports : Ports U S F) :
    Device.Shape ((upper U S).map F.vecMulLinear) Set.univ := by
  have count : p ≤ 1 ∨ p = 3 := by
    rw [ports.count]
    interval_cases order U S <;> decide
  rcases count with small | rfl
  · exact .inl fun i _ j _ ↦ Fin.ext (by omega)
  refine .inr ⟨id,Function.injective_id,Set.range_id,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have even : (x ᵥ* F) 2 = (x ᵥ* F) 0 + (x ᵥ* F) 1 :=
    ((ports.image _).mp ⟨x,hx,rfl⟩) rfl
  change (x ᵥ* F) 0 + (x ᵥ* F) 1 + (x ᵥ* F) 2 = 0
  rw [even,CharTwo.add_self_eq_zero]

private theorem portRead (low : order U S ≤ 2) (ports : Ports U S F)
    (valid : U ≤ LinearMap.ker f) :
    (∀ x ∈ upper U S, f x = 0) ∨
      ∃ j : Fin p, ∀ x ∈ upper U S, f x = F.vecMulLinear x j := by
  have kill (x) (hx : x ∈ upper U S)
      (zero : ∀ j ∈ (Set.univ : Set (Fin p)), F.vecMulLinear x j = 0) : f x = 0 := by
    have mem := (ports.kernel x hx).mp (funext fun j ↦ zero j (Set.mem_univ j))
    exact LinearMap.mem_ker.mp (valid (mem_lower.mp mem).1)
  exact (Device.oneReading _ _ _ f (portShape low ports) kill).imp_right
    fun ⟨j,_,eq⟩ ↦ ⟨j,eq⟩

private theorem interior (low : order U S ≤ 2) (ports : Ports U S F)
    (valid : U ≤ LinearMap.ker f) (support : ∀ x, (∀ a ∈ T, x a = 0) → f x = 0) :
    ∃ L : Finset (Fin (Sᶜ.card + p)), L.card ≤ (T ∩ S).card ∧
      ∀ x ∈ allowedWords U S, (∀ i ∈ L, send S F x i = 0) → f (keepOn S x) = 0 := by
  by_cases hit : (T ∩ S).Nonempty
  · rcases portRead low ports valid with vanish | ⟨j,eq⟩
    · exact ⟨∅,by simp,fun x hx _ ↦ vanish (keepOn S x) hx⟩
    refine ⟨{j.natAdd Sᶜ.card},by rw [card_singleton]; exact card_pos.mpr hit,?_⟩
    intro x hx zero
    rw [eq (keepOn S x) hx]
    simpa only [send,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right,signal,LinearMap.comp_apply] using
      zero (j.natAdd Sᶜ.card) (mem_singleton_self _)
  refine ⟨∅,by simp,fun x _ _ ↦ support _ fun i hi ↦ ?_⟩
  exact ite_eq_right (show i ∉ S from fun h ↦ hit ⟨i,mem_inter.mpr ⟨hi,h⟩⟩)

private theorem exterior (T : Finset (Fin n)) (S : Finset (Fin n)) (F : Box n p) :
    ∃ L : Finset (Fin (Sᶜ.card + p)), L.card ≤ (T \ S).card ∧
      ∀ x, (∀ i ∈ L, send S F x i = 0) → ∀ i ∈ T \ S, x i = 0 := by
  have pick (i : ↥(T \ S)) : ∃ a : Fin Sᶜ.card, Sᶜ.orderEmbOfFin rfl a = i.val := by
    obtain ⟨a,eq⟩ := (Sᶜ.orderIsoOfFin rfl).surjective
      ⟨i.val,mem_compl.mpr (mem_sdiff.mp i.property).2⟩
    exact ⟨a,congrArg Subtype.val eq⟩
  choose a eq using pick
  let pos := fun i ↦ (a i).castAdd p
  refine ⟨(T \ S).attach.image pos,card_image_le.trans_eq card_attach,?_⟩
  intro x zero i hi
  have h := zero (pos ⟨i,hi⟩) (mem_image_of_mem _ (mem_attach _ _))
  change Fin.append (x ∘ Sᶜ.orderEmbOfFin rfl) (signal S F x) ((a ⟨i,hi⟩).castAdd p) = 0 at h
  rw [Fin.append_left,Function.comp_apply,eq] at h
  exact h

theorem pushCover :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest in
    ∀ {n p : ℕ} {U : Space n} {S : Finset (Fin n)} {F : Box n p} {R : Space (Sᶜ.card + p)},
      order U S ≤ 2 → Ports U S F → Covers 3 (U.map (send S F)) R →
      Covers 3 U (expand U S F R) := by
  intro n p U S F R low ports covers f sparse valid x hx
  obtain ⟨T,small,support⟩ := sparse
  obtain ⟨K,sk,outside⟩ := exterior T S F
  obtain ⟨L,sl,inside⟩ := interior low ports valid support
  have le : (K ∪ L).card ≤ 3 := by
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add sk sl).trans
    rwa [card_sdiff_add_card_inter]
  have lift := (coverage 3 _ _).mp covers (K ∪ L) le
    (mem_upper.mpr ⟨send S F x,hx.2,rfl⟩)
  obtain ⟨_,⟨y,hy,rfl⟩,eq⟩ := mem_upper.mp lift
  have same (i) (hi : i ∈ K ∪ L) : send S F (x - y) i = 0 := by
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    simpa [PathCube.keep,hi] using congrFun eq i
  have yo : y ∈ allowedWords U S := mem_upper.mpr ⟨y,hy,rfl⟩
  have left := inside (x-y) ((allowedWords U S).sub_mem hx.1 yo)
    (fun i hi ↦ same i (mem_union_right _ hi))
  have right := outside (x-y) (fun i hi ↦ same i (mem_union_left _ hi))
  have zero : f ((x-y) - keepOn S (x-y)) = 0 := by
    apply support
    intro i hi
    change (x-y) i - (if i ∈ S then (x-y) i else 0) = 0
    by_cases h : i ∈ S
    · rw [ite_eq_left h,sub_self]
    rw [ite_eq_right h,sub_zero]
    exact right i (mem_sdiff.mpr ⟨hi,h⟩)
  rw [map_sub,left,sub_zero,map_sub,LinearMap.mem_ker.mp (valid hy),sub_zero] at zero
  exact LinearMap.mem_ker.mpr zero

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Compressing the same shore of a regular comparison -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Binary Matrix Replication
open scoped Classical

variable {n p : ℕ} {U W : Space n} {S : Finset (Fin n)} {F : Box n p}

private theorem marks_equal (sameUp : upper U S = upper W S) (F : Box n p) :
    U.map (marking S (portsMap S F)) = W.map (marking S (portsMap S F)) := by
  have via (V : Space n) : V.map (marking S (portsMap S F)) =
      (upper V S).map (marking S (portsMap S F)) := by
    have eq (x) : marking S (portsMap S F) (PathCube.keep S x) =
        marking S (portsMap S F) x := by
      have fix : keepOn S (PathCube.keep S x) = keepOn S x := by
        funext i
        by_cases h : i ∈ S <;> simp [keepOn,PathCube.keep,h]
      funext i
      cases i with
      | inl i => exact ite_eq_left i.property
      | inr j => exact congrFun (congrArg F.vecMulLinear fix) j
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,mem_upper.mpr ⟨y,hy,rfl⟩,eq y⟩
    rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_upper.mp hy
    exact ⟨z,hz,(eq z).symm⟩
  rw [via U,via W,sameUp]

private theorem kept (W : Space n) (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    restrictCoords (ZMod 2) (↑S : Set (Fin n)) x ∈ sectionSpace W (↑S) ↔ keepOn S x ∈ W := by
  have off (i) (hi : i ∉ S) : keepOn S x i = 0 := ite_eq_right hi
  have eq : restrictCoords (ZMod 2) (↑S : Set (Fin n)) (keepOn S x) =
      restrictCoords (ZMod 2) (↑S : Set (Fin n)) x := funext fun i ↦ ite_eq_left i.property
  constructor
  · intro mem
    have low : keepOn S x ∈ lower W S :=
      Block.Replacement.mem_pad.mpr ⟨eq.symm ▸ mem,off⟩
    exact (mem_lower.mp low).1
  intro mem
  exact mem_sectionSpace.mpr ⟨_,mem,funext fun i ↦ off _ i.property,eq⟩

private theorem other (S : Finset (Fin n)) {x : Fin n → ZMod 2} (hx : x ∈ W) :
    keepOn S x ∈ W ↔ keepOn Sᶜ x ∈ W := by
  have eq : keepOn Sᶜ x = x - keepOn S x := by
    funext i
    by_cases hi : i ∈ S <;> simp [keepOn,PathCube.keep,hi]
  rw [eq]
  exact ⟨fun h ↦ W.sub_mem hx h,fun h ↦ by simpa using W.sub_mem hx h⟩

private theorem send_regular (reg : Regular (W.map (marking Sᶜ (portsMap S F)))) :
    Regular (W.map (send S F)) := by
  let label : Fin (Sᶜ.card+p) → (↥(Sᶜ) ⊕ Fin p) :=
    Fin.append (Sum.inl ∘ Sᶜ.orderIsoOfFin rfl) Sum.inr
  have eq : send S F = (read (ZMod 2) label).comp (marking Sᶜ (portsMap S F)) := by
    ext x i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp only [send,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Fin.append_right,
        LinearMap.comp_apply,read_apply,label] <;> rfl
  rw [eq,Submodule.map_comp]
  exact Replication.regular label reg

theorem forwardRegular :
    open Finset Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {n p : ℕ} {U W : Space n} {S : Finset (Fin n)} {F : Box n p},
      Regular W → same U W S → least W S → Ports U S F →
      Regular (U.map (marking S (portsMap S F))) ∧ Regular (W.map (send S F)) ∧
        codimSum (U.map (send S F)) (W.map (send S F)) ≤ codimSum U W := by
  intro n p U W S F reg agree minimal ports
  have kernel (x) (hx : x ∈ W) : (∀ i, portsMap S F i x = 0) ↔ keepOn S x ∈ W := by
    have retained : keepOn S x ∈ upper U S := by
      rw [agree.1]
      exact mem_upper.mpr ⟨x,hx,rfl⟩
    have eq := ports.kernel _ retained
    rw [agree.2,mem_lower,and_iff_left (show ∀ i ∉ S, keepOn S x i = 0 from
      fun _ hi ↦ ite_eq_right hi)] at eq
    exact (show (∀ i, portsMap S F i x = 0) ↔ signal S F x = 0 from
      ⟨fun h ↦ funext h,fun h i ↦ congrFun h i⟩).trans eq
  have opposite : order W Sᶜ = order W S := by
    rw [order,order,Finset.coe_compl,cutOrder_compl]
  refine ⟨?_,?_,Nat.add_le_add (deficit_map_le U W _) (deficit_map_le W U _)⟩
  · rw [marks_equal agree.1]
    refine augment W S _ reg minimal.1.1 ?_ (fun x hx ↦ (kernel x hx).trans (kept W S x).symm)
    intro two
    have large := minimal.1.2.2
    rw [two] at large
    exact ⟨least_three minimal two,large⟩
  apply send_regular
  refine augment W Sᶜ _ reg (opposite.trans_le minimal.1.1) ?_ (fun x hx ↦
    (kernel x hx).trans ((other S hx).trans (kept W Sᶜ x).symm))
  rw [opposite,compl_compl]
  intro two
  have large := minimal.1.2.1
  rw [two] at large
  exact ⟨least_three minimal two,large⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Composing the saved expansion relation without increasing the error -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open BinaryCode

theorem back_identity {n : ℕ} (D : Mat n) :
    space (back (n := n) (identityLink n) D) = space D := by
  ext x
  rw [mem_back]
  constructor
  · rintro ⟨y,h,e⟩
    rwa [(link_identity x y).mp e]
  exact fun h ↦ ⟨x,h,(link_identity x x).mpr rfl⟩

theorem back_chain {n p k : ℕ} (M : Mat (n+p)) (N : Mat (p+k)) (D : Mat k) :
    space (back (n := n) (chain (n := n) (p := p) (k := k) M N) D) =
      space (back (n := n) M (back (n := p) N D)) := by
  ext x
  rw [mem_back,mem_back]
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨y,xy,yz⟩ := (link_chain M N x z).mp h
    exact ⟨y,(mem_back N D y).mpr ⟨z,hz,yz⟩,xy⟩
  rintro ⟨y,hy,xy⟩
  obtain ⟨z,hz,yz⟩ := (mem_back N D y).mp hy
  exact ⟨z,hz,(link_chain M N x z).mpr ⟨y,xy,yz⟩⟩

theorem initialLifts {n : ℕ} (B : Mat n) (b : ℕ) :
    lifts (space B) b B (identityLink n) := by
  refine ⟨id,fun h D ok ↦ ?_⟩
  rwa [saved,close,back_identity]

theorem chainLifts :
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest Binary in
    open scoped Classical in
    ∀ {n p k b : ℕ} {U : Space n} {B : Mat p} {C : Mat k} {M : Mat (n+p)} {N : Mat (p+k)},
      lifts U b B M → lifts (space B) b C N → lifts U b C (chain (n := n) (p := p) (k := k) M N) := by
  intro n p k b U B C M N l r
  refine ⟨r.1 ∘ l.1,fun h D ok ↦ ?_⟩
  rw [saved,close,back_chain (n := n) (p := p) (k := k)]
  exact l.2 h _ (r.2 h D ok)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # A compression can be inverted at no additional comparison cost -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}
variable {F : Box n p} {R : Space (Sᶜ.card + p)}

theorem shorter :
    ∀ {n p : ℕ} {U : Space n} {S : Finset (Fin n)} {F : Box n p},
      small U S → Ports U S F → Sᶜ.card + p < n := by
  intro n p U S F small ps
  have h := small.2.1
  have c := ps.count
  have : 0 < 2^order U S := by positivity
  rw [card_compl,Fintype.card_fin]
  have size : S.card ≤ n := by simpa using card_le_univ S
  omega

private theorem ker_mem (ps : Ports U S F) {x : Fin n → ZMod 2}
    (hx : x ∈ allowedWords U S) (zero : send S F x = 0) : x ∈ U := by
  have outer (i : Fin n) (hi : i ∉ S) : x i = 0 := by
    have hin : i ∈ Set.range (Sᶜ.orderEmbOfFin rfl) := by
      rw [Sᶜ.range_orderEmbOfFin rfl]
      exact mem_compl.mpr hi
    obtain ⟨j,rfl⟩ := hin
    have eq := congrFun zero (Fin.castAdd p j)
    change Fin.append (x ∘ Sᶜ.orderEmbOfFin rfl) (signal S F x) (Fin.castAdd p j) = 0 at eq
    rw [Fin.append_left] at eq
    exact eq
  have ins : keepOn S x = x := by
    funext i
    change (if i ∈ S then x i else 0) = x i
    split
    · rfl
    next hi => exact (outer i hi).symm
  have hz : signal S F x = 0 := by
    funext j
    have eq := congrFun zero (Fin.natAdd Sᶜ.card j)
    change Fin.append (x ∘ Sᶜ.orderEmbOfFin rfl) (signal S F x) (Fin.natAdd Sᶜ.card j) = 0 at eq
    rw [Fin.append_right] at eq
    exact eq
  have low := (ps.kernel (keepOn S x) hx).mp hz
  rw [ins] at low
  exact (mem_lower.mp low).1

theorem restoreInput :
    ∀ {n p : ℕ} {U : Space n} {S : Finset (Fin n)} {F : Box n p},
      Ports U S F → expand U S F (U.map (send S F)) = U := by
  intro n p U S F ps
  have sub : U ≤ allowedWords U S := fun x hx ↦ mem_upper.mpr ⟨x,hx,rfl⟩
  refine le_antisymm ?_ (le_inf sub (Submodule.le_comap_map _ _))
  rintro x ⟨ad,y,hy,eq⟩
  have hm := ker_mem ps ((allowedWords U S).sub_mem ad (sub hy)) (by rw [map_sub,eq,sub_self])
  simpa only [sub_add_cancel] using U.add_mem hm hy

private theorem pull_le {m : ℕ} (P : Space n)
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (X Y : Space m) :
    deficit (P ⊓ X.comap f) (P ⊓ Y.comap f) ≤ deficit X Y := by
  have eq (Z : Space m) : P ⊓ Z.comap f = P ⊓ (Z ⊓ P.map f).comap f := by
    ext x
    exact ⟨fun a ↦ ⟨a.1,a.2,⟨x,a.1,rfl⟩⟩,fun a ↦ ⟨a.1,a.2.1⟩⟩
  rw [eq X,eq Y,deficit_inf_comap_of_le_map P f inf_le_right inf_le_right]
  exact deficit_inf_le X Y _

theorem expandCost :
    ∀ {n p : ℕ} {U : Space n} {S : Finset (Fin n)} {F : Box n p} (R : Space (Sᶜ.card+p)),
      Ports U S F → codimSum U (expand U S F R) ≤ codimSum (U.map (send S F)) R := by
  intro n p U S F R ps
  calc
    _ = codimSum (expand U S F (U.map (send S F))) (expand U S F R) := by rw [restoreInput ps]
    _ ≤ _ := Nat.add_le_add (pull_le _ _ _ _) (pull_le _ _ _ _)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Turning a least-order cut into a smaller request -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n : ℕ}

def permitted (U : Space n) (b : ℕ) :=
  stuck U b ∧ ¬ either U (b+1)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # A single iteration of regular recovery

A pending frame records a presentation on the reduced label set and one
relation back to the original labels. A completed frame stores the final
answer, so later iterations can pass it through unchanged.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular.HopLoop

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode Binary
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

variable {n b h j : ℕ} {U : Space n}

structure Pending (U : Space n) (b j : ℕ) where
  p : ℕ
  B : Mat p
  M : Mat (n+p)
  left : j + p ≤ n
  ok : lifts U (b+1) B M

def Pending.data (s : Pending U b j) : Value :=
  .pair (SignTable.source s.B) (matrix s.M)

def result (U : Space n) (b h : ℕ) := output U (b+1) (4 * terminal (b+1) h)

def frame (U : Space n) (b h j : ℕ) (v : Value) :=
  (∃ s : Pending U b j, v = .pair (.bit false) s.data) ∨
    ∃ z, result U b h z ∧ v = .pair (.bit true) z

theorem initial (A : Mat n) (b h : ℕ) :
    frame (space A) b h 0
      (.pair (.bit false) (.pair (SignTable.source A) (matrix (identityLink n)))) :=
  .inl ⟨⟨n,A,identityLink n,by simp,initialLifts A _⟩,rfl⟩

variable {Ω : Type} {src : Ω → Value} {d k : Ω → ℕ}
    {V : ∀ i, Space (d i)} {s : ∀ i, Pending (V i) b (k i)} {z : Ω → Value}

private theorem restore (dim : Binary src (fun i ↦ .idx (d i)))
    (data : Binary src (fun i ↦ (s i).data))
    (ans : Binary src z) (ok : ∀ i, restored (space (s i).B) b h (z i)) :
    Procedure src (fun i ↦ frame (V i) b h (k i + 1)) := by
  let miss (i : Ω) := {u : Unit // ¬ regularCost (space (s i).B) ≤ b+1}
  let found (i : Ω) := {D : Mat (s i).p // saved (space (s i).B) (4*terminal (b+1) h) D}
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool dim true
  refine Gain.tagged (A := miss) (B := found) (fun _ _ ↦ .bit false)
    (fun _ D ↦ matrix D.val) ans ?_ ?_ ?_
  · intro i
    rcases ok i with ⟨bad,eq⟩ | ⟨D,good,eq⟩
    · exact .inl ⟨⟨(),bad⟩,eq⟩
    exact .inr ⟨⟨D,good⟩,eq⟩
  · intro Ξ π bad no
    exact ((yes.pull π).pair (no.pair no)).result fun i ↦
      .inr ⟨noResult,.inl ⟨fun small ↦ (bad i).property ((s (π i)).ok.1 small),rfl⟩,rfl⟩
  intro Ξ π D mat
  have cur := data.pull π
  have backMat := Binary.map cur.fst.fst ((dim.pull π).pair (cur.pair mat)) fun _ arg ↦
    backCode (M := fun i ↦ (s (π i)).M) (B := fun i ↦ (D i).val)
      arg.fst arg.snd.fst.fst.snd.fst arg.snd.fst.snd arg.snd.snd
  exact ((yes.pull π).pair ((yes.pull π).pair backMat)).result fun i ↦
    .inr ⟨_,.inr ⟨_,((s (π i)).ok.2 _ _ (D i).property).1,rfl⟩,rfl⟩

private theorem compress (dim : Binary src (fun i ↦ .idx (d i)))
    (data : Binary src (fun i ↦ (s i).data))
    (t : ∀ i, Pending (space (s i).B) b 1)
    (next : Binary src (fun i ↦ (t i).data)) :
    Procedure src (fun i ↦ frame (V i) b h (k i + 1)) := by
  have joined := Binary.map data.fst.fst (dim.pair (data.pair next)) fun _ arg ↦
    chainCode (M := fun i ↦ (s i).M) (N := fun i ↦ (t i).M)
      arg.fst arg.snd.fst.fst.snd.fst arg.snd.snd.fst.snd.fst arg.snd.fst.snd arg.snd.snd.snd
  have no : Binary src (fun _ ↦ .bit false) := Act.bool dim false
  refine (no.pair (next.fst.pair joined)).result fun i ↦
    .inl ⟨⟨(t i).p,(t i).B,_,?_,chainLifts (s i).ok (t i).ok⟩,rfl⟩
  have := (s i).left
  have := (t i).left
  omega

private theorem advance (step : Hop b h)
    (dim : Binary src (fun i ↦ .idx (d i)))
    (data : Binary src (fun i ↦ (s i).data)) :
    Procedure src (fun i ↦ frame (V i) b h (k i + 1)) := by
  obtain ⟨_,_,_,run⟩ := step
  obtain ⟨y,code,ok⟩ := subroutine data.fst (indexBound data.fst.snd.fst)
    fun i ↦ run (s i).B
  let done (i : Ω) := {v : Value // restored (space (s i).B) b h v}
  refine Gain.tagged (A := fun i ↦ Pending (space (s i).B) b 1) (B := done)
    (fun _ t ↦ t.data) (fun _ v ↦ v.val) (show Binary src y from code) ?_ ?_ ?_
  · intro i
    rcases ok i with ⟨v,hv,eq⟩ | ⟨p,lt,B,M,lift,eq⟩
    · exact .inr ⟨⟨v,hv⟩,eq⟩
    exact .inl ⟨⟨p,B,M,by omega,lift⟩,eq⟩
  · intro Ξ π t next
    exact compress (s := fun i ↦ s (π i)) (dim.pull π) (data.pull π) t next
  intro Ξ π v ans
  exact restore (s := fun i ↦ s (π i)) (dim.pull π) (data.pull π) ans fun i ↦ (v i).property

theorem update (step : Hop b h) (dim : Binary src (fun i ↦ .idx (d i)))
    (raw : Binary src z) (ok : ∀ i, frame (V i) b h (k i) (z i)) :
    Procedure src (fun i ↦ frame (V i) b h (k i + 1)) := by
  let done (i : Ω) := {y : Value // result (V i) b h y}
  refine Gain.tagged (A := fun i ↦ Pending (V i) b (k i)) (B := done)
    (fun _ x ↦ x.data) (fun _ y ↦ y.val) raw ?_ ?_ ?_
  · intro i
    rcases ok i with pending | ⟨y,hy,eq⟩
    · exact .inl pending
    exact .inr ⟨⟨y,hy⟩,eq⟩
  · intro Ξ π t data
    exact advance (s := t) step (dim.pull π) data
  intro Ξ π y data
  have yes : Binary (fun i ↦ src (π i)) (fun _ ↦ .bit true) := Act.bool (dim.pull π) true
  exact (yes.pair data).result fun i ↦ .inr ⟨_,(y i).property,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular.HopLoop

end

/-! # Iterating boundary compressions

The original presentation has n labels, and each pending update removes
at least one. Thus after n + 1 rounds only completed frames remain.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode
open TrimodularIP.Margin TrimodularIP.Program TrimodularIP.RepresentativeCode
open scoped Classical

namespace HopLoop

variable {n b h k : ℕ} {U : Space n} {z : Value}

private theorem frameSize (hz : frame U b h k z) :
    ∃ p ≤ n, ∃ (B : Mat p) (M : Mat (n+p)) (D : Mat n),
      size z ≤ size (SignTable.source B) + size (matrix M) + size (matrix D) + 10 := by
  rcases hz with ⟨s,rfl⟩ | ⟨y,hy,rfl⟩
  · refine ⟨s.p,(Nat.le_add_left _ _).trans s.left,s.B,s.M,0,(size_pair ..).trans ?_⟩
    have bound : size s.data ≤ size (SignTable.source s.B) + size (matrix s.M) + 1 :=
      size_pair ..
    change 1 + _ + 1 ≤ _
    omega
  rcases hy with ⟨_,rfl⟩ | ⟨D,_,rfl⟩
  · exact ⟨n,le_rfl,0,0,0,le_trans (show size (.pair (.bit true) noResult) ≤ 10 from by decide)
      (Nat.le_add_left ..)⟩
  refine ⟨n,le_rfl,0,0,D,(size_pair ..).trans ?_⟩
  have bound : size (withResult (matrix D)) ≤ 1 + size (matrix D) + 1 := size_pair ..
  change 1 + _ + 1 ≤ _
  omega

private theorem store {Ω : Type} {d j N : Ω → ℕ} {V : ∀ i, Space (d i)} {v : Ω → Value}
    (dim : Time N d) (ok : ∀ i, frame (V i) b h (j i) (v i)) :
    Time N (fun i ↦ size (v i)) := by
  choose p le B M D bound using fun i ↦ frameSize (ok i)
  have small := dim.mono le
  have width := dim.add small
  have cur := SignTable.sourceTime (A := B) small small
  have link := PathSize.mat (A := M) width width
  have ans := PathSize.mat (A := D) dim dim
  exact (((cur.add link).add ans).add (.const 10)).mono bound

private theorem runLoop {Ω : Type} {d r : Ω → ℕ}
    (A : ∀ i, Matrix (Fin (r i)) (Fin (d i)) (ZMod 2)) (step : Hop b h) :
    Procedure (fun i ↦ SignTable.source (A i)) (fun i ↦ result (space (A i)) b h) := by
  let src := fun i ↦ SignTable.source (A i)
  let count := fun i ↦ d i + 1
  let X := fun i k ↦ {v // frame (space (A i)) b h k v}
  let enc := fun i k (v : X i k) ↦ v.val
  have start (i : Ω) : frame (space (A i)) b h 0
      (.pair (.bit false) (.pair (SignTable.source (table (A i))) (matrix (identityLink (d i))))) := by
    simpa only [(sweep (A i)).2] using initial (table (A i)) b h
  let init := fun i ↦ (⟨_,start i⟩ : X i 0)
  have arg : Binary src src := Act.arg _ rfl
  have dim : Binary src (fun i ↦ .idx (d i)) := arg.snd.fst
  have total : Binary src (fun i ↦ .idx (count i)) :=
    Binary.map arg.fst dim fun E l ↦ l.add (Run.const E 1)
  have normalized := Binary.map arg.fst arg.snd fun _ h ↦ tableCode (A := A) h.fst h.snd
  have current := arg.fst.pair (dim.pair normalized)
  have link := Binary.map arg.fst dim fun _ h ↦ identityLinkCode h
  have no : Binary src (fun _ ↦ .bit false) := Act.bool dim false
  have iter : ∃ out : ∀ i, X i (count i), Binary src (fun i ↦ (out i).val) := by
    refine iterate (X := X) (init := init) (enc := enc) total (no.pair (current.pair link)) ?_ ?_
    · let f := fun i : States count X ↦ i.1.1
      exact store (V := fun i ↦ space (A (f i))) (j := fun i ↦ i.1.2.val)
        (b := b) (h := h) ((indexBound dim).pull f) (fun i ↦ i.2.property)
    intro Ξ y p k x _ input _ state
    obtain ⟨w,code,ok⟩ := Procedure.iff_binary.mp
      (update (V := fun i ↦ space (A (p i))) (k := k) step input.snd.fst state fun i ↦ (x i).property)
    exact ⟨fun i ↦ ⟨w i,ok i⟩,code⟩
  obtain ⟨out,code⟩ := iter
  have complete (i : Ω) : ∃ y, result (space (A i)) b h y ∧ (out i).val = .pair (.bit true) y := by
    apply (out i).property.resolve_left
    rintro ⟨s,_⟩
    have le := s.left
    unfold count at le
    omega
  choose y ok eq using complete
  exact (code.congr eq).snd.result ok

end HopLoop

theorem iterateHop :
    open Finset Matrix Module Function in
    open PathTest Binary in
    ∀ b h, Hop b h → At (b+1) (4 * terminal (b+1) h) := by
  intro b h step
  obtain ⟨_,code,ok⟩ := Procedure.iff_binary.mp (HopLoop.runLoop SignTable.Request.A step)
  obtain ⟨q,d,e,run⟩ := SignTable.finish code
  refine ⟨q,d,e,fun {r n} A ↦ ?_⟩
  obtain ⟨time,v,exec,s,steps,bits,rfl⟩ := run ⟨r,n,A⟩
  exact ⟨time,_,exec,s,steps,bits,ok ⟨r,n,A⟩⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Replacing a least cut by its port presentation -/

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode Binary
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

variable {n p b : ℕ} {A : Mat n} {S : Finset (Fin n)} {F : Box n p}

private theorem cost_transfer (stop : stuck (space A) b) (cut : least (space A) S)
    (bad : ¬ Regular (upper (space A) Sᶜ)) (ports : Ports (space A) S F)
    (cost : regularCost (space A) ≤ b+1) :
    Regular (space (extended A S F)) ∧ regularCost (space (forward A S F)) ≤ b+1 := by
  obtain ⟨W,reg,bound⟩ := (regularCost_le_iff _ _).mp cost
  have data := (minTransfer stop reg bound).1 S
  have agree := (data.2.1 cut.1).2.resolve_right fun other ↦ bad (by
    rw [other.1]
    exact ((shores W Sᶜ).2.2.2.2.2 reg).1)
  obtain ⟨ok,reg',le⟩ := forwardRegular reg agree (data.2.2.mp cut) ports
  rw [extended_ok,forward_ok]
  exact ⟨ok,(regularCost_le _ reg').trans (le.trans bound)⟩

private theorem back_graph (A : Mat n) (S : Finset (Fin n)) (F : Box n p)
    (D : Mat (Sᶜ.card + p)) :
    space (back (n := n) (graphLink A S F) D) = expand (space A) S F (space D) := by
  ext x
  rw [mem_back]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨hx,rfl⟩ := (graphLink_ok A S F x y).mp h
    exact ⟨hx,hy⟩
  exact fun h ↦ ⟨_,h.2,(graphLink_ok A S F x _).mpr ⟨h.1,rfl⟩⟩

private theorem lift_cut (stop : stuck (space A) b) (cut : least (space A) S)
    (bad : ¬ Regular (upper (space A) Sᶜ)) (ports : Ports (space A) S F)
    (reg : Regular (space (extended A S F))) :
    lifts (space A) (b+1) (forward A S F) (graphLink A S F) := by
  refine ⟨fun cost ↦ (cost_transfer stop cut bad ports cost).2,fun h D answer ↦ ?_⟩
  rw [saved,close,forward_ok] at answer
  rw [saved,close,back_graph]
  obtain ⟨⟨regular,le⟩,cover⟩ := answer
  exact ⟨⟨expandRegular cut.1.1 ports ((extended_ok A S F).mp reg) regular cover,
    (expandCost (space D) ports).trans le⟩,pushCover cut.1.1 ports cover⟩

theorem takeCut :
    open Matrix Module Function in
    open PathTest in
    ∀ {b h : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
      {A : ∀ i, Mat (n i)} {S : ∀ i, Finset (Fin (n i))},
      BitData src (fun i ↦ SignTable.source (A i)) → BitData src (fun i ↦ .mask (S i)) →
      (∀ i, stuck (space (A i)) b) → (∀ i, least (space (A i)) (S i)) →
      (∀ i, ¬ Regular (upper (space (A i)) (S i)ᶜ)) →
      BitRun src (fun i ↦ hop (space (A i)) b h) := by
  intro b h Ω src n A S input dataS stop cut bad
  have arg := bitData_iff.mp input
  have mask := bitData_iff.mp dataS
  have computed : Computes (binaryEnv src) fun i y ↦
      ∃ (p : ℕ) (F : Box (n i) p), Ports (space (A i)) (S i) F ∧
        y = .pair (SignTable.source (extended (A i) (S i) F))
          (.pair (SignTable.source (forward (A i) (S i) F)) (matrix (graphLink (A i) (S i) F))) := by
    refine Gain.Reading.Core.chooseAct arg.fst (arg.pair mask) fun _ input ↦ ?_
    obtain ⟨p,F,ok,size,mat⟩ := portCode (A := A) (S := S) input.fst input.snd
      (fun i ↦ (cut i).1.1)
    have ext := extendedCode (A := A) (S := S) input.fst input.snd size mat
    have next := forwardCode (A := A) (S := S) input.fst input.snd size mat
    have link := graphLinkCode (A := A) (S := S) input.fst input.snd size mat
    have seed := input.fst.fst
    exact ⟨_,(seed.both (ext.len.both ext)).both ((seed.both (next.len.both next)).both link),
      fun i ↦ ⟨_,_,ok i,rfl⟩⟩
  obtain ⟨v,code,ok⟩ := computed
  choose p F ports eq using ok
  have data := (show Binary src v from code).congr eq
  have check := SignTable.answerCode (A := fun i ↦ extended (A i) (S i) (F i)) data.fst
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst false
  refine Procedure.branch (C := fun i ↦ Regular (space (extended (A i) (S i) (F i))))
    check.fst ?_ ?_
  · exact ((no.pair data.snd).pull Subtype.val).result fun i ↦
      .inr ⟨_,shorter (cut i.val).1 (ports i.val),_,_,
        lift_cut (stop i.val) (cut i.val) (bad i.val) (ports i.val) i.property,rfl⟩
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
  exact ((yes.pair (no.pair no)).pull Subtype.val).result fun i ↦
    .inl ⟨_,.inl ⟨fun cost ↦ i.property
      (cost_transfer (stop i.val) (cut i.val) (bad i.val) (ports i.val) cost).1,rfl⟩,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

/-! # Turning a binary procedure on valid shore requests into a program -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

private structure Request (pre : ∀ {n}, Space n → Finset (Fin n) → Prop) where
  n : ℕ
  A : Mat n
  S : Finset (Fin n)
  valid : pre (space A) S

variable {pre : ∀ {n}, Space n → Finset (Fin n) → Prop}

private def Request.src (u : Request (@pre)) := query u.A u.S

private theorem requestTime : Time (@Request.n (@pre)) (fun i ↦ size i.src) := by
  have dim : Time (@Request.n (@pre)) Request.n := Small.base
  have mask : Time (@Request.n (@pre)) (fun i ↦ size (.mask i.S)) := by
    have words : Time (@Request.n (@pre)) (fun i ↦ (Value.mask i.S).words) := by
      simp only [Value.mask,Value.words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul,mul_one]
      exact (dim.add dim).add (.const 1)
    exact words.add ((Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ le_rfl)
  exact PathSize.pair (SignTable.sourceTime (A := Request.A) dim dim) mask

theorem finishRequest {P : ∀ {n}, Space n → Finset (Fin n) → Value → Prop}
    {pre : ∀ {n}, Space n → Finset (Fin n) → Prop}
    (run : ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {A : ∀ i, Mat (n i)}
      {S : ∀ i, Finset (Fin (n i))}, Binary src (fun i ↦ query (A i) (S i)) →
      (∀ i, pre (space (A i)) (S i)) → Procedure src (fun i ↦ P (space (A i)) (S i))) :
    property (@P) (@pre) := by
  have arg : Binary (@Request.src (@pre)) Request.src := Act.arg _ rfl
  obtain ⟨y,exec,ok⟩ := Procedure.iff_binary.mp
    (run (A := Request.A) (S := Request.S) arg Request.valid)
  have words : Time (@Request.n (@pre)) (fun u ↦ u.src.words) :=
    requestTime.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make Request.n Request.src words) y := exec.rescale requestTime
  obtain ⟨q,a,b,accept⟩ := Act.finish active ok
  exact ⟨q,a,b,fun {_} A S h ↦ accept ⟨_,A,S,h⟩⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Testing a lower regularity budget on both square shore presentations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode Binary
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

private theorem unpack {n b h : ℕ} {U : Space n} {v : Value}
    (ans : output U b h v) :
    ∃ (t : Bool) (w : Value), v = .pair (.bit t) w ∧
      (t = false → ¬ regularCost U ≤ b) ∧
      (t = true → ∃ B, close U h B ∧ w = matrix B) := by
  rcases ans with ⟨no,rfl⟩ | ⟨B,ok,rfl⟩
  · exact ⟨false,_,rfl,fun _ ↦ no,fun h ↦ by contradiction⟩
  exact ⟨true,_,rfl,fun h ↦ by contradiction,fun _ ↦ ⟨B,ok,rfl⟩⟩

variable {b h : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {A D : ∀ i, Mat (n i)} {S : ∀ i, Finset (Fin (n i))}

private theorem tryShore (solve : At b h) (arg : Binary src (fun i ↦ query (A i) (S i)))
    (mat : Binary src (fun i ↦ matrix (D i)))
    (side : ∀ i, space (D i) = upper (space (A i)) (S i) ∨
      space (D i) = lower (space (A i)) (S i)) :
    ∃ (C : Ω → Prop) (B : ∀ i : {i // C i}, Mat (n i.val)),
      Binary src (fun i ↦ .bit (decide (C i))) ∧
      Binary (src ∘ Subtype.val) (fun i ↦ matrix (B i)) ∧
      (∀ i, piece (space (A i.val)) (S i.val) (h + order (space (A i.val)) (S i.val))
        (space (B i))) ∧ ∀ i, ¬ C i → ¬ regularCost (space (D i)) ≤ b := by
  obtain ⟨_,_,_,run⟩ := solve
  have size := indexBound arg.fst.snd.fst
  have data := arg.fst.fst.pair (arg.fst.snd.fst.pair mat)
  obtain ⟨v,dat,ok⟩ := subroutine data (size.add size) fun i ↦ run (D i)
  choose t w eq no yes using fun i ↦ unpack (ok i)
  have raw := (show Binary src v from dat).congr eq
  choose B good enc using fun i : {i // t i = true} ↦ yes i.val i.property
  refine ⟨fun i ↦ t i = true,fun i ↦ up (B i) (S i.val),raw.fst.congr (fun _ ↦ by simp),
    ?_,?_,fun i h ↦ no i (Bool.eq_false_iff.mpr h)⟩
  · have rows := (raw.snd.pull Subtype.val).congr enc
    exact Binary.map (arg.fst.fst.pull Subtype.val) (rows.pair (arg.snd.pull Subtype.val))
      fun _ v ↦ (shoreCode v.fst v.snd).1
  intro i
  rw [(shoreMatrices _ _).1]
  apply sectionPiece _ _ _ (good i).1
  have cost := (good i).2
  rcases side i.val with he|he
  · exact .inl (he ▸ cost)
  exact .inr (he ▸ cost)

theorem smallerStep :
    open Finset Matrix Module Function in
    open PathTest in
    ∀ b h, At b h → Smaller b h := by
  intro b h solve
  apply finishRequest
  intro Ω src n A S arg _
  have hi := Binary.map arg.fst.fst (arg.fst.snd.snd.pair arg.snd)
    fun _ x ↦ (shoreCode (B := A) (S := S) x.fst x.snd).1
  have lo := Binary.map arg.fst.fst (arg.fst.snd.snd.pair arg.snd)
    fun _ x ↦ (shoreCode (B := A) (S := S) x.fst x.snd).2
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.fst.snd.fst true
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.snd.fst false
  obtain ⟨C,B,test,mat,good,miss⟩ := tryShore solve arg hi
    (fun i ↦ .inl (shoreMatrices (A i) (S i)).1)
  refine Procedure.branch (C := C) test ?_ ?_
  · exact ((yes.pull Subtype.val).pair mat).result fun i ↦ .inr ⟨_,good i,rfl⟩
  obtain ⟨D,W,test',mat',good',miss'⟩ := tryShore solve arg lo
    (fun i ↦ .inr (shoreMatrices (A i) (S i)).2)
  let rest := fun i : {i // ¬ C i} ↦ i.val
  refine Procedure.branch (C := fun i ↦ D (rest i)) (test'.pull rest) ?_ ?_
  · let pick := fun i : {i // D (rest i)} ↦ (⟨rest i.val,i.property⟩ : {i // D i})
    exact ((yes.pull (Subtype.val ∘ pick)).pair (mat'.pull pick)).result fun i ↦
      .inr ⟨_,good' (pick i),rfl⟩
  refine ((no.pair no).pull (rest ∘ Subtype.val)).result fun i ↦ .inl ⟨?_,rfl⟩
  have upperMiss := miss _ i.val.property
  have lowerMiss := miss' _ i.property
  rw [(shoreMatrices _ _).1] at upperMiss
  rw [(shoreMatrices _ _).2] at lowerMiss
  exact fun ok ↦ ok.elim upperMiss lowerMiss

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Testing the two restrictions for regularity -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {b h : ℕ}
    {A B C : ∀ i, Mat (n i)} {Y S : ∀ i, Finset (Fin (n i))}

theorem flipMask (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mask : Binary src (fun i ↦ .mask (S i))) :
    Binary src (fun i ↦ .mask (S i)ᶜ) := by
  refine Binary.map arg.fst mask fun _ h ↦ h.len.mask fun _ l j ↦ ?_
  exact ((h.pull l).mem j).neg.iff fun _ ↦ mem_compl.symm

theorem restMask (arg : Binary src (fun i ↦ query (A i) (Y i)))
    (mask : Binary src (fun i ↦ .mask (S i))) :
    Binary src (fun i ↦ .mask (Y i \ S i)) := by
  refine Binary.map arg.fst.fst (arg.snd.pair mask) fun _ h ↦ h.fst.len.mask fun _ l j ↦ ?_
  exact (((h.fst.pull l).mem j).conj ((h.snd.pull l).mem j).neg).iff fun _ ↦ mem_sdiff.symm

theorem downBinary (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mask : Binary src (fun i ↦ .mask (S i))) :
    Binary src (fun i ↦ matrix (down (A i) (S i))) :=
  Binary.map arg.fst (arg.snd.snd.pair mask) fun _ x ↦ (shoreCode (B := A) (S := S) x.fst x.snd).2

theorem upBinary (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mask : Binary src (fun i ↦ .mask (S i))) :
    Binary src (fun i ↦ matrix (up (A i) (S i))) :=
  Binary.map arg.fst (arg.snd.snd.pair mask) fun _ x ↦ (shoreCode (B := A) (S := S) x.fst x.snd).1

theorem combineBinary (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (left : Binary src (fun i ↦ matrix (B i))) (right : Binary src (fun i ↦ matrix (C i))) :
    Binary src (fun i ↦ matrix (combine (B i) (C i))) :=
  Binary.map arg.fst (left.pair right) fun _ x ↦ combineCode (B := B) (C := C) x.fst x.snd

theorem regularBinary (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mat : Binary src (fun i ↦ matrix (B i))) :
    Binary src (fun i ↦ .bit (decide (Regular (space (B i))))) :=
  (SignTable.answerCode (A := B) (arg.fst.pair (arg.snd.fst.pair mat))).fst

theorem clearBinary (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mask : Binary src (fun i ↦ .mask (S i))) :
    Binary src (fun i ↦ .bit (decide (clear (space (A i)) (S i)))) := by
  have p := regularBinary arg (upBinary arg mask)
  have q := regularBinary arg (downBinary arg mask)
  refine Binary.map arg.fst (p.pair q) fun _ x ↦ (x.fst.conj x.snd).iff fun i ↦ ?_
  rw [clear,(shoreMatrices _ _).1,(shoreMatrices _ _).2]

theorem shortBinary (c : ℕ) (arg : Binary src (fun i ↦ query (A i) (Y i))) :
    Binary src (fun i ↦ .bit (decide ((Y i).card ≤ c))) := by
  exact Binary.map arg.fst.fst arg.snd fun E x ↦ x.card.le (Run.const E c)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Enforcing sparse equations on a terminal comparison -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {b h : ℕ}
    {A B C : ∀ i, Mat (n i)} {Y S : ∀ i, Finset (Fin (n i))}

theorem directApprox {n b h : ℕ} {B : Mat n} {S : Finset (Fin n)}
    (small : order (space B) S ≤ 2)
    (l : Regular (upper (space B) S)) (r : Regular (upper (space B) Sᶜ)) :
    close (space B) (terminal (b+1) h) (combine (up B S) (up B Sᶜ)) := by
  let U := space B
  have sub : U ≤ upper U S ⊔ upper U Sᶜ := by
    intro x hx
    refine Submodule.mem_sup.mpr ⟨_,mem_upper.mpr ⟨x,hx,rfl⟩,_,mem_upper.mpr ⟨x,hx,rfl⟩,?_⟩
    ext i
    by_cases hi : i ∈ S <;> simp [PathCube.keep,hi]
  have ds : Disjoint (↑S : Set (Fin n)) (↑Sᶜ : Set (Fin n)) :=
    disjoint_coe.mpr disjoint_compl_right
  have a : Block.Replacement.On (upper U S) (↑S : Set (Fin n)) := (shores U S).1
  have c : Block.Replacement.On (upper U Sᶜ) (↑Sᶜ : Set (Fin n)) := (shores U Sᶜ).1
  rw [close,combine_ok,(shoreMatrices _ _).1,(shoreMatrices _ _).1]
  refine ⟨a.regular c ds l r,?_⟩
  rw [codimSum_of_le sub,a.rank c ds]
  unfold upper
  rw [coe_compl,finrank_cutSum,finrank_cutSum,finrank_bot,finrank_bot,add_zero,add_zero]
  exact small.trans ((show 2 ≤ 10 by decide).trans ((le_max_left ..).trans (le_max_right ..)))

theorem finishHop (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mat : Binary src (fun i ↦ matrix (B i)))
    (ok : ∀ i, close (space (A i)) (terminal (b+1) h) (B i)) :
    Procedure src (fun i ↦ hop (space (A i)) b h) := by
  obtain ⟨v,out,good⟩ := Procedure.iff_binary.mp (enforce _ arg.finish mat.finish ok)
  choose C fine keep eq using good
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
  exact (yes.pair (yes.pair (out.congr eq))).result fun i ↦
    .inl ⟨_,.inr ⟨C i,⟨fine i,keep i⟩,rfl⟩,rfl⟩

theorem rejectHop (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (ok : ∀ i, ¬ regularCost (space (A i)) ≤ b+1) :
    Procedure src (fun i ↦ hop (space (A i)) b h) := by
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst false
  exact (yes.pair (no.pair no)).result fun i ↦ .inl ⟨_,.inl ⟨ok i,rfl⟩,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end
