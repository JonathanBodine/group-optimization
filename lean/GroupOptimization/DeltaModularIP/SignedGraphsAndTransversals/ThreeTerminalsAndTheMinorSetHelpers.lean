import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.UnbalancedClosedWalks
import GroupOptimization.DeltaModularIP.GraphicHostReduction.AbsorptionHelpers.Project
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions
import GroupOptimization.DeltaModularIP.Shared.RowSpectrum

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace threeTerminalsAndTheMinorSet_aux_charts

open Finset hiding restrict

variable {n : ℕ} {S : TUBlocks n} {D : ∀ i, Description S i}

theorem row_exists {I E : Type} [Fintype I] (M : Matrix I E ℤ) (x : E → ℚ) :
    x ∈ row M ↔ ∃ y, x = (overQ M)ᵀ *ᵥ y := by
  rw [row,← range_vecMulLinear,← mulVecLin_transpose]
  exact ⟨fun ⟨y,h⟩ ↦ ⟨y,h.symm⟩,fun ⟨y,h⟩ ↦ ⟨y,h.symm⟩⟩

end threeTerminalsAndTheMinorSet_aux_charts

namespace threeTerminalsAndTheMinorSet_aux_normal

open Finset hiding restrict
open terminalDifferencesInConnectedBlocks_aux_basis
open findingSeparation_aux_search

variable {n m v : ℕ} {S : TUBlocks n}

/-- A partition of the rows by support permits independent sign choices on the blocks. -/
lemma private_tu (hs : System S) : TU S.M := by
  choose o ho using hs.1.2.2
  apply (Polyhedra.ghouilaHouri _ _ _).2.mpr
  intro s
  let F (i) := s.filter fun j ↦ o j = i
  let a (i) := (S.part i).orderIsoOfFin rfl
  let M (i) := (S.block i).submatrix id (a i)
  choose p sub bal using fun i ↦ (Polyhedra.ghouilaHouri _ _ (M i)).2.mp
    ((hs.1.1 i).2.submatrix id (a i)) (F i)
  let q := s.filter fun j ↦ j ∈ p (o j)
  refine ⟨q,filter_subset _ _,fun j ↦ ?_⟩
  obtain ⟨i,hj⟩ := hs.2.1 j
  have restrictSum (X : Finset (Fin S.m)) :
      ∑ k ∈ X, S.Mᵀ j k = ∑ k ∈ X.filter (fun l ↦ o l = i), S.Mᵀ j k := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro k hk hn
    have ne : o k ≠ i := fun e ↦ hn (mem_filter.mpr ⟨hk,e⟩)
    exact ho k _ (disjoint_left.mp (hs.1.2.1 ne.symm) hj)
  have picked : q.filter (fun l ↦ o l = i) = p i := by
    ext k
    constructor
    · intro h
      obtain ⟨hk,e⟩ := mem_filter.mp h
      exact e ▸ (mem_filter.mp hk).2
    intro h
    obtain ⟨hk,e⟩ := mem_filter.mp (sub i h)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hk,by rw [e]; exact h⟩,e⟩
  have rest : (s \ q).filter (fun l ↦ o l = i) = F i \ p i := by
    rw [← picked]
    ext k
    simp only [F,mem_filter,mem_sdiff]
    tauto
  rw [restrictSum q,restrictSum (s \ q),picked,rest]
  obtain ⟨u,hu⟩ := (a i).surjective ⟨j,hj⟩
  have atCol (k) : (M i)ᵀ u k = S.Mᵀ j k := by
    change S.M k (a i u).val = _
    rw [hu]; rfl
  simpa only [atCol] using bal i u

def allows (L : TerminalList v) (y : Fin v → ℤ) :=
  y = 0 ∨ ∃ x ∈ L.entries, ∃ w ∈ L.entries, y = x - w

/-- Columnwise labels agree on each private circuit. -/
def Coherent (M : Matrix (Fin m) (Fin n) ℤ) (P : Matrix (Fin v) (Fin n) ℤ)
    (L : Fin n → TerminalList v) :=
  ∀ z, Circuit (kernel M) z → ∀ j, z j ≠ 0 →
    allows (L j) (P *ᵥ z) ∧ ∀ k, z k ≠ 0 → L k = L j

lemma coherent (hs : System S) (ι : Fin n → Fin S.t) (mem : ∀ j, j ∈ S.part (ι j)) :
    Coherent S.M S.P (S.Λ ∘ ι) := by
  intro z hz j hj
  let i := ι j
  let f := (Function.Embedding.subtype (fun e ↦ e ∈ S.part i))
  have ne : z ∘ f ≠ 0 := fun h ↦ hj (congrFun h ⟨j,mem j⟩)
  have inside : (fun e ↦ (z (f e) : ℚ)) ∈ kernel (S.M.submatrix id f) := by
    change overQ (S.M.submatrix id f) *ᵥ _ = 0
    ext u
    obtain ⟨k,hk⟩ := hs.1.2.2 u
    by_cases hi : k = i
    · subst k
      refine (Fintype.sum_of_injective f f.injective _ _ ?_ ?_).trans (congrFun hz.2.1 u)
      · intro e he
        have off : e ∉ S.part i := fun h ↦ he ⟨⟨_,h⟩,rfl⟩
        simp [overQ,hk e off]
      intro e; rfl
    apply sum_eq_zero
    intro e _
    have off := disjoint_left.mp (hs.1.2.1 (Ne.symm hi)) e.property
    simp [overQ,hk _ off,f]
  obtain ⟨block,off⟩ := absorption_aux_component S.M f hz ne inside
  constructor
  · rw [absorption_aux_submul _ f _ off]
    exact hs.2.2 i _ block
  intro k he
  have e : ι k = i := by
    by_contra h
    apply he
    apply off
    rintro ⟨a,rfl⟩
    exact disjoint_left.mp (hs.1.2.1 h) (mem _) a.property
  exact congrArg S.Λ e

section

variable (M : Matrix (Fin m) (Fin n) ℤ) (P : Matrix (Fin v) (Fin n) ℤ)

abbrev pivot := frame M ∅

private def base (tu : TU M) : Fin (overQ M).rank ↪ Fin n where
  toFun := (pivot M).I
  inj' := by
    intro i j h
    have unit := Pivots.representingSeparation_aux_picked (pivot M) tu
    by_contra ne
    have e : (1 : Matrix (Fin (overQ M).rank) (Fin (overQ M).rank) ℤ) i i =
        (1 : Matrix (Fin (overQ M).rank) (Fin (overQ M).rank) ℤ) i j := by
      rw [← unit,submatrix_apply,submatrix_apply,h]
    simp [ne] at e

def residual := P - P.submatrix id (pivot M).I * table M ∅

private lemma clears (tu : TU M) : (residual M P).submatrix id (base M tu) = 0 := by
  ext u i
  have unit : (table M ∅).submatrix id (base M tu) = 1 :=
    Pivots.representingSeparation_aux_picked (pivot M) tu
  change P u (base M tu i) - (P.submatrix id (base M tu) * table M ∅) u (base M tu i) = 0
  simp [Matrix.mul_apply,basic unit,mul_ite]

lemma equal_kernel (tu : TU M) : kernel (table M ∅) = kernel M := by
  ext x
  exact (Pivots.representingSeparation_aux_kernel (pivot M) ℚ tu x).symm

lemma reads (x : Fin n → ℚ) (hx : x ∈ kernel (table M ∅)) :
    overQ (residual M P) *ᵥ x = overQ P *ᵥ x := by
  change overQ (table M ∅) *ᵥ x = 0 at hx
  have he : overQ (residual M P) =
      overQ P - overQ (P.submatrix id (pivot M).I) * overQ (table M ∅) := by
    have map {d} (A : Matrix (Fin v) (Fin d) ℤ) (B : Matrix (Fin d) (Fin n) ℤ) :
        overQ (P - A * B) = overQ P - overQ A * overQ B := by
      unfold overQ
      rw [Matrix.map_sub _ (map_sub _),Matrix.map_mul]
    exact map _ _
  rw [he,sub_mulVec,← mulVec_mulVec,hx,mulVec_zero,sub_zero]

private lemma keeps (tu : TU M) {L : Fin n → TerminalList v} (h : Coherent M P L) :
    Coherent (table M ∅) (residual M P) L := by
  intro z hz j hj
  have he : residual M P *ᵥ z = P *ᵥ z := by
    ext i
    apply Int.cast_injective (α := ℚ)
    simpa [overQ,mulVec,dotProduct,rat] using congrFun (reads M P (rat z) hz.2.1) i
  rw [he]
  rw [equal_kernel M tu] at hz
  exact h z hz j hj

end

/-- The pivot normalization retains all columns, including isolated ones. -/
structure Split (n v : ℕ) where
  p : ℕ
  T : Matrix (Fin p) (Fin n) ℤ
  b : Fin p ↪ Fin n
  P : Matrix (Fin v) (Fin n) ℤ
  L : Fin n → TerminalList v
  unit : T.submatrix id b = 1
  zero : P.submatrix id b = 0
  tu : TU T
  ok : Coherent T P L

def split (M : Matrix (Fin m) (Fin n) ℤ) (P : Matrix (Fin v) (Fin n) ℤ)
    (L : Fin n → TerminalList v) (tu : TU M) (h : Coherent M P L) : Split n v :=
  ⟨_,table M ∅,base M tu,residual M P,L,Pivots.representingSeparation_aux_picked _ tu,
    clears M P tu,Pivots.representingSeparation_aux_tu _ tu,keeps M P tu h⟩

end threeTerminalsAndTheMinorSet_aux_normal

namespace threeTerminalsAndTheMinorSet_aux_ground

open Finset hiding restrict
open threeTerminalsAndTheMinorSet_aux_normal

variable {v n : ℕ}

def up (L : TerminalList v) : TerminalList (v+2) :=
  ⟨false,Fin.append L.sign (fun j ↦ if j = 0 ∧ L.grounded then some 1 else none)⟩

end threeTerminalsAndTheMinorSet_aux_ground

namespace threeTerminalsAndTheMinorSet_aux_erase

open Finset hiding restrict
open threeTerminalsAndTheMinorSet_aux_normal
open threeTerminalsAndTheMinorSet_aux_ground

variable {n m v r d : ℕ}

def ownerOf (V : TUBlocks n) (sys : System V) (e) := (sys.2.1 e).choose

lemma onPart (V : TUBlocks n) (sys : System V) (e) :
    e ∈ V.part (ownerOf V sys e) := (sys.2.1 e).choose_spec

def initial (S : TUBlocks n) (hs : System S) :=
  split S.M S.P (S.Λ ∘ ownerOf S hs) (private_tu hs) (coherent hs _ (onPart S hs))

end threeTerminalsAndTheMinorSet_aux_erase

namespace threeTerminalsAndTheMinorSet_aux_code

open GroupSFM
open Finset hiding restrict
open threeTerminalsAndTheMinorSet_aux_normal
open threeTerminalsAndTheMinorSet_aux_ground threeTerminalsAndTheMinorSet_aux_erase
open Shared

variable {Ω : Type} {E : Env Ω} {m n v : Ω → ℕ}
    {D : ∀ u, Split (n u) (v u)}

def norm {n v : ℕ} (D : Split n v) : Value :=
  .pair (.idx n) (.pair (.indices fun j ↦ (D.b j).val)
    (.pair (.integerMatrix D.T) (.integerMatrix D.P)))

lemma normalize {M : ∀ u, Matrix (Fin (m u)) (Fin (n u)) ℤ}
    {P : ∀ u, Matrix (Fin (v u)) (Fin (n u)) ℤ} {L : ∀ u, Fin (n u) → TerminalList (v u)}
    (tu : ∀ u, TU (M u)) (ok : ∀ u, Coherent (M u) (P u) (L u))
    (hn : SP E (fun u ↦ .idx (n u))) (hm : SP E (fun u ↦ .mat (overQ (M u))))
    (hp : SP E (fun u ↦ .mat (overQ (P u)))) :
    SP E (fun u ↦ norm (split (M u) (P u) (L u) (tu u) (ok u))) := by
  have hb := hm.representingSeparation_aux_shoreChart hn.empty
  have ht : SP E (fun u ↦ .mat (overQ (findingSeparation_aux_search.table (M u) ∅))) :=
    GroupConstrainedIP.Resign.chartProgram hm hn hb tu (fun u ↦ (pivot (M u)).basis)
  have sub := coordinatesAtASeparation_aux_sub hp
    ((hp.representingSeparation_aux_columnsZ hb).representingSeparation_aux_matrixMulZ ht hn) hn
  have hr : SP E (fun u ↦ .mat (overQ (residual (M u) (P u)))) := by
    refine sub.congr fun u ↦ congrArg Value.mat ?_
    unfold threeTerminalsAndTheMinorSet_aux_normal.residual overQ
    rw [Matrix.map_sub _ (map_sub _)]
  exact hn.both (hb.both (ht.both hr))

end threeTerminalsAndTheMinorSet_aux_code

namespace threeTerminalsAndTheMinorSet_aux_signed

open Shared Shared.Gain Module

variable {n r : ℕ} {S : TUBlocks n} {C : Finset (Fin S.v)}

def Packed (S : TUBlocks n) (C : Finset (Fin S.v)) (k : ℕ) :=
  ∃ Z : Fin k → S.linkGraph.Cycle,
    (∀ j, (Z j).Unbalanced ∧ Set.range (Z j).vertex ⊆ ↑C) ∧
    Pairwise fun i j ↦ Disjoint (Set.range (Z i).vertex) (Set.range (Z j).vertex)

private lemma bounded (S : TUBlocks n) (C : Finset (Fin S.v)) :
    BddAbove {k | Packed S C k} := by
  refine ⟨S.v,?_⟩
  rintro k ⟨Z,_,dis⟩
  let f := fun i ↦ (Z i).vertex ⟨0,(Z i).positive⟩
  have inj : Function.Injective f := by
    intro i j h
    by_contra ne
    exact Set.disjoint_left.mp (dis ne) (Set.mem_range_self _) ⟨_,h.symm⟩
  simpa using Fintype.card_le_of_injective f inj

lemma pick {k : ℕ} (le : k ≤ packing S C) : Packed S C k := by
  have h : {k | Packed S C k}.Nonempty := ⟨0,Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  obtain ⟨Z,neg,dis⟩ := (show Packed S C (packing S C) from Nat.sSup_mem h (bounded S C))
  exact ⟨fun i ↦ Z (Fin.castLE le i),fun _ ↦ neg _,
    fun _ _ ne ↦ dis (fun e ↦ ne (Fin.castLE_injective le e))⟩

theorem signs (S : TUBlocks n) (X : Set (Fin S.v))
    (no : ¬ ∃ C : S.linkGraph.Cycle, C.Unbalanced ∧ Set.range C.vertex ⊆ X) :
    ∃ s : X → ℤˣ, ∀ e (v w : X), S.linkGraph.Joins e v w → S.linkGraph.σ e = s v * s w := by
  let H : Cut.PortGraph (Fin S.v) {e : S.Link // S.IsLink e} Empty (ZMod 2) :=
    ⟨S.linkGraph, fun e ↦ e.property.1.ne, Empty.elim, Empty.elim, ∅, 0, 0⟩
  exact (Cut.unbalancedClosedWalks H).2.1 X no

def shape (S : TUBlocks n) (f : Fin r → Fin S.v) (x : Fin r → ℤ) :=
  x = 0 ∨ (∃ i a, x = signedUnit i a) ∨
    ∃ i j a b, i ≠ j ∧ x = signedUnit i a + signedUnit j b ∧
      ∃ e, S.linkGraph.Joins e (f i) (f j) ∧ S.linkGraph.σ e = -(a * b)

theorem subshape {f : Fin r → Fin S.v}
    (inj : Function.Injective f) {v : Fin S.v → ℤ}
    (hv : shape S id v) :
    shape S f (v ∘ f) := by
  have on (i a) : signedUnit (f i) a ∘ f = signedUnit i a := by
    ext; simp [signedUnit, inj.eq_iff]
  have off (i a) (h : i ∉ Set.range f) : signedUnit i a ∘ f = 0 := by
    ext j
    simp [signedUnit, show f j ≠ i from fun e ↦ h ⟨j, e⟩]
  rcases hv with h|⟨i, a, h⟩|⟨i, j, a, b, ne, h, he⟩ <;> subst v
  · exact Or.inl rfl
  · by_cases hi : i ∈ Set.range f
    · obtain ⟨l, rfl⟩ := hi
      exact Or.inr (Or.inl ⟨l, a, on l a⟩)
    exact Or.inl (off i a hi)
  · change shape S f (signedUnit i a ∘ f + signedUnit j b ∘ f)
    by_cases hi : i ∈ Set.range f
    · obtain ⟨l, rfl⟩ := hi
      rw [on]
      by_cases hj : j ∈ Set.range f
      · obtain ⟨t, rfl⟩ := hj
        rw [on]
        exact Or.inr (Or.inr ⟨l, t, a, b, fun h ↦ ne (congrArg f h), rfl, he⟩)
      rw [off j b hj, add_zero]
      exact Or.inr (Or.inl ⟨l, a, rfl⟩)
    rw [off i a hi, zero_add]
    by_cases hj : j ∈ Set.range f
    · obtain ⟨t, rfl⟩ := hj
      exact Or.inr (Or.inl ⟨t, b, on t b⟩)
    exact Or.inl (off j b hj)

theorem simple {f : Fin r → Fin S.v} {v : Fin r → ℤ}
    (shape : shape S f v) : Reading.Simple v := by
  have eq (i : Fin r) (a : ℤˣ) : ∃ b, signedUnit i a = Reading.unit (i, b) := by
    rcases Int.units_eq_one_or a with h|h <;> subst a
    · exact ⟨true, by ext; simp [signedUnit, Reading.unit, Stable.Box.act]⟩
    · exact ⟨false, by ext; simp [signedUnit, Reading.unit, Stable.Box.act]⟩
  rcases shape with h|⟨i, a, h⟩|⟨i, j, a, b, ne, h, _⟩
  · exact Or.inl h
  · obtain ⟨s, hs⟩ := eq i a
    exact Or.inr (Or.inl ⟨(i,s), h.trans hs⟩)
  obtain ⟨s, hs⟩ := eq i a
  obtain ⟨t, ht⟩ := eq j b
  exact Or.inr (Or.inr ⟨(i,s), (j,t), ne, by rw [h, hs, ht]⟩)

abbrev bin (A : Matrix (Fin r) (Fin r) ℤ) :=
  A.map (Int.castRingHom (ZMod 2))

abbrev nullSpace (A : Matrix (Fin r) (Fin r) ℤ) :=
  LinearMap.ker (bin A).mulVecLin

private def coord (A : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) :
    nullSpace A →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj i).comp (nullSpace A).subtype

/-- In a nonsingular minor every nonzero binary coordinate class contains an
unbalanced cycle. Otherwise switching on this class supplies a nonzero
integral kernel vector supported there. -/
private theorem cycle {f : Fin r → Fin S.v}
    {A : Matrix (Fin r) (Fin r) ℤ} (shape : ∀ e, shape S f (A e))
    (nz : A.det ≠ 0) (p : nullSpace A →ₗ[ZMod 2] ZMod 2)
    (seen : p ∈ Set.range (coord A)) (live : p ≠ 0) :
    ∃ C : S.linkGraph.Cycle, C.Unbalanced ∧
      Set.range C.vertex ⊆ f '' {i | coord A i = p} := by
  let c := coord A
  let X := f '' {i | c i = p}
  by_contra bad
  obtain ⟨s, good⟩ := signs S X bad
  let x := fun i ↦ if h : c i = p then (s ⟨f i, i, h, rfl⟩ : ℤ) else 0
  have modtwo (i : Fin r) (a : ℤˣ) (y : Fin r → ZMod 2) :
      (fun j ↦ (signedUnit i a j : ZMod 2)) ⬝ᵥ y = y i := by
    rcases Int.units_eq_one_or a with h|h <;> subst a <;>
      simp [signedUnit, dotProduct, ite_mul, ZMod.neg_eq_self_mod_two]
  have unit (i : Fin r) (a : ℤˣ) : signedUnit i a ⬝ᵥ x = (a : ℤ) * x i := by
    simp [signedUnit, dotProduct, ite_mul]
  have hx : A *ᵥ x = 0 := by
    funext e
    change A e ⬝ᵥ x = 0
    have hz (y : nullSpace A) :
        (fun k ↦ (A e k : ZMod 2)) ⬝ᵥ y.val = 0 :=
      congrFun (LinearMap.mem_ker.mp y.property) e
    rcases shape e with h | ⟨i, a, h⟩ | ⟨i, j, a, b, _, h, l, hl, sl⟩
    · rw [h, zero_dotProduct]
    · have hc : c i = 0 := by
        apply LinearMap.ext
        intro y
        exact (modtwo i a y.val).symm.trans (by rw [← h]; exact hz y)
      have hi : c i ≠ p := fun he ↦ live (he.symm.trans hc)
      rw [h, unit]
      simp [x, hi]
    have eq : c i = c j := by
      apply LinearMap.ext
      intro y
      have H := hz y
      rw [h] at H
      simp only [Pi.add_apply, Int.cast_add] at H
      change ((fun k ↦ (signedUnit i a k : ZMod 2)) +
        fun k ↦ (signedUnit j b k : ZMod 2)) ⬝ᵥ y.val = 0 at H
      rw [add_dotProduct, modtwo, modtwo, ← sub_neg_eq_add, ZMod.neg_eq_self_mod_two] at H
      exact sub_eq_zero.mp H
    rw [h, add_dotProduct, unit, unit]
    by_cases hi : c i = p
    · have hj := eq.symm.trans hi
      let u : X := ⟨f i, i, hi, rfl⟩
      let v : X := ⟨f j, j, hj, rfl⟩
      have e' : s u * s v = -(a * b) := (good l u v hl).symm.trans sl
      have diff : a * s u = -(b * s v) := by
        calc
          _ = a * (s u * s v) * s v := by rw [mul_assoc a, mul_assoc, Int.units_mul_self, mul_one]
          _ = _ := by rw [e', mul_neg, ← mul_assoc, Int.units_mul_self, one_mul, neg_mul]
      simp only [x, dite_eq_left hi, dite_eq_left hj]
      exact add_eq_zero_iff_eq_neg.mpr (congrArg Units.val diff)
    have hj : c j ≠ p := fun he ↦ hi (eq.trans he)
    simp [x, hi, hj]
  have zero : x = 0 := (mulVec_injective_of_det_ne_zero nz) (hx.trans (mulVec_zero _).symm)
  obtain ⟨i, hi⟩ := seen
  change c i = p at hi
  have h := congrFun zero i
  simp [x, hi] at h

theorem upper {f : Fin r → Fin S.v} (inj : Function.Injective f)
    (insideC : ∀ i, f i ∈ C) (A : Matrix (Fin r) (Fin r) ℤ)
    (h : ∀ e, shape S f (A e)) (nz : A.det ≠ 0) :
    r - (bin A).rank ≤ packing S C := by
  let K := nullSpace A
  let c := coord A
  let U := {p : K →ₗ[ZMod 2] ZMod 2 // p ∈ Set.range c ∧ p ≠ 0}
  let _ : Finite U := Set.Finite.to_subtype ((Set.finite_range c).subset
    (show {p | p ∈ Set.range c ∧ p ≠ 0} ⊆ Set.range c from fun _ h ↦ h.1))
  let _ : Fintype U := Fintype.ofFinite U
  have bound : Fintype.card U ≤ packing S C := by
    let q := packing S C
    by_contra! lt
    have le : Fintype.card (Fin (q+1)) ≤ Fintype.card U := by simpa using Nat.succ_le_of_lt lt
    let g := Function.Embedding.nonempty_of_card_le le |>.some
    choose W neg inside using fun i ↦ cycle h nz
      (g i).val (g i).property.1 (g i).property.2
    apply (show ¬ Packed S C (q+1) from fun a ↦
      (Nat.not_succ_le_self q) (le_csSup (bounded S C) a))
    refine ⟨W,fun i ↦ ⟨neg i,?_⟩,?_⟩
    · intro u hu
      obtain ⟨j,_,rfl⟩ := inside i hu
      exact insideC j
    intro i j ne
    apply Set.disjoint_left.mpr
    intro v hi hj
    obtain ⟨l, hl, el⟩ := inside i hi
    obtain ⟨t, ht, et⟩ := inside j hj
    obtain rfl := inj (el.trans et.symm)
    exact ne (g.injective (Subtype.ext (Eq.trans (Eq.symm hl) ht)))
  let eval : K →ₗ[ZMod 2] (U → ZMod 2) :=
    { toFun := fun x p ↦ p.val x
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add ..
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul .. }
  have one : Function.Injective eval := by
    intro x y eq
    apply Subtype.ext
    funext i
    by_cases hi : c i = 0
    · change c i x = c i y
      rw [hi]; rfl
    exact congrFun eq (⟨c i, ⟨Set.mem_range_self _, hi⟩⟩ : U)
  have dim := LinearMap.finrank_le_finrank_of_injective one
  rw [finrank_pi] at dim
  have rk := (bin A).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at rk
  change (bin A).rank + finrank (ZMod 2) K = r at rk
  change r - (bin A).rank ≤ _
  omega

end threeTerminalsAndTheMinorSet_aux_signed
end GroupOptimization.DeltaModularIP
end
