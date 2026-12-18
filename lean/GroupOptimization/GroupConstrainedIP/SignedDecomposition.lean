import Challenges.GroupConstrainedIP.TreeEncoding
import Challenges.GroupConstrainedIP.TreeShape
import GroupOptimization.GroupConstrainedIP.Lemmas.BinaryTreeConstruction
import GroupOptimization.GroupConstrainedIP.Lemmas.SignedDecomposition
import GroupOptimization.GroupConstrainedIP.Lemmas.TUAlgorithm

/-!
# Theorem 5.1. Signed decomposition
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra StarRefinement Assembly Signed Circuits Matrix
open scoped Classical


variable {n b k p e : ℕ} {S : SignedTree n b k}

private theorem signedDecomposition_aux_projHead {v : ℕ} (a b : Fin e → Fin v) :
    ArcEndpoints.head ⟨a,b⟩ = b := rfl

private theorem signedDecomposition_aux_projTail {v : ℕ} (a b : Fin e → Fin v) :
    ArcEndpoints.tail ⟨a,b⟩ = a := rfl

attribute [local simp] signedDecomposition_aux_projHead signedDecomposition_aux_projTail

/-! ## Lifting the binary projection -/

/-- A ternary vector reducing to zero vanishes. -/
private theorem signedDecomposition_aux_zero (a : ℤ) (ha : |a| ≤ 1) (hz : (a : Binary) = 0) :
    a = 0 := by
  obtain ⟨z,hz'⟩ := (sign_iff_abs_le _).mpr ha
  rw [← hz'] at hz ⊢
  cases z <;> first | rfl | exact absurd hz (by decide)

/-- Reduction of a TU kernel is onto. Sign the support of the binary vector by
Ghouila-Houri. The row sums are even and ternary, hence zero. -/
private theorem signedDecomposition_aux_reduce {A : Mat ℤ p n} (hu : TotallyUnimodular A)
    (x : Fin n → Binary) :
    Traces.castM Binary A *ᵥ x = 0 ↔
      ∃ w : Fin n → ℤ, A *ᵥ w = 0 ∧ ∀ i, (w i : Binary) = x i := by
  have red (w : Fin n → ℤ) (h : ∀ i, (w i : Binary) = x i) (i : Fin p) :
      ((A *ᵥ w) i : Binary) = (Traces.castM Binary A *ᵥ x) i := by
    simp [Traces.castM,mulVec,dotProduct,h]
  constructor
  · intro hx
    obtain ⟨w,hw,hb⟩ := (Traces.by_signs A).mp hu (Finset.univ.filter fun i ↦ x i ≠ 0)
    have h (i) : (w i : Binary) = x i := by
      by_cases hi : x i = 0
      · have hz : w i = 0 := by simpa [hi] using hw i
        simp [hi,hz]
      have he : x i = 1 := (show ∀ a : Binary, a ≠ 0 → a = 1 by decide) _ hi
      have ht : |w i| = 1 := by simpa [hi] using hw i
      rcases eq_or_eq_neg_of_abs_eq ht with hs|hs <;> rw [hs,he] <;> decide
    exact ⟨w,funext fun i ↦ signedDecomposition_aux_zero _ (hb i) (by rw [red w h,hx]; rfl),h⟩
  rintro ⟨w,hw,h⟩
  ext i
  rw [← red w h,hw]
  simp

/-- Eliminating the unmarked positions gives a TU matrix. If the binary kernel
projects onto the marker, that matrix vanishes modulo two, hence integrally. -/
private theorem signedDecomposition_aux_onto {A : Mat ℤ p e} (hu : TotallyUnimodular A)
    (L : Set (Fin e))
    (hs : ∀ x : Fin e → Binary, ∃ y, Traces.castM Binary A *ᵥ y = 0 ∧ Set.EqOn y x L)
    (z : Fin e → ℤ) : ∃ v, A *ᵥ v = 0 ∧ Set.EqOn v z L := by
  let M := A.submatrix id (fun i : ↥Lᶜ ↦ i.val)
  have hm : TotallyUnimodular (M.fromCols A) := by
    have eq : M.fromCols A = A.submatrix id (Sum.elim (fun i : ↥Lᶜ ↦ i.val) id) := by
      ext i (j|j) <;> rfl
    rw [eq]
    exact hu.submatrix _ _
  obtain ⟨B,hB,h⟩ := Traces.project M A hm
  have hz (x : Fin e → Binary) : Traces.castM Binary B *ᵥ x = 0 := by
    obtain ⟨y,hy,he⟩ := hs x
    apply (h Binary x).mpr
    refine ⟨fun i ↦ (x-y) i.val,?_⟩
    rw [← sub_zero (Traces.castM Binary A *ᵥ x),← hy,← mulVec_sub]
    ext i
    change (∑ t : ↥Lᶜ, (Traces.castM Binary A i t.val) * (x-y) t.val) =
      ∑ t, (Traces.castM Binary A i t) * (x-y) t
    rw [← Finset.sum_subtype Lᶜ.toFinset (fun _ ↦ Set.mem_toFinset)
      (fun t ↦ Traces.castM Binary A i t * (x-y) t)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    have ha' : a ∈ L := by simpa using ha
    simp [he ha']
  have zb : B = 0 := by
    ext i j
    apply signedDecomposition_aux_zero _ ((sign_iff_abs_le _).mp (hB.apply i j))
    simpa [Traces.castM] using congrFun (hz (Pi.single j 1)) i
  have hzero : Traces.castM ℤ B *ᵥ z = 0 := by simp [zb]
  obtain ⟨y,hy⟩ := (h ℤ z).mp hzero
  rw [Traces.cast_int,Traces.cast_int] at hy
  let w (i : Fin e) := if h : i ∈ Lᶜ then y ⟨i,h⟩ else 0
  have hw : A *ᵥ w = M *ᵥ y := by
    ext i
    change (∑ t, A i t * w t) = ∑ t : ↥Lᶜ, A i t.val * y t
    rw [← Finset.sum_subset (Finset.subset_univ Lᶜ.toFinset)
      (f := fun t ↦ A i t * w t) (by intro t _ ht; simp [w,show t ∈ L by simpa using ht])]
    rw [Finset.sum_subtype Lᶜ.toFinset (fun _ ↦ Set.mem_toFinset)]
    apply Finset.sum_congr rfl
    intro t _
    simp only [w,dite_eq_left t.property]
  exact ⟨z - w,by rw [mulVec_sub,hw,hy,sub_self],fun i hi ↦ by simp [w,hi]⟩

/-- Prescribe the actual integers at one marker without changing any parities. -/
private theorem signedDecomposition_aux_lift (v : S.Valid) (t : BinaryTree S) (u : Fin b) (j : Fin k)
    (x : Fin (S.cols u) → Binary) (hx : Kernel (S.display u) x)
    (z : Fin (S.cols u) → ℤ)
    (hz : ∀ i ∈ (S.slot u j).uses, (z i : Binary) = x i) :
    ∃ w : Fin (S.cols u) → ℤ, Kernel (S.display u) w ∧
      (∀ i, (w i : Binary) = x i) ∧ Set.EqOn w z (S.slot u j).uses := by
  obtain ⟨p,A,hA,H⟩ := Traces.display _ _ (v.shape u)
  obtain ⟨w,hw,he⟩ := (signedDecomposition_aux_reduce hA x).mp ((H Binary x).mpr hx)
  have hs (a : Fin (S.cols u) → Binary) :
      ∃ y, Traces.castM Binary A *ᵥ y = 0 ∧ Set.EqOn y a (S.slot u j).uses := by
    obtain ⟨y,hy,h⟩ := t.surjective u j a
    refine ⟨y,(H Binary y).mpr hy,?_⟩
    cases hm : S.slot u j with
    | empty => simp [Slot.uses]
    | single i =>
      rw [hm] at h
      exact Set.eqOn_singleton.mpr (congrFun h 0)
    | triple f =>
      rw [hm] at h
      rintro _ ⟨i,rfl⟩
      exact congrFun h i
  -- A correction for the half difference has even double and the prescribed difference.
  obtain ⟨a,ha,ha'⟩ := signedDecomposition_aux_onto hA _ hs (fun i ↦ (z i - w i) / 2)
  refine ⟨w + (2 : ℤ) • a,(H ℤ _).mp (by rw [Traces.cast_int,mulVec_add,mulVec_smul,hw,ha,smul_zero,add_zero]),?_,?_⟩
  · intro i
    have h2 : ((2 : ℤ) : Binary) = 0 := by decide
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,h2,zero_mul,
      add_zero,he]
  intro i hi
  have heven : 2 ∣ z i - w i := by
    change ((2 : ℕ) : ℤ) ∣ z i - w i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub,hz i hi,he,sub_self]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ha' hi]
  omega


/-- Propagate local choices across the tree. At an edge we can prescribe the
choice at one end and extend across the cut without disturbing that side. -/
private theorem signedDecomposition_aux_propagate {Y : Fin b → Type} [∀ u, Nonempty (Y u)]
    {α : Type} (T : Rooted b k) (F : ∀ u, Y u → Fin k → α)
    (step : ∀ j u v, ((T.parent j = u ∧ T.child j = v) ∨
        (T.parent j = v ∧ T.child j = u)) →
      ∀ x : Y u, ∃ y : Y v, F v y j = F u x j) :
    ∃ q : Fin k → α, ∀ u, ∃ y : Y u,
      ∀ j, T.parent j = u ∨ T.child j = u → F u y j = q j := by
  have extend (s : Finset (Fin k)) (r : Fin b) (x : Y r) :
      ∃ y : ∀ u, Y u, y r = x ∧
        ∀ j ∈ s, F (T.parent j) (y (T.parent j)) j = F (T.child j) (y (T.child j)) j := by
    induction s using Finset.induction_on generalizing r x with
    | empty =>
      refine ⟨fun u ↦ if e : r = u then e ▸ x else Classical.arbitrary _,by simp,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨a,hr,ha⟩ := ih r x
      let same (u) := (u ∈ T.branch j ↔ r ∈ T.branch j)
      have merge (u v) (hu : same u) (hv : ¬same v)
          (ord : (T.parent j = u ∧ T.child j = v) ∨ (T.parent j = v ∧ T.child j = u)) :
          ∃ y : ∀ u, Y u, y r = x ∧ ∀ i ∈ insert j s,
            F (T.parent i) (y (T.parent i)) i = F (T.child i) (y (T.child i)) i := by
        obtain ⟨z,hz⟩ := step j u v ord (a u)
        obtain ⟨c,hc,hc'⟩ := ih v z
        refine ⟨fun w ↦ if same w then a w else c w,by simp [same,hr],?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [hu,hv,hc,hz]
        have he : same (T.parent i) ↔ same (T.child i) := by
          unfold same
          rw [T.cut j i (by rintro rfl; contradiction)]
        by_cases h : same (T.child i)
        · simpa only [ite_eq_left h,ite_eq_left (he.mpr h)] using ha i hi
        · simpa only [ite_eq_right h,ite_eq_right (he.not.mpr h)] using hc' i hi
      by_cases h : r ∈ T.branch j
      · exact merge (T.child j) (T.parent j) (by simp [same,h,T.inside])
          (by simp [same,h,T.outside]) (.inr ⟨rfl,rfl⟩)
      exact merge (T.parent j) (T.child j) (by simp [same,h,T.outside])
        (by simp [same,h,T.inside]) (.inl ⟨rfl,rfl⟩)
  obtain ⟨y,_,hy⟩ := extend Finset.univ T.root (Classical.arbitrary _)
  refine ⟨fun j ↦ F (T.parent j) (y (T.parent j)) j,fun u ↦ ⟨y u,?_⟩⟩
  rintro j (rfl|rfl)
  · rfl
  exact (hy j (Finset.mem_univ _)).symm

private theorem signedDecomposition_aux_ends {u v : Fin b} {j : Fin k}
    (h : (S.tree.parent j = u ∧ S.tree.child j = v) ∨
      (S.tree.parent j = v ∧ S.tree.child j = u)) (V : S.Valid) :
    S.incident u j ∧ S.incident v j ∧ arity (S.slot u j) = arity (S.slot v j) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨.inl rfl,.inr rfl,V.paired _⟩
  exact ⟨.inr rfl,.inl rfl,(V.paired _).symm⟩

private theorem signedDecomposition_aux_copy {d : ℕ} {s : Slot e} {t : Slot d} (h : arity s = arity t)
    (hd : t.distinct) (x : Fin e → ℤ) (y : Fin d → Binary)
    (hm : marker (fun i ↦ (x i : Binary)) s = marker y t) :
    ∃ z : Fin d → ℤ, (∀ i ∈ t.uses, (z i : Binary) = y i) ∧
      ∀ w : Fin d → ℤ, Set.EqOn w z t.uses → t.trace w = s.trace x := by
  cases s <;> cases t <;> simp only [arity] at h <;> try contradiction
  · exact ⟨0,by simp [Slot.uses],fun _ _ ↦ rfl⟩
  · rename_i i j
    refine ⟨fun _ ↦ x i,?_,fun w he ↦ ?_⟩
    · rintro a (rfl : a = j)
      exact congrFun hm 0
    simp [Slot.trace,show w j = x i from he (Set.mem_singleton j)]
  · rename_i f g
    have hi : Function.Injective g := hd
    refine ⟨Function.extend g (x ∘ f) 0,?_,fun w he ↦ ?_⟩
    · rintro _ ⟨i,rfl⟩
      rw [hi.extend_apply]
      exact congrFun hm i
    have he' (i) : w (g i) = x (f i) :=
      (he (Set.mem_range_self i)).trans (hi.extend_apply _ _ i)
    simp [Slot.trace,he']

private theorem signedDecomposition_aux_up (V : S.Valid) (B : BinaryTree S)
    {z : Fin n → Binary} (hz : BinaryProjection S z) :
    ∃ w : Fin n → ℤ, S.Matched w ∧ ∀ i, (w i : Binary) = z i := by
  obtain ⟨q,hq⟩ := hz
  choose x hx hp hm using hq
  let Y (u) := {w : Fin (S.cols u) → ℤ // Kernel (S.display u) w ∧
    ∀ i, (w i : Binary) = x u i}
  have hY (u) : Nonempty (Y u) := by
    obtain ⟨p,A,hA,H⟩ := Traces.display _ _ (V.shape u)
    obtain ⟨w,hw,h⟩ := (signedDecomposition_aux_reduce hA (x u)).mp ((H Binary _).mpr (hx u))
    exact ⟨w,(H ℤ _).mp (by simpa using hw),h⟩
  let F (u) (w : Y u) (j) := (S.slot u j).trace w.val
  obtain ⟨a,ha⟩ := signedDecomposition_aux_propagate S.tree F (by
    intro j u v h w
    obtain ⟨hu,hv,har⟩ := signedDecomposition_aux_ends h V
    obtain ⟨r,hr,he⟩ := signedDecomposition_aux_copy har (V.distinct v j) w.val (x v) (by
      simp only [w.property.2,hm u j hu,hm v j hv])
    obtain ⟨b,hb,hc,hd⟩ := signedDecomposition_aux_lift V B v j (x v) (hx v) r hr
    exact ⟨⟨b,hb,hc⟩,he b hd⟩)
  choose w hw using ha
  choose owner ho uniq using fun i ↦ show ∃ u, (S.pos u i).isSome ∧ ∀ v,
    (S.pos v i).isSome → v = u from V.owns i
  choose idx hi using fun i ↦ Option.isSome_iff_exists.mp (ho i)
  refine ⟨fun i ↦ (w (owner i)).val (idx i),⟨a,fun u ↦
    ⟨(w u).val,(w u).property.1,?_,hw u⟩⟩,fun i ↦
      ((w (owner i)).property.2 _).trans (hp _ _ _ (hi i))⟩
  intro i j hj
  obtain rfl := uniq i u (by simp [hj])
  rw [Option.some.inj (hj.symm.trans (hi i))]


/-- Equal triple traces determine the three entries up to one common constant. -/
private theorem signedDecomposition_aux_adjust {d : ℕ} {s : Slot e} {t : Slot d} (h : arity s = arity t)
    (x : Fin e → ℤ) (y : Fin d → ℤ) (ht : s.trace x = t.trace y) :
    ∃ a : Fin d → ℤ, (∀ i ∉ t.uses, a i = 0) ∧
      (t.short → a = 0) ∧ (∀ i ∈ t.uses, ∀ j ∈ t.uses, a i = a j) ∧
      t.trace (y + a) = t.trace y ∧
      marker (fun i ↦ ((y + a) i : Binary)) t = marker (fun i ↦ (x i : Binary)) s := by
  cases s <;> cases t <;> simp only [arity] at h <;> try contradiction
  · exact ⟨0,fun _ _ ↦ rfl,fun _ ↦ rfl,fun _ _ _ _ ↦ rfl,rfl,rfl⟩
  · rename_i i j
    have he : x i = y j := congrFun ht 0
    exact ⟨0,fun _ _ ↦ rfl,fun _ ↦ rfl,fun _ _ _ _ ↦ rfl,by rw [add_zero],
      by simp [marker,he]⟩
  rename_i f g
  let c := x (f 0) - y (g 0)
  let a (i : Fin d) := if i ∈ Set.range g then c else 0
  have he (i) : (y + a) (g i) = x (f i) := by
    have e₁ : x (f 1) - x (f 0) = y (g 1) - y (g 0) := congrFun ht 1
    have e₂ : x (f 2) - x (f 1) = y (g 2) - y (g 1) := congrFun ht 2
    simp only [Pi.add_apply,a,ite_eq_left (Set.mem_range_self _),c]
    fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> omega
  refine ⟨a,fun i hi ↦ ite_eq_right hi,fun h ↦ False.elim h,?_,?_,?_⟩
  · exact fun _ hi _ hj ↦ (ite_eq_left hi).trans (ite_eq_left hj).symm
  · rw [← ht]
    simp [Slot.trace,he]
  exact funext fun i ↦ congrArg (Int.cast (R := Binary)) (he i)

private theorem signedDecomposition_aux_down (V : S.Valid) {w : Fin n → ℤ} (hw : S.Matched w) :
    BinaryProjection S fun i ↦ (w i : Binary) := by
  obtain ⟨q,hq⟩ := hw
  let Y (u) := {y : Fin (S.cols u) → ℤ // Kernel (S.display u) y ∧
    (∀ i j, S.pos u i = some j → y j = w i) ∧
    ∀ j, S.incident u j → (S.slot u j).trace y = q j}
  have hY (u) : Nonempty (Y u) := by obtain ⟨y,h⟩ := hq u; exact ⟨y,h⟩
  let F (u) (y : Y u) (j) := marker (fun i ↦ (y.val i : Binary)) (S.slot u j)
  obtain ⟨r,hr⟩ := signedDecomposition_aux_propagate S.tree F (by
    intro j u v h x
    let y : Y v := Classical.arbitrary _
    obtain ⟨hu,hv,ha⟩ := signedDecomposition_aux_ends h V
    obtain ⟨a,ho,hs,hc,he,hm⟩ := signedDecomposition_aux_adjust ha x.val y.val
      ((x.property.2.2 j hu).trans (y.property.2.2 j hv).symm)
    refine ⟨⟨y.val + a,?_,?_,?_⟩,hm⟩
    · by_cases hshort : (S.slot v j).short
      · rw [hs hshort,add_zero]
        exact y.property.1
      have hk := ((V.line v j hshort).1 a ho).mpr hc
      obtain ⟨p,A,_,H⟩ := Traces.display _ _ (V.shape v)
      exact (H ℤ _).mp (by rw [mulVec_add,(H ℤ _).mpr y.property.1,(H ℤ _).mpr hk,zero_add])
    · intro i t ht
      have hz := ho t ((V.partition v t).mp (by simp [(V.inverse v t i).mpr ht]) j)
      rw [Pi.add_apply,hz,add_zero,y.property.2.1 i t ht]
    intro l hl
    rw [← y.property.2.2 l hl]
    by_cases hlj : l = j
    · subst l; exact he
    have eq (i) (hi : i ∈ (S.slot v l).uses) : (y.val + a) i = y.val i := by
      rw [Pi.add_apply,ho _ (V.apart v l j hlj _ hi),add_zero]
    cases e : S.slot v l with
    | empty => rfl
    | single i =>
      rw [e] at eq
      simp [Slot.trace,eq i (Set.mem_singleton i)]
    | triple f =>
      rw [e] at eq
      simp [Slot.trace,fun i ↦ eq (f i) (Set.mem_range_self i)])
  refine ⟨r,fun u ↦ ?_⟩
  obtain ⟨y,hy⟩ := hr u
  refine ⟨fun i ↦ (y.val i : Binary),?_,fun i j hj ↦
    congrArg (Int.cast (R := Binary)) (y.property.2.1 i j hj),hy⟩
  obtain ⟨p,A,hA,H⟩ := Traces.display _ _ (V.shape u)
  exact (H Binary _).mp ((signedDecomposition_aux_reduce hA _).mpr
    ⟨y.val,by simpa using (H ℤ _).mpr y.property.1,fun _ ↦ rfl⟩)

/-- The integer projection from Lemma 5.3 therefore has exactly the binary
kernel of the initial matrix. -/
private theorem signedDecomposition_aux_binary (V : S.Valid) (B : BinaryTree S)
    {A : Mat ℤ p n} (hu : TotallyUnimodular A)
    (h : ∀ w, A *ᵥ w = 0 ↔ S.Matched w) (x : Vec Binary n) :
    Traces.castM Binary A *ᵥ x = 0 ↔ BinaryProjection S x := by
  rw [signedDecomposition_aux_reduce hu x]
  constructor
  · rintro ⟨w,hw,he⟩
    rw [← funext he]
    exact signedDecomposition_aux_down V ((h _).mp hw)
  intro hx
  obtain ⟨w,hw,he⟩ := signedDecomposition_aux_up V B hx
  exact ⟨w,(h _).mpr hw,he⟩


/-! ## Projection onto the physical coordinates -/

private def signedDecomposition_aux_physical (n k : ℕ) : Set (Coordinates n k) :=
  Set.range Sum.inl

private def signedDecomposition_aux_index (n k : ℕ) : Fin n ≃ ↥(signedDecomposition_aux_physical n k) :=
  Equiv.ofInjective Sum.inl Sum.inl_injective

private theorem signedDecomposition_aux_scope (V : S.Valid) :
    signedDecomposition_aux_physical n k ⊆ scope S Finset.univ := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨u,hu,_⟩ := V.owns i
  exact ⟨u,Finset.mem_univ _,hu⟩

private theorem signedDecomposition_aux_image {R : Type} [CommRing R] (S : SignedTree n b k) (z : Fin n → R) :
    S.Matched z ↔ jointImage S Finset.univ (signedDecomposition_aux_physical n k)
      (z ∘ (signedDecomposition_aux_index n k).symm) := by
  let g := signedDecomposition_aux_index n k
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨Sum.elim z (Function.uncurry q),fun u _ ↦ ?_,?_⟩
    · obtain ⟨y,hy,hp,he⟩ := hq u
      exact ⟨y,hy,hp,fun j hj i ↦ congrFun (he j hj) i⟩
    intro a
    obtain ⟨i,rfl⟩ := g.surjective a
    exact congrArg z (g.symm_apply_apply i).symm
  rintro ⟨x,hx,he⟩
  refine ⟨fun j i ↦ x (.inr (j,i)),fun u ↦ ?_⟩
  obtain ⟨y,hy,hp,ht⟩ := hx u (Finset.mem_univ _)
  exact ⟨y,hy,fun a i hi ↦ (hp a i hi).trans ((he (g a)).trans
    (congrArg z (g.symm_apply_apply a))),fun j hj ↦ funext (ht j hj)⟩

section

variable {I : Type} [Fintype I] [DecidableEq I] (g : Fin n ≃ I)
  (J : Finset I) (P : Matrix ↥(Jᶜ) J ℤ)

/-- In the original column order use a zero equation on each basis row.
All the other equations are rows of the TU matrix [−P I]. -/
private def signedDecomposition_aux_matrix : Mat ℤ n n := fun i j ↦
  if hi : g i ∈ J then 0 else
  if hj : g j ∈ J then -P ⟨g i,Finset.mem_compl.mpr hi⟩ ⟨g j,hj⟩ else
    if i = j then 1 else 0

private theorem signedDecomposition_aux_matrixTU
    (h : TotallyUnimodular ((-P).fromCols (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ))) :
    TotallyUnimodular (signedDecomposition_aux_matrix g J P) := by
  let M := (-P).fromCols (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ)
  let A := M.fromRows (replicateRow Unit 0)
  let r (i) : ↥(Jᶜ) ⊕ Unit := if hi : g i ∈ J then .inr () else
    .inl ⟨g i,Finset.mem_compl.mpr hi⟩
  let c (j) : J ⊕ ↥(Jᶜ) := if hj : g j ∈ J then .inl ⟨g j,hj⟩ else
    .inr ⟨g j,Finset.mem_compl.mpr hj⟩
  have ha : TotallyUnimodular A :=
    (fromRows_replicateRow0_isTotallyUnimodular_iff M).mpr h
  have he : signedDecomposition_aux_matrix g J P = A.submatrix r c := by
    ext i j
    by_cases hi : g i ∈ J <;> by_cases hj : g j ∈ J <;>
      simp [signedDecomposition_aux_matrix,A,M,r,c,hi,hj,Matrix.one_apply,Subtype.ext_iff]
  rw [he]
  exact ha.submatrix _ _

private theorem signedDecomposition_aux_matrixKernel {R : Type} [CommRing R] (z : Fin n → R) :
    Traces.castM R (signedDecomposition_aux_matrix g J P) *ᵥ z = 0 ↔
      (fun i : ↥(Jᶜ) ↦ z (g.symm i.val)) =
        Traces.castM R P *ᵥ (fun j : J ↦ z (g.symm j.val)) := by
  let A := signedDecomposition_aux_matrix g J P
  have row (a : ↥(Jᶜ)) :
      (Traces.castM R A *ᵥ z) (g.symm a.val) =
        z (g.symm a.val) - (Traces.castM R P *ᵥ (fun j : J ↦ z (g.symm j.val))) a := by
    have ha := Finset.mem_compl.mp a.property
    let f (i : I) := Traces.castM R A (g.symm a.val) (g.symm i) * z (g.symm i)
    have e : (Traces.castM R A *ᵥ z) (g.symm a.val) = ∑ i, f i := by
      exact (Equiv.sum_comp g.symm (fun i ↦ Traces.castM R A (g.symm a.val) i * z i)).symm
    rw [e,← Finset.sum_add_sum_compl J,← Finset.sum_attach J,
      ← Finset.sum_attach Jᶜ,Finset.attach_eq_univ,Finset.attach_eq_univ]
    have left (i : J) : f i.val = -(Traces.castM R P a i * z (g.symm i.val)) := by
      simp [f,A,signedDecomposition_aux_matrix,Traces.castM,ha,i.property]
    have right (i : ↥(Jᶜ)) : f i.val = if a = i then z (g.symm i.val) else 0 := by
      by_cases e : a = i
      · subst i; simp [f,A,signedDecomposition_aux_matrix,Traces.castM,ha]
      have hne : a.val ≠ i.val := fun h ↦ e (Subtype.ext h)
      simp [f,A,signedDecomposition_aux_matrix,Traces.castM,ha,Finset.mem_compl.mp i.property,e,hne]
    simp only [left,right,Finset.sum_neg_distrib,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,sub_eq_add_neg,add_comm,mulVec,dotProduct]
  constructor
  · intro h
    exact funext fun i ↦ sub_eq_zero.mp ((row i).symm.trans (congrFun h _))
  intro h
  ext i
  by_cases hi : g i ∈ J
  · simp [Traces.castM,signedDecomposition_aux_matrix,hi,mulVec,dotProduct]
  have he := (row ⟨g i,Finset.mem_compl.mpr hi⟩).trans
    (sub_eq_zero.mpr (congrFun h ⟨g i,Finset.mem_compl.mpr hi⟩))
  simpa only [g.symm_apply_apply] using! he

end

private theorem signedDecomposition_aux_projection {J : Finset ↥(signedDecomposition_aux_physical n k)}
    {P : Matrix ↥(Jᶜ) J ℤ}
    (h : JointProjection S Finset.univ (signedDecomposition_aux_physical n k) J P) :
    let A := signedDecomposition_aux_matrix (signedDecomposition_aux_index n k) J P
    TotallyUnimodular A ∧ (∀ x, A *ᵥ x = 0 ↔ S.Matched x) ∧
      ∀ x, realMat A *ᵥ x = 0 ↔ S.Matched x := by
  let g := signedDecomposition_aux_index n k
  refine ⟨signedDecomposition_aux_matrixTU g J P h.1,fun x ↦ ?_,fun x ↦ ?_⟩
  · rw [signedDecomposition_aux_image,h.2.1]
    simpa only [Traces.cast_int] using! signedDecomposition_aux_matrixKernel g J P x
  rw [signedDecomposition_aux_image,h.2.2]
  exact signedDecomposition_aux_matrixKernel g J P x


/-! ## Signing only original columns -/

variable {R : Type} [CommRing R] {v : ℕ}

private def signedDecomposition_aux_flip (a : Fin e → Bool) (x : Fin e → R) (i : Fin e) :=
  if a i then -x i else x i

private theorem signedDecomposition_aux_twice (a : Fin e → Bool) (x : Fin e → R) :
    signedDecomposition_aux_flip a (signedDecomposition_aux_flip a x) = x := by
  funext i
  cases h : a i <;> simp [signedDecomposition_aux_flip,h]

private def signedDecomposition_aux_columns (a : Fin e → Bool) (A : Mat ℤ p e) : Mat ℤ p e :=
  fun i ↦ signedDecomposition_aux_flip a (A i)

private theorem signedDecomposition_aux_diag (a : Fin e → Bool) (A : Mat ℤ p e) :
    A * diagonal (fun i ↦ if a i then -1 else 1) = signedDecomposition_aux_columns a A := by
  ext i j
  cases h : a j <;> simp [signedDecomposition_aux_columns,signedDecomposition_aux_flip,h]

private theorem signedDecomposition_aux_cols (a : Fin e → Bool) (A : Mat ℤ p e) (x : Fin e → R) :
    Traces.castM R (signedDecomposition_aux_columns a A) *ᵥ x = Traces.castM R A *ᵥ signedDecomposition_aux_flip a x := by
  ext i
  simp only [mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  cases h : a j <;> simp [Traces.castM,signedDecomposition_aux_columns,signedDecomposition_aux_flip,h]

private def signedDecomposition_aux_reverse (a : Fin e → Bool) (G : Graph v e) : Graph v e :=
  ⟨fun i ↦ if a i then G.head i else G.tail i,
    fun i ↦ if a i then G.tail i else G.head i⟩

private theorem signedDecomposition_aux_connected (a : Fin e → Bool) (G : Graph v e) (h : ArcEndpoints.Connected G) :
    ArcEndpoints.Connected (signedDecomposition_aux_reverse a G) := by
  let graph (D : Graph v e) := SimpleGraph.fromRel fun u v ↦ ∃ i, D.tail i = u ∧ D.head i = v
  have eq : graph (signedDecomposition_aux_reverse a G) = graph G := by
    ext u w
    simp only [graph,SimpleGraph.fromRel_adj,← exists_or]
    apply and_congr_right
    intro _
    apply exists_congr
    intro i
    cases ha : a i <;> simp [signedDecomposition_aux_reverse,ha,and_comm,or_comm]
  change (graph (signedDecomposition_aux_reverse a G)).Connected
  rw [eq]
  exact h

private def signedDecomposition_aux_display (a : Fin e → Bool) : Display e → Display e
  | .graphic v G => .graphic v (signedDecomposition_aux_reverse a G)
  | .cographic v G => .cographic v (signedDecomposition_aux_reverse a G)
  | .matrix p A => .matrix p (signedDecomposition_aux_columns a A)

private theorem signedDecomposition_aux_kernel (a : Fin e → Bool) (D : Display e) (y : Fin e → R) :
    Kernel (signedDecomposition_aux_display a D) y ↔ Kernel D (signedDecomposition_aux_flip a y) := by
  cases D with
  | graphic v G =>
    have h : (signedDecomposition_aux_reverse a G).incidence = signedDecomposition_aux_columns a G.incidence := by
      ext i j
      cases he : a j <;> simp [signedDecomposition_aux_reverse,signedDecomposition_aux_columns,signedDecomposition_aux_flip,Digraph.incidence,he,neg_sub]
    simp only [signedDecomposition_aux_display,Kernel,h]
    exact iff_of_eq (congrArg (· = 0) (signedDecomposition_aux_cols a G.incidence y))
  | cographic v G =>
    refine exists_congr fun φ ↦ forall_congr' fun i ↦ ?_
    cases he : a i <;> simp [signedDecomposition_aux_reverse,signedDecomposition_aux_flip,he,neg_eq_iff_eq_neg,neg_sub]
  | matrix p A =>
    exact iff_of_eq (congrArg (· = 0) (signedDecomposition_aux_cols a A y))

private theorem signedDecomposition_aux_shape {s : Fin k → Slot e} {D : Display e} (h : StrictShape s D)
    (a : Fin e → Bool) (ha : ∀ j, ∀ i ∈ (s j).uses, a i = false) :
    StrictShape s (signedDecomposition_aux_display a D) := by
  have loopless {v : ℕ} {G : Graph v e} (hl : G.Loopless) : (signedDecomposition_aux_reverse a G).Loopless := by
    intro i
    cases ht : a i <;> simp [signedDecomposition_aux_reverse,ht,hl i,(hl i).symm]
  have onTriple {j f} (he : s j = .triple f) (i) (hi : i ∈ Set.range f) : a i = false :=
    ha j i (by rw [he]; exact hi)
  cases D with
  | matrix p A =>
    refine ⟨?_,?_,h.2.2⟩
    · have eq : signedDecomposition_aux_columns a A = fun i j ↦ ((1 : ℤˣ) : ℤ) * A i j *
          ((if a j then -1 else 1 : ℤˣ) : ℤ) := by
        ext i j
        cases he : a j <;> simp [signedDecomposition_aux_columns,signedDecomposition_aux_flip,he]
      rw [eq]
      exact tu_signs h.1 (fun _ ↦ 1) (fun j ↦ if a j then -1 else 1)
    · rw [← signedDecomposition_aux_diag,overQ,Matrix.map_mul]
      exact (rank_mul_le_left _ _).trans h.2.1
  | graphic v G =>
    refine ⟨loopless h.1,fun j f he ↦ ?_⟩
    obtain ⟨⟨hc,r,hr⟩,ho⟩ := h.2 j f he
    refine ⟨⟨hc,r,fun i ↦ ?_⟩,fun i ↦ ?_⟩
    · obtain ⟨l,hl,ht,hh⟩ := hr i
      exact ⟨l,hl,by simp [signedDecomposition_aux_reverse,onTriple he l hl,ht,hh]⟩
    simp [signedDecomposition_aux_reverse,fun i ↦ onTriple he (f i) (Set.mem_range_self _),ho]
  | cographic v G =>
    refine ⟨signedDecomposition_aux_connected a G h.1,loopless h.2.1,fun j f he ↦ ?_⟩
    obtain ⟨hc,c,hs,hin,hi⟩ := h.2.2 j f he
    refine ⟨hc,c,?_,?_,?_⟩
    · rw [hs]
      ext i
      cases ht : a i <;> simp [signedDecomposition_aux_reverse,ht,or_comm]
    · exact fun i hi ↦ by simpa [signedDecomposition_aux_reverse,onTriple he i hi] using hin i hi
    intro i hi' l hl eq
    exact hi hi' hl (by simpa [signedDecomposition_aux_reverse,onTriple he i hi',onTriple he l hl] using eq)

private def signedDecomposition_aux_local (S : SignedTree n b k) (a : Fin n → Bool) (u : Fin b)
    (i : Fin (S.cols u)) := ((S.name u i).map a).getD false

private theorem signedDecomposition_aux_fixed (V : S.Valid) (a : Fin n → Bool) (u : Fin b)
    (j : Fin k) (i) (hi : i ∈ (S.slot u j).uses) : signedDecomposition_aux_local S a u i = false := by
  have hn : S.name u i = none := by
    cases h : S.name u i with
    | none => rfl
    | some x => exact ((V.partition u i).mp (by simp [h]) j hi).elim
  simp [signedDecomposition_aux_local,hn]

private def signedDecomposition_aux_sign (S : SignedTree n b k) (a : Fin n → Bool) : SignedTree n b k :=
  { S with display := fun u ↦ signedDecomposition_aux_display (signedDecomposition_aux_local S a u) (S.display u) }

private theorem signedDecomposition_aux_line {D : Display e} {L : Set (Fin e)}
    (h : LineOn L (Kernel (R := R) D)) (a : Fin e → Bool) (ha : ∀ i ∈ L, a i = false) :
    LineOn L (Kernel (R := R) (signedDecomposition_aux_display a D)) := by
  intro y hy
  have he : signedDecomposition_aux_flip a y = y := by
    funext i
    by_cases hi : i ∈ L
    · simp [signedDecomposition_aux_flip,ha i hi]
    simp [signedDecomposition_aux_flip,hy i hi]
  rw [signedDecomposition_aux_kernel,he]
  exact h y hy

private theorem signedDecomposition_aux_valid (V : S.Valid) (a : Fin n → Bool) : (signedDecomposition_aux_sign S a).Valid := by
  refine ⟨⟨V.owns,V.inverse,V.partition,V.apart,V.distinct,V.off,V.paired⟩,fun u ↦
    signedDecomposition_aux_shape (V.shape u) _ (signedDecomposition_aux_fixed V a u),fun u j hj ↦ ?_⟩
  obtain ⟨h,t⟩ := V.line u j hj
  exact ⟨signedDecomposition_aux_line h _ (signedDecomposition_aux_fixed V a u j),signedDecomposition_aux_line t _ (signedDecomposition_aux_fixed V a u j)⟩

private theorem signedDecomposition_aux_match (V : S.Valid) (a : Fin n → Bool) (z : Fin n → R) :
    (signedDecomposition_aux_sign S a).Matched z ↔ S.Matched (signedDecomposition_aux_flip a z) := by
  have he (u : Fin b) (y : Fin (S.cols u) → R) (j : Fin k) :
      (S.slot u j).trace (signedDecomposition_aux_flip (signedDecomposition_aux_local S a u) y) = (S.slot u j).trace y := by
    have h := signedDecomposition_aux_fixed V a u j
    cases e : S.slot u j with
    | empty => rfl
    | single i =>
      rw [e] at h
      simp [Slot.trace,signedDecomposition_aux_flip,h i (Set.mem_singleton i)]
    | triple f =>
      rw [e] at h
      simp [Slot.trace,signedDecomposition_aux_flip,fun i ↦ h (f i) (Set.mem_range_self i)]
  have atPos (u i j) (hj : S.pos u i = some j) : signedDecomposition_aux_local S a u j = a i := by
    simp [signedDecomposition_aux_local,(V.inverse u j i).mpr hj]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q,fun u ↦ ?_⟩
    obtain ⟨y,hy,hp,ht⟩ := hq u
    refine ⟨_,(signedDecomposition_aux_kernel _ _ _).mp hy,fun i j hj ↦ ?_,fun j h ↦ (he u y j).trans (ht j h)⟩
    simp only [signedDecomposition_aux_flip,atPos u i j hj,hp i j hj]
  rintro ⟨q,hq⟩
  refine ⟨q,fun u ↦ ?_⟩
  obtain ⟨y,hy,hp,ht⟩ := hq u
  change ∃ x : Fin (S.cols u) → R, Kernel (signedDecomposition_aux_display
    (signedDecomposition_aux_local S a u) (S.display u)) x ∧
    (∀ i j, S.pos u i = some j → x j = z i) ∧
    ∀ j, S.incident u j → (S.slot u j).trace x = q j
  refine ⟨signedDecomposition_aux_flip (signedDecomposition_aux_local S a u) y,(signedDecomposition_aux_kernel _ _ _).mpr (by rw [signedDecomposition_aux_twice]; exact hy),
    fun i j hj ↦ ?_,fun j h ↦ (he u y j).trans (ht j h)⟩
  rw [signedDecomposition_aux_flip,atPos u i j hj,hp i j hj]
  cases h : a i <;> simp [signedDecomposition_aux_flip,h]


/-! ## Programs for the final display and projection -/

private def signedDecomposition_aux_tag : Display e → ℕ
  | .graphic .. => 0
  | .cographic .. => 1
  | .matrix .. => 2

private def signedDecomposition_aux_body : Display e → Value
  | .graphic _ G | .cographic _ G => .signedGraph G
  | .matrix _ A => .integerMatrix A

section
universe w

variable {Ω : Type w} {E : Env Ω} {e : Ω → ℕ} {d : ∀ u, Display (e u)}

private theorem signedDecomposition_aux_onDisplay {x : ∀ u, Display (e u) → Value}
    (hd : SP E (fun u ↦ .signedDisplay (d u)))
    (graphic : ∀ {U : Type w} (D : Env U) {π : U → Ω}, Lift D E π →
      ∀ {v : U → ℕ} (G : ∀ i, Graph (v i) (e (π i))), SP D (fun i ↦ .signedGraph (G i)) →
        SP D (fun i ↦ x (π i) (.graphic _ (G i))))
    (cographic : ∀ {U : Type w} (D : Env U) {π : U → Ω}, Lift D E π →
      ∀ {v : U → ℕ} (G : ∀ i, Graph (v i) (e (π i))), SP D (fun i ↦ .signedGraph (G i)) →
        SP D (fun i ↦ x (π i) (.cographic _ (G i))))
    (matrix : ∀ {U : Type w} (D : Env U) {π : U → Ω}, Lift D E π →
      ∀ {r : U → ℕ} (A : ∀ i, Mat ℤ (r i) (e (π i))),
        SP D (fun i ↦ .integerMatrix (A i)) →
        SP D (fun i ↦ x (π i) (.matrix _ (A i)))) :
    SP E (fun u ↦ x u (d u)) := by
  have pair : SP E (fun u ↦ .pair (.idx (signedDecomposition_aux_tag (d u))) (signedDecomposition_aux_body (d u))) :=
    hd.congr fun u ↦ by cases d u <;> rfl
  have ht := pair.fst
  have hb := pair.snd
  refine (ht.eq (Run.zero E)).branchOn ?_ ?_
  · intro F l
    have he (i : {i // signedDecomposition_aux_tag (d i) = 0}) : ∃ v G, d i.1 = .graphic v G := by
      have hi := i.2
      cases h : d i.1 <;> simp [h,signedDecomposition_aux_tag] at hi ⊢
    choose v G he using he
    exact (graphic F l G ((hb.pull l).congr fun i ↦ by rw [he]; rfl)).congr fun i ↦ by rw [he]
  intro F l
  refine ((ht.pull l).eq (Run.one F)).branchOn ?_ ?_
  · intro B t
    have he (i : {i : {i // ¬ signedDecomposition_aux_tag (d i) = 0} // signedDecomposition_aux_tag (d i.1) = 1}) :
        ∃ v G, d i.1.1 = .cographic v G := by
      have hi := i.2
      cases h : d i.1.1 <;> simp [h,signedDecomposition_aux_tag] at hi ⊢
    choose v G he using he
    refine (cographic B (t.trans l) G ((hb.pull (t.trans l)).congr ?_)).congr ?_
    · intro i; simp only [he]; rfl
    · intro i; simp only [he]
  intro B t
  have he (i : {i : {i // ¬ signedDecomposition_aux_tag (d i) = 0} // ¬ signedDecomposition_aux_tag (d i.1) = 1}) :
      ∃ r A, d i.1.1 = .matrix r A := by
    have hi := i.2
    have hj := i.1.2
    cases h : d i.1.1 <;> simp [h,signedDecomposition_aux_tag] at hi hj ⊢
  choose r A he using he
  refine (matrix B (t.trans l) A ((hb.pull (t.trans l)).congr ?_)).congr ?_
  · intro i; simp only [he]; rfl
  · intro i; simp only [he]


variable {v : Ω → ℕ} {a : ∀ u, Fin (e u) → Bool}

private theorem signedDecomposition_aux_reorientedGraph {G : ∀ u, Graph (v u) (e u)}
    (hg : SP E (fun u ↦ .signedGraph (G u)))
    (ha : SP E (fun u ↦ .vec (e u) fun i ↦ .bit (a u i))) :
    SP E (fun u ↦ .signedGraph (signedDecomposition_aux_reverse (a u) (G u))) := by
  refine hg.fst.both ((ha.len.vector ?_).both (ha.len.vector ?_))
  · intro _ l hi
    have h := ((ha.pull l).get (i := fun i ↦ i.2) hi).holds
    exact (h.ite ((hg.snd.snd.pull l).entry hi)
      ((hg.snd.fst.pull l).entry hi)).congr fun _ ↦ by
        simp only [signedDecomposition_aux_reverse]
        split <;> rfl
  intro _ l hi
  have h := ((ha.pull l).get (i := fun i ↦ i.2) hi).holds
  exact (h.ite ((hg.snd.fst.pull l).entry hi)
    ((hg.snd.snd.pull l).entry hi)).congr fun _ ↦ by
      simp only [signedDecomposition_aux_reverse]
      split <;> rfl

private theorem signedDecomposition_aux_redirectedDisplay {d : ∀ u, Display (e u)}
    (hd : SP E (fun u ↦ .signedDisplay (d u)))
    (ha : SP E (fun u ↦ .vec (e u) fun i ↦ .bit (a u i))) :
    SP E (fun u ↦ .signedDisplay (signedDecomposition_aux_display (a u) (d u))) := by
  refine signedDecomposition_aux_onDisplay (x := fun u d ↦ .signedDisplay (signedDecomposition_aux_display (a u) d)) hd ?_ ?_ ?_
  · intro _ D _ l _ _ hg
    exact (Run.zero D).both (signedDecomposition_aux_reorientedGraph hg (ha.pull l))
  · intro _ D _ l _ _ hg
    exact (Run.one D).both (signedDecomposition_aux_reorientedGraph hg (ha.pull l))
  intro _ D _ l _ M hm
  refine (Run.const D 2).both (hm.len.vec fun _ t hi ↦ ?_)
  have hr := (hm.pull t).line hi
  refine hr.len.vector fun _ q hj ↦ ?_
  have hv := (hr.pull q).entry hj
  have h := ((ha.pull (q.trans (t.trans l))).get (i := fun i ↦ i.2) hj).holds
  exact (h.ite hv.negQ hv).congr fun u ↦ by
    split <;> rename_i he <;> simp [signedDecomposition_aux_columns,signedDecomposition_aux_flip,he]


private theorem signedDecomposition_aux_lookup {o : ∀ u, Option (Fin (e u))}
    (ho : SP E (fun u ↦ .occurrence (o u)))
    (ha : SP E (fun u ↦ .vec (e u) fun i ↦ .bit (a u i))) :
    SP E (fun u ↦ .bit (((o u).map (a u)).getD false)) := by
  have someAt {m : ℕ} (o : Option (Fin m)) (h : o.isSome) {A : Type} (f : Fin m → A) (b : A) :
      (o.map f).getD b = f (o.get h) := by cases o <;> first | rfl | contradiction
  refine ho.fst.holds.branchOn ?_ ?_
  · intro F l
    have hi := (ho.pull l).snd.congr (y := fun i ↦ .idx ((o i.1).get i.2).val)
      fun i ↦ congrArg Value.idx (someAt _ i.2 Fin.val 0)
    exact ((ha.pull l).get (i := fun i ↦ (o i.1).get i.2) hi).congr fun i ↦ by
      rw [someAt _ i.2]
  intro F _
  exact (Run.no F).congr fun i ↦ by simp [Option.not_isSome_iff_eq_none.mp i.2]

variable {N B K : Ω → ℕ} {T : ∀ u, SignedTree (N u) (B u) (K u)}

private theorem signedDecomposition_aux_signProgram {c : ∀ u, Fin (N u) → Bool}
    (ht : SP E (fun u ↦ (T u).encode))
    (hc : SP E (fun u ↦ .vec (N u) fun i ↦ .bit (c u i))) :
    SP E (fun u ↦ (signedDecomposition_aux_sign (T u) (c u)).encode) := by
  refine ht.fst.both (ht.snd.len.vec ?_)
  intro D l hi
  have node := (ht.snd.pull l).get (i := fun i ↦ i.2) hi
  refine (signedDecomposition_aux_redirectedDisplay (a := fun i ↦ signedDecomposition_aux_local (T i.1) (c i.1) i.2)
    node.fst ?_).both node.snd
  exact node.snd.fst.len.vec fun F t hj ↦
    signedDecomposition_aux_lookup ((node.snd.fst.pull t).get (i := fun j ↦ j.2) hj) (hc.pull (t.trans l))

end


private def signedDecomposition_aux_coefficient {J : Finset ↥(signedDecomposition_aux_physical n k)}
    (P : Matrix ↥(Jᶜ) J ℤ) (i j : Fin n) : ℤ :=
  match blockIndex Jᶜ (.inl i), blockIndex J (.inl j) with
  | some r, some c => P r c
  | _, _ => 0

private theorem signedDecomposition_aux_entry {J : Finset ↥(signedDecomposition_aux_physical n k)}
    {P : Matrix ↥(Jᶜ) J ℤ}
    (h : TotallyUnimodular ((-P).fromCols (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ)))
    (i j : Fin n) :
    let g := signedDecomposition_aux_index n k
    let a := (blockIndex J (.inl i)).isSome
    let coeff := signedDecomposition_aux_coefficient P i j
    (if a = true then (0 : ℚ) else if i = j then 1 else
      if coeff < 0 then 1 else if 0 < coeff then -1 else 0) =
        (signedDecomposition_aux_matrix g J P i j : ℚ) := by
  let g := signedDecomposition_aux_index n k
  have atIndex (K : Finset ↥(signedDecomposition_aux_physical n k)) (x : Fin n) :
      blockIndex K (.inl x) = if hx : g x ∈ K then some ⟨g x,hx⟩ else none := by
    have hx : (Sum.inl x : Coordinates n k) ∈ signedDecomposition_aux_physical n k := Set.mem_range_self _
    rw [blockIndex,dite_eq_left hx]
    rfl
  dsimp only [signedDecomposition_aux_coefficient]
  rw [atIndex,atIndex,atIndex]
  rw [show signedDecomposition_aux_index n k = g from rfl]
  by_cases hi : g i ∈ J
  · simp only [signedDecomposition_aux_matrix,dite_eq_left hi,Option.isSome_some,ite_true,Int.cast_zero]
  by_cases hj : g j ∈ J
  · have hne : i ≠ j := by rintro rfl; contradiction
    let r : ↥(Jᶜ) := ⟨g i,Finset.mem_compl.mpr hi⟩
    let c : J := ⟨g j,hj⟩
    have ht : |-(P r c)| ≤ 1 := (sign_iff_abs_le _).mp (h.apply r (.inl c))
    have hh : P r c = 0 ∨ P r c = 1 ∨ P r c = -1 := by rw [abs_neg,abs_le] at ht; omega
    simp only [signedDecomposition_aux_matrix,dite_eq_right hi,dite_eq_left hj,dite_eq_left (show g i ∈ Jᶜ from r.property),
      Option.isSome_none,Bool.false_eq_true,ite_false,ite_eq_right hne]
    change (if P r c < 0 then (1 : ℚ) else if 0 < P r c then -1 else 0) = ((-P r c : ℤ) : ℚ)
    rcases hh with h'|h'|h' <;> norm_num [h']
  simp only [signedDecomposition_aux_matrix,dite_eq_right hi,dite_eq_right hj,Option.isSome_none,Bool.false_eq_true,
    ite_false]
  split <;> simp

section

variable {Ω : Type*} {E : Env Ω} {N B K : Ω → ℕ} {T : ∀ u, SignedTree (N u) (B u) (K u)}
  {J : ∀ u, Finset ↥(signedDecomposition_aux_physical (N u) (K u))}
  {P : ∀ u, Matrix ↥((J u)ᶜ) (J u) ℤ}

private theorem signedDecomposition_aux_matrixProgram
    (h : SP E (fun u ↦ .pair (basisMask (J u))
      (projectionOutput (signedDecomposition_aux_physical (N u) (K u)) (J u) (P u))))
    (hu : ∀ u, TotallyUnimodular ((-(P u)).fromCols
      (1 : Matrix ↥((J u)ᶜ) ↥((J u)ᶜ) ℤ))) :
    SP E (fun u ↦ .integerMatrix (signedDecomposition_aux_matrix (signedDecomposition_aux_index _ _) (J u) (P u))) := by
  refine h.fst.fst.len.vec fun D l hi ↦ ?_
  have mask := (h.fst.fst.pull l).get (i := fun i ↦ i.2) hi
  have row := (h.snd.fst.pull l).get (i := fun i ↦ i.2) hi
  refine row.fst.len.vector fun F t hj ↦ ?_
  have cell := (row.fst.pull t).get (i := fun i ↦ i.2) hj
  have cell := cell.congr (y := fun u ↦ tuEntry
    (signedDecomposition_aux_coefficient (P u.1.1) u.1.2 u.2)) fun u ↦ by
      dsimp only [signedDecomposition_aux_coefficient]
      cases blockIndex (J u.1.1)ᶜ (.inl u.1.2) <;>
        cases blockIndex (J u.1.1) (.inl u.2) <;> rfl
  have val := cell.fst.iteQ (Run.oneQ F) (cell.snd.iteQ (Run.oneQ F).negQ (Run.zeroQ F))
  exact ((mask.holds.pull t).iteQ (Run.zeroQ F)
    (((hi.pull t).eqFin hj).iteQ (Run.oneQ F) val)).congr fun u ↦
      congrArg Value.rat (signedDecomposition_aux_entry (P := P u.1.1) (hu _) u.1.2 u.2)

private theorem signedDecomposition_aux_request (hn : SP E (fun u ↦ .idx (N u)))
    (ht : SP E (fun u ↦ (T u).encode)) :
    SP E (fun u ↦ projectionInput (T u) Finset.univ (signedDecomposition_aux_physical (N u) (K u))) := by
  refine ht.both (ht.snd.len.univ.both ((hn.vec ?_).both (ht.fst.snd.len.vec ?_)))
  · exact fun D _ _ ↦ (Run.yes D).congr fun i ↦ by simp [signedDecomposition_aux_physical]
  exact fun D _ _ ↦ (Run.const D 3).vec fun F _ _ ↦
    (Run.no F).congr fun i ↦ by simp [signedDecomposition_aux_physical]

end


/-! ## Composition of the charged programs -/

section

variable {Ω : Type} {D : Ω → ℕ} {src x y : Ω → Value}

/-- On ternary inputs both the running time and the register width are bounded
in terms of dimensions alone. -/
private def signedDecomposition_aux_run (D : Ω → ℕ) (src x : Ω → Value) :=
  ∃ q, Seed.Integral.Runs D (fun _ _ ↦ True) src q x

private theorem signedDecomposition_aux_pair (a : signedDecomposition_aux_run D src x) (b : signedDecomposition_aux_run D src y) :
    signedDecomposition_aux_run D src (fun i ↦ .pair (x i) (y i)) := by
  obtain ⟨_,a⟩ := a
  obtain ⟨_,b⟩ := b
  exact ⟨_,a.pair b⟩

private theorem signedDecomposition_aux_fits (a : signedDecomposition_aux_run D src x) :
    Time D (fun i ↦ (x i).words) ∧ Time D (fun i ↦ (x i).width) := by
  obtain ⟨_,a⟩ := a
  exact a.out

private theorem signedDecomposition_aux_call {size : Ω → ℕ} {q : ICode} {d e : ℕ} {P : Ω → Value → Prop}
    (a : signedDecomposition_aux_run D src x) (hs : Time D size) (h : ∀ i, Runs q d e (size i) (x i) (P i)) :
    ∃ out, signedDecomposition_aux_run D src out ∧ ∀ i, P i (out i) := by
  obtain ⟨_,a⟩ := a
  choose t out he _ ht hw ok using h
  have w : Time D (fun i ↦ (x i).width) := a.out.2
  exact ⟨out,⟨_,a.comp (q := q) ⟨t,he,((hs.add (.const 2)).pow d).mono
    (fun i ↦ by simpa only [one_mul] using ht i),
    (((hs.add w).add (.const 2)).pow e).mono (fun i ↦ by simpa only [one_mul] using hw i)⟩⟩,ok⟩

private theorem signedDecomposition_aux_compute (seed : signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true))
    (a : signedDecomposition_aux_run D src x)
    (h : ∀ E : Env Ω, SP E x → SP E y) : signedDecomposition_aux_run D src y := by
  obtain ⟨_,s⟩ := signedDecomposition_aux_pair seed a
  let E : Env Ω := ⟨fun _ ↦ silent,D,x,fun _ _ ↦ True,(signedDecomposition_aux_fits a).1,(signedDecomposition_aux_fits a).2⟩
  obtain ⟨_,h⟩ := Seed.Integral.simulated ((h E (Run.arg E)).integer fun _ ↦ rfl)
  exact ⟨_,s.comp h⟩

variable {N B K M : Ω → ℕ} {T : ∀ u, SignedTree (N u) (B u) (K u)}
    {A : ∀ i, Mat ℤ (M i) (N i)}

/-- Invoke the basis search in Lemma 5.3 on the whole tree, retaining exactly
the original coordinates. Read the two-bit entries of its projection matrix. -/
private theorem signedDecomposition_aux_projectRun (seed : signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true))
    (hn : signedDecomposition_aux_run D src (fun i ↦ .idx (N i)))
    (ht : signedDecomposition_aux_run D src (fun i ↦ (T i).encode)) (V : ∀ i, (T i).Valid) :
    ∃ F : ∀ i, Mat ℤ (N i) (N i), signedDecomposition_aux_run D src (fun i ↦ .integerMatrix (F i)) ∧
    ∀ i, TotallyUnimodular (F i) ∧ (∀ x, F i *ᵥ x = 0 ↔ (T i).Matched x) ∧
      ∀ x, realMat (F i) *ᵥ x = 0 ↔ (T i).Matched x := by
  obtain ⟨q,_,d,e,h⟩ := jointTUSystem
  let data (i) := projectionInput (T i) Finset.univ (signedDecomposition_aux_physical (N i) (K i))
  have hd : signedDecomposition_aux_run D src data :=
    signedDecomposition_aux_compute seed (signedDecomposition_aux_pair hn ht) fun _ a ↦ signedDecomposition_aux_request a.fst a.snd
  obtain ⟨out,ho,spec⟩ := signedDecomposition_aux_call hd ((signedDecomposition_aux_fits hd).1.add (signedDecomposition_aux_fits hd).2)
    (fun i ↦ (h (T i) (V i) _ (Traces.fullSubtree (T i)) _ (signedDecomposition_aux_scope (V i))).1)
  choose J P _ gives eq using spec
  refine ⟨fun i ↦ signedDecomposition_aux_matrix (signedDecomposition_aux_index _ _) (J i) (P i),?_,fun i ↦ signedDecomposition_aux_projection (gives i)⟩
  have ho' := ho
  rw [funext eq] at ho'
  exact signedDecomposition_aux_compute seed ho' fun _ l ↦ signedDecomposition_aux_matrixProgram l (fun i ↦ (gives i).1)

private theorem signedDecomposition_aux_signedKernel {F : Mat ℤ n n} {M : Mat ℤ p n}
    (V : S.Valid) (a : Fin n → Bool)
    (h : ∀ x : Fin n → R, Traces.castM R F *ᵥ x = 0 ↔ S.Matched x)
    (he : ∀ x, Traces.castM R (F * diagonal (fun i ↦ if a i then -1 else 1)) *ᵥ x = 0 ↔
        Traces.castM R M *ᵥ x = 0) (x : Fin n → R) :
    Traces.castM R M *ᵥ x = 0 ↔ (signedDecomposition_aux_sign S a).Matched x := by
  rw [← he,signedDecomposition_aux_diag,signedDecomposition_aux_cols,h,signedDecomposition_aux_match V]

/-- Apply Claim B.C to the projection and the input, and implement the signs
locally. The shape and the counts do not depend on which signing is returned. -/
private theorem signedDecomposition_aux_signRun (seed : signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true))
    (hn : signedDecomposition_aux_run D src (fun i ↦ .idx (N i)))
    (ha : signedDecomposition_aux_run D src (fun i ↦ .integerMatrix (A i)))
    (ht : signedDecomposition_aux_run D src (fun i ↦ (T i).encode)) (hu : ∀ i, TotallyUnimodular (A i))
    (V : ∀ i, (T i).Valid) (bin : ∀ i, BinaryTree (T i))
    (proj : ∀ i z, BinaryProjection (T i) z ↔ Traces.castM Binary (A i) *ᵥ z = 0) :
    ∃ U : ∀ i, SignedTree (N i) (B i) (K i), signedDecomposition_aux_run D src (fun i ↦ (U i).encode) ∧
      ∀ i, (U i).cols = (T i).cols ∧ (U i).Valid ∧
        (∀ x, A i *ᵥ x = 0 ↔ (U i).Matched x) ∧
        ∀ x, realMat (A i) *ᵥ x = 0 ↔ (U i).Matched x := by
  obtain ⟨F,hf,h⟩ := signedDecomposition_aux_projectRun seed hn ht V
  obtain ⟨q,d,e,signs⟩ := signingTwoRepresentations
  have nt : Time D N := (signedDecomposition_aux_fits hn).1.mono fun _ ↦ Nat.le_succ _
  have mt : Time D M := (signedDecomposition_aux_fits ha).1.mono fun i ↦ by
    simp only [Value.integerMatrix,Value.words]; omega
  obtain ⟨out,ho,spec⟩ := signedDecomposition_aux_call (signedDecomposition_aux_pair hn (signedDecomposition_aux_pair hf ha)) ((nt.add mt).add nt)
    (fun i ↦ signs _ _ _ (F i) (A i) (h i).1 (hu i) fun z ↦
      (signedDecomposition_aux_binary (V i) (bin i) (h i).1 (h i).2.1 z).trans (proj i z))
  choose a eq good using spec
  rw [funext eq] at ho
  refine ⟨fun i ↦ signedDecomposition_aux_sign (T i) (a i),
    signedDecomposition_aux_compute seed (signedDecomposition_aux_pair ht ho) (fun _ s ↦ signedDecomposition_aux_signProgram s.fst s.snd),
    fun i ↦ ⟨rfl,signedDecomposition_aux_valid (V i) (a i),?_,?_⟩⟩
  · have left (x) : Traces.castM ℤ (F i) *ᵥ x = 0 ↔ (T i).Matched x := by
      rw [Traces.cast_int]; exact (h i).2.1 x
    simpa only [Traces.cast_int] using!
      signedDecomposition_aux_signedKernel (M := A i) (V i) (a i) left
        (fun x ↦ by rw [Traces.cast_int,Traces.cast_int]; exact (good i).1 x)
  exact signedDecomposition_aux_signedKernel (R := ℝ) (F := F i) (M := A i) (V i) (a i)
    (h i).2.2 (good i).2

end


/-! ## The input and the zero matrix -/

private def signedDecomposition_aux_single (A : Mat ℤ p n) : SignedTree n 1 0 where
  tree := ⟨0,(fun j ↦ Fin.elim0 j),(fun j ↦ Fin.elim0 j),(fun j ↦ Fin.elim0 j),(fun j ↦ Fin.elim0 j),(fun j ↦ Fin.elim0 j),(fun j ↦ Fin.elim0 j),(fun j ↦ Fin.elim0 j),
    fun _ h _ u ↦ by rwa [Subsingleton.elim u 0]⟩
  cols := fun _ ↦ n
  display := fun _ ↦ .matrix p A
  name := fun _ ↦ some
  pos := fun _ ↦ some
  slot := fun _ ↦ Fin.elim0

private theorem signedDecomposition_aux_singleValid {A : Mat ℤ p n} (h : TotallyUnimodular A)
    (hr : (overQ A).rank ≤ 5) : (signedDecomposition_aux_single A).Valid := by
  refine ⟨⟨fun i ↦ ⟨0,rfl,fun _ _ ↦ Subsingleton.elim ..⟩,?_,?_,fun _ ↦ (fun j ↦ Fin.elim0 j),
    fun _ ↦ (fun j ↦ Fin.elim0 j),fun _ ↦ (fun j ↦ Fin.elim0 j),(fun j ↦ Fin.elim0 j)⟩,fun _ ↦ ⟨h,hr,(fun j ↦ Fin.elim0 j)⟩,
    fun _ ↦ (fun j ↦ Fin.elim0 j)⟩
  · simp [signedDecomposition_aux_single,eq_comm]
  intro u i
  exact ⟨fun _ ↦ (fun j ↦ Fin.elim0 j),fun _ ↦ rfl⟩

private theorem signedDecomposition_aux_singleKernel (A : Mat ℤ p n) (z : Fin n → R) :
    Traces.castM R A *ᵥ z = 0 ↔ (signedDecomposition_aux_single A).Matched z := by
  constructor
  · exact fun h ↦ ⟨(fun j ↦ Fin.elim0 j),fun _ ↦ ⟨z,h,fun _ _ he ↦
      congrArg z (Option.some.inj he).symm,(fun j ↦ Fin.elim0 j)⟩⟩
  rintro ⟨_,h⟩
  obtain ⟨x,hx,he,_⟩ := h 0
  have eq : x = z := funext fun i ↦ he i i rfl
  rw [← eq]
  exact hx

/-- Even without a nonzero rational register, the original array and index
operations suffice to output a one-node tree. -/
private theorem signedDecomposition_aux_singleProgram {Ω : Type} {E : Env Ω} {m N : Ω → ℕ}
    {A : ∀ u, Mat ℤ (m u) (N u)}
    (hn : Seed.SP E (fun i ↦ .idx (N i))) (ha : Seed.SP E (fun i ↦ .integerMatrix (A i))) :
    Seed.SP E (fun i ↦ (signedDecomposition_aux_single (A i)).encode) := by
  have empty {f : ∀ _ : Ω, Fin 0 → Value} : Seed.SP E (fun i ↦ .vec 0 (f i)) :=
    (Seed.Run.zero E).vec fun D _ _ ↦ (Seed.Run.arg D).congr fun j ↦ Fin.elim0 j.2
  have ids : Seed.SP E (fun i ↦ .vec (N i) fun j ↦ .occurrence (some j)) :=
    hn.vec fun D _ hj ↦ (Seed.Run.yes D).both hj
  refine ((Seed.Run.zero E).both empty).both ((Seed.Run.one E).vec ?_)
  intro D l _
  exact ((Seed.Run.const D 2).both (ha.pull l)).both
    ((ids.pull l).both ((ids.pull l).both
      ((Seed.Run.zero D).vec fun F _ _ ↦ (Seed.Run.arg F).congr fun j ↦ Fin.elim0 j.2)))

private structure signedDecomposition_aux_input where
  p : ℕ
  n : ℕ
  A : Mat ℤ p n
  pos : 1 ≤ n
  tu : TotallyUnimodular A

local notation "Input" => signedDecomposition_aux_input

private def signedDecomposition_aux_dim (I : Input) := I.p + I.n
private def signedDecomposition_aux_src (I : Input) := Value.pair (.idx I.n) (.integerMatrix I.A)

private def signedDecomposition_aux_env : Env Input := by
  have hp : Time signedDecomposition_aux_dim (fun I ↦ I.p) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time signedDecomposition_aux_dim (fun I ↦ I.n) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have ha := ((hp.mul ((hn.add hn).add (.const 1))).add hp).add (.const 1)
  refine ⟨fun _ ↦ silent,signedDecomposition_aux_dim,signedDecomposition_aux_src,fun _ _ ↦ True,?_,?_⟩
  · change Time signedDecomposition_aux_dim (fun I ↦ (Value.pair (.idx I.n) (.mat (overQ I.A))).words)
    simp only [Value.words,Value.mat_words]
    exact ((hn.add (.const 1)).add ha).add (.const 1)
  refine (Small.const 4).mono fun I ↦ max_le (Nat.zero_le _)
    (Value.mat_width (A := overQ I.A) fun i j ↦ ?_)
  obtain ⟨a,e⟩ := I.tu.apply i j
  change RationalTape.ratSize (I.A i j : ℚ) ≤ 4
  rw [← e]
  cases a <;> decide

private def signedDecomposition_aux_present (I : Input) := ∃ i j, I.A i j ≠ 0

local notation "Active" => {I : Input // signedDecomposition_aux_present I}

/-- Use the column count to initialize index operations. On the nonzero branch
division of a nonzero input entry by itself also initializes rational arithmetic. -/
private theorem signedDecomposition_aux_startup :
    signedDecomposition_aux_run (fun i : Active ↦ signedDecomposition_aux_dim i.val)
      (fun i ↦ .pair (Seed.seed false) (signedDecomposition_aux_src i.val)) (fun _ ↦ Seed.seed true) := by
  let D := signedDecomposition_aux_env.on signedDecomposition_aux_present
  let J (u : Active) : Resign.Task :=
    ⟨u.val.n,u.val.p,u.val.p,u.val.A,u.val.A,u.val.tu,u.val.tu,fun _ ↦ Iff.rfl⟩
  have h : Seed.SP D (fun i ↦ signedDecomposition_aux_src i.val) := Seed.Run.arg D
  exact Seed.Integral.discrete (E := D) (fun _ ↦ rfl)
    (Resign.Task.prepare (J := J) (h.fst.both (h.snd.both h.snd)) fun u ↦ u.property).fst

private theorem signedDecomposition_aux_boot :
    signedDecomposition_aux_run signedDecomposition_aux_dim signedDecomposition_aux_src (fun i ↦ .pair (Seed.seed false) (signedDecomposition_aux_src i)) := by
  let E := signedDecomposition_aux_env
  have a : Certificates.Act E signedDecomposition_aux_src := Certificates.Act.arg E rfl
  obtain ⟨_,q⟩ := a
  obtain ⟨_,z⟩ := Resign.zeros (E := E) (N := fun I ↦ I.n)
    (Certificates.Act.fst (a := fun I ↦ .idx I.n)
      (b' := fun I ↦ .integerMatrix I.A) (E := E) (Certificates.Act.arg E rfl))
  have pad := q.pair (z.pair q)
  have start := pad.comp (Seed.Integral.start (fun I ↦ I.pos) pad.out)
  exact ⟨_,(start.comp start.out.first).pair q⟩


/-! ## Ordering the graphic triples -/

section

variable {e v : ℕ} (D : Graph v e) (f : Fin 3 → Fin e)

private def signedDecomposition_aux_backward : Slot e → Bool
  | .triple f => decide (D.head (f 0) ≠ D.tail (f 1))
  | _ => false

private theorem signedDecomposition_aux_permutation (h : DirectedTriangle D (Set.range f)) :
    ∃ (p : Fin 3 ≃ Fin 3) (u : Fin 3 ↪ Fin v), ∀ i,
      D.tail (f i) = u (p i) ∧ D.head (f i) = u (p i + 1) := by
  obtain ⟨_,u,hu⟩ := h
  have sel (i) : ∃ j, D.tail (f j) = u i ∧ D.head (f j) = u (i+1) := by
    obtain ⟨_,⟨j,rfl⟩,ht,hh⟩ := hu i
    exact ⟨j,ht,hh⟩
  choose s hs using sel
  have inj : Function.Injective s := by
    intro i j he
    exact u.injective ((hs i).1.symm.trans (he ▸ (hs j).1))
  let p := Equiv.ofBijective s (Finite.injective_iff_bijective.mp inj)
  refine ⟨p.symm,u,fun i ↦ ?_⟩
  have he : s (p.symm i) = i := p.apply_symm_apply i
  simpa only [he] using hs (p.symm i)

private theorem signedDecomposition_aux_orientation : ∀ a b c : Fin 3, a ≠ b → b ≠ c → c ≠ a →
    (a+1 = b ∧ b+1 = c ∧ c+1 = a) ∨
      (a+1 ≠ b ∧ a = b+1 ∧ b = c+1 ∧ c = a+1) := by decide

private theorem signedDecomposition_aux_ordered (h : DirectedTriangle D (Set.range f)) :
    (signedDecomposition_aux_backward D (.triple f) = false ∧ ∀ i, D.head (f i) = D.tail (f (i+1))) ∨
    (signedDecomposition_aux_backward D (.triple f) = true ∧ ∀ i, D.tail (f i) = D.head (f (i+1))) := by
  obtain ⟨p,u,hp⟩ := signedDecomposition_aux_permutation D f h
  have ht := fun i ↦ (hp i).1
  have hh := fun i ↦ (hp i).2
  rcases signedDecomposition_aux_orientation (p 0) (p 1) (p 2) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) with ⟨a,b,c⟩|⟨d,a,b,c⟩
  · left
    refine ⟨by simp [signedDecomposition_aux_backward,hh,ht,a],fun i ↦ ?_⟩
    rw [hh,ht]
    apply congrArg u
    fin_cases i
    · exact a
    · exact b
    · exact c
  · right
    refine ⟨by simp [signedDecomposition_aux_backward,hh,ht,d],fun i ↦ ?_⟩
    rw [ht,hh]
    apply congrArg u
    fin_cases i
    · exact a
    · exact b
    · exact c

end

section

variable {e v : ℕ} {D : Graph v e} {f : Fin 3 → Fin e} {a : Fin e → Bool}

/-- One decision per slot. Singletons have no required direction. -/
private def signedDecomposition_aux_turn : Display e → Slot e → Bool
  | .graphic _ D => signedDecomposition_aux_backward D
  | .cographic _ _ => fun _ ↦ false
  | .matrix .. => fun _ ↦ false

private theorem signedDecomposition_aux_redirect_ordered (h : DirectedTriangle D (Set.range f))
    (ha : ∀ i ∈ Set.range f, a i = signedDecomposition_aux_backward D (.triple f)) :
    Ordered (signedDecomposition_aux_reverse a D) f := by
  have he (i) := ha _ (Set.mem_range_self i)
  have eq (i) : (signedDecomposition_aux_reverse a D).head (f i) = (signedDecomposition_aux_reverse a D).tail (f (i+1)) := by
    rcases signedDecomposition_aux_ordered D f h with ⟨hs,ho⟩|⟨hs,ho⟩ <;>
      simp [signedDecomposition_aux_reverse,he,hs,ho]
  obtain ⟨p,u,hp⟩ := signedDecomposition_aux_permutation D f h
  have inj : Function.Injective ((signedDecomposition_aux_reverse a D).tail ∘ f) := by
    intro i j
    cases hs : signedDecomposition_aux_backward D (.triple f) <;>
      simp [signedDecomposition_aux_reverse,he,hs,fun i ↦ (hp i).1,fun i ↦ (hp i).2]
  exact ⟨⟨h.1,⟨_,inj⟩,fun i ↦ ⟨f i,Set.mem_range_self _,rfl,eq i⟩⟩,eq⟩

end


private def signedDecomposition_aux_switch (s : Fin k → Slot e) (D : Display e) (i : Fin e) :=
  decide (∃ j, i ∈ (s j).uses ∧ signedDecomposition_aux_turn D (s j))

private def signedDecomposition_aux_order (S : SignedTree n b k) : SignedTree n b k :=
  { S with display := fun u ↦ signedDecomposition_aux_display (signedDecomposition_aux_switch (S.slot u) (S.display u)) (S.display u) }

private def signedDecomposition_aux_kind (D : Display e) : Prop :=
  match D with
  | .graphic _ G => G.Loopless
  | .cographic _ G => ArcEndpoints.Connected G ∧ G.Loopless
  | .matrix _ A => TotallyUnimodular A ∧ (overQ A).rank ≤ 5

private def signedDecomposition_aux_forms (S : SignedTree n b k) :=
  (∀ u, signedDecomposition_aux_kind (S.display u)) ∧
  ∀ u j f, S.slot u j = .triple f → MarkerForm (Set.range f) (S.display u)

private theorem signedDecomposition_aux_constant (h : S.Placement) (u : Fin b) (D : Display (S.cols u))
    (j : Fin k) (i) (hi : i ∈ (S.slot u j).uses) :
    signedDecomposition_aux_switch (S.slot u) D i = signedDecomposition_aux_turn D (S.slot u j) := by
  apply Bool.eq_iff_iff.mpr
  rw [signedDecomposition_aux_switch,decide_eq_true_eq]
  constructor
  · rintro ⟨l,hl,ht⟩
    have he : j = l := by_contra fun hne ↦ h.apart u j l hne i hi hl
    exact he.symm ▸ ht
  exact fun ht ↦ ⟨j,hi,ht⟩

private theorem signedDecomposition_aux_sameLine {D : Display e} {L : Set (Fin e)}
    (h : LineOn L (Kernel (R := R) D)) (a : Fin e → Bool) (c : Bool) (ha : ∀ i ∈ L, a i = c) :
    LineOn L (Kernel (R := R) (signedDecomposition_aux_display a D)) := by
  intro y hy
  rw [signedDecomposition_aux_kernel,h _ (fun i hi ↦ by simp [signedDecomposition_aux_flip,hy i hi])]
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦
    forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  cases c <;> simp [signedDecomposition_aux_flip,ha i hi,ha j hj]

private theorem signedDecomposition_aux_orderedShape (h : S.Placement) (u : Fin b) (D : Display (S.cols u))
    (hd : signedDecomposition_aux_kind D)
    (ht : ∀ j f, S.slot u j = .triple f → MarkerForm (Set.range f) D) :
    StrictShape (S.slot u) (signedDecomposition_aux_display (signedDecomposition_aux_switch (S.slot u) D) D) := by
  have fixed (hD : ∀ s, signedDecomposition_aux_turn D s = false) (i) : signedDecomposition_aux_switch (S.slot u) D i = false := by
    simp [signedDecomposition_aux_switch,hD]
  cases D with
  | graphic v G =>
    refine ⟨fun i ↦ ?_,fun j f he ↦ signedDecomposition_aux_redirect_ordered (ht j f he).2.2 ?_⟩
    · simp only [signedDecomposition_aux_reverse]
      split
      · exact (hd i).symm
      · exact hd i
    · intro i hi
      simpa only [he,signedDecomposition_aux_turn] using
        signedDecomposition_aux_constant h u (.graphic v G) j i (by rw [he]; exact hi)
  | cographic v G =>
    exact signedDecomposition_aux_shape (D := .cographic v G) ⟨hd.1,hd.2,fun j f he ↦ (ht j f he).2.2⟩ _
      fun _ i _ ↦ fixed (fun _ ↦ rfl) i
  | matrix p A =>
    refine signedDecomposition_aux_shape (D := .matrix p A) ⟨hd.1,hd.2,fun j ↦ ?_⟩ _
      (fun _ i _ ↦ fixed (fun _ ↦ rfl) i)
    cases he : S.slot u j with
    | triple f => exact False.elim (ht j f he).2.2
    | _ => trivial

private theorem signedDecomposition_aux_orderedTree (h : BinaryTree S) (g : signedDecomposition_aux_forms S) :
    (signedDecomposition_aux_order S).Valid ∧ BinaryTree (signedDecomposition_aux_order S) ∧
      ∀ x, BinaryProjection (signedDecomposition_aux_order S) x ↔ BinaryProjection S x := by
  have pl : (signedDecomposition_aux_order S).Placement :=
    ⟨h.owns,h.inverse,h.partition,h.apart,h.distinct,h.off,h.paired⟩
  have hk (u) (x : Vec Binary (S.cols u)) :
      Kernel ((signedDecomposition_aux_order S).display u) x ↔ Kernel (S.display u) x := by
    have eq (a : Fin (S.cols u) → Bool) : signedDecomposition_aux_flip a x = x := by
      funext i
      simp [signedDecomposition_aux_flip,show ∀ a : Binary, -a = a by decide]
    simp only [signedDecomposition_aux_order,signedDecomposition_aux_kernel,eq]
  refine ⟨⟨pl,fun u ↦ signedDecomposition_aux_orderedShape h.toPlacement u _ (g.1 u) (g.2 u),?_⟩,
    ⟨pl,fun u j v ↦ ?_⟩,fun x ↦ ?_⟩
  · intro u j hj
    change ¬(S.slot u j).short at hj
    have hl : MarkerForm (S.slot u j).uses (S.display u) := by
      cases he : S.slot u j with
      | triple f => exact g.2 u j f he
      | _ => exact False.elim (hj (by rw [he]; trivial))
    have hc := signedDecomposition_aux_constant h.toPlacement u (S.display u) j
    exact ⟨signedDecomposition_aux_sameLine hl.1 _ _ hc,signedDecomposition_aux_sameLine hl.2.1 _ _ hc⟩
  · obtain ⟨y,hy,hm⟩ := h.surjective u j v
    exact ⟨y,(hk u y).mpr hy,hm⟩
  exact exists_congr fun _ ↦ forall_congr' fun u ↦ exists_congr fun y ↦ and_congr (hk u y) Iff.rfl

section

universe w

private def signedDecomposition_aux_slotData {e : ℕ} : Slot e → ℕ × Value
  | .empty => (0,.bit false)
  | .single i => (1,.idx i)
  | .triple f => (3,.vec 3 fun i ↦ .idx (f i))

private theorem signedDecomposition_aux_empty_slot {e} {s : Slot e} (h : (signedDecomposition_aux_slotData s).1 = 0) : s = .empty := by
  cases s <;> simp [signedDecomposition_aux_slotData] at *

private theorem signedDecomposition_aux_one_slot {e} {s : Slot e} (h : (signedDecomposition_aux_slotData s).1 = 1) : ∃ i, s = .single i := by
  cases s <;> simp [signedDecomposition_aux_slotData] at *

private theorem signedDecomposition_aux_three_slot {e} {s : Slot e}
    (h : (signedDecomposition_aux_slotData s).1 ≠ 0) (g : (signedDecomposition_aux_slotData s).1 ≠ 1) : ∃ f, s = .triple f := by
  cases s <;> simp [signedDecomposition_aux_slotData] at *

private theorem signedDecomposition_aux_bagSlotCases {Ω : Type w} {E : Env Ω} {e : Ω → ℕ} {s : ∀ u, Slot (e u)}
    {x : ∀ u, Slot (e u) → Value} (hs : SP E (fun u ↦ .bagSlot (s u)))
    (empty : SP E (fun u ↦ x u .empty))
    (single : ∀ {U : Type w} (F : Env U) {π : U → Ω}, Lift F E π →
      ∀ i : ∀ u, Fin (e (π u)), SP F (fun u ↦ .idx (i u)) →
        SP F (fun u ↦ x (π u) (.single (i u))))
    (triple : ∀ {U : Type w} (F : Env U) {π : U → Ω}, Lift F E π →
      ∀ f : ∀ u, Fin 3 → Fin (e (π u)), SP F (fun u ↦ .vec 3 fun j ↦ .idx (f u j)) →
        SP F (fun u ↦ x (π u) (.triple (f u)))) :
    SP E (fun u ↦ x u (s u)) := by
  have h : SP E (fun u ↦ .pair (.idx (signedDecomposition_aux_slotData (s u)).1) (signedDecomposition_aux_slotData (s u)).2) :=
    hs.congr fun u ↦ by cases s u <;> rfl
  let A (u) := (signedDecomposition_aux_slotData (s u)).1
  refine (h.fst.eq (Run.zero E)).branchOn ?_ ?_
  · intro F l
    exact (empty.pull l).congr fun u ↦ by rw [signedDecomposition_aux_empty_slot u.2]
  intro F l
  refine ((h.fst.pull l).eq (Run.one F)).branchOn ?_ ?_
  · intro B r
    choose i hi using fun u : {u : {u // A u ≠ 0} // A u.1 = 1} ↦ signedDecomposition_aux_one_slot u.2
    refine (single B (r.trans l) i ?_).congr fun u ↦ ?_
    · exact (h.snd.pull (r.trans l)).congr fun u ↦ by rw [hi u]; rfl
    · rw [hi u]
  · intro B r
    choose f hf using fun u : {u : {u // A u ≠ 0} // A u.1 ≠ 1} ↦ signedDecomposition_aux_three_slot u.1.2 u.2
    refine (triple B (r.trans l) f ?_).congr fun u ↦ ?_
    · exact (h.snd.pull (r.trans l)).congr fun u ↦ by rw [hf u]; rfl
    · rw [hf u]

variable {Ω : Type w} {E : Env Ω} {e : Ω → ℕ} {d : ∀ u, Display (e u)}

variable {s : ∀ u, Slot (e u)}

private theorem signedDecomposition_aux_slotTurn (hd : SP E (fun u ↦ .signedDisplay (d u)))
    (hs : SP E (fun u ↦ .bagSlot (s u))) :
    SP E (fun u ↦ .bit (signedDecomposition_aux_turn (d u) (s u))) := by
  refine signedDecomposition_aux_onDisplay (x := fun u d ↦ .bit (signedDecomposition_aux_turn d (s u))) hd ?_ ?_ ?_
  · intro _ A _ l _ G hg
    refine signedDecomposition_aux_bagSlotCases (hs.pull l)
      (x := fun u s ↦ .bit (signedDecomposition_aux_backward (G u) s)) (Run.no A) (fun F _ _ _ _ ↦ Run.no F) ?_
    intro _ F _ t f hf
    have h := (hg.snd.snd.pull t).entry (hf.get (i := fun _ ↦ 0) (Run.zero F))
    have q := (hg.snd.fst.pull t).entry (hf.get (i := fun _ ↦ 1) (Run.one F))
    exact (h.eqQ q).neg.iff fun _ ↦ not_congr (Nat.cast_inj.trans Fin.ext_iff.symm)
  · intro _ A _ _ _ _ _
    exact Run.no A
  intro _ A _ _ _ _ _
  exact Run.no A

private theorem signedDecomposition_aux_usesSlot {s : ∀ u, Slot (e u)} {i : ∀ u, Fin (e u)}
    (hs : SP E (fun u ↦ .bagSlot (s u))) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .bit (decide (i u ∈ (s u).uses))) := by
  refine signedDecomposition_aux_bagSlotCases hs (x := fun u s ↦ .bit (decide (i u ∈ s.uses)))
    ((Run.no E).congr fun u ↦ by simp [Slot.uses]) ?_ ?_
  · intro _ A _ l j hj
    exact ((hi.pull l).eqFin hj).iff fun _ ↦ Iff.rfl
  intro _ A _ l f hf
  refine ((Run.const A 3).any (R := fun u j ↦ f u j = i _) ?_).iff fun _ ↦ Iff.rfl
  exact fun _ t hj ↦ ((hf.pull t).get hj).eqFin (hi.pull (t.trans l))


private theorem signedDecomposition_aux_orderProgram {N B K : Ω → ℕ} {T : ∀ u, SignedTree (N u) (B u) (K u)}
    (ht : SP E (fun u ↦ (T u).encode)) :
    SP E (fun u ↦ (signedDecomposition_aux_order (T u)).encode) := by
  refine ht.fst.both (ht.snd.len.vec ?_)
  intro D r hi
  have node := (ht.snd.pull r).get (i := fun i ↦ i.2) hi
  have hs := node.snd.snd.snd
  refine (signedDecomposition_aux_redirectedDisplay (a := fun i ↦ signedDecomposition_aux_switch ((T i.1).slot i.2) ((T i.1).display i.2))
    node.fst ?_).both node.snd
  refine node.snd.fst.len.vec fun _ l ha ↦ ?_
  refine (hs.len.pull l).any (R := fun a j ↦
    a.2 ∈ ((T a.1.1).slot a.1.2 j).uses ∧ signedDecomposition_aux_turn ((T a.1.1).display a.1.2) ((T a.1.1).slot a.1.2 j)) ?_
  intro F t hj
  have h := (hs.pull (t.trans l)).get (i := fun j ↦ j.2) hj
  exact (signedDecomposition_aux_usesSlot h (ha.pull t)).conj (signedDecomposition_aux_slotTurn (node.fst.pull (t.trans l)) h).holds

end

/-! ## The size of the refinements -/

private theorem signedDecomposition_aux_childInjective (T : Rooted b k) : Function.Injective T.child := by
  intro i j eq
  by_contra ne
  have hi : T.child j ∈ T.branch i := eq ▸ T.inside i
  have hj : T.child i ∈ T.branch j := eq.symm ▸ T.inside j
  have h := T.connected (fun v ↦ v ∉ T.branch i ∧ v ∉ T.branch j)
    ⟨T.start _,T.start _⟩ (by
      intro e
      by_cases he : i = e
      · subst e
        simp [(T.cut j i (Ne.symm ne)).mpr hj,hj]
      by_cases he' : j = e
      · subst e
        simp [(T.cut i j ne).mpr hi,hi]
      rw [T.cut i e he,T.cut j e he'])
  exact (h _).1 (T.inside i)

private def signedDecomposition_aux_degree (S : SignedTree n b k) (u : Fin b) :=
  (Finset.univ.filter (S.incident u)).card

private theorem signedDecomposition_aux_degrees (S : SignedTree n b k) :
    (∑ u, signedDecomposition_aux_degree S u) ≤ 2*b := by
  have hk : k ≤ b := by simpa using Fintype.card_le_of_injective _ (signedDecomposition_aux_childInjective S.tree)
  simp only [signedDecomposition_aux_degree,Finset.card_filter]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ _ : Fin k, 2) (Finset.sum_le_sum fun j _ ↦ ?_) (by simpa [mul_comm])
  rw [← Finset.card_filter]
  refine (Finset.card_le_card (t := {S.tree.parent j,S.tree.child j}) ?_).trans (Finset.card_le_two)
  intro u hu
  simp [SignedTree.incident,eq_comm] at hu ⊢
  exact hu

/-- Count a center by one endpoint of the first edge of a triple centered
there. This bound does not require proving uniqueness of the center of a star. -/
private theorem signedDecomposition_aux_added {m v r t : ℕ} {G : Graph v n}
    {f : Fin m → Fin n} {T : Fin t → Fin 3 ↪ Fin m} {U : SignedTree m b k}
    (h : AddedNodes G f T U) (A : Mat ℤ r n) (ht : MarkedCopies A f T) :
    b ≤ 1 + 2*t ∧ k ≤ 2*t ∧ 3*t ≤ m := by
  let Z := {u // u ≠ U.tree.root}
  obtain ⟨center,hc,hi⟩ := h
  choose j hj using hc
  let arc (i : Fin t) := f (T i 0)
  let code (z : Z) := (decide (G.head (arc (j z)) = center z),j z)
  have back (z : Z) :
      (if (code z).1 then G.head (arc (code z).2) else G.tail (arc (code z).2)) = center z := by
    have h := (hj z (arc (j z))).mp (Set.mem_range_self 0)
    simp only [code,decide_eq_true_eq]
    split
    · assumption
    exact h.resolve_left ‹_›
  have inj : Function.Injective code := by
    intro x y he
    have eq : center x = center y := by rw [← back x,he,back y]
    exact hi (center y) eq rfl
  have hz : Fintype.card Z ≤ 2*t := by simpa using Fintype.card_le_of_injective _ inj
  have hb : Fintype.card Z + 1 = b := by
    have pos := U.tree.root.isLt
    simp only [Z,Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_subtype_eq]
    omega
  have hk : k ≤ Fintype.card Z := by
    let g (i : Fin k) : Z := ⟨U.tree.child i,fun he ↦ U.tree.start i (he ▸ U.tree.inside i)⟩
    simpa using Fintype.card_le_of_injective g
      (fun i j h ↦ signedDecomposition_aux_childInjective U.tree (congrArg Subtype.val h))
  refine ⟨by omega,hk.trans hz,?_⟩
  have dis : Function.Injective (fun z : Fin 3 × Fin t ↦ T z.2 z.1) := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    change T i x = T j y at he
    have : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (ht.2.1 h) (Set.mem_range_self x) (Set.mem_range.mpr ⟨y,he.symm⟩)
    subst j
    rw [(T i).injective he]
  simpa using Fintype.card_le_of_injective _ dis

/-- A replacement has one external position per old column. It retains
the old triples as whole markers in addition to its own internal edges. -/
private structure signedDecomposition_aux_piece (S : SignedTree n b k) (u : Fin b) where
  nodes : ℕ
  edges : ℕ
  tree : SignedTree (S.cols u) nodes edges
  binary : BinaryTree tree
  forms : signedDecomposition_aux_forms tree
  triples : ∀ j (f : Fin 3 ↪ Fin (S.cols u)), S.slot u j = .triple f → RealizedMarker tree f
  project : ∀ x, BinaryProjection tree x ↔ Kernel (S.display u) x
  bags : nodes ≤ 1 + 2 * signedDecomposition_aux_degree S u
  size : (∑ v, tree.cols v) ≤ 5 * S.cols u

private theorem signedDecomposition_aux_pieceBound (P : ∀ u, signedDecomposition_aux_piece S u) :
    (∑ u, (P u).nodes) ≤ 5*b ∧
    (∑ u, ∑ v, (P u).tree.cols v) ≤ 5 * ∑ u, S.cols u := by
  constructor
  · refine (Finset.sum_le_sum (fun u _ ↦ (P u).bags)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul]
    have := signedDecomposition_aux_degrees S
    omega
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ ↦ (P u).size

private structure signedDecomposition_aux_cographic (S : SignedTree n b k) (u : Fin b) where
  p : ℕ
  a : ℕ
  v : ℕ
  t : ℕ
  A : Mat ℤ p a
  G : Graph v a
  f : Fin (S.cols u) → Fin a
  T : Fin t → Fin 3 ↪ Fin (S.cols u)
  graph : CographicPiece A G
  marked : MarkedCopies A f T
  covers : ∀ j (g : Fin 3 ↪ Fin (S.cols u)), S.slot u j = .triple g → ∃ i, T i = g
  count : t ≤ signedDecomposition_aux_degree S u
  same : ∀ x : Vec Binary (S.cols u),
    Traces.castM Binary (A.submatrix id f) *ᵥ x = 0 ↔ Kernel (S.display u) x

private theorem signedDecomposition_aux_graphForms {U : SignedTree n b k} (h : GraphForms U) : signedDecomposition_aux_forms U := by
  refine ⟨fun u ↦ ?_,h.2.2⟩
  by_cases hu : u = U.tree.root
  · obtain ⟨w,G,he,hc,hl⟩ := h.1
    rw [hu,he]
    exact ⟨hc,hl⟩
  obtain ⟨w,G,he,hl⟩ := h.2.1 u hu
  rw [he]
  exact hl

section

variable {Ω : Type} {D : Ω → ℕ} {src : Ω → Value} {N B K : Ω → ℕ}
  {S : ∀ i, SignedTree (N i) (B i) (K i)} {u : ∀ i, Fin (B i)}

/-- Run Claim B.B on the simplified cographic node and its class map. -/
private theorem signedDecomposition_aux_restore (R : ∀ i, signedDecomposition_aux_cographic (S i) (u i))
    (h : signedDecomposition_aux_run D src (fun i ↦ restorationInput (R i).A (R i).G (R i).f (R i).T))
    (hs : Time D (fun i ↦ (R i).p + (R i).a + (R i).v + (S i).cols (u i) + (R i).t)) :
    ∃ P : ∀ i, signedDecomposition_aux_piece (S i) (u i), signedDecomposition_aux_run D src (fun i ↦ (P i).tree.encode) := by
  obtain ⟨q,d,e,alg⟩ := restoringParallelCopies
  obtain ⟨out,ho,spec⟩ := signedDecomposition_aux_call h hs
    (fun i ↦ alg (R i).A (R i).G _ (R i).f (R i).T (R i).graph (R i).marked)
  choose b l U eq sz tree form markers proj more using spec
  have count (i) := signedDecomposition_aux_added (more i) (R i).A (R i).marked
  refine ⟨fun i ↦ ⟨b i,l i,U i,tree i,signedDecomposition_aux_graphForms (form i),?_,
    fun x ↦ (proj i x).trans ((R i).same x),?_,?_⟩,?_⟩
  · intro j g he
    obtain ⟨w,rfl⟩ := (R i).covers j g he
    exact markers i w
  · exact (count i).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (R i).count) _)
  · rw [(sz i).1]
    have := (count i).2
    omega
  rw [funext eq] at ho
  exact ho

end

/-! ## Assembly -/

private def signedDecomposition_aux_terminal (S : SignedTree n b k) :=
  ∀ u, ∃ (r : ℕ) (M : Mat ℤ r (S.cols u)), S.display u = .matrix r M ∧
    TotallyUnimodular M ∧ CompleteBelow M 3 ∧
    ∀ j f, S.slot u j = .triple f → Triangle M (Finset.univ.image f)


section

variable {Ω : Type} {D : Ω → ℕ} {src : Ω → Value} {N B K : Ω → ℕ}
  {S : ∀ i, SignedTree (N i) (B i) (K i)} {u : ∀ i, Fin (B i)}

private def signedDecomposition_aux_classified (D : Ω → ℕ) (src : Ω → Value)
    (S : ∀ i, SignedTree (N i) (B i) (K i)) (u : ∀ i, Fin (B i)) :=
  ∃ C : Ω → Prop, signedDecomposition_aux_run D src (fun i ↦ .bit (decide (C i))) ∧
    (∃ R : ∀ i : {i // C i}, signedDecomposition_aux_cographic (S i.1) (u i.1),
      signedDecomposition_aux_run (fun i ↦ D i.1) (fun i ↦ src i.1)
        (fun i ↦ restorationInput (R i).A (R i).G (R i).f (R i).T) ∧
      Time (fun i ↦ D i.1) (fun i ↦ (R i).p + (R i).a + (R i).v + (S i.1).cols (u i.1) + (R i).t)) ∧
    ∃ P : ∀ i : {i // ¬C i}, signedDecomposition_aux_piece (S i.1) (u i.1),
      signedDecomposition_aux_run (fun i ↦ D i.1) (fun i ↦ src i.1) (fun i ↦ (P i).tree.encode)

/-- Construct the cographic refinements on just the branch where they
are required. On the other branch use the direct realizations. -/
private theorem signedDecomposition_aux_branch (h : signedDecomposition_aux_classified D src S u) :
    ∃ P : ∀ i, signedDecomposition_aux_piece (S i) (u i), signedDecomposition_aux_run D src (fun i ↦ (P i).tree.encode) := by
  obtain ⟨C,⟨_,test⟩,⟨R,hr,hs⟩,Q,hq⟩ := h
  obtain ⟨P,hp⟩ := signedDecomposition_aux_restore (S := fun i : {i // C i} ↦ S i.1)
    (u := fun i ↦ u i.1) R hr hs
  let L (i) : signedDecomposition_aux_piece (S i) (u i) := if h : C i then P ⟨i,h⟩ else Q ⟨i,h⟩
  let E : Env Ω := ⟨fun _ ↦ silent,D,fun i ↦ .bit (decide (C i)),fun _ _ ↦ True,
    test.out.1,test.out.2⟩
  refine ⟨L,Seed.Integral.split (E := E) (C := C) (a := fun i ↦ (L i).tree.encode) test ?_ ?_⟩
  · have eq : (fun i : {i // C i} ↦ (L i.1).tree.encode) = (fun i ↦ (P i).tree.encode) := by
      funext i
      dsimp only [L]
      rw [dite_eq_left i.2]
    rw [eq]
    exact hp
  have eq : (fun i : {i // ¬C i} ↦ (L i.1).tree.encode) = (fun i ↦ (Q i).tree.encode) := by
    funext i
    dsimp only [L]
    rw [dite_eq_right i.2]
  rw [eq]
  exact hq

private def signedDecomposition_aux_batch (S : ∀ i, SignedTree (N i) (B i) (K i)) (i : Ω) :=
  Value.pair (Seed.seed true) (.pair (.idx (N i)) (S i).encode)

private def signedDecomposition_aux_step (S : ∀ i, SignedTree (N i) (B i) (K i)) (i : Steps B) :=
  Value.pair (signedDecomposition_aux_batch S i.1) (.idx i.2.val)

/-- Normalize the simplification of a terminal piece. The two path replies
determine a direct graphic or small-rank display, or data for Claim B.B. -/
private def signedDecomposition_aux_classify :=
  ∀ {Ω : Type} {D N B K : Ω → ℕ} (S : ∀ i, SignedTree (N i) (B i) (K i)),
    Seed.Integral.Fits D (fun _ _ ↦ True) (signedDecomposition_aux_batch S) →
    (∀ i, BinaryTree (S i)) → (∀ i, signedDecomposition_aux_terminal (S i)) →
    let size := fun j : Steps B ↦ D j.1
    signedDecomposition_aux_classified size (signedDecomposition_aux_step S) (fun i ↦ S i.1) (fun i ↦ i.2)

/-- One call per binary node. The nested running times are bounded in the
original input dimensions, so summing over all nodes is polynomial. -/
private theorem signedDecomposition_aux_allPieces (classify : signedDecomposition_aux_classify)
    (seed : signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true)) (hn : signedDecomposition_aux_run D src (fun i ↦ .idx (N i)))
    (ht : signedDecomposition_aux_run D src (fun i ↦ (S i).encode)) (bin : ∀ i, BinaryTree (S i))
    (term : ∀ i, signedDecomposition_aux_terminal (S i)) :
    ∃ P : ∀ i u, signedDecomposition_aux_piece (S i) u,
      signedDecomposition_aux_run D src (fun i ↦ .vec (B i) fun u ↦ (P i u).tree.encode) := by
  obtain ⟨_,input⟩ := signedDecomposition_aux_pair seed (signedDecomposition_aux_pair hn ht)
  obtain ⟨P,q,b,hb,bt,bw⟩ := signedDecomposition_aux_branch (classify S input.out bin term)
  let E : Env Ω := ⟨fun _ ↦ silent,D,fun i ↦ .pair (.idx (N i)) (S i).encode,
    fun _ _ ↦ True,input.out.second.out.1,input.out.second.out.2⟩
  have count : signedDecomposition_aux_run D (signedDecomposition_aux_batch S) (fun i ↦ .idx (B i)) :=
    Seed.Integral.simulated ((Run.arg E).snd.snd.len.integer fun _ ↦ rfl)
  obtain ⟨r,a,ha,atime,aw⟩ := count
  have hsize : Time D B :=
    (signedDecomposition_aux_fits (x := fun i ↦ .idx (B i)) (D := D) (src := signedDecomposition_aux_batch S)
      ⟨r,a,ha,atime,aw⟩).1.mono fun i ↦ Nat.le_succ _
  have hs := Small.sum (f := fun i j ↦ (b ⟨i,j⟩).time) bt hsize
  have hw : Time D (fun i ↦ (Cost.many fun j ↦ b ⟨i,j⟩).bits) :=
    Small.sup (f := fun i j ↦ (b ⟨i,j⟩).bits) bw
  exact ⟨fun i j ↦ P ⟨i,j⟩,_,input.comp (q := .tab r q)
    ⟨fun i ↦ (a i).join (.many fun j ↦ b ⟨i,j⟩),
      fun i ↦ .tab (ha i) (fun j ↦ hb ⟨i,j⟩),
      (atime.add (hs.add ((hsize.add (.const 1)).pow 2))).add (.const 1),aw.max hw⟩⟩

end


/-! ## Substitution of the local trees -/

section

variable {c l : ℕ} {U : SignedTree n c l} {P : ∀ u, signedDecomposition_aux_piece S u}

private def signedDecomposition_aux_agrees {S : SignedTree n b k} (v : Fin b) (x : Vec Binary n)
    (y : Vec Binary (S.cols v)) :=
  ∀ a i, S.pos v a = some i → y i = x a

/-- Relabel the disjoint unions of nodes and links. A link of the old
tree ends at the node containing its marker. All columns of the marker
are read there in their original order. -/
private structure signedDecomposition_aux_wiring (P : ∀ u, signedDecomposition_aux_piece S u) (U : SignedTree n c l) where
  node : (Σ u, Fin (P u).nodes) ≃ Fin c
  link : (Fin k ⊕ (Σ u, Fin (P u).edges)) ≃ Fin l
  col : ∀ u v, Fin ((P u).tree.cols v) ≃ Fin (U.cols (node ⟨u,v⟩))
  placement : U.Placement
  forms : signedDecomposition_aux_forms U
  kernel : ∀ u v y, Kernel (U.display (node ⟨u,v⟩)) (R := Binary) y ↔
    Kernel ((P u).tree.display v) (y ∘ col u v)
  positions : ∀ u v a i, U.pos (node ⟨u,v⟩) a = some (col u v i) ↔
    ∃ j, S.pos u a = some j ∧ (P u).tree.pos v j = some i
  inside : ∀ u v j, U.incident (node ⟨u,v⟩) (link (.inr ⟨u,j⟩)) ↔ (P u).tree.incident v j
  same : ∀ u v w j, U.incident (node ⟨u,v⟩) (link (.inr ⟨w,j⟩)) → w = u
  internal : ∀ u v j (y : Vec Binary (U.cols (node ⟨u,v⟩))),
    marker y (U.slot (node ⟨u,v⟩) (link (.inr ⟨u,j⟩))) =
      marker (y ∘ col u v) ((P u).tree.slot v j)
  visits : ∀ u j, S.incident u j ↔ ∃ v, U.incident (node ⟨u,v⟩) (link (.inl j))
  external : ∀ u v j, U.incident (node ⟨u,v⟩) (link (.inl j)) →
    ∀ (x : Vec Binary (S.cols u)) (y : Vec Binary (U.cols (node ⟨u,v⟩))),
      signedDecomposition_aux_agrees (S := (P u).tree) v x (y ∘ col u v) →
      marker y (U.slot (node ⟨u,v⟩) (link (.inl j))) = marker x (S.slot u j)

private theorem signedDecomposition_aux_readBack (h : S.Placement) (y : ∀ u, Vec Binary (S.cols u)) :
    ∃ x, ∀ u, signedDecomposition_aux_agrees (S := S) u x (y u) := by
  have own (a) : ∃ u i, S.pos u a = some i := by
    obtain ⟨u,hu,_⟩ := h.owns a
    exact ⟨u,Option.isSome_iff_exists.mp hu⟩
  choose u i he using own
  refine ⟨fun a ↦ y (u a) (i a),fun v a j hj ↦ ?_⟩
  have hv := (h.owns a).unique (y₁ := v) (y₂ := u a)
    (by simp [hj]) (by simp [he a])
  subst v
  rw [Option.some.inj (hj.symm.trans (he a))]

/-- Lifting the old local kernel supplies compatible assignments inside the
replacement, simultaneously at every old port. -/
private theorem signedDecomposition_aux_localLift (W : signedDecomposition_aux_wiring P U) (u : Fin b)
    {x : Vec Binary (S.cols u)} (hx : Kernel (S.display u) x) :
    ∃ (r : Fin (P u).edges → Fin 3 → Binary), ∀ v, ∃ y,
      Kernel (U.display (W.node ⟨u,v⟩)) y ∧
      signedDecomposition_aux_agrees (S := (P u).tree) v x (y ∘ W.col u v) ∧
      ∀ j, (P u).tree.incident v j →
        marker y (U.slot (W.node ⟨u,v⟩) (W.link (.inr ⟨u,j⟩))) = r j := by
  obtain ⟨r,hr⟩ := ((P u).project x).mpr hx
  refine ⟨r,fun v ↦ ?_⟩
  obtain ⟨z,hz,he,hm⟩ := hr v
  let y := z ∘ (W.col u v).symm
  have eq : y ∘ W.col u v = z := by ext; simp [y]
  refine ⟨y,(W.kernel u v y).mpr (eq.symm ▸ hz),?_,fun j hj ↦ ?_⟩
  · rw [eq]
    exact he
  rw [W.internal,eq,hm j hj]

private theorem signedDecomposition_aux_glue (W : signedDecomposition_aux_wiring P U) (x : Vec Binary n) :
    BinaryProjection U x ↔ BinaryProjection S x := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨fun j ↦ t (W.link (.inl j)),fun u ↦ ?_⟩
    choose y hy he hm using fun v ↦ h (W.node ⟨u,v⟩)
    obtain ⟨z,hz⟩ := signedDecomposition_aux_readBack (P u).binary.toPlacement (fun v ↦ y v ∘ W.col u v)
    refine ⟨z,((P u).project z).mp ⟨fun j ↦ t (W.link (.inr ⟨u,j⟩)),fun v ↦ ?_⟩,
      fun a i hi ↦ ?_,fun j hj ↦ ?_⟩
    · refine ⟨_,(W.kernel u v _).mp (hy v),hz v,fun j hj ↦ ?_⟩
      rw [← W.internal,hm v _ ((W.inside u v j).mpr hj)]
    · obtain ⟨v,hv,_⟩ := (P u).binary.owns i
      obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hv
      rw [← hz v i w hw]
      exact he v _ _ ((W.positions u v _ _).mpr ⟨i,hi,hw⟩)
    obtain ⟨v,hv⟩ := (W.visits u j).mp hj
    exact (W.external u v j hv z (y v) (hz v)).symm.trans (hm v _ hv)
  rintro ⟨t,h⟩
  choose z hz he hm using h
  choose r hr using fun u ↦ signedDecomposition_aux_localLift W u (hz u)
  let q := Sum.elim t (fun j : Σ u, Fin (P u).edges ↦ r j.1 j.2)
  refine ⟨q ∘ W.link.symm,fun i ↦ ?_⟩
  obtain ⟨⟨u,v⟩,rfl⟩ := W.node.surjective i
  obtain ⟨y,hy,hz',hr'⟩ := hr u v
  refine ⟨y,hy,fun a i hi ↦ ?_,fun j hj ↦ ?_⟩
  · obtain ⟨i,rfl⟩ := (W.col u v).surjective i
    obtain ⟨w,hw,hw'⟩ := (W.positions u v a i).mp hi
    exact (hz' w i hw').trans (he u a w hw)
  obtain ⟨j,rfl⟩ := W.link.surjective j
  rw [Function.comp_apply,W.link.symm_apply_apply]
  rcases j with j|⟨w,j⟩
  · exact (W.external u v j hj _ y hz').trans (hm u j ((W.visits u j).mpr ⟨v,hj⟩))
  obtain rfl := W.same u v w j hj
  exact hr' j ((W.inside _ v j).mp hj)


private theorem signedDecomposition_aux_wiringBinary (W : signedDecomposition_aux_wiring P U) (hs : BinaryTree S) : BinaryTree U := by
  refine ⟨W.placement,fun i j y ↦ ?_⟩
  obtain ⟨⟨u,v⟩,rfl⟩ := W.node.surjective i
  obtain ⟨j,rfl⟩ := W.link.surjective j
  by_cases hi : U.incident (W.node ⟨u,v⟩) (W.link j)
  · rcases j with j|⟨w,j⟩
    · let x (a) := (((P u).tree.pos v a).map (y ∘ W.col u v)).getD 0
      have h : signedDecomposition_aux_agrees (S := (P u).tree) v x (y ∘ W.col u v) :=
        fun a i he ↦ by simp [x,he]
      obtain ⟨z,hz,he⟩ := hs.surjective u j x
      obtain ⟨_,hr⟩ := signedDecomposition_aux_localLift W u hz
      obtain ⟨a,ha,hz',_⟩ := hr v
      exact ⟨a,ha,by rw [W.external u v j hi z a hz',W.external u v j hi x y h,he]⟩
    have eq := W.same u v w j hi
    subst w
    obtain ⟨z,hz,he⟩ := (P u).binary.surjective v j (y ∘ W.col u v)
    let a := z ∘ (W.col u v).symm
    have eq : a ∘ W.col u v = z := by ext; simp [a]
    exact ⟨a,(W.kernel u v a).mpr (by rw [eq]; exact hz),
      by rw [W.internal,W.internal,eq,he]⟩
  rw [W.placement.off _ _ hi]
  refine ⟨0,?_,rfl⟩
  rw [W.kernel]
  change Kernel _ (0 : Vec Binary ((P u).tree.cols v))
  cases (P u).tree.display v with
  | graphic | matrix => simp [Kernel]
  | cographic => exact ⟨0,by simp⟩

private theorem signedDecomposition_aux_wiringSize (W : signedDecomposition_aux_wiring P U) :
    c ≤ 5 * b ∧ (∑ i, U.cols i) ≤ 5 * (∑ u, S.cols u) := by
  have h : (∑ u, (P u).nodes) = c := by
    simpa [Fintype.card_sigma] using Fintype.card_congr W.node
  refine ⟨h ▸ (signedDecomposition_aux_pieceBound P).1,?_⟩
  rw [← Equiv.sum_comp W.node,Fintype.sum_sigma]
  have eq (u v) : U.cols (W.node ⟨u,v⟩) = (P u).tree.cols v := by
    simpa using (Fintype.card_congr (W.col u v)).symm
  simp_rw [eq]
  exact (signedDecomposition_aux_pieceBound P).2

end



/-! ## Routing old markers and retaining local positions -/

private def signedDecomposition_aux_has {d : ℕ} (r : Fin e → Option (Fin d)) (s : Slot e) :=
  ∀ i ∈ s.uses, (r i).isSome

private def signedDecomposition_aux_relocate {d : ℕ} (r : Fin e → Option (Fin d)) : Slot e → Slot d
  | .empty => .empty
  | .single i => ((r i).map Slot.single).getD .empty
  | .triple f => if h : ∀ j, (r (f j)).isSome then
      .triple fun j ↦ (r (f j)).get (h j) else .empty

section

variable {S : SignedTree n b k} (h : S.Placement) (v : Fin b) (s : Slot n)

private theorem signedDecomposition_aux_missing (hn : ¬signedDecomposition_aux_has (S.pos v) s) :
    signedDecomposition_aux_relocate (S.pos v) s = .empty := by
  cases s with
  | empty => rfl
  | single i =>
    have he : S.pos v i = none := Option.not_isSome_iff_eq_none.mp
      (fun hi ↦ hn fun x hx ↦ (show x = i from hx).symm ▸ hi)
    simp [signedDecomposition_aux_relocate,he]
  | triple f =>
    apply dite_eq_right
    intro ha
    apply hn
    rintro _ ⟨i,rfl⟩
    exact ha i

private theorem signedDecomposition_aux_relocatedUses (hs : signedDecomposition_aux_has (S.pos v) s) (a) :
    a ∈ (signedDecomposition_aux_relocate (S.pos v) s).uses ↔ ∃ i ∈ s.uses, S.pos v i = some a := by
  cases s with
  | empty => simp [signedDecomposition_aux_relocate,Slot.uses]
  | single i =>
    obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp (hs i rfl)
    simp [signedDecomposition_aux_relocate,hj,Slot.uses,eq_comm]
  | triple f =>
    have h (i) := hs _ (Set.mem_range_self i)
    simp only [signedDecomposition_aux_relocate,dite_eq_left h,Slot.uses,Set.mem_range]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨j,rfl⟩,(Option.some_get (h j)).symm⟩
    rintro ⟨_,⟨i,rfl⟩,hi⟩
    exact ⟨i,Option.some.inj ((Option.some_get (h i)).trans hi)⟩

private theorem signedDecomposition_aux_relocatedArity (hs : signedDecomposition_aux_has (S.pos v) s) :
    arity (signedDecomposition_aux_relocate (S.pos v) s) = arity s := by
  cases s with
  | empty => rfl
  | single i =>
    obtain ⟨_,hj⟩ := Option.isSome_iff_exists.mp (hs i rfl)
    rw [signedDecomposition_aux_relocate,hj]; rfl
  | triple f =>
    have h (i) := hs _ (Set.mem_range_self i)
    rw [signedDecomposition_aux_relocate,dite_eq_left h]; rfl

private theorem signedDecomposition_aux_relocatedTrace (hs : signedDecomposition_aux_has (S.pos v) s)
    {x y} (he : signedDecomposition_aux_agrees (S := S) v x y) :
    marker y (signedDecomposition_aux_relocate (S.pos v) s) = marker x s := by
  cases s with
  | empty => rfl
  | single i =>
    obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp (hs i rfl)
    simp [signedDecomposition_aux_relocate,hj,marker,he _ _ hj]
  | triple f =>
    have h (i) := hs _ (Set.mem_range_self i)
    rw [signedDecomposition_aux_relocate,dite_eq_left h]
    exact funext fun i ↦ he _ _ (Option.some_get (h i)).symm

include h in
private theorem signedDecomposition_aux_relocatedDistinct (hd : s.distinct) :
    (signedDecomposition_aux_relocate (S.pos v) s).distinct := by
  by_cases hs : signedDecomposition_aux_has (S.pos v) s
  · cases s with
    | empty => trivial
    | single i =>
      obtain ⟨_,hj⟩ := Option.isSome_iff_exists.mp (hs i rfl)
      rw [signedDecomposition_aux_relocate,hj]; trivial
    | triple f =>
      have hf (i) := hs _ (Set.mem_range_self i)
      rw [signedDecomposition_aux_relocate,dite_eq_left hf]
      have hn (i) := (h.inverse v _ _).mpr (Option.some_get (hf i)).symm
      intro i j he
      dsimp at he
      exact (show Function.Injective f from hd) (Option.some.inj
        ((hn i).symm.trans (he.symm ▸ hn j)))
  rw [signedDecomposition_aux_missing v s hs]
  trivial

end

section

variable (P : ∀ u, signedDecomposition_aux_piece S u) (u : Fin b) (j : Fin k)

private theorem signedDecomposition_aux_canRoute (hs : S.Placement) :
    ∃ v, signedDecomposition_aux_has ((P u).tree.pos v) (S.slot u j) := by
  cases he : S.slot u j with
  | empty => exact ⟨(P u).tree.tree.root,fun _ h ↦ False.elim h⟩
  | single i =>
    obtain ⟨v,hv,_⟩ := (P u).binary.owns i
    exact ⟨v,fun a ha ↦ (show a = i from ha).symm ▸ hv⟩
  | triple f =>
    have hf : Function.Injective f := by
      have := hs.distinct u j
      rw [he] at this
      exact this
    obtain ⟨v,g,hg,_⟩ := (P u).triples j ⟨f,hf⟩ he
    refine ⟨v,?_⟩
    rintro _ ⟨i,rfl⟩
    exact Option.isSome_iff_exists.mpr ⟨_,hg i⟩

private def signedDecomposition_aux_route (hs : S.Placement) := pick (signedDecomposition_aux_canRoute P u j hs)

private theorem signedDecomposition_aux_atRoute (hs : S.Placement) :
    signedDecomposition_aux_has ((P u).tree.pos (signedDecomposition_aux_route P u j hs)) (S.slot u j) :=
  pick_spec (signedDecomposition_aux_canRoute P u j hs)

private theorem signedDecomposition_aux_notRouted (hs : S.Placement) (v) (hn : v ≠ signedDecomposition_aux_route P u j hs) :
    signedDecomposition_aux_relocate ((P u).tree.pos v) (S.slot u j) = .empty := by
  by_cases h : signedDecomposition_aux_has ((P u).tree.pos v) (S.slot u j)
  · have no (a) (ha : a ∈ (S.slot u j).uses) : False :=
      hn (((P u).binary.owns a).unique (h a ha) (signedDecomposition_aux_atRoute P u j hs a ha))
    cases he : S.slot u j with
    | empty => rfl
    | single a => exact False.elim (no a (by rw [he]; exact rfl))
    | triple f => exact False.elim (no (f 0) (by rw [he]; exact Set.mem_range_self _))
  exact signedDecomposition_aux_missing _ _ h

private theorem signedDecomposition_aux_visit (hs : S.Placement) (v) (a) :
    a ∈ (signedDecomposition_aux_relocate ((P u).tree.pos v) (S.slot u j)).uses ↔
      ∃ i ∈ (S.slot u j).uses, (P u).tree.pos v i = some a := by
  by_cases h : v = signedDecomposition_aux_route P u j hs
  · subst v
    exact signedDecomposition_aux_relocatedUses _ _ (signedDecomposition_aux_atRoute P u j hs) a
  rw [signedDecomposition_aux_notRouted P u j hs v h]
  refine iff_of_false (fun ha ↦ ha) ?_
  rintro ⟨i,hi,he⟩
  exact h (((P u).binary.owns i).unique (by simp [he]) (signedDecomposition_aux_atRoute P u j hs i hi))

private theorem signedDecomposition_aux_routedForm (hs : S.Placement) (v)
    (g : Fin 3 → Fin ((P u).tree.cols v))
    (he : signedDecomposition_aux_relocate ((P u).tree.pos v) (S.slot u j) = .triple g) :
    MarkerForm (Set.range g) ((P u).tree.display v) := by
  cases hj : S.slot u j with
  | empty => rw [hj] at he; contradiction
  | single i =>
    cases hi : (P u).tree.pos v i <;> simp [signedDecomposition_aux_relocate,hj,hi] at he
  | triple f =>
    have hf : Function.Injective f := by
      have := hs.distinct u j
      rw [hj] at this
      exact this
    obtain ⟨w,r,hr,form,_⟩ := (P u).triples j ⟨f,hf⟩ hj
    rw [hj,signedDecomposition_aux_relocate] at he
    split at he
    · rename_i h
      have hw : v = w := ((P u).binary.owns (f 0)).unique (h 0)
        (Option.isSome_iff_exists.mpr ⟨_,hr 0⟩)
      subst w
      have eq : g = r := by
        rw [← Slot.triple.inj he]
        exact funext fun i ↦ Option.some.inj ((Option.some_get (h i)).trans (hr i))
      rw [eq]
      exact form
    contradiction

end


private abbrev signedDecomposition_aux_nodes (P : ∀ u, signedDecomposition_aux_piece S u) := Σ u, Fin (P u).nodes

private abbrev signedDecomposition_aux_links (P : ∀ u, signedDecomposition_aux_piece S u) :=
  Fin k ⊕ (Σ u, Fin (P u).edges)

private def signedDecomposition_aux_internalSlot {u : Fin b} (P : ∀ u, signedDecomposition_aux_piece S u) (v : Fin (P u).nodes)
    (w : Fin b) (j : Fin (P w).edges) :=
  if h : w = u then (P u).tree.slot v (h ▸ j) else .empty

private def signedDecomposition_aux_slot (P : ∀ u, signedDecomposition_aux_piece S u) (u : Fin b) (v : Fin (P u).nodes) :
    signedDecomposition_aux_links P → Slot ((P u).tree.cols v)
  | .inl j => signedDecomposition_aux_relocate ((P u).tree.pos v) (S.slot u j)
  | .inr ⟨w,j⟩ => signedDecomposition_aux_internalSlot P v w j

private structure signedDecomposition_aux_layout {c l : ℕ} (P : ∀ u, signedDecomposition_aux_piece S u) (hs : S.Placement) where
  node : signedDecomposition_aux_nodes P ≃ Fin c
  link : signedDecomposition_aux_links P ≃ Fin l
  tree : Rooted c l
  old : ∀ u v j, (tree.parent (link (.inl j)) = node ⟨u,v⟩ ∨
    tree.child (link (.inl j)) = node ⟨u,v⟩) ↔ S.incident u j ∧ v = signedDecomposition_aux_route P u j hs
  fresh : ∀ u v j, (tree.parent (link (.inr ⟨u,j⟩)) = node ⟨u,v⟩ ∨
    tree.child (link (.inr ⟨u,j⟩)) = node ⟨u,v⟩) ↔ (P u).tree.incident v j
  within : ∀ u v w j, (tree.parent (link (.inr ⟨w,j⟩)) = node ⟨u,v⟩ ∨
    tree.child (link (.inr ⟨w,j⟩)) = node ⟨u,v⟩) → w = u

private structure signedDecomposition_aux_row (n l : ℕ) where
  cols : ℕ
  display : Display cols
  name : Fin cols → Option (Fin n)
  pos : Fin n → Option (Fin cols)
  slot : Fin l → Slot cols

private def signedDecomposition_aux_okRow {c l : ℕ} (T : Rooted c l) (i : Fin c) (B : signedDecomposition_aux_row n l) : Prop :=
  (∀ x a, B.name x = some a ↔ B.pos a = some x) ∧
  (∀ x, (B.name x).isSome ↔ ∀ j, x ∉ (B.slot j).uses) ∧
  (∀ j j', j ≠ j' → ∀ x ∈ (B.slot j).uses, x ∉ (B.slot j').uses) ∧
  (∀ j, (B.slot j).distinct) ∧
  (∀ j, ¬ (T.parent j = i ∨ T.child j = i) → B.slot j = .empty) ∧
  signedDecomposition_aux_kind B.display ∧
  ∀ j f, B.slot j = .triple f → MarkerForm (Set.range f) B.display

section

variable {c l : ℕ} {P : ∀ u, signedDecomposition_aux_piece S u} {hs : S.Placement}
    (L : signedDecomposition_aux_layout (c := c) (l := l) P hs) (u : Fin b) (v : Fin (P u).nodes)

private abbrev signedDecomposition_aux_merged : signedDecomposition_aux_row n l where
  cols := (P u).tree.cols v
  display := (P u).tree.display v
  name a := ((P u).tree.name v a).bind (S.name u)
  pos a := (S.pos u a).bind ((P u).tree.pos v)
  slot j := signedDecomposition_aux_slot P u v (L.link.symm j)

private def signedDecomposition_aux_bag (i : Fin c) := signedDecomposition_aux_merged L (L.node.symm i).1 (L.node.symm i).2

private theorem signedDecomposition_aux_bag_eq : signedDecomposition_aux_bag L (L.node ⟨u,v⟩) = signedDecomposition_aux_merged L u v := by
  exact congrArg (fun z : signedDecomposition_aux_nodes P ↦ signedDecomposition_aux_merged L z.1 z.2) (L.node.symm_apply_apply ⟨u,v⟩)

private def signedDecomposition_aux_joined : SignedTree n c l where
  tree := L.tree
  cols i := (signedDecomposition_aux_bag L i).cols
  display i := (signedDecomposition_aux_bag L i).display
  name i := (signedDecomposition_aux_bag L i).name
  pos i := (signedDecomposition_aux_bag L i).pos
  slot i := (signedDecomposition_aux_bag L i).slot

include hs in
private theorem signedDecomposition_aux_part (a : Fin ((P u).tree.cols v)) :
    (((P u).tree.name v a).bind (S.name u)).isSome ↔
    ∀ j, a ∉ (signedDecomposition_aux_slot P u v j).uses := by
  have hb := (P u).binary
  cases he : (P u).tree.name v a with
  | none =>
    simp only [Option.bind_none,Option.isSome_none,Bool.false_eq_true,false_iff]
    intro no
    have hn := (hb.partition v a).mpr fun j ↦ by
      simpa [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot] using no (.inr ⟨u,j⟩)
    simp [he] at hn
  | some x =>
    simp only [Option.bind_some,hs.partition]
    constructor
    · intro h j
      rcases j with j|⟨w,j⟩
      · rw [signedDecomposition_aux_slot,signedDecomposition_aux_visit P u j hs]
        rintro ⟨i,hi,he'⟩
        have eq := Option.some.inj (he.symm.trans ((hb.inverse _ _ _).mpr he'))
        exact h j (eq.symm ▸ hi)
      by_cases hw : w = u
      · subst w
        simpa [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot] using
          (hb.partition v a).mp (by simp [he]) j
      simp [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot,hw,Slot.uses]
    intro h j hi
    exact h (.inl j) ((signedDecomposition_aux_visit P u j hs v a).mpr ⟨_,hi,(hb.inverse _ _ _).mp he⟩)

include hs in
private theorem signedDecomposition_aux_apart (i j : signedDecomposition_aux_links P) (hne : i ≠ j) (a)
    (hi : a ∈ (signedDecomposition_aux_slot P u v i).uses) (hj : a ∈ (signedDecomposition_aux_slot P u v j).uses) : False := by
  have hb := (P u).binary
  have old (j) (h : a ∈ (signedDecomposition_aux_slot P u v (.inl j)).uses) :
      ∃ x ∈ (S.slot u j).uses, (P u).tree.name v a = some x := by
    obtain ⟨x,hx,he⟩ := (signedDecomposition_aux_visit P u j hs v a).mp h
    exact ⟨x,hx,(hb.inverse _ _ _).mpr he⟩
  have int (w j) (h : a ∈ (signedDecomposition_aux_slot P u v (.inr ⟨w,j⟩)).uses) : w = u := by
    by_contra hw
    simp [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot,hw,Slot.uses] at h
  rcases i with i|⟨w,i⟩ <;> rcases j with j|⟨z,j⟩
  · obtain ⟨x,hx,he⟩ := old i hi
    obtain ⟨y,hy,he'⟩ := old j hj
    obtain rfl := Option.some.inj (he.symm.trans he')
    exact hs.apart u i j (fun he ↦ hne (by rw [he])) x hx hy
  · obtain ⟨x,_,he⟩ := old i hi
    have hz := int z j hj
    subst z
    exact (hb.partition v a).mp (by simp [he]) j (by simpa [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot] using hj)
  · obtain ⟨x,_,he⟩ := old j hj
    have hw := int w i hi
    subst w
    exact (hb.partition v a).mp (by simp [he]) i (by simpa [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot] using hi)
  have hz := int z j hj
  have hw := int w i hi
  subst w z
  simp only [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot,dite_true] at hi hj
  exact hb.apart v i j (fun he ↦ hne (by rw [he])) a hi hj

private theorem signedDecomposition_aux_rowGood (i : Fin c) : signedDecomposition_aux_okRow L.tree i (signedDecomposition_aux_bag L i) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := L.node.surjective i
  rw [signedDecomposition_aux_bag_eq]
  have hb := (P u).binary
  refine ⟨fun x a ↦ ?_,fun x ↦ ?_,fun j j' hne x hx ↦ ?_,fun j ↦ ?_,fun j ho ↦ ?_,
    (P u).forms.1 v,fun j f he ↦ ?_⟩
  · dsimp only [signedDecomposition_aux_merged]
    rw [Option.bind_eq_some_iff,Option.bind_eq_some_iff]
    exact exists_congr fun i ↦ by rw [hb.inverse,hs.inverse,and_comm]
  · refine (signedDecomposition_aux_part (hs := hs) u v x).trans ?_
    exact ⟨fun h j ↦ h _,fun h j ↦ by simpa only [signedDecomposition_aux_merged,Equiv.symm_apply_apply] using h (L.link j)⟩
  · exact signedDecomposition_aux_apart (hs := hs) u v _ _ (L.link.symm.injective.ne hne) x hx
  · obtain ⟨j,rfl⟩ := L.link.surjective j
    simp only [signedDecomposition_aux_merged,L.link.symm_apply_apply]
    rcases j with j|⟨w,j⟩
    · exact signedDecomposition_aux_relocatedDistinct hb.toPlacement v _ (hs.distinct u j)
    by_cases hw : w = u
    · subst w
      simpa [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot] using hb.distinct v j
    simp [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot,hw,Slot.distinct]
  · obtain ⟨j,rfl⟩ := L.link.surjective j
    simp only [signedDecomposition_aux_merged,L.link.symm_apply_apply]
    rcases j with j|⟨w,j⟩
    · rw [signedDecomposition_aux_slot]
      by_cases hn : v = signedDecomposition_aux_route P u j hs
      · rw [hs.off u j (fun h ↦ ho ((L.old u v j).mpr ⟨h,hn⟩))]
        rfl
      exact signedDecomposition_aux_notRouted P u j hs v hn
    by_cases hw : w = u
    · subst w
      simpa [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot] using hb.off v j (mt (L.fresh u v j).mpr ho)
    simp [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot,hw]
  obtain ⟨j,rfl⟩ := L.link.surjective j
  simp only [signedDecomposition_aux_merged,L.link.symm_apply_apply] at he
  rcases j with j|⟨w,j⟩
  · exact signedDecomposition_aux_routedForm P u j hs v f he
  by_cases hw : w = u
  · subst w
    exact (P u).forms.2 v j f (by simpa [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot] using he)
  simp [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot,hw] at he

end


section

variable {c l : ℕ} {P : ∀ u, signedDecomposition_aux_piece S u} {hs : S.Placement}
    (L : signedDecomposition_aux_layout (c := c) (l := l) P hs)

private theorem signedDecomposition_aux_owns (a : Fin n) : ∃! i, ((signedDecomposition_aux_bag L i).pos a).isSome := by
  obtain ⟨u,hu,hu'⟩ := hs.owns a
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨v,hv,hv'⟩ := (P u).binary.owns j
  refine ⟨L.node ⟨u,v⟩,?_,fun i hi ↦ ?_⟩
  · dsimp only
    rw [signedDecomposition_aux_bag_eq]
    simpa [signedDecomposition_aux_merged,hj] using hv
  obtain ⟨⟨w,z⟩,rfl⟩ := L.node.surjective i
  rw [signedDecomposition_aux_bag_eq] at hi
  have he : w = u := hu' w (by
    cases h : S.pos w a with
    | none => simp [signedDecomposition_aux_merged,h] at hi
    | some => simp [h])
  subst w
  have : z = v := hv' z (by simpa [signedDecomposition_aux_merged,hj] using hi)
  subst z; rfl

private theorem signedDecomposition_aux_arityOld (i j) (h : L.tree.parent (L.link (.inl j)) = i ∨
    L.tree.child (L.link (.inl j)) = i) :
    arity ((signedDecomposition_aux_bag L i).slot (L.link (.inl j))) = arity (S.slot (S.tree.parent j) j) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := L.node.surjective i
  obtain ⟨hu,rfl⟩ := (L.old u v j).mp h
  rw [signedDecomposition_aux_bag_eq]
  dsimp only [signedDecomposition_aux_merged]
  rw [L.link.symm_apply_apply,signedDecomposition_aux_slot,signedDecomposition_aux_relocatedArity _ _ (signedDecomposition_aux_atRoute P u j hs)]
  rcases hu with rfl|rfl
  · rfl
  exact (hs.paired j).symm

private theorem signedDecomposition_aux_arityNew (i u j) (h : L.tree.parent (L.link (.inr ⟨u,j⟩)) = i ∨
    L.tree.child (L.link (.inr ⟨u,j⟩)) = i) :
    arity ((signedDecomposition_aux_bag L i).slot (L.link (.inr ⟨u,j⟩))) =
      arity ((P u).tree.slot ((P u).tree.tree.parent j) j) := by
  obtain ⟨⟨w,v⟩,rfl⟩ := L.node.surjective i
  have := L.within w v u j h
  subst w
  rw [signedDecomposition_aux_bag_eq]
  dsimp only [signedDecomposition_aux_merged]
  rw [L.link.symm_apply_apply,signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot,dite_eq_left rfl]
  rcases (L.fresh u v j).mp h with rfl|rfl
  · rfl
  exact ((P u).binary.paired j).symm

private theorem signedDecomposition_aux_placed : (signedDecomposition_aux_joined L).Placement := by
  have h := fun i ↦ signedDecomposition_aux_rowGood L i
  refine ⟨signedDecomposition_aux_owns L,fun i ↦ (h i).1,fun i ↦ (h i).2.1,fun i ↦ (h i).2.2.1,
    fun i ↦ (h i).2.2.2.1,fun i ↦ (h i).2.2.2.2.1,fun j ↦ ?_⟩
  obtain ⟨j,rfl⟩ := L.link.surjective j
  rcases j with j|⟨u,j⟩
  · exact (signedDecomposition_aux_arityOld L _ j (.inl rfl)).trans (signedDecomposition_aux_arityOld L _ j (.inr rfl)).symm
  exact (signedDecomposition_aux_arityNew L _ u j (.inl rfl)).trans (signedDecomposition_aux_arityNew L _ u j (.inr rfl)).symm

end


section

variable {c l : ℕ} {P : ∀ u, signedDecomposition_aux_piece S u} {hs : S.Placement}
    (L : signedDecomposition_aux_layout (c := c) (l := l) P hs)

private def signedDecomposition_aux_compat (u : Fin b) (v : Fin (P u).nodes) (B : signedDecomposition_aux_row n l) :=
  ∃ g : Fin ((P u).tree.cols v) ≃ Fin B.cols,
    (∀ y, Kernel B.display (R := Binary) y ↔ Kernel ((P u).tree.display v) (y ∘ g)) ∧
    (∀ a i, B.pos a = some (g i) ↔ ∃ j, S.pos u a = some j ∧ (P u).tree.pos v j = some i) ∧
    (∀ j (y : Vec Binary B.cols), marker y (B.slot (L.link (.inr ⟨u,j⟩))) =
      marker (y ∘ g) ((P u).tree.slot v j)) ∧
    ∀ j, v = signedDecomposition_aux_route P u j hs → ∀ (x : Vec Binary (S.cols u)) (y : Vec Binary B.cols),
      signedDecomposition_aux_agrees (S := (P u).tree) v x (y ∘ g) →
      marker y (B.slot (L.link (.inl j))) = marker x (S.slot u j)

private theorem signedDecomposition_aux_compatible (u v) : signedDecomposition_aux_compat L u v (signedDecomposition_aux_bag L (L.node ⟨u,v⟩)) := by
  rw [signedDecomposition_aux_bag_eq]
  refine ⟨Equiv.refl _,fun _ ↦ Iff.rfl,fun _ _ ↦ Option.bind_eq_some_iff,fun j y ↦ ?_,?_⟩
  · simp [signedDecomposition_aux_merged,signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot]
  rintro j rfl x y he
  simpa only [signedDecomposition_aux_merged,Equiv.symm_apply_apply,signedDecomposition_aux_slot] using!
    signedDecomposition_aux_relocatedTrace _ _ (signedDecomposition_aux_atRoute P u j hs) he

private theorem signedDecomposition_aux_wire : Nonempty (signedDecomposition_aux_wiring P (signedDecomposition_aux_joined L)) := by
  have hf (i) := (signedDecomposition_aux_rowGood L i).2.2.2.2.2
  have h := signedDecomposition_aux_compatible L
  unfold signedDecomposition_aux_compat at h
  choose g hk hp hi he using h
  refine ⟨⟨L.node,L.link,g,signedDecomposition_aux_placed L,⟨fun i ↦ (hf i).1,fun i ↦ (hf i).2⟩,hk,hp,
    L.fresh,L.within,hi,fun u j ↦ ?_,fun u v j h ↦ he u v j ((L.old u v j).mp h).2⟩⟩
  exact ⟨fun h ↦ ⟨_,(L.old u _ j).mpr ⟨h,rfl⟩⟩,
    fun ⟨v,h⟩ ↦ ((L.old u v j).mp h).1⟩

end


/-! ## Orienting the combined tree -/

private structure signedDecomposition_aux_raw (c l : ℕ) where
  root : Fin c
  left : Fin l → Fin c
  right : Fin l → Fin c
  connected : ∀ H : Fin c → Prop, H root → (∀ j, H (left j) ↔ H (right j)) → ∀ i, H i
  separates : ∀ j, ∃ d : Fin c → Bool, d (left j) ≠ d (right j) ∧
    ∀ i, i ≠ j → d (left i) = d (right i)

section

variable {c l : ℕ} (A : signedDecomposition_aux_raw c l) (j : Fin l)

/-- Reachability after omitting the chosen edge, computed from the two
directions of every remaining edge. -/
private def signedDecomposition_aux_arcs :=
  (List.finRange l).map fun i ↦ if i = j then (A.root,A.root) else (A.left i,A.right i)

private def signedDecomposition_aux_rules : GroupSFM.Presentation (Fin c) :=
  ⟨false,∅,∅,signedDecomposition_aux_arcs A j ++ (signedDecomposition_aux_arcs A j).map Prod.swap⟩

private def signedDecomposition_aux_shore := (signedDecomposition_aux_rules A j).closure {A.root}

private theorem signedDecomposition_aux_closed (X : Finset (Fin c)) :
    (signedDecomposition_aux_rules A j).Closed X ↔ ∀ i, i ≠ j → (A.left i ∈ X ↔ A.right i ∈ X) := by
  constructor
  · intro h i hi
    have hm : (A.left i,A.right i) ∈ signedDecomposition_aux_arcs A j :=
      List.mem_map.mpr ⟨i,List.mem_finRange _,ite_eq_right hi⟩
    exact ⟨h _ (List.mem_append_left _ hm),
      h _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hm,rfl⟩))⟩
  intro h a ha
  rcases List.mem_append.mp ha with hm|hm
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    by_cases hi : i = j
    · simp [hi]
    simpa [hi] using (h i hi).mp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  by_cases hi : i = j
  · simp [hi]
  simpa [hi] using (h i hi).mpr

private theorem signedDecomposition_aux_rootIn : A.root ∈ signedDecomposition_aux_shore A j :=
  (signedDecomposition_aux_rules A j).le_closure _ (Finset.mem_singleton_self _)

private theorem signedDecomposition_aux_oneSide :
    A.left j ∈ signedDecomposition_aux_shore A j ↔ A.right j ∉ signedDecomposition_aux_shore A j := by
  constructor
  · intro hl hr
    obtain ⟨d,hne,hi⟩ := A.separates j
    let X := Finset.univ.filter fun i ↦ d i = d A.root
    have hc : (signedDecomposition_aux_rules A j).Closed X := (signedDecomposition_aux_closed A j X).mpr fun i he ↦ by simp [X,hi i he]
    have sub : signedDecomposition_aux_shore A j ⊆ X := (signedDecomposition_aux_rules A j).closure_le (by simp [X]) hc
    exact hne (((Finset.mem_filter.mp (sub hl)).2).trans (Finset.mem_filter.mp (sub hr)).2.symm)
  intro hr
  by_contra hl
  apply hl
  refine A.connected (fun x ↦ x ∈ signedDecomposition_aux_shore A j) (signedDecomposition_aux_rootIn A j) (fun i ↦ ?_) _
  by_cases he : i = j
  · subst i; exact iff_of_false hl hr
  exact (signedDecomposition_aux_closed A j _).mp ((signedDecomposition_aux_rules A j).closed_closure _) i he

private def signedDecomposition_aux_parent := if A.left j ∈ signedDecomposition_aux_shore A j then A.left j else A.right j

private def signedDecomposition_aux_child := if A.left j ∈ signedDecomposition_aux_shore A j then A.right j else A.left j

private theorem signedDecomposition_aux_orientIff (H : Fin c → Prop) :
    (H (signedDecomposition_aux_parent A j) ↔ H (signedDecomposition_aux_child A j)) ↔ (H (A.left j) ↔ H (A.right j)) := by
  unfold signedDecomposition_aux_parent signedDecomposition_aux_child
  split
  · rfl
  exact iff_comm

private def signedDecomposition_aux_oriented : Rooted c l where
  root := A.root
  parent := signedDecomposition_aux_parent A
  child := signedDecomposition_aux_child A
  branch j := (signedDecomposition_aux_shore A j)ᶜ
  inside j := by
    apply Finset.mem_compl.mpr
    unfold signedDecomposition_aux_child
    split
    · exact (signedDecomposition_aux_oneSide A j).mp ‹_›
    assumption
  outside j := by
    rw [Finset.notMem_compl]
    unfold signedDecomposition_aux_parent
    split
    · assumption
    exact not_not.mp (mt (signedDecomposition_aux_oneSide A j).mpr ‹_›)
  start j := fun h ↦ (Finset.mem_compl.mp h) (signedDecomposition_aux_rootIn A j)
  cut i j he := by
    apply (signedDecomposition_aux_orientIff A j (fun a ↦ a ∈ (signedDecomposition_aux_shore A i)ᶜ)).mpr
    simp only [Finset.mem_compl]
    exact not_congr ((signedDecomposition_aux_closed A i _).mp ((signedDecomposition_aux_rules A i).closed_closure _) j he.symm)
  connected H h0 h := A.connected H h0 fun j ↦ (signedDecomposition_aux_orientIff A j H).mp (h j)

private theorem signedDecomposition_aux_incident (i : Fin c) :
    ((signedDecomposition_aux_oriented A).parent j = i ∨ (signedDecomposition_aux_oriented A).child j = i) ↔
      A.left j = i ∨ A.right j = i := by
  simp only [signedDecomposition_aux_oriented,signedDecomposition_aux_parent,signedDecomposition_aux_child]
  split
  · rfl
  exact or_comm

end


section

variable (P : ∀ u, signedDecomposition_aux_piece S u) (hs : S.Placement)

private def signedDecomposition_aux_endAt (a : Bool) : signedDecomposition_aux_links P → signedDecomposition_aux_nodes P
  | .inl j =>
    let u := if a then S.tree.child j else S.tree.parent j
    ⟨u,signedDecomposition_aux_route P u j hs⟩
  | .inr ⟨u,j⟩ =>
    let T := (P u).tree.tree
    ⟨u,if a then T.child j else T.parent j⟩

private def signedDecomposition_aux_start : signedDecomposition_aux_nodes P :=
  ⟨S.tree.root,(P S.tree.root).tree.tree.root⟩

private theorem signedDecomposition_aux_continuous (H : signedDecomposition_aux_nodes P → Prop) (hr : H (signedDecomposition_aux_start P))
    (he : ∀ e, H (signedDecomposition_aux_endAt P hs false e) ↔ H (signedDecomposition_aux_endAt P hs true e)) :
    ∀ i, H i := by
  have all (u) (v : Fin (P u).nodes) :
      H ⟨u,v⟩ ↔ H ⟨u,(P u).tree.tree.root⟩ := by
    refine (P u).tree.tree.connected
      (fun i ↦ H ⟨u,i⟩ ↔ H ⟨u,(P u).tree.tree.root⟩) Iff.rfl (fun j ↦ ?_) v
    exact iff_congr (he (.inr ⟨u,j⟩)) Iff.rfl
  rintro ⟨u,v⟩
  refine (all u v).mpr (S.tree.connected (fun u ↦ H ⟨u,(P u).tree.tree.root⟩) hr ?_ u)
  intro j
  exact (all _ _).symm.trans ((he (.inl j)).trans (all _ _))

/-- A cut inside one replacement extends to a cut of the combined tree.
Choose the sides of the other components so no old edge crosses. -/
private theorem signedDecomposition_aux_separates (e : signedDecomposition_aux_links P) :
    ∃ d : signedDecomposition_aux_nodes P → Bool, d (signedDecomposition_aux_endAt P hs false e) ≠ d (signedDecomposition_aux_endAt P hs true e) ∧
      ∀ i, i ≠ e → d (signedDecomposition_aux_endAt P hs false i) = d (signedDecomposition_aux_endAt P hs true i) := by
  rcases e with j|⟨w,j⟩
  · refine ⟨fun z ↦ decide (z.1 ∈ S.tree.branch j),?_,?_⟩
    · simp [signedDecomposition_aux_endAt,S.tree.outside,S.tree.inside]
    rintro (i|⟨u,i⟩) hi
    · have ne : j ≠ i := fun he ↦ hi (by rw [he])
      simp [signedDecomposition_aux_endAt,S.tree.cut j i ne]
      rfl
    rfl
  let color (u : Fin b) (v : Fin (P u).nodes) : Bool :=
    if h : u = w then decide ((h ▸ v) ∈ (P w).tree.tree.branch j) else false
  let F (u) (a : Bool) (i : Fin k) := a ^^ color u (signedDecomposition_aux_route P u i hs)
  have step (i) (u v : Fin b) (_ : (S.tree.parent i = u ∧ S.tree.child i = v) ∨
      (S.tree.parent i = v ∧ S.tree.child i = u)) (x : Bool) : ∃ y, F v y i = F u x i :=
    ⟨F u x i ^^ color v (signedDecomposition_aux_route P v i hs),by simp [F]⟩
  obtain ⟨q,hq⟩ := signedDecomposition_aux_propagate (Y := fun _ ↦ Bool) S.tree F step
  choose a ha using hq
  refine ⟨fun z ↦ a z.1 ^^ color z.1 z.2,?_,?_⟩
  · simp [signedDecomposition_aux_endAt,color,(P w).tree.tree.inside,(P w).tree.tree.outside]
  rintro (i|⟨u,i⟩) hi
  · exact (ha _ i (.inl rfl)).trans (ha _ i (.inr rfl)).symm
  by_cases h : u = w
  · subst u
    have ne : j ≠ i := fun he ↦ hi (by rw [he])
    simp [signedDecomposition_aux_endAt,color,(P w).tree.tree.cut j i ne]
  simp [signedDecomposition_aux_endAt,color,h]

variable {c l : ℕ} (N : signedDecomposition_aux_nodes P ≃ Fin c) (E : signedDecomposition_aux_links P ≃ Fin l)

private def signedDecomposition_aux_edgelist : signedDecomposition_aux_raw c l where
  root := N (signedDecomposition_aux_start P)
  left := N ∘ signedDecomposition_aux_endAt P hs false ∘ E.symm
  right := N ∘ signedDecomposition_aux_endAt P hs true ∘ E.symm
  connected H hr he i := by
    obtain ⟨z,rfl⟩ := N.surjective i
    exact signedDecomposition_aux_continuous P hs (H ∘ N) hr (fun e ↦ by
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using he (E e)) z
  separates j := by
    obtain ⟨d,hd,he⟩ := signedDecomposition_aux_separates P hs (E.symm j)
    exact ⟨d ∘ N.symm,by simpa using hd,fun i hi ↦ by simpa using he _ (E.symm.injective.ne hi)⟩

private def signedDecomposition_aux_plan : signedDecomposition_aux_layout (c := c) (l := l) P hs where
  node := N
  link := E
  tree := signedDecomposition_aux_oriented (signedDecomposition_aux_edgelist P hs N E)
  old u v j := by
    rw [signedDecomposition_aux_incident]
    simp only [signedDecomposition_aux_edgelist,Function.comp_apply,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,
      signedDecomposition_aux_endAt,SignedTree.incident]
    constructor
    · rintro (h|h)
      · have he := congrArg Sigma.fst h
        dsimp only at he
        subst u
        exact ⟨.inl rfl,by simpa using h.symm⟩
      · have he := congrArg Sigma.fst h
        dsimp only at he
        subst u
        exact ⟨.inr rfl,by simpa using h.symm⟩
    rintro ⟨h,rfl⟩
    rcases h with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  fresh u v j := by
    rw [signedDecomposition_aux_incident]
    simp [signedDecomposition_aux_edgelist,signedDecomposition_aux_endAt,SignedTree.incident]
  within u v w j h := by
    rw [signedDecomposition_aux_incident] at h
    simp only [signedDecomposition_aux_edgelist,Function.comp_apply,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq] at h
    rcases h with h|h <;> exact congrArg Sigma.fst h

end


/-! ## Numbering the disjoint unions -/

private def signedDecomposition_aux_addresses (d : Fin b → ℕ) : List (Σ i, Fin (d i)) :=
  (List.finRange b).flatMap fun i ↦ (List.finRange (d i)).map (Sigma.mk i)

private theorem signedDecomposition_aux_addresses_mem (d : Fin b → ℕ) (z : Σ i, Fin (d i)) :
    z ∈ signedDecomposition_aux_addresses d := by
  obtain ⟨i,j⟩ := z
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

private theorem signedDecomposition_aux_addresses_nodup (d : Fin b → ℕ) : (signedDecomposition_aux_addresses d).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ ↦ (List.nodup_finRange _).map (fun x y h ↦ by simpa using h),?_⟩
  apply (List.nodup_finRange _).imp
  intro i j h a hi hj
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,_,he⟩ := List.mem_map.mp hj
  exact h (congrArg Sigma.fst he.symm)

private def signedDecomposition_aux_numbers {A : Type} (x : List A) (h : x.Nodup) (m : ∀ i, i ∈ x) :
    A ≃ Fin x.length :=
  (Equiv.ofBijective x.get ⟨h.injective_get,fun i ↦ List.mem_iff_get.mp (m i)⟩).symm

private def signedDecomposition_aux_address {d : Fin b → ℕ} (i : Σ u, Fin (d u)) :=
  Value.pair (.idx i.1.val) (.idx i.2.val)

private def signedDecomposition_aux_key {d : Fin b → ℕ} : Fin k ⊕ (Σ u, Fin (d u)) → Value
  | .inl j => .pair (.bit true) (.idx j.val)
  | .inr a => .pair (.bit false) (signedDecomposition_aux_address a)

section

variable (P : ∀ u, signedDecomposition_aux_piece S u)

private def signedDecomposition_aux_vertices : List (signedDecomposition_aux_nodes P) := signedDecomposition_aux_addresses fun u ↦ (P u).nodes

private def signedDecomposition_aux_edges : List (signedDecomposition_aux_links P) :=
  ((List.finRange k).map Sum.inl) ++
    (signedDecomposition_aux_addresses (fun u ↦ (P u).edges)).map Sum.inr

private def signedDecomposition_aux_nodeId : signedDecomposition_aux_nodes P ≃ Fin (signedDecomposition_aux_vertices P).length :=
  signedDecomposition_aux_numbers _ (signedDecomposition_aux_addresses_nodup _) (signedDecomposition_aux_addresses_mem _)

private def signedDecomposition_aux_edgeId : signedDecomposition_aux_links P ≃ Fin (signedDecomposition_aux_edges P).length := by
  apply signedDecomposition_aux_numbers
  · apply List.nodup_append.mpr
    refine ⟨(List.nodup_finRange _).map Sum.inl_injective,
      (signedDecomposition_aux_addresses_nodup _).map Sum.inr_injective,?_⟩
    intro a ha b hb he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    cases he
  rintro (j|a)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨a,signedDecomposition_aux_addresses_mem _ a,rfl⟩)

private def signedDecomposition_aux_layoutOf (hs : S.Placement) :=
  signedDecomposition_aux_plan P hs (signedDecomposition_aux_nodeId P) (signedDecomposition_aux_edgeId P)

end

section

variable {Ω : Type} {E : Env Ω}

private theorem signedDecomposition_aux_flatten {A : Ω → Type} {e : ∀ i, A i → Value} {x : ∀ i, List (List (A i))}
    (h : SP E (fun i ↦ .list (.list (e i)) (x i))) :
    SP E (fun i ↦ .list (e i) (x i).flatten) := by
  refine h.share fun D _ hp hw ↦ ?_
  have member (i : Scan x) (a) (ha : a ∈ ((x i.1).drop ((x i.1).length - i.2.val)).flatten) :
      (e i.1 a).words ≤ (Value.list (.list (e i.1)) (x i.1)).words ∧
      (e i.1 a).width ≤ (Value.list (.list (e i.1)) (x i.1)).width := by
    obtain ⟨s,hs,ha⟩ := List.mem_flatten.mp ha
    have out := Value.list_mem (enc := .list (e i.1)) (List.mem_of_mem_drop hs)
    have inner := Value.list_mem (enc := e i.1) ha
    exact ⟨inner.1.trans out.1,inner.2.trans out.2⟩
  refine hp.scan (g := fun i l ↦ .list (e i) l.flatten) (Run.nil D e)
    ⟨?_,?_⟩ (fun _ _ _ _ ha ht ↦ ha.append ht)
  · have aux {α : Type} {l : List (List α)} {m : ℕ} (hh : ∀ a ∈ l, a.length ≤ m) :
        l.flatten.length ≤ l.length * m := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
        have := ih fun b hb ↦ hh b (List.mem_cons_of_mem _ hb)
        have := hh a List.mem_cons_self
        omega
    have ht := hp.len.idx_time.mul hp.words
    refine ((((ht.mul hp.words).add ht).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    have len : ((x i.1).drop ((x i.1).length - i.2.val)).flatten.length ≤
        (x i.1).length * (Value.list (.list (e i.1)) (x i.1)).words := by
      refine (aux (m := (Value.list (.list (e i.1)) (x i.1)).words) ?_).trans
        (Nat.mul_le_mul_right _ (by simp))
      intro a ha
      refine le_trans ?_ (Value.list_mem (enc := .list (e i.1)) (List.mem_of_mem_drop ha)).1
      simp only [Value.list,Value.words]
      omega
    exact (Value.list_words (enc := e i.1) (fun a ha ↦ (member i a ha).1)).trans
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ len) len) _)
  exact ((hw.pull Sigma.fst).restrict fun _ _ t ↦ t.1).mono fun i ↦
    Value.list_width (enc := e i.1) fun a ha ↦ (member i a ha).2

private theorem signedDecomposition_aux_addressProgram {B : Ω → ℕ} {d : ∀ i, Fin (B i) → ℕ}
    (hd : SP E (fun i ↦ .vec (B i) fun u ↦ .idx (d i u))) :
    SP E (fun i ↦ .list signedDecomposition_aux_address (signedDecomposition_aux_addresses (d i))) := by
  simp only [signedDecomposition_aux_addresses,List.flatMap_def]
  apply signedDecomposition_aux_flatten
  refine hd.len.finRange.listMap ?_
  intro D l hu
  have h := (hd.pull l).get (i := fun i ↦ (List.finRange (B i.1)).get i.2) hu
  refine h.finRange.listMap ?_
  intro _ t hv
  exact (hu.pull t).both hv

end


/-! ## Computing the routed arrays -/

section

variable {Ω : Type} {E : Env Ω}
  {N B K : Ω → ℕ} {T : ∀ i, SignedTree (N i) (B i) (K i)}
  {P : ∀ i u, signedDecomposition_aux_piece (T i) u}

private theorem signedDecomposition_aux_verticesRun
    (hp : SP E (fun i ↦ .vec (B i) fun u ↦ (P i u).tree.encode)) :
    SP E (fun i ↦ .list signedDecomposition_aux_address (signedDecomposition_aux_vertices (P i))) := by
  refine signedDecomposition_aux_addressProgram (d := fun i u ↦ (P i u).nodes) (hp.len.vec ?_)
  exact fun _ r hu ↦ ((hp.pull r).get (i := fun i ↦ i.2) hu).snd.len

private theorem signedDecomposition_aux_edgesRun (ht : SP E (fun i ↦ (T i).encode))
    (hp : SP E (fun i ↦ .vec (B i) fun u ↦ (P i u).tree.encode)) :
    SP E (fun i ↦ .list signedDecomposition_aux_key (signedDecomposition_aux_edges (P i))) := by
  have h : SP E (fun i ↦ .list signedDecomposition_aux_address (signedDecomposition_aux_addresses (fun u ↦ (P i u).edges))) :=
    signedDecomposition_aux_addressProgram (hp.len.vec fun _ r hu ↦
      ((hp.pull r).get (i := fun i ↦ i.2) hu).fst.snd.len)
  refine Run.append (ht.fst.snd.len.finRange.listMap ?_) (h.listMap ?_)
  · exact fun D _ hj ↦ (Run.yes D).both hj
  exact fun D _ hj ↦ (Run.no D).both hj

private theorem signedDecomposition_aux_idRun {z : ∀ i, signedDecomposition_aux_nodes (P i)}
    (hv : SP E (fun i ↦ .list signedDecomposition_aux_address (signedDecomposition_aux_vertices (P i))))
    (hz : SP E (fun i ↦ signedDecomposition_aux_address (z i))) :
    SP E (fun i ↦ .idx (signedDecomposition_aux_nodeId (P i) (z i)).val) := by
  have ex (i) : ∃ j, (signedDecomposition_aux_vertices (P i)).get j = z i :=
    List.mem_iff_get.mp (signedDecomposition_aux_addresses_mem _ _)
  have he (i) : pick (ex i) = signedDecomposition_aux_nodeId (P i) (z i) :=
    (signedDecomposition_aux_nodeId (P i)).symm.injective ((pick_spec (ex i)).trans
      ((signedDecomposition_aux_nodeId (P i)).symm_apply_apply _).symm)
  simp_rw [← he]
  refine hv.len.selectIndex ex ?_
  intro F r hj
  have hw := (hv.pull r).listGet (i := fun i ↦ i.2) hj
  refine ((hw.fst.eqFin (hz.fst.pull r)).conj (hw.snd.eq (hz.snd.pull r))).iff fun i ↦ ?_
  generalize (signedDecomposition_aux_vertices (P i.1)).get i.2 = a
  generalize z i.1 = b
  rcases a with ⟨u,v⟩
  rcases b with ⟨w,q⟩
  simp only [Sigma.mk.inj_iff]
  by_cases h : u = w
  · subst w; simp [Fin.ext_iff]
  simp [h]

private theorem signedDecomposition_aux_keyCases {j : ∀ i, signedDecomposition_aux_links (P i)} {y : ∀ i, signedDecomposition_aux_links (P i) → Value}
    (hj : SP E (fun i ↦ signedDecomposition_aux_key (j i)))
    (old : ∀ {U : Type} (F : Env U) {π : U → Ω}, Lift F E π →
      ∀ a : ∀ i, Fin (K (π i)), SP F (fun i ↦ .idx (a i).val) →
        SP F (fun i ↦ y (π i) (.inl (a i))))
    (fresh : ∀ {U : Type} (F : Env U) {π : U → Ω}, Lift F E π →
      ∀ a : ∀ i, Σ w, Fin (P (π i) w).edges, SP F (fun i ↦ signedDecomposition_aux_address (a i)) →
        SP F (fun i ↦ y (π i) (.inr (a i)))) :
    SP E (fun i ↦ y i (j i)) := by
  have h : SP E (fun i ↦ .pair (.bit (j i).isLeft)
      ((j i).elim (fun j ↦ Value.idx j.val) signedDecomposition_aux_address)) :=
    hj.congr fun i ↦ by cases j i <;> rfl
  refine h.fst.holds.branchOn ?_ ?_
  · intro D r
    have ex (i : {i // (j i).isLeft}) : ∃ a, j i.1 = .inl a := by
      have := i.2
      cases e : j i.1 <;> simp [e] at *
    choose a he using ex
    exact (old D r a ((h.snd.pull r).congr fun i ↦ by rw [he]; rfl)).congr
      fun i ↦ by rw [he]
  intro D r
  have ex (i : {i // ¬(j i).isLeft}) : ∃ a, j i.1 = .inr a := by
    have := i.2
    cases e : j i.1 <;> simp [e] at *
  choose a he using ex
  exact (fresh D r a ((h.snd.pull r).congr fun i ↦ by rw [he]; rfl)).congr
    fun i ↦ by rw [he]

variable {m n d : Ω → ℕ} {s : ∀ i, Slot (m i)} {r : ∀ i, Fin (m i) → Option (Fin (d i))}

private theorem signedDecomposition_aux_bind {o : ∀ i, Option (Fin (m i))}
    (ho : SP E (fun i ↦ .occurrence (o i)))
    (hr : SP E (fun i ↦ .vec (m i) fun j ↦ .occurrence (r i j))) :
    SP E (fun i ↦ .occurrence ((o i).bind (r i))) := by
  refine ho.fst.holds.branchOn ?_ ?_
  · intro F l
    choose a he using fun i : {i // (o i).isSome} ↦ Option.isSome_iff_exists.mp i.2
    have hi := (ho.snd.pull l).congr (y := fun i ↦ .idx (a i).val) fun i ↦ by rw [he]; rfl
    exact ((hr.pull l).get (i := a) hi).congr fun i ↦ by rw [he]; rfl
  intro F _
  exact ((Run.no F).both (Run.zero F)).congr fun i ↦ by
    rw [Option.not_isSome_iff_eq_none.mp i.2]; rfl

private theorem signedDecomposition_aux_hasRun
    (hm : SP E (fun i ↦ .vec (m i) fun j ↦ .occurrence (r i j)))
    (hs : SP E (fun i ↦ .bagSlot (s i))) :
    SP E (fun i ↦ .bit (decide (signedDecomposition_aux_has (r i) (s i)))) := by
  refine (hm.len.all (R := fun i j ↦ j ∈ (s i).uses → (r i j).isSome) ?_).iff (fun _ ↦ Iff.rfl)
  intro D l hi
  exact (signedDecomposition_aux_usesSlot (hs.pull l) hi).imp ((hm.pull l).get (i := fun i ↦ i.2) hi).fst.holds

private theorem signedDecomposition_aux_relocateRun
    (hm : SP E (fun i ↦ .vec (m i) fun j ↦ .occurrence (r i j)))
    (hs : SP E (fun i ↦ .bagSlot (s i))) :
    SP E (fun i ↦ .bagSlot (signedDecomposition_aux_relocate (r i) (s i))) := by
  refine signedDecomposition_aux_bagSlotCases (x := fun i s ↦ .bagSlot (signedDecomposition_aux_relocate (r i) s)) hs
    ((Run.zero E).both (Run.no E)) ?_ ?_
  · intro U F π l j hj
    have h := (hm.pull l).get (i := j) hj
    exact (h.fst.holds.ite ((Run.one F).both h.snd)
      ((Run.zero F).both (Run.no F))).congr fun i ↦ by
        simp only [signedDecomposition_aux_relocate]
        cases he : r (π i) (j i) <;> rfl
  intro U F π l f hf
  have test := (Run.const F 3).all (R := fun i j ↦ (r (π i) (f i j)).isSome)
    fun D t hj ↦ ((hm.pull (t.trans l)).get ((hf.pull t).get (i := fun j ↦ j.2) hj)).fst.holds
  have old := hf.len.vec (x := fun i j ↦ .idx (((r (π i) (f i j)).map Fin.val).getD 0))
    fun _ t hj ↦ ((hm.pull (t.trans l)).get ((hf.pull t).get (i := fun j ↦ j.2) hj)).snd
  refine (test.ite ((Run.const F 3).both old) ((Run.zero F).both (Run.no F))).congr fun i ↦ ?_
  by_cases h : ∀ j, (r (π i) (f i j)).isSome
  · simp only [ite_eq_left h,signedDecomposition_aux_relocate,dite_eq_left h,Value.bagSlot]
    congr 2
    funext j
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (h j)
    simp [ha]
  rw [ite_eq_right h,signedDecomposition_aux_relocate,dite_eq_right h]
  rfl

end


section

variable {Ω : Type} {E : Env Ω} {N B K : Ω → ℕ}
  {T : ∀ i, SignedTree (N i) (B i) (K i)}
  {P : ∀ i u, signedDecomposition_aux_piece (T i) u} {z : ∀ i, signedDecomposition_aux_nodes (P i)} {a : ∀ i, signedDecomposition_aux_links (P i)}

private theorem signedDecomposition_aux_runSlot (ht : SP E (fun i ↦ (T i).encode))
    (hp : SP E (fun i ↦ .vec (B i) fun u ↦ (P i u).tree.encode))
    (hz : SP E (fun i ↦ signedDecomposition_aux_address (z i)))
    (ha : SP E (fun i ↦ signedDecomposition_aux_key (a i))) :
    SP E (fun i ↦ .bagSlot (signedDecomposition_aux_slot (P i) (z i).1 (z i).2 (a i))) := by
  have row := (hp.get (i := fun i ↦ (z i).1) hz.fst).snd.get (i := fun i ↦ (z i).2) hz.snd
  refine signedDecomposition_aux_keyCases (P := P) (j := a) (y := fun i j ↦
    .bagSlot (signedDecomposition_aux_slot (P i) (z i).1 (z i).2 j)) ha ?_ ?_
  · intro _ _ _ r j hj
    have old := (ht.snd.get (i := fun i ↦ (z i).1) hz.fst).snd.snd.snd
    exact signedDecomposition_aux_relocateRun (row.snd.snd.fst.pull r) ((old.pull r).get (i := j) hj)
  intro U F π r j hj
  refine (hj.fst.eqFin (hz.fst.pull r)).branchOn ?_ ?_
  · intro D t
    let x (i : {i // (j i).1 = (z (π i)).1}) : Fin (P (π i.1) (z (π i.1)).1).edges :=
      Fin.cast (congrArg (fun w ↦ (P (π i.1) w).edges) i.2) (j i.1).2
    refine ((row.snd.snd.snd.pull (t.trans r)).get (i := x) (hj.snd.pull t)).congr fun i ↦ ?_
    rw [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot,dite_eq_left i.2]
    have e : x i = (i.2 ▸ (j i.1).2 : Fin (P (π i.1) (z (π i.1)).1).edges) := by
      have move (w u) (h : w = u) (a : Fin (P (π i.1) w).edges) :
          Fin.cast (congrArg (fun v ↦ (P (π i.1) v).edges) h) a =
            (h ▸ a : Fin (P (π i.1) u).edges) := by subst u; rfl
      exact move _ _ i.2 _
    rw [e]
  intro D _
  exact ((Run.zero D).both (Run.no D)).congr fun i ↦ by
    rw [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot,dite_eq_right i.2]; rfl

private theorem signedDecomposition_aux_endRun (hs : ∀ i, (T i).Placement)
    (ht : SP E (fun i ↦ (T i).encode))
    (hp : SP E (fun i ↦ .vec (B i) fun u ↦ (P i u).tree.encode))
    (ha : SP E (fun i ↦ signedDecomposition_aux_key (a i))) (side : Bool) :
    SP E (fun i ↦ .idx (signedDecomposition_aux_nodeId (P i) (signedDecomposition_aux_endAt (P i) (hs i) side (a i))).val) := by
  refine signedDecomposition_aux_idRun (signedDecomposition_aux_verticesRun hp) ?_
  refine signedDecomposition_aux_keyCases (P := P) (j := a)
    (y := fun i j ↦ signedDecomposition_aux_address (signedDecomposition_aux_endAt (P i) (hs i) side j)) ha ?_ ?_
  · intro U F π r j hj
    let u (i) := if side then (T (π i)).tree.child (j i) else (T (π i)).tree.parent (j i)
    have e := (ht.fst.snd.pull r).get (i := j) hj
    have hu : SP F (fun i ↦ .idx (u i).val) := by cases side; exact e.fst; exact e.snd
    have sub := (hp.pull r).get (i := u) hu
    have slot := ((ht.snd.pull r).get (i := u) hu).snd.snd.snd.get (i := j) hj
    refine hu.both (sub.snd.len.selectIndex
      (fun i ↦ signedDecomposition_aux_canRoute (P (π i)) (u i) (j i) (hs (π i))) ?_)
    intro D l hv
    exact signedDecomposition_aux_hasRun ((sub.snd.pull l).get (i := fun i ↦ i.2) hv).snd.snd.fst (slot.pull l)
  intro U F π r j hj
  have e := ((hp.pull r).get (i := fun i ↦ (j i).1) hj.fst).fst.snd.get
    (i := fun i ↦ (j i).2) hj.snd
  cases side
  · exact hj.fst.both e.fst
  exact hj.fst.both e.snd

private def signedDecomposition_aux_encoded (hs : S.Placement) (R : ∀ u, signedDecomposition_aux_piece S u) :=
  (signedDecomposition_aux_joined (signedDecomposition_aux_layoutOf R hs)).encode

private def signedDecomposition_aux_pairs {c l} (R : signedDecomposition_aux_raw c l) :=
  Value.pair (.idx R.root.val) (.vec l fun j ↦ .pair (.idx (R.left j).val) (.idx (R.right j).val))

private theorem signedDecomposition_aux_orientRun {c l : Ω → ℕ} {R : ∀ i, signedDecomposition_aux_raw (c i) (l i)}
    (hc : SP E (fun i ↦ .idx (c i))) (h : SP E (fun i ↦ signedDecomposition_aux_pairs (R i))) :
    SP E (fun i ↦ .branchEnds (signedDecomposition_aux_oriented (R i))) := by
  refine h.fst.both (h.snd.len.vec ?_)
  intro D r hj
  let A := fun i : Steps l ↦ R i.1
  let j := fun i : Steps l ↦ i.2
  have arcs : SP D (fun i ↦ .list .arc (signedDecomposition_aux_arcs (A i) (j i))) := by
    refine (h.snd.len.pull r).finRange.listMap ?_
    intro F t hi
    have he := (h.snd.pull (t.trans r)).get (i := fun i ↦ (List.finRange _).get i.2) hi
    have hr := h.fst.pull (t.trans r)
    refine ((hi.eqFin (hj.pull t)).ite (hr.both hr) he).congr fun i ↦ ?_
    simp only [j,A]
    split <;> rfl
  have blank := (hc.pull r).empty
  have rules : SP D (fun i ↦ .presentation (signedDecomposition_aux_rules (A i) (j i))) :=
    (Run.no D).both ((blank.both blank).both (arcs.append
      (arcs.listMap fun _ _ ha ↦ ha.snd.both ha.fst)))
  have shore : SP D (fun i ↦ .mask (signedDecomposition_aux_shore (A i) (j i))) :=
    rules.closure ((blank.insert (i := fun i ↦ (A i).root)
      (h.fst.pull r)).congr fun _ ↦ by simp)
  have ends := (h.snd.pull r).get (i := j) hj
  have test := shore.mem ends.fst
  exact ((test.ite ends.fst ends.snd).both (test.ite ends.snd ends.fst)).congr fun i ↦ by
    simp only [signedDecomposition_aux_oriented,signedDecomposition_aux_parent,signedDecomposition_aux_child,A,j]
    split <;> rfl

private theorem signedDecomposition_aux_joinRun (hs : ∀ i, (T i).Placement) (ht : SP E (fun i ↦ (T i).encode))
    (hp : SP E (fun i ↦ .vec (B i) fun u ↦ (P i u).tree.encode)) :
    SP E (fun i ↦ signedDecomposition_aux_encoded (hs i) (P i)) := by
  have hv := signedDecomposition_aux_verticesRun hp
  have he := signedDecomposition_aux_edgesRun ht hp
  let R (i) := signedDecomposition_aux_edgelist (P i) (hs i) (signedDecomposition_aux_nodeId (P i)) (signedDecomposition_aux_edgeId (P i))
  have pa : SP E (fun i ↦ signedDecomposition_aux_pairs (R i)) := by
    refine Run.both (signedDecomposition_aux_idRun (z := fun i ↦ signedDecomposition_aux_start (P i)) hv ?_) (he.len.vec ?_)
    · exact ht.fst.fst.both (hp.get (i := fun i ↦ (T i).tree.root) ht.fst.fst).fst.fst
    intro F r hi
    have a := (he.pull r).listGet (i := fun i ↦ i.2) hi
    let j := fun i : Steps (fun i ↦ (signedDecomposition_aux_edges (P i)).length) ↦ (signedDecomposition_aux_edges (P i.1)).get i.2
    have ends := signedDecomposition_aux_endRun (a := j) (P := fun i ↦ P i.1) (fun i ↦ hs i.1)
      (ht.pull r) (hp.pull r) a
    exact (ends false).both (ends true)
  refine (signedDecomposition_aux_orientRun hv.len pa).both (hv.len.vec ?_)
  intro F r hi
  let z := fun i : Steps (fun i ↦ (signedDecomposition_aux_vertices (P i)).length) ↦ (signedDecomposition_aux_vertices (P i.1)).get i.2
  have hz := (hv.pull r).listGet (i := fun i ↦ i.2) hi
  have row := ((hp.pull r).get (i := fun i ↦ (z i).1) hz.fst).snd.get
    (i := fun i ↦ (z i).2) hz.snd
  have old := (ht.snd.pull r).get (i := fun i ↦ (z i).1) hz.fst
  refine row.fst.both ((row.snd.fst.len.vec ?_).both
    ((old.snd.snd.fst.len.vec ?_).both ((he.len.pull r).vec ?_)))
  · intro D t hj
    exact signedDecomposition_aux_bind ((row.snd.fst.pull t).get (i := fun i ↦ i.2) hj) (old.snd.fst.pull t)
  · intro D t hj
    exact signedDecomposition_aux_bind ((old.snd.snd.fst.pull t).get (i := fun i ↦ i.2) hj) (row.snd.snd.fst.pull t)
  intro D t hj
  exact signedDecomposition_aux_runSlot (P := fun i ↦ P i.1.1) (z := fun i ↦ z i.1)
    (a := fun i ↦ (signedDecomposition_aux_edges (P i.1.1)).get i.2)
    (ht.pull (t.trans r)) (hp.pull (t.trans r)) (hz.pull t)
    ((he.pull (t.trans r)).listGet (i := fun i ↦ i.2) hj)

end

/-- Reindex all nodes and edges, moving each endpoint of an old link to
the owner of its old marker. -/
private def signedDecomposition_aux_splice :=
  ∀ {Ω : Type} {D : Ω → ℕ} {src : Ω → Value} {N b k : Ω → ℕ}
    (S : ∀ i, SignedTree (N i) (b i) (k i)) (P : ∀ i u, signedDecomposition_aux_piece (S i) u),
    signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true) →
    signedDecomposition_aux_run D src (fun i ↦ .idx (N i)) →
    signedDecomposition_aux_run D src (fun i ↦ (S i).encode) →
    signedDecomposition_aux_run D src (fun i ↦ .vec (b i) fun u ↦ (P i u).tree.encode) →
    (∀ i, BinaryTree (S i)) →
    ∃ (c l : Ω → ℕ) (U : ∀ i, SignedTree (N i) (c i) (l i)),
      signedDecomposition_aux_run D src (fun i ↦ (U i).encode) ∧ ∀ i, Nonempty (signedDecomposition_aux_wiring (P i) (U i))



/-! ## Simplification of the terminal pieces -/

section

open Finset Resign

variable (A : Mat ℤ p n)

/-- Keep the least old index of each binary parallel class. -/
private def signedDecomposition_aux_reps :=
  Finset.univ.filter fun j ↦ ∀ i, (modTwo A).col i = (modTwo A).col j → j ≤ i

private def signedDecomposition_aux_rep := (signedDecomposition_aux_reps A).orderEmbOfFin rfl

private def signedDecomposition_aux_simple := A.submatrix id (signedDecomposition_aux_rep A)

private theorem signedDecomposition_aux_unique : Function.Injective (modTwo (signedDecomposition_aux_simple A)).col := by
  intro i j he
  have h (i) : signedDecomposition_aux_rep A i ∈ signedDecomposition_aux_reps A := Finset.orderEmbOfFin_mem _ _ _
  exact (signedDecomposition_aux_rep A).injective (le_antisymm ((mem_filter.mp (h i)).2 _ he.symm)
    ((mem_filter.mp (h j)).2 _ he))

private theorem signedDecomposition_aux_repExists (i : Fin n) :
    ∃ j, (modTwo (signedDecomposition_aux_simple A)).col j = (modTwo A).col i := by
  let C := univ.filter fun j ↦ (modTwo A).col j = (modTwo A).col i
  have hc : C.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have h := (mem_filter.mp (C.min'_mem hc)).2
  have hm : C.min' hc ∈ signedDecomposition_aux_reps A :=
    mem_filter.mpr ⟨mem_univ _,fun j hj ↦ C.min'_le j (mem_filter.mpr
      ⟨mem_univ _,hj.trans h⟩)⟩
  obtain ⟨j,he⟩ : C.min' hc ∈ Set.range (signedDecomposition_aux_rep A) := by
    rw [signedDecomposition_aux_rep,range_orderEmbOfFin]
    exact hm
  refine ⟨j,?_⟩
  change (modTwo A).col (signedDecomposition_aux_rep A j) = _
  rw [he,h]

private def signedDecomposition_aux_classOf (i : Fin n) := pick (signedDecomposition_aux_repExists A i)

private theorem signedDecomposition_aux_colEq (i : Fin n) :
    (modTwo (signedDecomposition_aux_simple A)).col (signedDecomposition_aux_classOf A i) = (modTwo A).col i :=
  pick_spec (signedDecomposition_aux_repExists A i)

private theorem signedDecomposition_aux_ontoClasses : Function.Surjective (signedDecomposition_aux_classOf A) :=
  fun i ↦ ⟨signedDecomposition_aux_rep A i,signedDecomposition_aux_unique A (signedDecomposition_aux_colEq A _)⟩

private theorem signedDecomposition_aux_expand :
    modTwo ((signedDecomposition_aux_simple A).submatrix id (signedDecomposition_aux_classOf A)) = modTwo A :=
  Matrix.ext fun i j ↦ congrFun (signedDecomposition_aux_colEq A j) i

private theorem signedDecomposition_aux_complete (h : CompleteBelow A 3) : CompleteBelow (signedDecomposition_aux_simple A) 3 := by
  let f := signedDecomposition_aux_classOf A
  let pre (X : Finset (Fin (signedDecomposition_aux_reps A).card)) := univ.filter fun i ↦ f i ∈ X
  have span (X) : binarySpan A (pre X) = binarySpan (signedDecomposition_aux_simple A) X := by
    unfold binarySpan
    congr 1
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨f i,(mem_filter.mp hi).2,signedDecomposition_aux_colEq A i⟩
    rintro ⟨i,hi,rfl⟩
    obtain ⟨a,rfl⟩ := signedDecomposition_aux_ontoClasses A i
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,hi⟩,(signedDecomposition_aux_colEq A a).symm⟩
  have ne {X} (hx : X.Nonempty) : (pre X).Nonempty := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨a,rfl⟩ := signedDecomposition_aux_ontoClasses A i
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  intro s hs X hx
  apply h s hs (pre X)
  have he : (pre X)ᶜ = pre Xᶜ := by ext; simp [pre]
  unfold Separation
  rw [he,span,span]
  exact ⟨ne hx.1,ne hx.2.1,hx.2.2⟩

private theorem signedDecomposition_aux_nonzeroCols (h : CompleteBelow A 3) (hn : 1 < n) (j : Fin n) :
    (modTwo A).col j ≠ 0 := by
  intro he
  have hz : binarySpan A {j} = ⊥ := by
    change Submodule.span Binary ((modTwo A).col '' (↑({j} : Finset (Fin n)))) = ⊥
    simp [he]
  let _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
  obtain ⟨i,hi⟩ := exists_ne j
  exact h 0 (by decide) {j} ⟨singleton_nonempty _,⟨i,by simp [hi]⟩,by simp [hz],by simp⟩

/-- Independence within a set of different classes is unchanged on
passing to the representatives. -/
private theorem signedDecomposition_aux_independent (X : Finset (Fin n)) (hi : Set.InjOn (signedDecomposition_aux_classOf A) X) :
    LinearIndepOn Binary (modTwo (signedDecomposition_aux_simple A)).col (↑(X.image (signedDecomposition_aux_classOf A))) ↔
      LinearIndepOn Binary (modTwo A).col X := by
  rw [Finset.coe_image]
  let g : ↥X ≃ ↥(signedDecomposition_aux_classOf A '' (↑X : Set (Fin n))) := Equiv.Set.imageOfInjOn _ _ hi
  let V := fun i : ↥(signedDecomposition_aux_classOf A '' (↑X : Set (Fin n))) ↦ (modTwo (signedDecomposition_aux_simple A)).col i
  change LinearIndependent Binary V ↔ LinearIndependent Binary (fun i : ↥X ↦ (modTwo A).col i)
  rw [← linearIndependent_equiv g]
  have he : (fun i : ↥X ↦ (modTwo (signedDecomposition_aux_simple A)).col (g i)) =
      (fun i : ↥X ↦ (modTwo A).col i) := funext fun i ↦ signedDecomposition_aux_colEq A i
  change LinearIndependent Binary (fun i : ↥X ↦ (modTwo (signedDecomposition_aux_simple A)).col (g i)) ↔ _
  rw [he]

private theorem signedDecomposition_aux_triangleClasses {X : Finset (Fin n)} (h : Triangle A X) :
    Triangle (signedDecomposition_aux_simple A) (X.image (signedDecomposition_aux_classOf A)) := by
  have inj : Set.InjOn (signedDecomposition_aux_classOf A) X := by
    intro i hi j hj e
    let Y : Finset (Fin n) := {i,j}
    have hsub : Y ⊂ X := by
      refine ⟨insert_subset hi (singleton_subset_iff.mpr hj),fun hxy ↦ ?_⟩
      have hc := (card_le_card hxy).trans (show Y.card ≤ 2 from card_le_two)
      rw [h.1] at hc
      contradiction
    have il : LinearIndependent Binary (fun a : ↥Y ↦ (modTwo A).col a) := h.2.2 Y hsub
    have eq := il.injective (a₁ := ⟨i,by simp [Y]⟩) (a₂ := ⟨j,by simp [Y]⟩)
      (show (modTwo A).col i = (modTwo A).col j by rw [← signedDecomposition_aux_colEq A i,← signedDecomposition_aux_colEq A j,e])
    exact congrArg Subtype.val eq
  refine ⟨(card_image_of_injOn inj).trans h.1,fun hl ↦ h.2.1 ((signedDecomposition_aux_independent A X inj).mp hl),?_⟩
  intro Y hy
  let Z := X.filter fun i ↦ signedDecomposition_aux_classOf A i ∈ Y
  have sub : Z ⊆ X := filter_subset _ _
  have eq : Z.image (signedDecomposition_aux_classOf A) = Y := by
    ext y
    constructor
    · rintro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hi).2
    intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hy.1 he)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,rfl⟩
  have lt : Z ⊂ X := ⟨sub,fun hz ↦ hy.2 (eq ▸ image_mono _ hz)⟩
  rw [← eq]
  exact (signedDecomposition_aux_independent A Z (inj.mono sub)).mpr (h.2.2 Z lt)

end


private structure signedDecomposition_aux_terminalNode where
  n : ℕ
  b : ℕ
  k : ℕ
  S : SignedTree n b k
  u : Fin b
  p : ℕ
  A : Mat ℤ p (S.cols u)
  bin : BinaryTree S
  eq : S.display u = .matrix p A
  tu : TotallyUnimodular A
  complete : CompleteBelow A 3
  tri : ∀ j f, S.slot u j = .triple f → Triangle A (Finset.univ.image f)

local notation "Leaf" => signedDecomposition_aux_terminalNode

section

open Finset Resign

variable (I : Leaf)

private def signedDecomposition_aux_marks := Finset.univ.filter fun j ↦ ¬ (I.S.slot I.u j).short

private def signedDecomposition_aux_mark := (signedDecomposition_aux_marks I).orderEmbOfFin rfl

private theorem signedDecomposition_aux_readTriple (t : Fin (signedDecomposition_aux_marks I).card) :
    ∃ f : Fin 3 ↪ Fin (I.S.cols I.u), I.S.slot I.u (signedDecomposition_aux_mark I t) = .triple f := by
  have h := (mem_filter.mp (show signedDecomposition_aux_mark I t ∈ signedDecomposition_aux_marks I from orderEmbOfFin_mem _ _ _)).2
  have hd := I.bin.distinct I.u (signedDecomposition_aux_mark I t)
  cases he : I.S.slot I.u (signedDecomposition_aux_mark I t) with
  | triple f => rw [he] at hd; exact ⟨⟨f,hd⟩,rfl⟩
  | _ => exact False.elim (h (by rw [he]; trivial))

private def signedDecomposition_aux_triple (t) := (signedDecomposition_aux_readTriple I t).choose

private theorem signedDecomposition_aux_slotEq (t) : I.S.slot I.u (signedDecomposition_aux_mark I t) = .triple (signedDecomposition_aux_triple I t) :=
  (signedDecomposition_aux_readTriple I t).choose_spec

private theorem signedDecomposition_aux_markCount : (signedDecomposition_aux_marks I).card ≤ signedDecomposition_aux_degree I.S I.u := by
  apply card_le_card
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra h
  exact (mem_filter.mp hj).2 (by rw [I.bin.off _ _ h]; trivial)

private theorem signedDecomposition_aux_covers (j) (g : Fin 3 ↪ Fin (I.S.cols I.u))
    (h : I.S.slot I.u j = .triple g) : ∃ t, signedDecomposition_aux_triple I t = g := by
  have hm : j ∈ signedDecomposition_aux_marks I := mem_filter.mpr ⟨mem_univ _,by rw [h]; exact id⟩
  obtain ⟨t,rfl⟩ : j ∈ Set.range (signedDecomposition_aux_mark I) := by rw [signedDecomposition_aux_mark,range_orderEmbOfFin]; exact hm
  exact ⟨t,DFunLike.coe_injective (Slot.triple.inj ((signedDecomposition_aux_slotEq I t).symm.trans h))⟩

private theorem signedDecomposition_aux_copies : MarkedCopies (signedDecomposition_aux_simple I.A) (signedDecomposition_aux_classOf I.A) (signedDecomposition_aux_triple I) := by
  refine ⟨signedDecomposition_aux_ontoClasses I.A,?_,fun i ↦ ⟨?_,fun w ↦ ?_⟩⟩
  · intro i j h
    exact Set.disjoint_left.mpr fun x hx hy ↦
      I.bin.apart I.u _ _ ((signedDecomposition_aux_mark I).injective.ne h) x
        (by rw [signedDecomposition_aux_slotEq]; exact hx) (by rw [signedDecomposition_aux_slotEq]; exact hy)
  · rw [← Finset.image_image]
    exact signedDecomposition_aux_triangleClasses I.A (I.tri _ _ (signedDecomposition_aux_slotEq I i))
  let f := signedDecomposition_aux_triple I i
  let x := Function.extend f w (fun _ ↦ 0)
  obtain ⟨y,hy,he⟩ := I.bin.surjective I.u (signedDecomposition_aux_mark I i) x
  rw [signedDecomposition_aux_slotEq,marker,marker] at he
  rw [I.eq,Kernel] at hy
  refine ⟨y,?_,he.trans (funext fun j ↦ f.injective.extend_apply w (fun _ ↦ 0) j)⟩
  change modTwo _ *ᵥ y = 0
  rw [signedDecomposition_aux_expand]
  exact hy

private def signedDecomposition_aux_requestB {v} (G : Graph v (signedDecomposition_aux_reps I.A).card)
    (hg : CographicPiece (signedDecomposition_aux_simple I.A) G) : signedDecomposition_aux_cographic I.S I.u where
  p := I.p
  a := (signedDecomposition_aux_reps I.A).card
  v := v
  t := (signedDecomposition_aux_marks I).card
  A := signedDecomposition_aux_simple I.A
  G := G
  f := signedDecomposition_aux_classOf I.A
  T := signedDecomposition_aux_triple I
  graph := hg
  marked := signedDecomposition_aux_copies I
  covers := signedDecomposition_aux_covers I
  count := signedDecomposition_aux_markCount I
  same x := by
    change modTwo _ *ᵥ x = 0 ↔ _
    rw [signedDecomposition_aux_expand,I.eq]
    rfl

private def signedDecomposition_aux_free (A : Mat ℤ p n) :=
  Finset.univ.filter fun i ↦ ¬∃ j, indices A j = i

private def signedDecomposition_aux_block (A : Mat ℤ p n) :=
  (indices_basis A).table.submatrix id ((signedDecomposition_aux_free A).orderEmbOfFin rfl)

end


section

open Resign

variable {Ω : Type} {E : Env Ω} {m n p : Ω → ℕ} {A : ∀ i, Mat ℤ (p i) (n i)}

private theorem signedDecomposition_aux_colTest {j k : ∀ i, Fin (n i)}
    (ha : SP E (fun i ↦ .integerMatrix (A i))) (ht : ∀ i, TotallyUnimodular (A i))
    (hj : SP E (fun i ↦ .idx (j i).val)) (hk : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .bit (decide ((modTwo (A i)).col (j i) = (modTwo (A i)).col (k i)))) := by
  refine (ha.len.all (R := fun i r ↦ (A i r (j i) = 0 ↔ A i r (k i) = 0)) ?_).iff ?_
  · intro D l hr
    have row := (ha.pull l).line hr
    have a := (row.entry (hj.pull l)).eqQ (Run.zeroQ D)
    have b := (row.entry (hk.pull l)).eqQ (Run.zeroQ D)
    exact ((a.imp b).conj (b.imp a)).iff fun i ↦ by
      simp only [Int.cast_eq_zero,iff_iff_implies_and_implies]
  intro i
  rw [funext_iff]
  refine forall_congr' fun r ↦ ?_
  change _ ↔ (A i r (j i) : Binary) = (A i r (k i) : Binary)
  obtain ⟨a,h⟩ := (ht i).apply r (j i)
  obtain ⟨b,g⟩ := (ht i).apply r (k i)
  rw [← h,← g]
  cases a <;> cases b <;> decide

private theorem signedDecomposition_aux_keep (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hn : SP E (fun i ↦ .idx (n i))) (ht : ∀ i, TotallyUnimodular (A i)) :
    SP E (fun i ↦ .indices fun j ↦ (signedDecomposition_aux_rep (A i) j).val) := by
  refine Run.orderedIndices (X := fun i ↦ signedDecomposition_aux_reps (A i)) (hn.mask ?_) (fun _ ↦ rfl)
  intro F r hj
  refine ((hn.pull r).all (R := fun j l ↦
    (modTwo (A j.1)).col l = (modTwo (A j.1)).col j.2 → j.2 ≤ l) ?_).iff fun j ↦ by
      simp only [signedDecomposition_aux_reps,Finset.mem_filter,Finset.mem_univ,true_and]
  intro D t hl
  exact (signedDecomposition_aux_colTest (ha.pull (t.trans r)) (fun i ↦ ht i.1.1) hl (hj.pull t)).imp
    (((hj.pull t).le hl).iff fun _ ↦ Iff.rfl)

private theorem signedDecomposition_aux_simpleRun (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hn : SP E (fun i ↦ .idx (n i))) (ht : ∀ i, TotallyUnimodular (A i)) :
    SP E (fun i ↦ .integerMatrix (signedDecomposition_aux_simple (A i))) := by
  have m : SP E (fun i ↦ .mat (overQ (A i))) := ha
  exact m.pickColumns (signedDecomposition_aux_keep ha hn ht)

private theorem signedDecomposition_aux_classRun (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hn : SP E (fun i ↦ .idx (n i))) (ht : ∀ i, TotallyUnimodular (A i)) :
    SP E (fun i ↦ .vec (n i) fun j ↦ .idx (signedDecomposition_aux_classOf (A i) j).val) := by
  have h := signedDecomposition_aux_keep ha hn ht
  refine hn.vec fun D l hj ↦ (h.len.pull l).selectIndex (fun i ↦ signedDecomposition_aux_repExists (A i.1) i.2) ?_
  intro F t hk
  exact signedDecomposition_aux_colTest (ha.pull (t.trans l)) (fun i ↦ ht i.1.1)
    ((h.pull (t.trans l)).indexAt hk) (hj.pull t)

private theorem signedDecomposition_aux_freeRun (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .indices fun j ↦ ((signedDecomposition_aux_free (A i)).orderEmbOfFin rfl j).val) := by
  have m : SP E (fun i ↦ .mat (overQ (A i))) := ha
  have t := m.transposed hn
  have k := t.greedyOrder t.len.empty (fun i ↦ rank_transpose (overQ (A i)))
  refine Run.orderedIndices (X := fun i ↦ signedDecomposition_aux_free (A i)) (hn.mask ?_) (fun _ ↦ rfl)
  intro D l hi
  refine ((k.len.pull l).any (R := fun i j ↦ indices (A i.1) j = i.2) ?_).neg.iff (fun i ↦ ?_)
  · exact fun _ r hj ↦ ((k.pull (r.trans l)).indexAt hj).eqFin (hi.pull r)
  simp [signedDecomposition_aux_free]

private theorem signedDecomposition_aux_blockRun (ha : SP E (fun i ↦ .integerMatrix (A i)))
    (hn : SP E (fun i ↦ .idx (n i))) (ht : ∀ i, TotallyUnimodular (A i)) :
    SP E (fun i ↦ .integerMatrix (signedDecomposition_aux_block (A i))) := by
  have m : SP E (fun i ↦ .mat (overQ (A i))) := ha
  have t := m.transposed hn
  have k := t.greedyOrder t.len.empty (fun i ↦ rank_transpose (overQ (A i)))
  exact (chartProgram ha hn k ht (fun i ↦ indices_basis (A i))).pickColumns (signedDecomposition_aux_freeRun ha hn)


end

/-! ## Graphic displays -/

open private triangle_flow sum_via_range from GroupOptimization.TU.StarRefinement

section

open Set

private theorem signedDecomposition_aux_graphicForm {G : Graph v e} {s : Set (Fin e)}
    (h : DirectedTriangle G s) : MarkerForm s (.graphic v G) := by
  have line {R : Type} [CommRing R] : LineOn s (Kernel (R := R) (.graphic v G)) := by
    intro y hy
    have flow : Kernel (.graphic v G) y ↔ ∃ c, ∀ i ∈ s, y i = c := triangle_flow h y hy
    rw [flow]
    constructor
    · rintro ⟨c,hc⟩ i hi j hj
      exact (hc i hi).trans (hc j hj).symm
    intro he
    obtain ⟨i,hi⟩ := (Set.ncard_pos s.toFinite).mp (by rw [h.1]; decide)
    exact ⟨y i,fun j hj ↦ he j hj i hi⟩
  exact ⟨line,line,h⟩

end


section

private def signedDecomposition_aux_touch (G : Graph v e) (i : Fin e) (x : Fin v) :=
  G.tail i = x ∨ G.head i = x

private theorem signedDecomposition_aux_share {G : Graph v e} (h : G.Loopless) {a b : Fin e}
    (ht : signedDecomposition_aux_touch G b (G.tail a)) (hh : signedDecomposition_aux_touch G b (G.head a)) (x : Fin v) :
    signedDecomposition_aux_touch G b x → signedDecomposition_aux_touch G a x := by
  rcases ht with ht|ht <;> rcases hh with hh|hh
  · exact False.elim (h a (ht.symm.trans hh))
  · exact fun y ↦ y.imp (ht.symm.trans ·) (hh.symm.trans ·)
  · exact fun y ↦ y.symm.imp (ht.symm.trans ·) (hh.symm.trans ·)
  exact False.elim (h a (ht.symm.trans hh))

private theorem signedDecomposition_aux_cycleBits {G : Graph v e} {A : Mat ℤ p e} {f : Fin 3 ↪ Fin e}
    (hl : G.Loopless) (hg : ∀ y, Resign.modTwo A *ᵥ y = 0 ↔ Kernel (.graphic v G) y)
    (ht : Triangle A (Finset.univ.image f)) (i : Fin 3) (x : Fin v)
    (hi : signedDecomposition_aux_touch G (f i) x) :
    signedDecomposition_aux_touch G (f (i+1)) x ↔ ¬ signedDecomposition_aux_touch G (f (i+2)) x := by
  let X := Finset.univ.image f
  have hd : ¬LinearIndependent Binary (fun j : ↥X ↦ (Resign.modTwo A).col j) := ht.2.1
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hd
  let y (a) := if h : a ∈ X then c ⟨a,h⟩ else 0
  have hy (a) (h : a ∉ X) : y a = 0 := dite_eq_right h
  have hk : Resign.modTwo A *ᵥ y = 0 := by
    rw [show Resign.modTwo A *ᵥ y = ∑ a : ↥X, y a • (Resign.modTwo A).col a from ?_,← hc]
    · exact Finset.sum_congr rfl fun a _ ↦ by simp [y,a.property]
    rw [← Finset.sum_subtype X (fun _ ↦ Iff.rfl) (fun a ↦ y a • (Resign.modTwo A).col a),
      Finset.sum_subset (Finset.subset_univ _) (fun i _ h ↦ by simp [hy i h])]
    ext r
    simp [mulVec,dotProduct,Finset.sum_apply,Matrix.col,mul_comm]
  have hfull := Bonds.full_support ht hk hy ⟨j,by simpa [y,j.property] using hj⟩
  have hone (i) : y (f i) = 1 := (show ∀ a : Binary, a ≠ 0 → a = 1 by decide) _
    ((hfull _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hsum := congrFun ((hg y).mp hk) x
  change (∑ a, Resign.modTwo G.incidence x a * y a) = 0 at hsum
  rw [sum_via_range f _ (fun a h ↦ by
    simp [hy a (by simpa [X,Set.mem_range] using h)])] at hsum
  have eval (i) : Resign.modTwo G.incidence x (f i) * y (f i) =
      if signedDecomposition_aux_touch G (f i) x then 1 else 0 := by
    rw [hone,mul_one]
    by_cases ha : G.tail (f i) = x
    · have hb := (hl (f i)).symm
      have hn : G.head (f i) ≠ x := ha ▸ hb
      simp [signedDecomposition_aux_touch,Resign.modTwo,Digraph.incidence,ha,hn,ZMod.neg_eq_self_mod_two]
    by_cases hb : G.head (f i) = x <;> simp [signedDecomposition_aux_touch,Resign.modTwo,Digraph.incidence,ha,hb]
  simp only [eval] at hsum
  rw [← Equiv.sum_comp (Equiv.addLeft i),Fin.sum_univ_three] at hsum
  simp only [Equiv.coe_addLeft,add_zero,ite_eq_left hi] at hsum
  by_cases h1 : signedDecomposition_aux_touch G (f (i+1)) x <;> by_cases h2 : signedDecomposition_aux_touch G (f (i+2)) x <;>
    simp only [h1,h2,ite_true,ite_false,not_true_eq_false,not_false_eq_true] at hsum ⊢ <;>
      exact False.elim (absurd hsum (by decide))

private theorem signedDecomposition_aux_triangleOrientation {G : Graph v e} {A : Mat ℤ p e} {f : Fin 3 ↪ Fin e}
    (hl : G.Loopless) (hg : ∀ y, Resign.modTwo A *ᵥ y = 0 ↔ Kernel (.graphic v G) y)
    (ht : Triangle A (Finset.univ.image f)) (a : Fin e → Bool)
    (ha : ∀ i, a (f i) = decide (signedDecomposition_aux_touch G (f (i+1)) (G.tail (f i)))) :
    DirectedTriangle (signedDecomposition_aux_reverse a G) (Set.range f) := by
  have par := signedDecomposition_aux_cycleBits hl hg ht
  let D := signedDecomposition_aux_reverse a G
  have endAt (i) : signedDecomposition_aux_touch G (f i) (D.head (f i)) := by
    simp only [D,signedDecomposition_aux_reverse,signedDecomposition_aux_projHead,signedDecomposition_aux_touch]
    split <;> simp
  have meet (i) : signedDecomposition_aux_touch G (f (i+1)) (D.head (f i)) := by
    simp only [D,signedDecomposition_aux_reverse,signedDecomposition_aux_projHead,ha,decide_eq_true_eq]
    split
    · assumption
    rename_i h
    by_contra h'
    have ht := not_not.mp ((par i _ (.inl rfl)).not.mp h)
    have hh := not_not.mp ((par i _ (.inr rfl)).not.mp h')
    have add (i : Fin 3) : i+1+2 = i := by exact (show ∀ j : Fin 3, j+1+2 = j by decide) i
    have h1 := par (i+1) _ (Or.inl rfl)
    rw [add,add_assoc,show (1:Fin 3)+1 = 2 from rfl] at h1
    have h2 : ¬signedDecomposition_aux_touch G (f i) (G.tail (f (i+1))) := by
      intro hx
      have h3 : signedDecomposition_aux_touch G (f (i+2)) (G.tail (f (i+1))) := by
        rcases hx with hx|hx <;> rw [← hx] <;> assumption
      exact h1.mp h3 hx
    exact h2 (signedDecomposition_aux_share hl ht hh _ (h1.mpr h2))
  have order (i) : D.head (f i) = D.tail (f (i+1)) := by
    have ne : D.head (f i) ≠ D.head (f (i+1)) := by
      intro eq
      have he := meet (i+1)
      rw [← eq,add_assoc,show (1 : Fin 3)+1 = 2 from rfl] at he
      exact (par i _ (endAt i)).mp (meet i) he
    have hn := meet i
    unfold D at *
    cases h : a (f (i+1)) <;> simp only [signedDecomposition_aux_reverse,signedDecomposition_aux_projHead,signedDecomposition_aux_projTail,h,Bool.false_eq_true,ite_false,ite_true] at ne ⊢
    · exact (hn.resolve_right (Ne.symm ne)).symm
    exact (hn.resolve_left (Ne.symm ne)).symm
  have inj : Function.Injective (D.tail ∘ f) := by
    have ne (i) : D.tail (f i) ≠ D.tail (f (i+1)) := by
      rw [← order]
      cases h : a (f i) <;> simp [D,signedDecomposition_aux_reverse,h,hl _,(hl _).symm]
    intro i j he
    by_contra hn
    rcases (show ∀ i j : Fin 3, i ≠ j → i+1 = j ∨ j+1 = i by decide) i j hn with rfl|rfl
    · exact ne i he
    exact ne j he.symm
  exact ⟨by rw [Set.ncard_range_of_injective f.injective]; simp,
    ⟨_,inj⟩,fun i ↦ ⟨f i,Set.mem_range_self _,rfl,order i⟩⟩

end


section

open Resign

private theorem signedDecomposition_aux_weighted (A : Mat ℤ p n) (f : Fin e → Fin n) (x : Vec Binary e) :
    modTwo (A.submatrix id f) *ᵥ x = modTwo A *ᵥ Restore.total f x := by
  ext a
  rw [mulVec,dotProduct,← Fintype.sum_fiberwise f,mulVec,dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Restore.total,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change modTwo A a (f i) * x i = _
  rw [i.2]

private def signedDecomposition_aux_duplicate (G : Graph v n) (f : Fin e → Fin n) : Graph v e :=
  ⟨G.tail ∘ f,G.head ∘ f⟩

private def signedDecomposition_aux_turnArc (G : Graph v e) (T : Fin k → Fin 3 ↪ Fin e) (a : Fin e) :=
  decide (∃ t j, T t j = a ∧ signedDecomposition_aux_touch G (T t (j+1)) (G.tail a))

private def signedDecomposition_aux_oneNode (D : Display e) : SignedTree e 1 0 :=
  { signedDecomposition_aux_single (0 : Mat ℤ 0 e) with display := fun _ ↦ D }

private def signedDecomposition_aux_direct (I : Leaf) (D : Display (I.S.cols I.u))
    (hd : signedDecomposition_aux_kind D) (hk : ∀ x : Vec Binary (I.S.cols I.u), Kernel D x ↔ modTwo I.A *ᵥ x = 0)
    (hf : ∀ i, MarkerForm (Set.range (signedDecomposition_aux_triple I i)) D) :
    signedDecomposition_aux_piece I.S I.u where
  nodes := 1
  edges := 0
  tree := signedDecomposition_aux_oneNode D
  binary := by
    have h := (signedDecomposition_aux_singleValid (A := (0 : Mat ℤ 0 (I.S.cols I.u)))
      (by intro n f g h₁ h₂; cases n with
          | zero => exact ⟨1,by simp⟩
          | succ => exact Fin.elim0 (f 0)) (by simp [overQ])).toPlacement
    exact ⟨⟨h.owns,h.inverse,h.partition,h.apart,h.distinct,h.off,h.paired⟩,fun _ j ↦ Fin.elim0 j⟩
  forms := ⟨fun _ ↦ hd,fun _ j ↦ Fin.elim0 j⟩
  triples := by
    intro j f he
    obtain ⟨t,ht⟩ := signedDecomposition_aux_covers I j f he
    refine ⟨0,f,fun _ ↦ rfl,ht ▸ hf t,fun w ↦ ?_⟩
    let z := Function.extend f w (fun _ ↦ 0)
    obtain ⟨y,hy,hm⟩ := I.bin.surjective I.u j z
    rw [he,marker,marker] at hm
    rw [I.eq,Kernel] at hy
    exact ⟨y,(hk y).mpr hy,hm.trans (funext fun i ↦ f.injective.extend_apply w (fun _ ↦ 0) i)⟩
  project := by
    intro x
    rw [I.eq]
    constructor
    · rintro ⟨_,h⟩
      obtain ⟨y,hy,he,_⟩ := h 0
      have eq : y = x := funext fun j ↦ he j j rfl
      exact eq ▸ (hk y).mp hy
    exact fun h ↦ ⟨Fin.elim0,fun _ ↦ ⟨x,(hk x).mpr h,fun _ _ he ↦
      congrArg x (Option.some.inj he).symm,fun j ↦ Fin.elim0 j⟩⟩
  bags := Nat.le_add_right _ _
  size := by simp [signedDecomposition_aux_oneNode,signedDecomposition_aux_single]; omega

private def signedDecomposition_aux_tiny (A : Mat ℤ p n) :=
  (overQ A).rank ≤ 5 ∧ ∀ X, ¬ Triangle A X

private def signedDecomposition_aux_bounded (I : Leaf) (h : signedDecomposition_aux_tiny (signedDecomposition_aux_simple I.A)) : signedDecomposition_aux_piece I.S I.u := by
  have he := rank_eq I.tu (I.tu.submatrix id (signedDecomposition_aux_rep I.A) |>.submatrix id (signedDecomposition_aux_classOf I.A))
    (show Agrees I.A ((signedDecomposition_aux_simple I.A).submatrix id (signedDecomposition_aux_classOf I.A)) from
      fun x ↦ by rw [signedDecomposition_aux_expand])
  have small : (overQ I.A).rank ≤ 5 :=
    he.trans_le ((rank_submatrix_le (overQ (signedDecomposition_aux_simple I.A)) id (signedDecomposition_aux_classOf I.A)).trans h.1)
  exact signedDecomposition_aux_direct I (.matrix I.p I.A) ⟨I.tu,small⟩ (fun _ ↦ Iff.rfl)
    fun i ↦ False.elim (h.2 _ ((signedDecomposition_aux_copies I).2.2 i).1)

private def signedDecomposition_aux_graphic (A : Mat ℤ p n) (G : Graph v n) :=
  G.Loopless ∧ ∀ y, modTwo A *ᵥ y = 0 ↔ Kernel (.graphic v G) y

private def signedDecomposition_aux_circuits (I : Leaf) (G : Graph v (signedDecomposition_aux_reps I.A).card)
    (h : signedDecomposition_aux_graphic (signedDecomposition_aux_simple I.A) G) : signedDecomposition_aux_piece I.S I.u := by
  let H := signedDecomposition_aux_duplicate G (signedDecomposition_aux_classOf I.A)
  let T := signedDecomposition_aux_triple I
  let a := signedDecomposition_aux_turnArc H T
  have hl : H.Loopless := fun i ↦ h.1 _
  have hk (x) : modTwo I.A *ᵥ x = 0 ↔ Kernel (.graphic v H) x := by
    rw [← signedDecomposition_aux_expand I.A,signedDecomposition_aux_weighted,h.2]
    change modTwo G.incidence *ᵥ _ = 0 ↔
      modTwo (G.incidence.submatrix id (signedDecomposition_aux_classOf I.A)) *ᵥ x = 0
    rw [signedDecomposition_aux_weighted]
  refine signedDecomposition_aux_direct I (.graphic v (signedDecomposition_aux_reverse a H)) ?_ ?_ (fun i ↦ signedDecomposition_aux_graphicForm ?_)
  · intro i
    cases he : a i <;> simp [signedDecomposition_aux_reverse,he,hl i,(hl i).symm]
  · intro x
    have eq : signedDecomposition_aux_flip a x = x := funext fun i ↦ by
      simp [signedDecomposition_aux_flip,show ∀ y : Binary, -y = y by decide]
    exact (signedDecomposition_aux_kernel a (.graphic v H) x).trans (by rw [eq,hk])
  refine signedDecomposition_aux_triangleOrientation hl hk (I.tri _ _ (signedDecomposition_aux_slotEq I i)) a ?_
  intro j
  unfold a signedDecomposition_aux_turnArc
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨t,l,he,ht⟩
    have eq : t = i := by
      by_contra hne
      exact Set.disjoint_left.mp ((signedDecomposition_aux_copies I).2.1 hne) (Set.mem_range_self l)
        (Set.mem_range.mpr ⟨j,he.symm⟩)
    subst t
    obtain rfl := (T i).injective he
    exact ht
  exact fun hx ↦ ⟨i,j,rfl,hx⟩

end


section

variable {Ω : Type} {E : Env Ω} {N K V : Ω → ℕ} {G : ∀ i, Graph (V i) (N i)}
  {T : ∀ i, Fin (K i) → Fin 3 ↪ Fin (N i)}

private def signedDecomposition_aux_data (I : Leaf) : Value :=
  .pair (.idx (I.S.cols I.u)) (.pair (.integerMatrix I.A)
    (.vec I.k fun j ↦ .bagSlot (I.S.slot I.u j)))

private def signedDecomposition_aux_tripleArray (T : Fin k → Fin 3 ↪ Fin n) : Value :=
  .vec k fun t ↦ .vec 3 fun j ↦ .idx (T t j).val

private theorem signedDecomposition_aux_triplesRun {I : Ω → Leaf} (h : SP E (fun i ↦ signedDecomposition_aux_data (I i))) :
    SP E (fun i ↦ signedDecomposition_aux_tripleArray (signedDecomposition_aux_triple (I i))) := by
  have slots := h.snd.snd
  have tags : SP E (fun i ↦ .mask (signedDecomposition_aux_marks (I i))) := by
    refine slots.len.mask ?_
    intro F r hj
    have s := (slots.pull r).get (i := fun i ↦ i.2) hj
    refine signedDecomposition_aux_bagSlotCases (x := fun _ s ↦ .bit (decide (¬s.short)))
      s ((Run.no F).congr fun _ ↦ by simp [Slot.short])
        (fun D _ _ _ _ ↦ (Run.no D).congr fun _ ↦ by simp [Slot.short])
        (fun D _ _ _ _ ↦ (Run.yes D).congr fun _ ↦ by simp [Slot.short]) |>.congr ?_
    intro j
    simp [signedDecomposition_aux_marks]
  have ids := tags.orderedIndices (r := fun i ↦ (signedDecomposition_aux_marks (I i)).card) fun _ ↦ rfl
  refine ids.len.vec ?_
  intro F r ht
  have s := (slots.pull r).get (i := fun i ↦ signedDecomposition_aux_mark (I i.1) i.2) ((ids.pull r).indexAt ht)
  have e := s.congr (y := fun i ↦ .bagSlot (.triple (signedDecomposition_aux_triple (I i.1) i.2)))
    fun _ ↦ by rw [signedDecomposition_aux_slotEq]
  exact e.snd

private theorem signedDecomposition_aux_duplicateRun {n : Ω → ℕ} {f : ∀ i, Fin (n i) → Fin (N i)}
    (h : SP E (fun i ↦ .signedGraph (G i)))
    (hf : SP E (fun i ↦ .vec (n i) fun j ↦ .idx (f i j).val)) :
    SP E (fun i ↦ .signedGraph (signedDecomposition_aux_duplicate (G i) (f i))) := by
  refine h.fst.both ((hf.len.vector ?_).both (hf.len.vector ?_))
  · exact fun _ r hj ↦ (h.snd.fst.pull r).entry ((hf.pull r).get (i := fun i ↦ i.2) hj)
  exact fun _ r hj ↦ (h.snd.snd.pull r).entry ((hf.pull r).get (i := fun i ↦ i.2) hj)

private theorem signedDecomposition_aux_next {j : Ω → Fin 3} (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (j i + 1).val) := by
  refine ((hj.eq (Run.const E 2)).ite (Run.zero E) (hj.add (Run.one E))).congr fun i ↦ ?_
  generalize j i = a
  fin_cases a <;> rfl

private theorem signedDecomposition_aux_turnRun (h : SP E (fun i ↦ .signedGraph (G i)))
    (ht : SP E (fun i ↦ signedDecomposition_aux_tripleArray (T i))) :
    SP E (fun i ↦ .vec (N i) fun j ↦ .bit (signedDecomposition_aux_turnArc (G i) (T i) j)) := by
  refine h.snd.fst.len.vec ?_
  intro F r hj
  refine (ht.len.pull r).any (R := fun j t ↦ ∃ l, T j.1 t l = j.2 ∧
    signedDecomposition_aux_touch (G j.1) (T j.1 t (l+1)) ((G j.1).tail j.2)) ?_
  intro D s hk
  have idx := (ht.pull (s.trans r)).get (i := fun i ↦ i.2) hk
  refine (Run.const D 3).any (R := fun i l ↦ T i.1.1 i.2 l = i.1.2 ∧
    signedDecomposition_aux_touch (G i.1.1) (T i.1.1 i.2 (l+1)) ((G i.1.1).tail i.1.2)) ?_
  intro M t hl
  have x := (idx.pull t).get (i := fun i ↦ i.2) hl
  have y := (idx.pull t).get (i := fun i ↦ i.2 + 1) (signedDecomposition_aux_next hl)
  have g := h.snd.pull (t.trans (s.trans r))
  have tail := g.fst.entry (hj.pull (t.trans s))
  refine (x.eqFin (hj.pull (t.trans s))).conj (Q := fun _ _ ↦ True) ?_
  exact (((g.fst.entry y).eqQ tail).disj ((g.snd.entry y).eqQ tail)).iff fun _ ↦ by
    simp only [signedDecomposition_aux_touch,Nat.cast_inj,Fin.ext_iff]

private theorem signedDecomposition_aux_oneRun {d : ∀ i, Display (N i)}
    (hn : SP E (fun i ↦ .idx (N i)))
    (hd : SP E (fun i ↦ .signedDisplay (d i))) :
    SP E (fun i ↦ (signedDecomposition_aux_oneNode (d i)).encode) := by
  have empty {f : ∀ _ : Ω, Fin 0 → Value} : SP E (fun i ↦ .vec 0 (f i)) :=
    (Run.zero E).vec fun D _ _ ↦ (Run.arg D).congr fun j ↦ Fin.elim0 j.2
  have ids : SP E (fun i ↦ .vec (N i) fun j ↦ .occurrence (some j)) :=
    hn.vec fun D _ hj ↦ (Run.yes D).both hj
  refine ((Run.zero E).both empty).both ((Run.one E).vec ?_)
  intro D l _
  exact (hd.pull l).both ((ids.pull l).both ((ids.pull l).both
    ((Run.zero D).vec fun F _ _ ↦ (Run.arg F).congr fun j ↦ Fin.elim0 j.2)))

private theorem signedDecomposition_aux_circuitsRun {I : Ω → Leaf} {v : Ω → ℕ}
    {H : ∀ i, Graph (v i) (signedDecomposition_aux_reps (I i).A).card}
    (h : SP E (fun i ↦ signedDecomposition_aux_data (I i))) (hg : SP E (fun i ↦ .signedGraph (H i)))
    (ok : ∀ i, signedDecomposition_aux_graphic (signedDecomposition_aux_simple (I i).A) (H i)) :
    SP E (fun i ↦ (signedDecomposition_aux_circuits (I i) (H i) (ok i)).tree.encode) := by
  have f := signedDecomposition_aux_classRun h.snd.fst h.fst fun i ↦ (I i).tu
  have g := signedDecomposition_aux_duplicateRun hg f
  have a := signedDecomposition_aux_turnRun g (signedDecomposition_aux_triplesRun h)
  exact signedDecomposition_aux_oneRun (d := fun i ↦ .graphic (v i)
    (signedDecomposition_aux_reverse (signedDecomposition_aux_turnArc (signedDecomposition_aux_duplicate (H i) (signedDecomposition_aux_classOf (I i).A)) (signedDecomposition_aux_triple (I i)))
      (signedDecomposition_aux_duplicate (H i) (signedDecomposition_aux_classOf (I i).A)))) h.fst
    ((Run.zero E).both (signedDecomposition_aux_reorientedGraph g a))

end


/-! ## Reading the tests on a simple normalized piece -/

section

variable {Ω : Type} {D : Ω → ℕ} {src x : Ω → Value}

private theorem signedDecomposition_aux_pull {U : Type} (π : U → Ω) (h : signedDecomposition_aux_run D src x) :
    signedDecomposition_aux_run (fun i ↦ D (π i)) (fun i ↦ src (π i)) (fun i ↦ x (π i)) := by
  obtain ⟨q,t,run,ht,hb⟩ := h
  exact ⟨q,fun i ↦ t (π i),fun i ↦ run (π i),ht.pull π,hb.pull π⟩

private def signedDecomposition_aux_directCases {n p : Ω → ℕ} (D : Ω → ℕ) (src : Ω → Value)
    (A : ∀ i, Mat ℤ (p i) (n i)) :=
  ∃ H : Ω → Prop, signedDecomposition_aux_run D src (fun i ↦ .bit (decide (H i))) ∧
    (∃ (v : {i // H i} → ℕ) (G : ∀ i, Graph (v i) (n i.1)),
      signedDecomposition_aux_run (fun i ↦ D i.1) (fun i ↦ src i.1) (fun i ↦ .signedGraph (G i)) ∧
      ∀ i, signedDecomposition_aux_graphic (A i.1) (G i)) ∧
    ∀ i, ¬H i → signedDecomposition_aux_tiny (A i)

private def signedDecomposition_aux_outcome {n p : Ω → ℕ} (D : Ω → ℕ) (src : Ω → Value)
    (A : ∀ i, Mat ℤ (p i) (n i)) :=
  ∃ C : Ω → Prop, signedDecomposition_aux_run D src (fun i ↦ .bit (decide (C i))) ∧
    (∃ (v : {i // C i} → ℕ) (G : ∀ i, Graph (v i) (n i.1)),
      signedDecomposition_aux_run (fun i ↦ D i.1) (fun i ↦ src i.1) (fun i ↦ .signedGraph (G i)) ∧
      Time (fun i ↦ D i.1) v ∧ ∀ i, CographicPiece (A i.1) (G i)) ∧
    signedDecomposition_aux_directCases (fun i : {i // ¬C i} ↦ D i.1) (fun i ↦ src i.1) (fun i ↦ A i.1)

/-- The simple, irreducible case of the graph tests. The graph queries
use the fundamental all-zero and nonzero patterns of a column basis. -/
private def signedDecomposition_aux_simpleTest :=
  ∀ {Ω : Type} {D : Ω → ℕ} {src : Ω → Value} {n p : Ω → ℕ}
    (A : ∀ i, Mat ℤ (p i) (n i)),
    signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true) → signedDecomposition_aux_run D src (fun i ↦ .idx (n i)) →
    signedDecomposition_aux_run D src (fun i ↦ .integerMatrix (A i)) →
    (∀ i, TotallyUnimodular (A i)) → (∀ i, CompleteBelow (A i) 3) →
    (∀ i, Function.Injective (Resign.modTwo (A i)).col) →
    (∀ i, 1 < n i → ∀ j, (Resign.modTwo (A i)).col j ≠ 0) →
    signedDecomposition_aux_outcome D src A

private theorem signedDecomposition_aux_directCasesRun (I : Ω → Leaf)
    (seed : signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true))
    (data : signedDecomposition_aux_run D src (fun i ↦ signedDecomposition_aux_data (I i)))
    (h : signedDecomposition_aux_directCases D src (fun i ↦ signedDecomposition_aux_simple (I i).A)) :
    ∃ P : ∀ i, signedDecomposition_aux_piece (I i).S (I i).u, signedDecomposition_aux_run D src (fun i ↦ (P i).tree.encode) := by
  obtain ⟨H,⟨_,test⟩,⟨v,G,hg,ok⟩,small⟩ := h
  let P (i) := if hi : H i then signedDecomposition_aux_circuits (I i) (G ⟨i,hi⟩) (ok ⟨i,hi⟩)
    else signedDecomposition_aux_bounded (I i) (small i hi)
  let E : Env Ω := ⟨fun _ ↦ silent,D,fun i ↦ .bit (decide (H i)),fun _ _ ↦ True,
    test.out.1,test.out.2⟩
  refine ⟨P,Seed.Integral.split (E := E) (C := H) (a := fun i ↦ (P i).tree.encode) test ?_ ?_⟩
  · have eq : (fun i : {i // H i} ↦ (P i.1).tree.encode) =
        (fun i ↦ (signedDecomposition_aux_circuits (I i.1) (G i) (ok i)).tree.encode) := by
      funext i
      dsimp only [P]
      rw [dite_eq_left i.2]
    rw [eq]
    exact signedDecomposition_aux_compute (signedDecomposition_aux_pull Subtype.val seed) (signedDecomposition_aux_pair (signedDecomposition_aux_pull Subtype.val data) hg)
      (fun _ h ↦ signedDecomposition_aux_circuitsRun (v := v) (H := G) (I := fun i ↦ I i.1) h.fst h.snd ok)
  have eq : (fun i : {i // ¬H i} ↦ (P i.1).tree.encode) =
      (fun i ↦ (signedDecomposition_aux_oneNode (.matrix (I i.1).p (I i.1).A)).encode) := by
    funext i
    dsimp only [P]
    rw [dite_eq_right i.2]
    rfl
  rw [eq]
  exact signedDecomposition_aux_compute (signedDecomposition_aux_pull Subtype.val seed) (signedDecomposition_aux_pull Subtype.val data)
    fun E h ↦ signedDecomposition_aux_oneRun (d := fun i ↦ .matrix (I i.1).p (I i.1).A) h.fst
      ((Run.const E 2).both h.snd.fst)

private theorem signedDecomposition_aux_outcomeRun (I : Ω → Leaf)
    (seed : signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true))
    (data : signedDecomposition_aux_run D src (fun i ↦ signedDecomposition_aux_data (I i)))
    (h : signedDecomposition_aux_outcome D src (fun i ↦ signedDecomposition_aux_simple (I i).A)) :
    signedDecomposition_aux_classified D src (fun i ↦ (I i).S) (fun i ↦ (I i).u) := by
  obtain ⟨C,test,⟨v,G,hg,hv,ok⟩,direct⟩ := h
  let J (i : {i // C i}) := I i.1
  let R (i) := signedDecomposition_aux_requestB (J i) (G i) (ok i)
  have input := signedDecomposition_aux_pull (Subtype.val (p := C)) data
  refine ⟨C,test,⟨R,?_,?_⟩,signedDecomposition_aux_directCasesRun (fun i ↦ I i.1) (signedDecomposition_aux_pull Subtype.val seed)
    (signedDecomposition_aux_pull Subtype.val data) direct⟩
  · refine signedDecomposition_aux_compute (signedDecomposition_aux_pull Subtype.val seed) (signedDecomposition_aux_pair input hg) fun E a ↦ ?_
    have mat := signedDecomposition_aux_simpleRun a.fst.snd.fst a.fst.fst (fun i ↦ (J i).tu)
    have f := signedDecomposition_aux_classRun a.fst.snd.fst a.fst.fst (fun i ↦ (J i).tu)
    exact mat.both (a.snd.both (f.both (signedDecomposition_aux_triplesRun (I := J) a.fst)))
  have w := (signedDecomposition_aux_fits input).1
  have p : Time (fun i : {i // C i} ↦ D i.1) (fun i ↦ (J i).p) :=
    w.mono fun i ↦ by simp only [J,signedDecomposition_aux_data,Value.integerMatrix,Value.words]; omega
  have m : Time (fun i : {i // C i} ↦ D i.1) (fun i ↦ (J i).S.cols (J i).u) :=
    w.mono fun i ↦ by simp only [J,signedDecomposition_aux_data,Value.words]; omega
  have a := m.mono (x := fun i ↦ (signedDecomposition_aux_reps (J i).A).card)
    fun i ↦ by simpa using Finset.card_le_univ (signedDecomposition_aux_reps (J i).A)
  have t : Time (fun i : {i // C i} ↦ D i.1) (fun i ↦ (signedDecomposition_aux_marks (J i)).card) :=
    w.mono fun i ↦ by
      have le : (signedDecomposition_aux_marks (J i)).card ≤ (J i).k := by simpa using Finset.card_le_univ (signedDecomposition_aux_marks (J i))
      simp only [J,signedDecomposition_aux_data,Value.words] at le ⊢
      omega
  exact (((p.add a).add hv).add m).add t

end


private theorem signedDecomposition_aux_classifyProof (test : signedDecomposition_aux_simpleTest) : signedDecomposition_aux_classify := by
  intro Ω D N B K S fit bin term
  let size := fun j : Steps B ↦ D j.1
  let src := signedDecomposition_aux_step S
  have hb : Time D B := fit.1.mono fun i ↦ by
    simp only [signedDecomposition_aux_batch,SignedTree.encode,Value.words]; omega
  have hw : Time size (fun j ↦ (Value.idx j.2.val).words) :=
    (hb.pull Sigma.fst).mono fun i ↦ i.2.isLt
  have input : Seed.Integral.Fits size (fun _ _ ↦ True) src :=
    ⟨((fit.1.pull Sigma.fst).add hw).add (.const 1),(fit.2.pull Sigma.fst).max (.const 0)⟩
  have seed : signedDecomposition_aux_run size src (fun _ ↦ Seed.seed true) :=
    ⟨_,input.first.comp input.first.out.first⟩
  choose p A eq tu complete tri using fun j : Steps B ↦ term j.1 j.2
  let I (j : Steps B) : Leaf :=
    ⟨_,_,_,S j.1,j.2,p j,A j,bin j.1,eq j,tu j,complete j,tri j⟩
  have data : signedDecomposition_aux_run size src (fun j ↦ signedDecomposition_aux_data (I j)) := by
    refine signedDecomposition_aux_compute seed (signedDecomposition_aux_pair ⟨_,input.first.comp input.first.out.second⟩
      ⟨_,input.second⟩) fun E h ↦ ?_
    have node := h.fst.snd.snd.get (i := Sigma.snd) h.snd
    have disp : SP E (fun j ↦ .signedDisplay (.matrix (p j) (A j))) :=
      node.fst.congr fun i ↦ by rw [eq]
    exact node.snd.fst.len.both (disp.snd.both node.snd.snd.snd)
  have simple : signedDecomposition_aux_run size src (fun j ↦ .integerMatrix (signedDecomposition_aux_simple (A j))) :=
    signedDecomposition_aux_compute seed data fun _ h ↦ signedDecomposition_aux_simpleRun (A := A) h.snd.fst h.fst tu
  have count : signedDecomposition_aux_run size src (fun j ↦ .idx (signedDecomposition_aux_reps (A j)).card) :=
    signedDecomposition_aux_compute seed data fun _ h ↦ (signedDecomposition_aux_keep (A := A) h.snd.fst h.fst tu).len
  have unit := fun j ↦ (tu j).submatrix id (signedDecomposition_aux_rep (A j))
  refine signedDecomposition_aux_outcomeRun I seed data ?_
  refine test (fun i ↦ signedDecomposition_aux_simple (A i)) seed count simple unit
    (fun i ↦ signedDecomposition_aux_complete _ (complete i)) (fun i ↦ signedDecomposition_aux_unique _) ?_
  intro i h j
  have hn : 1 < (S i.1).cols i.2 :=
    h.trans_le (by simpa using Finset.card_le_univ (signedDecomposition_aux_reps (A i)))
  exact signedDecomposition_aux_nonzeroCols _ (complete i) hn (signedDecomposition_aux_rep (A i) j)


/-! ## Completing the endpoint arrays -/

section

open TreePaths (TreeEdges ColumnPairs)
open Resign

private theorem signedDecomposition_aux_ternary {A : Mat ℤ p n} (h : TotallyUnimodular A) (i j) :
    Polyhedra.Ternary (A i j) := by
  obtain ⟨a,ha⟩ := h.apply i j
  rw [← ha]
  cases a <;> simp [Polyhedra.Ternary]

private def signedDecomposition_aux_chartAnswer (A : Mat ℤ p n) (o : TreePaths.Output) :=
  (o.1.headD false ≠ true ∧ ¬TreePaths.Realizable A ∧ o.2 = []) ∨
  ∃ (T : TreeEdges p) (G : ColumnPairs p n), T.Tree ∧
    modTwo (pathMatrix T G) = modTwo A ∧ o.1.headD false = true ∧ o.2 = TreePaths.endpoints T G

/-- Keep the path endpoints produced by the program for Lemma B.1.
For a ternary matrix the support determines all entries modulo two. -/
private theorem signedDecomposition_aux_chart {A : Mat ℤ p n} {o : TreePaths.Output}
    (tu : TotallyUnimodular A) (h : TreePaths.SupportResult A o) :
    signedDecomposition_aux_chartAnswer A ([decide (0 < o.2.length)], o.2.tail) := by
  rcases h with ⟨T,P,hm,rfl⟩ | ⟨no,rfl⟩
  · refine .inr ⟨T,P,hm.1,?_,by simp [TreePaths.supportAnswer],rfl⟩
    ext i j
    have e := hm.2.1 i j
    rcases TreePaths.pathMatrix_ternary T P i j with h₁|h₁|h₁ <;>
      rcases signedDecomposition_aux_ternary tu i j with h₂|h₂|h₂ <;>
      simp [modTwo,h₁,h₂,ZMod.neg_eq_self_mod_two] at e ⊢
  refine .inl ⟨by decide,?_,rfl⟩
  rintro ⟨T,P,ht,rfl⟩
  exact no ⟨T,P,ht,fun _ _ ↦ Iff.rfl,fun j ↦
    (TreePaths.pathMatrix_column_zero_iff T P ht j).mp⟩

end

section

variable {Ω : Type} {D : Ω → ℕ} {src : Ω → Value} {m n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (m i) (n i)}

private def signedDecomposition_aux_read (o : TreePaths.Output) :=
  Value.pair (.bit (o.1.headD false)) (.list .rat o.2)

private theorem signedDecomposition_aux_integralAnswer {r s : ℕ} {B : Mat ℤ r s} {o}
    (h : TreePaths.SupportResult B o) :
    (Tape.integers (TreePaths.outputBits o)).map Int.cast = o.2 := by
  rw [Tape.integers_output,List.map_map]
  rcases h with ⟨T,P,_,rfl⟩ | ⟨_,rfl⟩
  · simp [TreePaths.supportAnswer,TreePaths.endpoints,IntegerTape.idArray,Function.comp_def]
  rfl

private theorem signedDecomposition_aux_readRun (seed : signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true))
    (hn : signedDecomposition_aux_run D src (fun i ↦ .idx (n i)))
    (ha : signedDecomposition_aux_run D src (fun i ↦ .integerMatrix (A i)))
    (tu : ∀ i, TotallyUnimodular (A i)) :
    ∃ o : Ω → TreePaths.Output, signedDecomposition_aux_run D src (fun i ↦ signedDecomposition_aux_read (o i)) ∧
      ∀ i, signedDecomposition_aux_chartAnswer (A i) (o i) := by
  obtain ⟨B,c,d,hb⟩ := TreePaths.supportRecognition
  let M (i) : TreePaths.TernaryInput := ⟨m i,n i,A i,signedDecomposition_aux_ternary (tu i)⟩
  choose o ret ans using fun i ↦ hb (M i)
  refine ⟨fun i ↦ ([decide (0 < (o i).2.length)],(o i).2.tail),
    signedDecomposition_aux_compute seed (signedDecomposition_aux_pair hn ha) ?_,
    fun i ↦ signedDecomposition_aux_chart (tu i) (ans i)⟩
  intro F arg
  have w := Run.matrixWord arg.fst arg.snd (fun i ↦ signedDecomposition_aux_ternary (tu i))
  have b := (Run.const F c).mul ((((Run.one F).add arg.snd.len).add arg.fst).powIndex d)
  have out := Run.bitMachineReturns B w b ret
  have data : SP F (fun i ↦ .list .rat (o i).2) := out.outputIntegers.congr fun i ↦ by
    rw [← signedDecomposition_aux_integralAnswer (ans i),Value.list_map]
  exact ((Run.zero F).lt data.len).both data.listTail

end

/-! ## Reassembling the edge labels of a fundamental representation -/

section

open TreePaths (TreeEdges ColumnPairs)
open Resign

variable {r s : ℕ}

private def signedDecomposition_aux_labels (A : Mat ℤ p n) :
    (Fin (overQ A).rank ⊕ Fin (signedDecomposition_aux_free A).card) ≃ Fin n := by
  let f := (signedDecomposition_aux_free A).orderEmbOfFin rfl
  have hn (i j) : indices A i ≠ f j :=
    fun h ↦ (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (signedDecomposition_aux_free A) rfl j)).2 ⟨i,h⟩
  refine Equiv.ofBijective (Sum.elim (indices A) f) ⟨?_,?_⟩
  · rintro (i|i) (j|j) e
    · exact congrArg Sum.inl ((indices_basis A).injective (congrArg (overQ A).col e))
    · exact (hn i j e).elim
    · exact (hn j i e.symm).elim
    · exact congrArg Sum.inr (f.injective e)
  intro j
  by_cases h : ∃ i, indices A i = j
  · obtain ⟨i,rfl⟩ := h
    exact ⟨.inl i,rfl⟩
  have hf : j ∈ Set.range f := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  obtain ⟨i,rfl⟩ := hf
  exact ⟨.inr i,rfl⟩

private def signedDecomposition_aux_relabel (l : (Fin r ⊕ Fin s) ≃ Fin n) (T : Graph v r) (P : Graph v s) : Graph v n :=
  ⟨Sum.elim T.tail P.tail ∘ l.symm,Sum.elim T.head P.head ∘ l.symm⟩

private theorem signedDecomposition_aux_edgeL (l : (Fin r ⊕ Fin s) ≃ Fin n) (T : Graph v r) (P : Graph v s) (j) :
    ArcEndpoints.tail (signedDecomposition_aux_relabel l T P) (l (.inl j)) = T.tail j ∧
    ArcEndpoints.head (signedDecomposition_aux_relabel l T P) (l (.inl j)) = T.head j := by simp [signedDecomposition_aux_relabel]

private theorem signedDecomposition_aux_edgeR (l : (Fin r ⊕ Fin s) ≃ Fin n) (T : Graph v r) (P : Graph v s) (j) :
    ArcEndpoints.tail (signedDecomposition_aux_relabel l T P) (l (.inr j)) = P.tail j ∧
    ArcEndpoints.head (signedDecomposition_aux_relabel l T P) (l (.inr j)) = P.head j := by simp [signedDecomposition_aux_relabel]

variable {Ω : Type} {E : Env Ω} {R S N V : Ω → ℕ}

private theorem signedDecomposition_aux_splitFields {f : ∀ i, Fin (R i) → Fin (V i)} {x : Ω → List ℚ}
    (hr : SP E (fun i ↦ .idx (R i)))
    (h : SP E (fun i ↦ .list .rat (IntegerTape.idArray (f i) ++ x i))) :
    SP E (fun i ↦ .slotIDs fun j ↦ (f i j).val) ∧ SP E (fun i ↦ .list .rat (x i)) := by
  have he (i) : (IntegerTape.idArray (f i)).length = R i := List.length_ofFn
  constructor
  · refine (h.listTake hr).congr fun i ↦ ?_
    rw [List.take_left' (he i),IntegerTape.idArray,Value.list_fn]
    rfl
  refine (h.listDrop hr).congr fun i ↦ ?_
  rw [List.drop_left' (he i)]

private theorem signedDecomposition_aux_arrays {T : ∀ i, TreeEdges (R i)} {P : ∀ i, ColumnPairs (R i) (S i)}
    (hr : SP E (fun i ↦ .idx (R i))) (hs : SP E (fun i ↦ .idx (S i)))
    (h : SP E (fun i ↦ .list .rat (TreePaths.endpoints (T i) (P i)))) :
    SP E (fun i ↦ .signedGraph (T i)) ∧ SP E (fun i ↦ .signedGraph (P i)) := by
  simp only [TreePaths.endpoints,List.append_assoc] at h
  obtain ⟨a,h⟩ := signedDecomposition_aux_splitFields hr h
  obtain ⟨b,h⟩ := signedDecomposition_aux_splitFields hr h
  obtain ⟨c,h⟩ := signedDecomposition_aux_splitFields hs h
  have hv := (hr.add (Run.one E)).castQ
  refine ⟨hv.both (a.both b),hv.both (c.both (h.congr fun i ↦ ?_))⟩
  rw [IntegerTape.idArray,Value.list_fn]
  rfl

private theorem signedDecomposition_aux_mergeArray {l : ∀ i, (Fin (R i) ⊕ Fin (S i)) ≃ Fin (N i)}
    {f : ∀ i, Fin (R i) → ℕ} {g : ∀ i, Fin (S i) → ℕ}
    (hn : SP E (fun i ↦ .idx (N i)))
    (ha : SP E (fun i ↦ .indices fun j ↦ (l i (.inl j)).val))
    (hb : SP E (fun i ↦ .indices fun j ↦ (l i (.inr j)).val))
    (hf : SP E (fun i ↦ .slotIDs (f i))) (hg : SP E (fun i ↦ .slotIDs (g i))) :
    SP E (fun i ↦ .slotIDs (Sum.elim (f i) (g i) ∘ (l i).symm)) := by
  refine hn.vector fun D t hj ↦ ?_
  have h := (ha.len.pull t).any (R := fun i k ↦ l i.1 (.inl k) = i.2)
    (fun _ u hk ↦ ((ha.pull (u.trans t)).indexAt hk).eqFin (hj.pull u))
  refine h.branchOn ?_ ?_
  · intro F u
    have s := (ha.len.pull (u.trans t)).selectIndex (R := fun i k ↦ l i.1.1 (.inl k) = i.1.2)
      (fun i ↦ i.2) fun _ w hk ↦ ((ha.pull (w.trans (u.trans t))).indexAt hk).eqFin (hj.pull (w.trans u))
    refine ((hf.pull (u.trans t)).entry s).congr fun i ↦ ?_
    simp only [Function.comp_apply,(l i.1.1).symm_apply_eq.mpr (pick_spec i.2).symm,Sum.elim_inl]
  intro F u
  have ex : ∀ i : {i : Steps N // ¬∃ k, l i.1 (.inl k) = i.2}, ∃ k, l i.1.1 (.inr k) = i.1.2 := by
    intro i
    obtain ⟨k|k,hk⟩ := (l i.1.1).surjective i.1.2
    · exact (i.2 ⟨k,hk⟩).elim
    exact ⟨k,hk⟩
  have s := (hb.len.pull (u.trans t)).selectIndex ex
    fun _ w hk ↦ ((hb.pull (w.trans (u.trans t))).indexAt hk).eqFin (hj.pull (w.trans u))
  refine ((hg.pull (u.trans t)).entry s).congr fun i ↦ ?_
  simp only [Function.comp_apply,(l i.1.1).symm_apply_eq.mpr (pick_spec (ex i)).symm,Sum.elim_inr]

private theorem signedDecomposition_aux_mergeGraph {l : ∀ i, (Fin (R i) ⊕ Fin (S i)) ≃ Fin (N i)}
    {T : ∀ i, Graph (V i) (R i)} {P : ∀ i, Graph (V i) (S i)}
    (hn : SP E (fun i ↦ .idx (N i)))
    (ha : SP E (fun i ↦ .indices fun j ↦ (l i (.inl j)).val))
    (hb : SP E (fun i ↦ .indices fun j ↦ (l i (.inr j)).val))
    (ht : SP E (fun i ↦ .signedGraph (T i))) (hp : SP E (fun i ↦ .signedGraph (P i))) :
    SP E (fun i ↦ .signedGraph (signedDecomposition_aux_relabel (l i) (T i) (P i))) := by
  refine ht.fst.both (((signedDecomposition_aux_mergeArray hn ha hb ht.snd.fst hp.snd.fst).congr fun i ↦ ?_).both
    ((signedDecomposition_aux_mergeArray hn ha hb ht.snd.snd hp.snd.snd).congr fun i ↦ ?_))
  all_goals
    congr 1
    funext j
    simp only [signedDecomposition_aux_relabel,signedDecomposition_aux_projTail,signedDecomposition_aux_projHead,Function.comp_apply]
    cases (l i).symm j <;> rfl

end


section

open Resign
open TreePaths (TreeEdges ColumnPairs)

variable {r s : ℕ} {A : Mat ℤ p n}

private theorem signedDecomposition_aux_blockTU (ht : TotallyUnimodular A) : TotallyUnimodular (signedDecomposition_aux_block A) :=
  ((indices_basis A).tu ht).submatrix _ _

private theorem signedDecomposition_aux_splitMV {C : Mat Binary p n} (l : (Fin r ⊕ Fin s) ≃ Fin n) (x : Fin n → Binary) :
    C *ᵥ x = C.submatrix id (l ∘ Sum.inl) *ᵥ (x ∘ l ∘ Sum.inl) +
      C.submatrix id (l ∘ Sum.inr) *ᵥ (x ∘ l ∘ Sum.inr) := by
  funext i
  simp only [mulVec,dotProduct,Pi.add_apply]
  rw [← Equiv.sum_comp l (fun j ↦ C i j * x j),Fintype.sum_sum_type]
  rfl

private theorem signedDecomposition_aux_tableBasis (ht : TotallyUnimodular A) :
    (indices_basis A).table.submatrix id (indices A) = 1 := by
  have h := indices_basis A
  exact show h.block⁻¹ * h.block = 1 from nonsing_inv_mul _ (h.invert ht)

private theorem signedDecomposition_aux_tableMV (ht : TotallyUnimodular A) (x : Fin n → Binary) :
    modTwo A *ᵥ x = 0 ↔ modTwo (indices_basis A).table *ᵥ x = 0 := by
  have h := indices_basis A
  have e : modTwo (A.submatrix id (indices A)) * modTwo h.table = modTwo A := by
    unfold modTwo
    rw [← Matrix.map_mul,h.reconstruct ht rfl]
  have inj := mulVec_injective_iff.mpr ((independent_iff (ht.submatrix id (indices A))).mp h)
  rw [← inj.eq_iff (a := modTwo h.table *ᵥ x),mulVec_mulVec,e,mulVec_zero]

private theorem signedDecomposition_aux_basisEq (ht : TotallyUnimodular A) (x : Fin n → Binary) :
    modTwo A *ᵥ x = 0 ↔ x ∘ signedDecomposition_aux_labels A ∘ Sum.inl =
      modTwo (signedDecomposition_aux_block A) *ᵥ (x ∘ signedDecomposition_aux_labels A ∘ Sum.inr) := by
  rw [signedDecomposition_aux_tableMV ht,signedDecomposition_aux_splitMV (signedDecomposition_aux_labels A)]
  have e : (modTwo (indices_basis A).table).submatrix id (signedDecomposition_aux_labels A ∘ Sum.inl) = 1 := by
    change modTwo ((indices_basis A).table.submatrix id (indices A)) = 1
    rw [signedDecomposition_aux_tableBasis ht,modTwo,Matrix.map_one] <;> simp
  rw [e,one_mulVec,add_eq_zero_iff_eq_neg]
  rw [show ∀ {d : ℕ} (z : Fin d → Binary), -z = z from fun z ↦ funext fun i ↦ ZMod.neg_eq_self_mod_two (z i)]
  rfl

private theorem signedDecomposition_aux_networkEq {T : TreeEdges r} (P : ColumnPairs r s) (h : T.Tree) :
    modTwo T.incidence * modTwo (pathMatrix T P) = modTwo P.incidence ∧
    modTwo (cutMatrix T) * modTwo T.incidence = 1 := by
  have he : SpanningForest T P := ⟨h.1,fun _ ↦ h.2 _ _⟩
  unfold modTwo
  rw [← Matrix.map_mul,← Matrix.map_mul,incidence_mul_path he,cut_mul_forest h.1,Matrix.map_one] <;> simp

private theorem signedDecomposition_aux_circulation {T : TreeEdges r} {P : ColumnPairs r s}
    (l : (Fin r ⊕ Fin s) ≃ Fin n) (h : T.Tree) (x : Fin n → Binary) :
    Kernel (.graphic (r+1) (signedDecomposition_aux_relabel l T P)) x ↔
      x ∘ l ∘ Sum.inl = modTwo (pathMatrix T P) *ᵥ (x ∘ l ∘ Sum.inr) := by
  let G := signedDecomposition_aux_relabel l T P
  have et : (modTwo G.incidence).submatrix id (l ∘ Sum.inl) = modTwo T.incidence := by
    ext i j
    simp [modTwo,Digraph.incidence,G,signedDecomposition_aux_relabel]
  have ep : (modTwo G.incidence).submatrix id (l ∘ Sum.inr) = modTwo P.incidence := by
    ext i j
    simp [modTwo,Digraph.incidence,G,signedDecomposition_aux_relabel]
  obtain ⟨he,hc⟩ := signedDecomposition_aux_networkEq P h
  change modTwo G.incidence *ᵥ x = 0 ↔ _
  rw [signedDecomposition_aux_splitMV l,et,ep,← he,← mulVec_mulVec,← mulVec_add]
  have inj : Function.Injective (modTwo T.incidence).mulVec := by
    intro x y h
    have h' := congrArg (modTwo (cutMatrix T)).mulVec h
    simpa only [mulVec_mulVec,hc,one_mulVec] using h'
  have hi (y) : modTwo T.incidence *ᵥ y = 0 ↔ y = 0 := by rw [← inj.eq_iff (a := y),mulVec_zero]
  rw [hi,add_eq_zero_iff_eq_neg]
  rw [show ∀ {d : ℕ} (z : Fin d → Binary), -z = z from fun z ↦ funext fun i ↦ ZMod.neg_eq_self_mod_two (z i)]

end


section

open Resign
open TreePaths (TreeEdges ColumnPairs)
variable {r s : ℕ} {A : Mat ℤ p n}

private theorem signedDecomposition_aux_potential {a : ℕ} (T : Graph v a) (φ : Fin v → Binary) (j) :
    (φ ᵥ* modTwo T.incidence) j = φ (T.head j) - φ (T.tail j) := by
  simp [vecMul,dotProduct,modTwo,Digraph.incidence,mul_sub,Finset.sum_sub_distrib]

private theorem signedDecomposition_aux_tension {T : TreeEdges r} {P : ColumnPairs r s}
    (l : (Fin r ⊕ Fin s) ≃ Fin n) (h : T.Tree) (x : Fin n → Binary) :
    Kernel (.cographic (r+1) (signedDecomposition_aux_relabel l T P)) x ↔
      x ∘ l ∘ Sum.inr = (x ∘ l ∘ Sum.inl) ᵥ* modTwo (pathMatrix T P) := by
  obtain ⟨he,hc⟩ := signedDecomposition_aux_networkEq P h
  constructor
  · rintro ⟨φ,hφ⟩
    have e : x ∘ l ∘ Sum.inl = φ ᵥ* modTwo T.incidence := by
      funext j
      rw [signedDecomposition_aux_potential,Function.comp_apply,Function.comp_apply,hφ,
        (signedDecomposition_aux_edgeL l T P j).1,(signedDecomposition_aux_edgeL l T P j).2]
    rw [e,vecMul_vecMul,he]
    funext j
    rw [signedDecomposition_aux_potential,Function.comp_apply,Function.comp_apply,hφ,
      (signedDecomposition_aux_edgeR l T P j).1,(signedDecomposition_aux_edgeR l T P j).2]
  intro hx
  let φ := (x ∘ l ∘ Sum.inl) ᵥ* modTwo (cutMatrix T)
  have e : φ ᵥ* modTwo T.incidence = x ∘ l ∘ Sum.inl := by
    rw [show φ = _ from rfl,vecMul_vecMul,hc,vecMul_one]
  have e' : φ ᵥ* modTwo P.incidence = x ∘ l ∘ Sum.inr := by
    rw [← he,← vecMul_vecMul,e,hx]
  refine ⟨φ,fun i ↦ ?_⟩
  obtain ⟨j|j,rfl⟩ := l.surjective i
  · rw [(signedDecomposition_aux_edgeL l T P j).1,(signedDecomposition_aux_edgeL l T P j).2,← signedDecomposition_aux_potential,e]
    rfl
  rw [(signedDecomposition_aux_edgeR l T P j).1,(signedDecomposition_aux_edgeR l T P j).2,← signedDecomposition_aux_potential,e']
  rfl

private theorem signedDecomposition_aux_graphConnected {T : TreeEdges r} {P : ColumnPairs r s}
    (l : (Fin r ⊕ Fin s) ≃ Fin n) (h : T.Tree) :
    ArcEndpoints.Connected (signedDecomposition_aux_relabel l T P) := by
  refine ⟨fun a b ↦ ?_⟩
  have hw := h.2 a b
  induction hw with
  | rel x y e =>
    by_cases h : x = y
    · subst y; exact .rfl
    obtain ⟨j,_,rfl,rfl⟩ := e
    exact SimpleGraph.Adj.reachable ⟨h,.inl ⟨l (.inl j),signedDecomposition_aux_edgeL l T P j⟩⟩
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

private theorem signedDecomposition_aux_graphicOfTree {T : TreeEdges (overQ A).rank}
    {P : ColumnPairs (overQ A).rank (signedDecomposition_aux_free A).card}
    (ht : TotallyUnimodular A) (hn : ∀ j, (modTwo A).col j ≠ 0)
    (tree : T.Tree) (he : modTwo (pathMatrix T P) = modTwo (signedDecomposition_aux_block A)) :
    signedDecomposition_aux_graphic A (signedDecomposition_aux_relabel (signedDecomposition_aux_labels A) T P) := by
  let G := signedDecomposition_aux_relabel (signedDecomposition_aux_labels A) T P
  have eq (x) : modTwo A *ᵥ x = 0 ↔ Kernel (.graphic _ G) x := by
    rw [signedDecomposition_aux_basisEq ht,signedDecomposition_aux_circulation _ tree,he]
  refine ⟨?_,eq⟩
  intro j h
  apply hn j
  have hz : modTwo G.incidence *ᵥ Pi.single j 1 = 0 := by
    have h' : G.tail j = G.head j := h
    ext i
    simp [modTwo,Digraph.incidence,h']
  simpa using (eq _).mpr hz

private def signedDecomposition_aux_dualLabels (A : Mat ℤ p n) :=
  (Equiv.sumComm _ _).trans (signedDecomposition_aux_labels A)

private theorem signedDecomposition_aux_cographicOfTree {T : TreeEdges (signedDecomposition_aux_free A).card}
    {P : ColumnPairs (signedDecomposition_aux_free A).card (overQ A).rank}
    (ht : TotallyUnimodular A) (tree : T.Tree) (he : modTwo (pathMatrix T P) = modTwo (signedDecomposition_aux_block A)ᵀ)
    (x : Fin n → Binary) :
    modTwo A *ᵥ x = 0 ↔ Kernel (.cographic _ (signedDecomposition_aux_relabel (signedDecomposition_aux_dualLabels A) T P)) x := by
  rw [signedDecomposition_aux_basisEq ht,signedDecomposition_aux_tension _ tree,he]
  change _ ↔ x ∘ signedDecomposition_aux_labels A ∘ Sum.inl = (x ∘ signedDecomposition_aux_labels A ∘ Sum.inr) ᵥ* (modTwo (signedDecomposition_aux_block A))ᵀ
  rw [vecMul_transpose]

end


section

open Resign
open TreePaths (TreeEdges ColumnPairs)

/-- Consequences of the regular-matroid classification on a simplified
terminal piece, with the basis fixed by the column order. -/
private def signedDecomposition_aux_criteria :=
  ∀ {p n} (A : Mat ℤ p n), TotallyUnimodular A → CompleteBelow A 3 →
    Function.Injective (modTwo A).col → 1 < n → (∀ j, (modTwo A).col j ≠ 0) →
    ¬TreePaths.Realizable (signedDecomposition_aux_block A) →
    (¬∃ (w : ℕ) (H : Graph w n), ∀ x, modTwo A *ᵥ x = 0 ↔ Kernel (.graphic w H) x) ∧
    (¬TreePaths.Realizable (signedDecomposition_aux_block A)ᵀ → signedDecomposition_aux_tiny A)

private theorem signedDecomposition_aux_few (A : Mat ℤ p n) (h : ¬1 < n) : signedDecomposition_aux_tiny A := by
  constructor
  · have hm := rank_le_card_width (overQ A)
    simp only [Fintype.card_fin] at hm
    omega
  intro X hX
  have he := hX.1
  have hm : X.card ≤ n := by simpa using Finset.card_le_univ X
  omega

variable {Ω : Type} {E : Env Ω} {N M : Ω → ℕ}
  {A : ∀ i, Mat ℤ (M i) (N i)}

private theorem signedDecomposition_aux_basisRun (hn : SP E (fun i ↦ .idx (N i))) (ha : SP E (fun i ↦ .integerMatrix (A i))) :
    SP E (fun i ↦ .indices fun j ↦ (indices (A i) j).val) := by
  have m : SP E (fun i ↦ .mat (overQ (A i))) := ha
  have t := m.transposed hn
  exact t.greedyOrder t.len.empty (fun i ↦ rank_transpose (overQ (A i)))

private theorem signedDecomposition_aux_accepted {a b : ℕ} {B : Mat ℤ a b} {o}
    (h : signedDecomposition_aux_chartAnswer B o) (he : o.1.headD false = true) :
    ∃ (T : TreeEdges a) (P : ColumnPairs a b), T.Tree ∧
      modTwo (pathMatrix T P) = modTwo B ∧ o.2 = TreePaths.endpoints T P := by
  rcases h with ⟨hn,_⟩|⟨T,P,t,hp,_,ho⟩
  · exact (hn he).elim
  exact ⟨T,P,t,hp,ho⟩

private theorem signedDecomposition_aux_rejected {a b : ℕ} {B : Mat ℤ a b} {o}
    (h : signedDecomposition_aux_chartAnswer B o) (he : o.1.headD false ≠ true) :
    ¬TreePaths.Realizable B := by
  rcases h with ⟨_,hn,_⟩|⟨_,_,_,_,hf,_⟩
  · exact hn
  exact (he hf).elim

set_option maxHeartbeats 800000 in
private theorem signedDecomposition_aux_directTest {D : Ω → ℕ} {src : Ω → Value} {o : Ω → TreePaths.Output}
    (seed : signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true))
    (hn : signedDecomposition_aux_run D src (fun i ↦ .idx (N i))) (ha : signedDecomposition_aux_run D src (fun i ↦ .integerMatrix (A i)))
    (tu : ∀ i, TotallyUnimodular (A i)) (nz : ∀ i, 1 < N i → ∀ j, (modTwo (A i)).col j ≠ 0)
    (ho : signedDecomposition_aux_run D src (fun i ↦ signedDecomposition_aux_read (o i))) (ans : ∀ i, signedDecomposition_aux_chartAnswer (signedDecomposition_aux_block (A i)) (o i))
    (tiny : ∀ i, 1 < N i → ¬TreePaths.Realizable (signedDecomposition_aux_block (A i)) → (o i).1.headD false ≠ true → signedDecomposition_aux_tiny (A i)) :
    signedDecomposition_aux_directCases D src A := by
  let H i := 1 < N i ∧ (o i).1.headD false = true
  refine ⟨H,signedDecomposition_aux_compute seed (signedDecomposition_aux_pair hn ho) (fun E a ↦ (((Run.one E).lt a.fst).conj a.snd.fst.holds).congr fun i ↦ by simp [H]),?_,?_⟩
  · choose T P tree eq data using fun i : {i // H i} ↦ signedDecomposition_aux_accepted (ans i.1) i.2.2
    refine ⟨_,fun i ↦ signedDecomposition_aux_relabel (signedDecomposition_aux_labels (A i.1)) (T i) (P i),?_,
      fun i ↦ signedDecomposition_aux_graphicOfTree (tu i.1) (nz i.1 i.2.1) (tree i) (eq i)⟩
    refine signedDecomposition_aux_compute (signedDecomposition_aux_pull Subtype.val seed) (signedDecomposition_aux_pull Subtype.val (signedDecomposition_aux_pair hn (signedDecomposition_aux_pair ha ho))) fun E a ↦ ?_
    have b := signedDecomposition_aux_basisRun a.fst a.snd.fst
    have f := signedDecomposition_aux_freeRun a.snd.fst a.fst
    have fields := signedDecomposition_aux_arrays (T := T) (P := P) b.len f.len (a.snd.snd.snd.congr fun i ↦ by rw [data])
    exact signedDecomposition_aux_mergeGraph (Ω := {i // H i}) (T := T) (P := P) (l := fun i ↦ signedDecomposition_aux_labels (A i.1)) a.fst
      (b.congr fun i ↦ rfl) (f.congr fun i ↦ rfl) fields.1 fields.2
  intro i h
  by_cases hi : 1 < N i
  · have hf : (o i).1.headD false ≠ true := fun e ↦ h ⟨hi,e⟩
    exact tiny i hi (signedDecomposition_aux_rejected (ans i) hf) hf
  exact signedDecomposition_aux_few (A i) hi

set_option maxHeartbeats 1200000 in
private theorem signedDecomposition_aux_simpleTestProof (cr : signedDecomposition_aux_criteria) : signedDecomposition_aux_simpleTest := by
  intro Ω D src n p A seed hn ha tu done inj nz
  have hr := signedDecomposition_aux_pair hn ha
  have block : signedDecomposition_aux_run D src (fun i ↦ .integerMatrix (signedDecomposition_aux_block (A i))) :=
    signedDecomposition_aux_compute seed hr fun _ h ↦ signedDecomposition_aux_blockRun h.snd h.fst tu
  have size : signedDecomposition_aux_run D src (fun i ↦ .idx (signedDecomposition_aux_free (A i)).card) :=
    signedDecomposition_aux_compute seed hr fun _ h ↦ (signedDecomposition_aux_freeRun h.snd h.fst).len
  have rank : signedDecomposition_aux_run D src (fun i ↦ .idx (overQ (A i)).rank) :=
    signedDecomposition_aux_compute seed block fun _ h ↦ h.len
  have trans : signedDecomposition_aux_run D src (fun i ↦ .integerMatrix (signedDecomposition_aux_block (A i))ᵀ) :=
    signedDecomposition_aux_compute seed (signedDecomposition_aux_pair block size) fun _ a ↦ a.fst.transposed a.snd
  obtain ⟨o,ho,ans⟩ := signedDecomposition_aux_readRun seed size block (fun i ↦ signedDecomposition_aux_blockTU (tu i))
  obtain ⟨u,hu,aux⟩ := signedDecomposition_aux_readRun seed rank trans (fun i ↦ (signedDecomposition_aux_blockTU (tu i)).transpose)
  let C i := 1 < n i ∧ (o i).1.headD false ≠ true ∧ (u i).1.headD false = true
  refine ⟨C,?_,?_,?_⟩
  · refine signedDecomposition_aux_compute seed (signedDecomposition_aux_pair hn (signedDecomposition_aux_pair ho hu)) fun E a ↦ ?_
    exact (((Run.one E).lt a.fst).conj (a.snd.fst.fst.holds.neg.conj a.snd.snd.fst.holds)).congr fun i ↦ by simp [C]
  · choose T P tree eq data using fun i : {i // C i} ↦ signedDecomposition_aux_accepted (aux i.1) i.2.2.2
    refine ⟨_,fun i ↦ signedDecomposition_aux_relabel (signedDecomposition_aux_dualLabels (A i.1)) (T i) (P i),?_,?_,fun i ↦ ?_⟩
    · refine signedDecomposition_aux_compute (signedDecomposition_aux_pull Subtype.val seed) (signedDecomposition_aux_pull Subtype.val (signedDecomposition_aux_pair hn (signedDecomposition_aux_pair ha hu))) fun E a ↦ ?_
      have b := signedDecomposition_aux_basisRun a.fst a.snd.fst
      have f := signedDecomposition_aux_freeRun a.snd.fst a.fst
      have fields := signedDecomposition_aux_arrays (T := T) (P := P) f.len b.len (a.snd.snd.snd.congr fun i ↦ by rw [data])
      exact signedDecomposition_aux_mergeGraph (Ω := {i // C i}) (T := T) (P := P) (l := fun i ↦ signedDecomposition_aux_dualLabels (A i.1)) a.fst
        (f.congr fun i ↦ rfl) (b.congr fun i ↦ rfl) fields.1 fields.2
    · exact (signedDecomposition_aux_fits (signedDecomposition_aux_pull (fun i : {i // C i} ↦ i.1) size)).1
    exact ⟨tu i.1,done i.1,inj i.1,nz i.1 i.2.1,signedDecomposition_aux_graphConnected (P := P i) (signedDecomposition_aux_dualLabels (A i.1)) (tree i),
      (cr _ (tu i.1) (done i.1) (inj i.1) i.2.1 (nz i.1 i.2.1) (signedDecomposition_aux_rejected (ans i.1) i.2.2.1)).1,
      signedDecomposition_aux_cographicOfTree (tu i.1) (tree i) (eq i)⟩
  refine signedDecomposition_aux_directTest (signedDecomposition_aux_pull Subtype.val seed) (signedDecomposition_aux_pull Subtype.val hn) (signedDecomposition_aux_pull Subtype.val ha)
    (fun i ↦ tu i.1) (fun i ↦ nz i.1) (signedDecomposition_aux_pull Subtype.val ho) (fun i ↦ ans i.1) ?_
  intro i h he hf
  exact (cr _ (tu i.1) (done i.1) (inj i.1) h (nz i.1 h) he).2
    (signedDecomposition_aux_rejected (aux i.1) fun hu ↦ i.2 ⟨h,hf,hu⟩)

end


/-! ## The three-connected case -/

section

open Resign Set
open BinaryMatroids (Represents Regular KConnected connectivity rank_columns rank_mono indep_iff_rank)
open GraphicMatroids (Graphic Cographic)

variable {M : Matroid (Fin n)} {A : Mat ℤ p n}

private theorem signedDecomposition_aux_noSplit (hd : CompleteBelow A 3) (hg : M.E = univ) (hr : Represents (modTwo A) M)
    {X : Set (Fin n)} (hl : connectivity M X < 3) (hx : X.Nonempty) (hy : (M.E \ X).Nonempty)
    (hb : connectivity M X ≠ 0 → connectivity M X < BinaryMatroids.rank M X ∧
      connectivity M X < BinaryMatroids.rank M (M.E \ X)) : False := by
  have hs : X ⊆ M.E := hg ▸ subset_univ X
  have he := SignedSums.finrank_intersection hr hs
  have h1 := rank_columns hr hs
  have h2 := rank_columns hr (sdiff_subset (s := M.E) (t := X))
  have hc : (↑X.toFinsetᶜ : Set (Fin n)) = M.E \ X := by
    rw [hg,Finset.coe_compl,coe_toFinset,compl_eq_univ_sdiff]
  apply hd _ hl X.toFinset
  rw [Separation,← Finset.coe_nonempty,← Finset.coe_nonempty,binarySpan,binarySpan,hc,coe_toFinset]
  exact ⟨hx,hy,he,fun h ↦ ⟨(hb h).1.trans_eq h1,(hb h).2.trans_eq h2⟩⟩

private theorem signedDecomposition_aux_simpleRank (hg : M.E = univ) (hr : Represents (modTwo A) M)
    (hi : Function.Injective (modTwo A).col) (hz : ∀ i, (modTwo A).col i ≠ 0)
    (X : Set (Fin n)) (hx : 2 ≤ X.ncard) : 2 ≤ BinaryMatroids.rank M X := by
  obtain ⟨i,j,hi',hj,ne⟩ := (one_lt_ncard_iff X.toFinite).mp hx
  have hp : M.Indep {i,j} := by
    apply (hr _ (by rw [hg]; exact subset_univ _)).mpr
    apply (linearIndepOn_pair_iff _ ne (hz i)).mpr
    intro c
    rcases (show ∀ c : Binary, c = 0 ∨ c = 1 by decide) c with e|e
    · simpa [e] using (hz j).symm
    simpa [e] using (show (modTwo A).col i ≠ (modTwo A).col j from fun h ↦ ne (hi h))
  have he := indep_iff_rank.mp hp
  rw [ncard_pair ne] at he
  exact he.ge.trans (rank_mono M (insert_subset hi' (singleton_subset_iff.mpr hj)))

private theorem signedDecomposition_aux_three (hd : CompleteBelow A 3) (hg : M.E = univ) (hr : Represents (modTwo A) M)
    (hi : Function.Injective (modTwo A).col) (hz : ∀ i, (modTwo A).col i ≠ 0) :
    KConnected 3 M := by
  rintro k hk X ⟨_,hx,hy,hc⟩
  apply signedDecomposition_aux_noSplit hd hg hr (hc.trans hk) ((ncard_pos X.toFinite).mp (by omega))
    ((ncard_pos (M.E \ X).toFinite).mp (by omega))
  intro hn
  exact ⟨lt_of_lt_of_le (by omega) (signedDecomposition_aux_simpleRank hg hr hi hz X (by omega)),
    lt_of_lt_of_le (by omega) (signedDecomposition_aux_simpleRank hg hr hi hz _ (by omega))⟩

open private SporadicMatroids.small_indep from GroupOptimization.Matroid.R10R12 in
private theorem signedDecomposition_aux_exception (ht : TotallyUnimodular A) (hg : M.E = univ)
    (hr : Represents (modTwo A) M) (h : Decomposition.IsR10Copy M) : signedDecomposition_aux_tiny A := by
  obtain ⟨R,l,hR,rfl⟩ := h
  have hm := BinaryMatroids.exceptionalModels.2.2.1 R hR
  have hrank : BinaryMatroids.rank (R.mapEmbedding l) (l '' R.E) = BinaryMatroids.rank R R.E :=
    congrArg ENat.toNat (R.eRk_map l.injective.injOn Subset.rfl)
  have hq : Represents (overQ A) (R.mapEmbedding l) := (BinaryMatroids.tuReduction _ A ht _).mpr hr
  constructor
  · rw [rank_eq_finrank_span_cols,← image_univ,← hg,← rank_columns hq Subset.rfl,
      Matroid.mapEmbedding_ground_eq,hrank,hm.2.1]
  intro X hX
  have hXE : (X : Set (Fin n)) ⊆ (R.mapEmbedding l).E := by rw [hg]; exact subset_univ _
  apply hX.2.1
  apply (hr _ hXE).mp
  rw [Matroid.mapEmbedding_ground_eq] at hXE
  obtain ⟨U,hU,hu⟩ := subset_image_iff.mp hXE
  have hn : U.ncard = 3 := by
    rw [← l.injective.injOn.ncard_image (s := U),hu,ncard_coe_finset,hX.1]
  rw [← hu]
  apply (Matroid.map_image_indep_iff hU).mpr
  by_contra hni
  obtain ⟨C,hCU,hC⟩ := ((Matroid.not_indep_iff hU).mp hni).exists_isCircuit_subset
  have hc := ncard_le_ncard hCU
  have hnt := hm.2.2.2.1 C hC
  exact hC.dep.not_indep (SporadicMatroids.small_indep hm.2.2.1 (by simp [hR.1]) hC.subset_ground (by omega))

private theorem signedDecomposition_aux_excludeR12 (dec : Decomposition.R12MinorTheorem)
    (hd : CompleteBelow A 3) (hg : M.E = univ) (hr : Represents (modTwo A) M)
    (reg : Regular M) (hc : KConnected 3 M) (hn : ¬ Graphic M) (hn' : ¬ Cographic M) :
    Decomposition.IsR10Copy M := by
  by_contra h
  obtain ⟨R,l,hR,hmin⟩ := dec _ M reg hc hn hn' h
  obtain ⟨X,hX,_,_,htrace⟩ := SporadicMatroids.main.2 _ M R l reg hc hR hmin
  have hm : TriangleSums.IsVirtualSeparatorFamily M ∅ := ⟨by simp,fun _ h ↦ h.elim⟩
  have he : TriangleSums.ExtendsR12Partition M l X := by
    constructor
    · rw [← htrace]
      exact inter_subset_left
    rintro _ ⟨j,hj,rfl⟩
    have hh : l j ∈ (R.mapEmbedding l).E := ⟨j,hR.1.symm ▸ mem_univ _,rfl⟩
    refine ⟨hmin.subset hh,fun hx ↦ ?_⟩
    have ht : l j ∈ l '' BinaryMatroids.a12 := htrace ▸ mem_inter hx hh
    obtain ⟨i,hi,hij⟩ := ht
    exact hj (l.injective hij ▸ hi)
  obtain ⟨Y,_,hv,_,hy,hz,hry,hrz⟩ := (TriangleSums.main.2 _ M ∅ reg hm).2.2 R l hR hmin X hX he
  exact signedDecomposition_aux_noSplit hd hg hr (by omega : connectivity M Y < 3)
    ((ncard_pos Y.toFinite).mp (by omega)) ((ncard_pos (M.E \ Y).toFinite).mp (by omega))
    (fun _ ↦ ⟨by omega,by omega⟩)

end


section

open Set Resign
open BinaryMatroids (Represents Regular)
open GraphicMatroids (Graphic Cographic)

/-- The exceptional-minor theorem and the standard representations
of the cycle and cocycle matroids. -/
private def signedDecomposition_aux_structureTheorem :=
  Decomposition.R12MinorTheorem ∧
  ∀ {r s n} (B : Mat ℤ r s) (M : Matroid (Fin n)) (l : (Fin r ⊕ Fin s) ≃ Fin n),
    TotallyUnimodular B → (M.mapEquiv l.symm).E = univ →
    Represents ((1 : Mat ℚ r r).fromCols (overQ B)) (M.mapEquiv l.symm) →
    (Graphic M → TreePaths.Realizable B) ∧ (Cographic M → TreePaths.Realizable Bᵀ)

variable {M : Matroid (Fin n)} {A : Mat ℤ p n}

private theorem signedDecomposition_aux_sameMatroid {r : ℕ} {B : Mat ℤ r n} (hr : Represents (modTwo A) M)
    (h : Agrees A B) : Represents (modTwo B) M := by
  intro X hx
  rw [hr X hx]
  let J : X → Fin n := Subtype.val
  let W := (1 : Mat Binary n n).submatrix id J
  have he (x : X → Binary) :
      ((modTwo A).submatrix id J) *ᵥ x = 0 ↔ ((modTwo B).submatrix id J) *ᵥ x = 0 := by
    have e := h (W *ᵥ x)
    rw [mulVec_mulVec,mulVec_mulVec,show modTwo A * W = _ from
      mul_submatrix_one (Equiv.refl _) J (modTwo A),show modTwo B * W = _ from
      mul_submatrix_one (Equiv.refl _) J (modTwo B)] at e
    exact e
  change LinearIndependent Binary ((modTwo A).submatrix id J).col ↔
    LinearIndependent Binary ((modTwo B).submatrix id J).col
  rw [← mulVec_injective_iff,← mulVec_injective_iff]
  change Function.Injective ((modTwo A).submatrix id J).mulVecLin ↔
    Function.Injective ((modTwo B).submatrix id J).mulVecLin
  rw [← LinearMap.ker_eq_bot,← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot',LinearMap.ker_eq_bot']
  exact forall_congr' fun x ↦ imp_congr_left (he x)

private theorem signedDecomposition_aux_graphicMatroid {H : Graph v n} (hg : M.E = univ)
    (hr : Represents (modTwo A) M) (h : ∀ x, modTwo A *ᵥ x = 0 ↔ Kernel (.graphic v H) x) :
    Graphic M := by
  refine ⟨v,n,H,M,Function.Embedding.refl _,⟨hg,signedDecomposition_aux_sameMatroid (B := H.incidence) hr h⟩,?_⟩
  apply Matroid.ext_indep
  · simp
  intro X _
  rw [Matroid.mapEmbedding_indep_iff]
  exact and_iff_left (fun i _ ↦ ⟨i,rfl⟩)

private theorem signedDecomposition_aux_standardRep (ht : TotallyUnimodular A) (hg : M.E = univ)
    (hr : Represents (modTwo A) M) :
    (M.mapEquiv (signedDecomposition_aux_labels A).symm).E = univ ∧
    Represents ((1 : Mat ℚ (overQ A).rank (overQ A).rank).fromCols (overQ (signedDecomposition_aux_block A)))
      (M.mapEquiv (signedDecomposition_aux_labels A).symm) := by
  have hb := (indices_basis A).tu ht
  have hr' := signedDecomposition_aux_sameMatroid (B := (indices_basis A).table) hr (signedDecomposition_aux_tableMV ht)
  have hq : Represents (overQ (indices_basis A).table) M :=
    (BinaryMatroids.tuReduction _ _ hb M).mpr hr'
  have e : (overQ (indices_basis A).table).submatrix id (signedDecomposition_aux_labels A) =
      (1 : Mat ℚ (overQ A).rank (overQ A).rank).fromCols (overQ (signedDecomposition_aux_block A)) := by
    ext i (j|j)
    · change ((indices_basis A).table.submatrix id (indices A) i j : ℚ) =
        (1 : Mat ℚ (overQ A).rank (overQ A).rank) i j
      rw [signedDecomposition_aux_tableBasis ht]
      simp [Matrix.one_apply]
    rfl
  constructor
  · rw [Matroid.mapEquiv_ground_eq,hg,image_univ,(signedDecomposition_aux_labels A).symm.surjective.range_eq]
  rw [← e]
  intro X _
  rw [Matroid.mapEquiv_indep_iff,Equiv.symm_symm,hq _ (by rw [hg]; exact subset_univ _)]
  exact (linearIndepOn_equiv (signedDecomposition_aux_labels A)).symm

private theorem signedDecomposition_aux_criteriaProof (dec : signedDecomposition_aux_structureTheorem) : signedDecomposition_aux_criteria := by
  intro p n A ht hd hi _ hz hn
  obtain ⟨M,⟨hg,hr⟩,_⟩ := BinaryMatroids.exists_column_matroid (modTwo A) univ
  obtain ⟨hE,hB⟩ := signedDecomposition_aux_standardRep ht hg hr
  obtain ⟨graphic,cographic⟩ := dec.2 _ M (signedDecomposition_aux_labels A) (signedDecomposition_aux_blockTU ht) hE hB
  have hng : ¬ Graphic M := fun h ↦ hn (graphic h)
  constructor
  · rintro ⟨_,H,hH⟩
    exact hng (signedDecomposition_aux_graphicMatroid (H := H) hg hr hH)
  intro hnc
  have reg : Regular M := ⟨p,A,ht,(BinaryMatroids.tuReduction _ A ht M).mpr hr⟩
  exact signedDecomposition_aux_exception ht hg hr (signedDecomposition_aux_excludeR12 dec.1 hd hg hr reg (signedDecomposition_aux_three hd hg hr hi hz) hng
    (fun h ↦ hnc (cographic h)))

end


section

open private TableauRep standard_dual network_of_graphic from GroupOptimization.Matroid.SeymourDecomp
open GraphicMatroids (graphic_mapEmbedding_iff)

private theorem signedDecomposition_aux_structureProof : signedDecomposition_aux_structureTheorem := by
  refine ⟨Decomposition.main.1,?_⟩
  intro r s n B M l ht hE hB
  let P := M.mapEquiv l.symm
  have hP : TableauRep B P := ⟨hE,hB⟩
  constructor
  · intro hg
    have h := (graphic_mapEmbedding_iff M l.symm.toEmbedding).mpr hg
    obtain ⟨T,G,hT,he⟩ := network_of_graphic B P ht hP h
    exact ⟨T,G,hT,he.symm⟩
  intro hc
  obtain ⟨Q,⟨hQ,hq⟩,_⟩ := BinaryMatroids.exists_column_matroid
    ((1 : Mat ℚ s s).fromCols (overQ Bᵀ)) Set.univ
  have hdual : P.dual.mapEquiv (Equiv.sumComm _ _) = Q :=
    standard_dual hP.1 hP.2 hQ hq
  have g : GraphicMatroids.Graphic P.dual := by
    have eq : P.dual = M.dual.mapEquiv l.symm := by
      simp only [P,Matroid.mapEquiv,Matroid.mapEmbedding,Matroid.map_dual]
    rw [eq]
    exact (graphic_mapEmbedding_iff M.dual l.symm.toEmbedding).mpr hc
  have g' : GraphicMatroids.Graphic Q := by
    rw [← hdual]
    exact (graphic_mapEmbedding_iff _ (Equiv.sumComm _ _).toEmbedding).mpr g
  obtain ⟨T,G,hT,he⟩ := network_of_graphic Bᵀ Q ht.transpose ⟨hQ,hq⟩ g'
  exact ⟨T,G,hT,he.symm⟩

end

private theorem signedDecomposition_aux_spliceProof : signedDecomposition_aux_splice := by
  intro Ω D src N b k S P seed _ ht hp bin
  let L (i) := signedDecomposition_aux_layoutOf (P i) (bin i).toPlacement
  refine ⟨_,_,fun i ↦ signedDecomposition_aux_joined (L i),?_,fun i ↦ signedDecomposition_aux_wire (L i)⟩
  exact signedDecomposition_aux_compute seed (signedDecomposition_aux_pair ht hp) fun _ h ↦ signedDecomposition_aux_joinRun
    (P := P) (fun i ↦ (bin i).toPlacement) h.fst h.snd

/-- Interface of the piece realizations of Appendix B, before signing.
Their input is the tree returned by the three separation stages. -/
private def signedDecomposition_aux_realization :=
  ∃ C : ℕ, ∀ {Ω : Type} {D : Ω → ℕ} {src : Ω → Value} {N b k : Ω → ℕ}
    (S : ∀ i, SignedTree (N i) (b i) (k i)),
    signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true) →
    signedDecomposition_aux_run D src (fun i ↦ .idx (N i)) →
    signedDecomposition_aux_run D src (fun i ↦ (S i).encode) →
    (∀ i, BinaryTree (S i)) → (∀ i, signedDecomposition_aux_terminal (S i)) →
    ∃ (c l : Ω → ℕ) (T : ∀ i, SignedTree (N i) (c i) (l i)),
      signedDecomposition_aux_run D src (fun i ↦ (T i).encode) ∧
      ∀ i, c i ≤ C * b i ∧ (∑ u, (T i).cols u) ≤ C * (∑ u, (S i).cols u) ∧
        signedDecomposition_aux_forms (T i) ∧ BinaryTree (T i) ∧
        ∀ z, BinaryProjection (T i) z ↔ BinaryProjection (S i) z


private theorem signedDecomposition_aux_realize (h : signedDecomposition_aux_classify ∧ signedDecomposition_aux_splice) : signedDecomposition_aux_realization := by
  refine ⟨5,?_⟩
  intro Ω D src N b k S seed hn ht bin term
  obtain ⟨P,hp⟩ := signedDecomposition_aux_allPieces h.1 seed hn ht bin term
  obtain ⟨c,l,U,hu,hw⟩ := h.2 S P seed hn ht hp bin
  refine ⟨c,l,U,hu,fun i ↦ ?_⟩
  obtain ⟨W⟩ := hw i
  exact ⟨(signedDecomposition_aux_wiringSize W).1,(signedDecomposition_aux_wiringSize W).2,W.forms,signedDecomposition_aux_wiringBinary W (bin i),signedDecomposition_aux_glue W⟩

private def signedDecomposition_aux_result (C : ℕ) (I : Input) (out : Value) :=
  ∃ (b k : ℕ) (T : SignedTree I.n b k), out = T.encode ∧ b ≤ C*I.n ∧
    (∑ u, T.cols u) ≤ C*I.n ∧ T.Valid ∧
    (∀ z, I.A *ᵥ z = 0 ↔ T.Matched z) ∧
    (∀ z, realMat I.A *ᵥ z = 0 ↔ T.Matched z)

private theorem signedDecomposition_aux_nonzero (realize : signedDecomposition_aux_realization) :
    ∃ (C : ℕ) (out : Active → Value),
      signedDecomposition_aux_run (fun i ↦ signedDecomposition_aux_dim i.val)
        (fun i ↦ .pair (Seed.seed false) (signedDecomposition_aux_src i.val)) out ∧
      ∀ i, signedDecomposition_aux_result C i.val (out i) := by
  let E := signedDecomposition_aux_env.on signedDecomposition_aux_present
  let D (i : Active) := signedDecomposition_aux_dim i.val
  let src (i : Active) := Value.pair (Seed.seed false) (signedDecomposition_aux_src i.val)
  have base : Seed.SP E (fun i ↦ signedDecomposition_aux_src i.val) := Seed.Run.arg E
  have ha : signedDecomposition_aux_run D src (fun i ↦ .integerMatrix i.val.A) :=
    Seed.Integral.discrete (E := E) (fun _ ↦ rfl) base.snd
  have hn : signedDecomposition_aux_run D src (fun i ↦ .idx i.val.n) :=
    Seed.Integral.discrete (E := E) (fun _ ↦ rfl) base.fst
  obtain ⟨q,d,e,C,h⟩ := binaryDecomposition
  obtain ⟨out,hr,spec⟩ := signedDecomposition_aux_call (signedDecomposition_aux_pair hn ha) (Small.base (N := D))
    (fun i ↦ h _ _ i.val.A i.val.pos i.val.tu)
  choose b k S eq hb hs _ bin pieces hp using spec
  rw [funext eq] at hr
  obtain ⟨L,realize⟩ := realize
  obtain ⟨c,l,T,ht,hT⟩ := realize S signedDecomposition_aux_startup hn hr bin pieces
  have ord := fun i ↦ signedDecomposition_aux_orderedTree (hT i).2.2.2.1 (hT i).2.2.1
  have horder : signedDecomposition_aux_run D src (fun i ↦ (signedDecomposition_aux_order (T i)).encode) :=
    signedDecomposition_aux_compute signedDecomposition_aux_startup ht fun _ h ↦ signedDecomposition_aux_orderProgram h
  obtain ⟨U,hu,hU⟩ := signedDecomposition_aux_signRun signedDecomposition_aux_startup hn ha horder (fun i ↦ i.val.tu)
    (fun i ↦ (ord i).1) (fun i ↦ (ord i).2.1)
    (fun i z ↦ ((ord i).2.2 z).trans (((hT i).2.2.2.2 z).trans (hp i z)))
  refine ⟨L*C,fun i ↦ (U i).encode,hu,fun i ↦
    ⟨c i,l i,U i,rfl,?_,?_,(hU i).2⟩⟩
  · rw [Nat.mul_assoc]
    exact (hT i).1.trans (Nat.mul_le_mul_left L (hb i))
  rw [(hU i).1,Nat.mul_assoc]
  exact (hT i).2.1.trans (Nat.mul_le_mul_left L (hs i))

private theorem signedDecomposition_aux_assemble (realize : signedDecomposition_aux_realization) :
    ∃ (C : ℕ) (out : Input → Value), signedDecomposition_aux_run signedDecomposition_aux_dim signedDecomposition_aux_src out ∧
      ∀ i, signedDecomposition_aux_result C i (out i) := by
  obtain ⟨C,yes,hy,ok⟩ := signedDecomposition_aux_nonzero realize
  let out (I : Input) := if h : signedDecomposition_aux_present I then yes ⟨I,h⟩ else (signedDecomposition_aux_single I.A).encode
  refine ⟨C+1,out,?_,?_⟩
  · let E := signedDecomposition_aux_env
    let J (u : Input) : Resign.Task :=
      ⟨u.n,u.p,u.p,u.A,u.A,u.tu,u.tu,fun _ ↦ Iff.rfl⟩
    have h : Seed.SP E signedDecomposition_aux_src := Seed.Run.arg E
    obtain ⟨_,test⟩ := Seed.Integral.discrete (E := E) (fun _ ↦ rfl)
      (Resign.Task.test (J := J) (h.fst.both (h.snd.both h.snd)))
    obtain ⟨_,boot⟩ := signedDecomposition_aux_boot
    have run : signedDecomposition_aux_run signedDecomposition_aux_dim (fun i ↦ .pair (Seed.seed false) (signedDecomposition_aux_src i)) out := by
      refine Seed.Integral.split (E := E) (a := out) (C := signedDecomposition_aux_present) test ?_ ?_
      · have eq (i : Active) : out i.val = yes i := dite_eq_left i.property
        simp_rw [eq]
        exact hy
      let F := E.on (fun I ↦ ¬ signedDecomposition_aux_present I)
      have a : Seed.SP F (fun i ↦ signedDecomposition_aux_src i.val) := Seed.Run.arg F
      exact Seed.Integral.discrete (E := F) (fun _ ↦ rfl)
        ((signedDecomposition_aux_singleProgram a.fst a.snd).congr fun i ↦ by simp only [out,dite_eq_right i.2])
    obtain ⟨_,hr⟩ := run
    exact ⟨_,boot.comp hr⟩
  intro i
  unfold out
  split
  · rename_i h
    obtain ⟨b,k,S,he,hb,hs,hv⟩ := ok ⟨i,h⟩
    have le := Nat.mul_le_mul_right i.n (Nat.le_succ C)
    exact ⟨b,k,S,he,hb.trans le,hs.trans le,hv⟩
  rename_i h
  have hz : i.A = 0 := Matrix.ext fun r c ↦ by
    by_contra hn
    exact h ⟨r,c,hn⟩
  have le : i.n ≤ (C+1)*i.n := Nat.le_mul_of_pos_left _ (Nat.succ_pos C)
  refine ⟨1,0,signedDecomposition_aux_single i.A,rfl,i.pos.trans le,?_,
    signedDecomposition_aux_singleValid i.tu ?_,fun z ↦ ?_,fun z ↦ signedDecomposition_aux_singleKernel i.A z⟩
  · simpa [signedDecomposition_aux_single] using le
  · simp [overQ,hz]
  simpa only [Traces.cast_int] using signedDecomposition_aux_singleKernel i.A z

/-- Theorem 5.1 (Signed decomposition).
For a TU matrix with at least one column, construct in deterministic polynomial bit time a tree of
circulation, tension and rank-at-most-five TU kernels with linearly many nodes and occurrences.
Its matched vectors project exactly to the integer and real kernels. -/
theorem signedDecomposition :
    ∃ (code : ICode) (c d C : ℕ), ∀ (p N : ℕ) (T : Mat ℤ p N), 1 ≤ N →
      TotallyUnimodular T → ∃ (b k : ℕ) (tree : SignedTree N b k) (t : Cost),
        -- The separate column count preserves N even when the matrix has no rows.
        IExec code (.pair (.idx N) (.integerMatrix T)) t tree.encode ∧
        -- TU entries are 0 or ±1. Polynomial time and width give polynomial bit cost here.
        t.calls = 0 ∧ t.time ≤ (p + N + 2)^c ∧ t.bits ≤ (p + N + 2)^d ∧
        b ≤ C * N ∧ (∑ u, tree.cols u) ≤ C * N ∧ tree.Valid ∧
        (∀ z, T *ᵥ z = 0 ↔ tree.Matched z) ∧
        (∀ z, realMat T *ᵥ z = 0 ↔ tree.Matched z) := by
  suffices h : signedDecomposition_aux_simpleTest by
    obtain ⟨C,out,⟨q,t,he,ht,hb⟩,ok⟩ := signedDecomposition_aux_assemble (signedDecomposition_aux_realize ⟨signedDecomposition_aux_classifyProof h,signedDecomposition_aux_spliceProof⟩)
    obtain ⟨c,hc⟩ := ht.bound
    obtain ⟨d,hd⟩ := Time.bound hb
    refine ⟨q,c,d,C,?_⟩
    intro p N T hn hu
    let I : Input := ⟨p,N,T,hn,hu⟩
    obtain ⟨b,k,S,eq,spec⟩ := ok I
    exact ⟨b,k,S,t I,eq ▸ he I,(Seed.Integral.noCalls (he I)).1,hc I,hd I,spec⟩
  apply signedDecomposition_aux_simpleTestProof
  exact signedDecomposition_aux_criteriaProof signedDecomposition_aux_structureProof

end GroupConstrainedIP

end GroupOptimization
