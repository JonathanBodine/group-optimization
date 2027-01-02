import GroupOptimization.DeltaModularIP.Shared.Interpolation.Save

/-! # Compatibility of splits and independent row complements on parts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def constant (a : Bits I) (A : Set I) := ∀ x ∈ A, ∀ y ∈ A, a x = a y

def active (f : J → Bits I) (i : J) (A : Set I) := ¬ constant (f i) A

def four (f : J → Bits I) (i j : J) (A : Set I) :=
  ∀ a b : ZMod 2, ∃ x ∈ A, f i x = a ∧ f j x = b

def compatible (f : J → Bits I) (R : Set J) (A : Set I) :=
  ∀ i ∈ R, ∀ j ∈ R, ¬ four f i j A

def flips (f g : J → Bits I) (R : Set J) (P : Set (Set I)) :=
  ∀ i ∈ R, ∀ A ∈ P, constant (f i - g i) A

def fits (f : J → Bits I) (R : Set J) (P : Set (Set I)) :=
  ∃ g, flips f g R P ∧ compatible g R (⋃₀ P)

def localFit (f : J → Bits I) (R : Set J) (P : Set (Set I)) :=
  ∀ S ⊆ R, S.ncard ≤ 4 → fits f S P

def parts (P : Set (Set I)) := P.Pairwise Disjoint

def twice (f : J → Bits I) (R : Set J) (P : Set (Set I)) :=
  ∀ i ∈ R, ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P,
    active f i A → active f i B → active f i C → A = B ∨ A = C ∨ B = C

def group (f : J → Bits I) (R : Set J) (A B : Set I) :=
  {i ∈ R | active f i A ∧ active f i B}

def separated (f : J → Bits I) (A B : Set I) (i j : J) :=
  ¬constant (f i - f j) A ∧ ¬constant (f i - f j) B

def linked (f : J → Bits I) (R : Set J) (A B : Set I) :=
  ∃ u : Fin 3 → J, (∀ a, u a ∈ group f R A B) ∧ Pairwise (fun a b ↦ separated f A B (u a) (u b))

def distinguish (f : J → Bits I) (R : Set J) (x y : I) :=
  ∃ i ∈ R, f i x ≠ f i y

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Bounded tests for shared rows and incident groups -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def large (f : J → Bits I) (U : Set J) (i : J) (A : Set I) :=
  active f i A ∧ ∀ j ∈ U, ¬constant (f i - f j) A

def special (f : J → Bits I) (R : Set J) (K : Set I) (A B : Set I) (x : I) :=
  ∃ y ∈ K ∩ A, ¬distinguish f (group f R A B) x y

def testRows (f : J → Bits I) (R : Set J) (P : Set (Set I)) (U : Set J) :=
  ∀ A ∈ P, ∀ B ∈ P, ∀ i ∈ R, large f U i A → large f U i B → linked f R A B

def testCols (f : J → Bits I) (R : Set J) (P : Set (Set I)) (K : Set I) :=
  ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → A ≠ C → B ≠ C →
    ∀ x ∈ A, special f R K A B x ∨ special f R K A C x

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Small sets of tests for rows and columns -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations
open scoped Classical

/-- The ends of one distinguished pair suffice, since a point distinguished
from both ends would give a distinguished triple. -/
theorem twoTests :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair in
    ∀ {I : Type} [Fintype I] (A : Set I) (d : I → I → Prop), (∀ i j, d i j → d j i) →
      (∀ i ∈ A, ¬d i i) → (¬∃ u : Fin 3 → I, (∀ a, u a ∈ A) ∧ Pairwise (fun a b ↦ d (u a) (u b))) →
      ∃ B ⊆ A, B.ncard ≤ 2 ∧ ∀ x ∈ A, ∃ y ∈ B, ¬d x y := by
  intro I _ A d sym _ no
  by_cases pair : ∃ x ∈ A, ∃ y ∈ A, d x y
  · obtain ⟨x,hx,y,hy,xy⟩ := pair
    refine ⟨{x,y},Set.insert_subset hx (Set.singleton_subset_iff.mpr hy),
      (Set.ncard_insert_le _ _).trans (by simp),?_⟩
    intro z hz
    by_cases zx : d z x
    · by_cases zy : d z y
      · exfalso
        refine no ⟨![x,y,z],?_,?_⟩
        · intro a
          fin_cases a <;> first | exact hx | exact hy | exact hz
        intro a b ne
        fin_cases a <;> fin_cases b <;>
          first | exact (ne rfl).elim | exact xy | exact sym _ _ xy | exact zx |
            exact sym _ _ zx | exact zy | exact sym _ _ zy
      exact ⟨y,by simp,zy⟩
    exact ⟨x,by simp,zx⟩
  rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨∅,Set.Subset.rfl,by simp,by simp⟩
  exact ⟨{x},Set.singleton_subset_iff.mpr hx,by simp,
    fun z hz ↦ ⟨x,rfl,fun h ↦ pair ⟨z,hz,x,hx,h⟩⟩⟩

private theorem gather {I J : Type} [Fintype I] [Fintype J] (A : Set I)
    (test : I → Set J → Prop)
    (pick : ∀ i ∈ A, ∃ F : Set J, F.ncard ≤ 2 ∧ test i F) :
    ∃ U : Set J, U.ncard ≤ 2 * A.ncard ∧ ∀ i ∈ A, ∃ F ⊆ U, test i F := by
  choose! F small works using pick
  exact ⟨⋃ i ∈ A, F i,(Interpolation.unionBound A F 2 small).trans_eq (Nat.mul_comm ..),
    fun i hi ↦ ⟨F i,Set.subset_iUnion₂_of_subset i hi Set.Subset.rfl,works i hi⟩⟩

private theorem sep_symm {I J : Type} (f : J → Bits I) (A B : Set I)
    (i j : J) (h : separated f A B i j) : separated f A B j i := by
  have rev (S : Set I) (hc : constant (f j - f i) S) : constant (f i - f j) S := by
    rw [← neg_sub]
    exact fun x hx y hy ↦ congrArg Neg.neg (hc x hx y hy)
  exact ⟨fun c ↦ h.1 (rev A c),fun c ↦ h.2 (rev B c)⟩

/-- On an unlinked pair, store at most two rows against which every
shared row fails separation on at least one side. -/
theorem pickRows :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (P : Set (Set I)),
      ∃ U : Set J, U.ncard ≤ 2 * P.ncard^2 ∧ testRows f R P U := by
  intro I J _ _ f R P
  let test (t : Set I × Set I) (F : Set J) :=
    ¬linked f R t.1 t.2 → ∀ i ∈ group f R t.1 t.2, ∃ j ∈ F, ¬separated f t.1 t.2 i j
  have pick : ∀ t ∈ P ×ˢ P, ∃ F : Set J, F.ncard ≤ 2 ∧ test t F := by
    rintro ⟨A,B⟩ _
    by_cases h : linked f R A B
    · exact ⟨∅,by simp,fun no ↦ (no h).elim⟩
    obtain ⟨F,_,small,hit⟩ := twoTests (group f R A B) (separated f A B)
      (sep_symm f A B) (fun i _ sep ↦ sep.1 (by rw [sub_self]; exact fun _ _ _ _ ↦ rfl)) h
    exact ⟨F,small,fun _ ↦ hit⟩
  obtain ⟨U,small,cover⟩ := gather _ test pick
  refine ⟨U,by simpa [Set.ncard_prod,pow_two] using small,?_⟩
  intro A ha B hb i hi la lb
  by_contra no
  obtain ⟨F,sub,hit⟩ := cover (A,B) ⟨ha,hb⟩
  obtain ⟨j,hj,fail⟩ := hit no i ⟨hi,la.1,lb.1⟩
  exact fail ⟨la.2 j (sub hj),lb.2 j (sub hj)⟩

private theorem dist_symm {I J : Type} {f : J → Bits I} {S : Set J} {x y : I}
    (h : distinguish f S x y) : distinguish f S y x := by
  obtain ⟨i,hi,ne⟩ := h
  exact ⟨i,hi,ne.symm⟩

/-- Apply the two-test bound to simultaneous distinction by the two
incident groups of each ordered triple of distinct parts. -/
theorem pickCols_of_incident (inc : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (P : Set (Set I)),
      twice f R P → localFit f R P → ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → A ≠ C → B ≠ C →
      ∀ u : Fin 3 → I, (∀ a, u a ∈ A) →
      Pairwise (fun a b ↦ distinguish f (group f R A B) (u a) (u b)) →
      ¬Pairwise (fun a b ↦ distinguish f (group f R A C) (u a) (u b)))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (P : Set (Set I)),
      twice f R P → localFit f R P →
      ∃ K : Set I, K.ncard ≤ 2 * P.ncard^3 ∧ testCols f R P K := by
  intro I J _ _ f R P tw fit
  let test (t : Set I × Set I × Set I) (F : Set I) :=
    t.1 ≠ t.2.1 → t.1 ≠ t.2.2 → t.2.1 ≠ t.2.2 → ∀ x ∈ t.1,
      special f R F t.1 t.2.1 x ∨ special f R F t.1 t.2.2 x
  have pick : ∀ t ∈ P ×ˢ P ×ˢ P, ∃ F : Set I, F.ncard ≤ 2 ∧ test t F := by
    rintro ⟨A,B,C⟩ ⟨ha,hb,hc⟩
    by_cases good : A ≠ B ∧ A ≠ C ∧ B ≠ C
    · let d := fun x y ↦ distinguish f (group f R A B) x y ∧ distinguish f (group f R A C) x y
      have no : ¬∃ u : Fin 3 → I, (∀ a, u a ∈ A) ∧ Pairwise (fun a b ↦ d (u a) (u b)) := by
        rintro ⟨u,mem,pair⟩
        exact inc f R P tw fit A ha B hb C hc good.1 good.2.1 good.2.2 u mem
          (fun _ _ ne ↦ (pair ne).1) (fun _ _ ne ↦ (pair ne).2)
      obtain ⟨F,sub,small,hit⟩ := twoTests A d
        (fun _ _ h ↦ ⟨dist_symm h.1,dist_symm h.2⟩)
        (fun _ _ h ↦ by obtain ⟨_,_,ne⟩ := h.1; exact ne rfl) no
      refine ⟨F,small,?_⟩
      intro _ _ _ x hx
      obtain ⟨y,hy,fail⟩ := hit x hx
      by_cases b : distinguish f (group f R A B) x y
      · exact .inr ⟨y,⟨hy,sub hy⟩,fun c ↦ fail ⟨b,c⟩⟩
      exact .inl ⟨y,⟨hy,sub hy⟩,b⟩
    exact ⟨∅,by simp,fun ab ac bc ↦ (good ⟨ab,ac,bc⟩).elim⟩
  obtain ⟨K,small,cover⟩ := gather _ test pick
  refine ⟨K,by simpa [Set.ncard_prod,pow_succ,Nat.mul_assoc] using small,?_⟩
  intro A ha B hb C hc ab ac bc x hx
  obtain ⟨F,sub,hit⟩ := cover (A,B,C) ⟨ha,hb,hc⟩
  rcases hit ab ac bc x hx with ⟨y,⟨hy,ya⟩,eq⟩|⟨y,⟨hy,ya⟩,eq⟩
  · exact .inl ⟨y,⟨sub hy,ya⟩,eq⟩
  exact .inr ⟨y,⟨sub hy,ya⟩,eq⟩

end GroupOptimization.DeltaModularIP.Shared.Laminar

/-! # Partitioning each part into regions for its incident links -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def tag (f : J → Bits I) (R : Set J) (P : Set (Set I)) (K : Set I) (A : Set I) (x : I) :=
  insert A {B ∈ P | linked f R A B ∧ ¬special f R K A B x}

def zone (f : J → Bits I) (R : Set J) (P : Set (Set I)) (K : Set I) (Q : Set (Set I)) :=
  {x | ∃ A ∈ P, x ∈ A ∧ tag f R P K A x = Q}

def sameCode (f : J → Bits I) (R U : Set J) (P : Set (Set I)) (K : Set I)
    (A : Set I) (x y : I) :=
  tag f R P K A x = tag f R P K A y ∧
    (∀ j ∈ U, f j x = f j y) ∧
    ∀ B ∈ P, ∀ z ∈ K ∩ A,
      (distinguish f (group f R A B) x z ↔ distinguish f (group f R A B) y z)

def varies (f : J → Bits I) (R U : Set J) (P : Set (Set I)) (K : Set I)
    (i : J) (A : Set I) (x : I) :=
  x ∈ A ∧ ∃ y ∈ A, sameCode f R U P K A x y ∧ f i x ≠ f i y

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # The rank cost of a simultaneous merge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def colorBound (n : ℕ) := 1 + n * (2^n * (2^(2*n^2) * 2^(n * (2*n^3))))

def edit (f g : J → Bits I) (R : Set J) (k : ℕ) :=
  finrank (ZMod 2) (rows (f-g) R) ≤ k

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Bounding the rank of corrections by column colors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations PairRepair Module Function
open scoped Classical

namespace ColorsProof

variable {I J : Type} {f : J → Bits I} {P : Set (Set I)} {K : Set I} {U R : Set J}

abbrev Label (P : Set (Set I)) (U : Set J) (K : Set I) :=
  ↥P × Set ↥P × Bits ↥U × Set (↥P × ↥K)

/-- Include all test results, even for test points outside the chosen part. -/
def label (f : J → Bits I) (R U : Set J) (P : Set (Set I)) (K : Set I)
    (A : P) (x : I) : Label P U K :=
  (A,{B | B.val ∈ tag f R P K A.val x},fun j ↦ f j.val x,
    {p | distinguish f (group f R A.val p.1.val) x p.2.val})

theorem read {A B : P} {x y : I}
    (h : label f R U P K A x = label f R U P K B y) :
    A = B ∧ sameCode f R U P K A.val x y := by
  unfold label at h
  obtain ⟨rfl,h⟩ := Prod.mk.inj h
  obtain ⟨tags,h⟩ := Prod.mk.inj h
  obtain ⟨values,tests⟩ := Prod.mk.inj h
  refine ⟨rfl,?_,fun j hj ↦ congrFun values ⟨j,hj⟩,fun C hc z hz ↦
    Set.ext_iff.mp tests (⟨C,hc⟩,⟨z,hz.1⟩)⟩
  ext C
  by_cases hc : C ∈ P
  · exact Set.ext_iff.mp tags ⟨C,hc⟩
  have ne : C ≠ A.val := fun eq ↦ hc (eq.symm ▸ A.property)
  simp [tag,ne,hc]

theorem count [Fintype I] [Fintype J] (small : U.ncard ≤ 2 * P.ncard^2)
    (few : K.ncard ≤ 2 * P.ncard^3) :
    Fintype.card (Option (Label P U K)) ≤ colorBound P.ncard := by
  have size (α : Type) [Fintype α] (S : Set α) : Fintype.card ↥S = S.ncard := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  simp only [Label,Bits,Fintype.card_option,Fintype.card_prod,Fintype.card_set,
    Fintype.card_fun,ZMod.card,size,colorBound]
  rw [Nat.add_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ few))))) _

/-- Every error row is the pullback of a function on the color set. -/
theorem cost [Fintype I] {C : Type} [Fintype C] (q : I → C)
    (z : J → Bits I) (R : Set J)
    (same : ∀ i ∈ R, ∀ x y, q x = q y → z i x = z i y) :
    finrank (ZMod 2) (rows z R) ≤ Fintype.card C := by
  let L := Replication.read (ZMod 2) q
  have sub : rows z R ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    let v : Bits C := fun c ↦ if h : c ∈ Set.range q then z i h.choose else 0
    refine ⟨v,funext fun x ↦ ?_⟩
    change v (q x) = z i x
    have hx := Set.mem_range_self (f := q) x
    rw [show v (q x) = _ from dite_eq_left hx]
    exact same i hi _ _ hx.choose_spec
  exact ((Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le L)).trans_eq
    (finrank_pi (R := ZMod 2))

end ColorsProof

open ColorsProof

theorem byColors :
    open Finset Matrix Binary Cap Saturation in
    open Block in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I) (R U : Set J)
      (P : Set (Set I)) (K : Set I), U.ncard ≤ 2 * P.ncard^2 → K.ncard ≤ 2 * P.ncard^3 →
      (∀ i ∈ R, support (g i) ⊆ ⋃₀ P) →
      (∀ i ∈ R, ∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ A, sameCode f R U P K A x y →
        f i x - g i x = f i y - g i y) →
      edit (fun i ↦ (⋃₀ P).indicator (f i)) g R (colorBound P.ncard) := by
  intro I J _ _ f g R U P K small few inside agree
  have part (x : I) (hx : x ∈ ⋃₀ P) : ∃ A : P, x ∈ A.val := by
    obtain ⟨A,ha,mem⟩ := hx
    exact ⟨⟨A,ha⟩,mem⟩
  let q (x : I) : Option (Label P U K) :=
    if hx : x ∈ ⋃₀ P then some (label f R U P K (part x hx).choose x) else none
  unfold edit
  apply le_trans _ (count small few)
  apply cost q
  intro i hi x y eq
  have off (z) (hz : z ∉ ⋃₀ P) : g i z = 0 :=
    by_contra fun ne ↦ hz (inside i hi ne)
  by_cases hx : x ∈ ⋃₀ P <;> by_cases hy : y ∈ ⋃₀ P
  · simp only [q,dite_eq_left hx,dite_eq_left hy,Option.some.injEq] at eq
    obtain ⟨same,code⟩ := ColorsProof.read eq
    have mem := (part y hy).choose_spec
    rw [← same] at mem
    simp only [Pi.sub_apply,Set.indicator_of_mem hx,Set.indicator_of_mem hy]
    exact agree i hi _ (part x hx).choose.property x (part x hx).choose_spec y mem code
  · simp only [q,dite_eq_left hx,dite_eq_right hy,reduceCtorEq] at eq
  · simp only [q,dite_eq_right hx,dite_eq_left hy,reduceCtorEq] at eq
  simp [hx,hy,off x hx,off y hy]

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Ordered obstructions to approximation by laminar rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def triple (a : Bool) : Bits (Fin 3) := if a then ![0,1,1] else ![1,0,1]

def forbidden (f : J → Bits I) (n : ℕ) :=
  ∃ (u : Fin n → Bool → J) (v : Fin n → Fin 3 → I)
    (T B : Bool → Bits (Fin 3)),
    Injective (uncurry u) ∧ Injective (uncurry v) ∧
    (∀ i a b, f (u i a) (v i b) = T a b + triple a b) ∧
    (∀ i j, i < j → ∀ a b, f (u i a) (v j b) = T a b) ∧
    (∀ i j, i < j → ∀ a b, f (u j a) (v i b) = B a b)

def avoids (f : J → Bits I) (H : ℕ → ℕ) (k : ℕ) :=
  ∀ r ≤ k, ∀ g, edit f g Set.univ r → ¬forbidden g (H r)

structure Sample (f : J → Bits I) (m n : ℕ) where
  row : Fin m → J
  col : Fin n → I
  part : Fin n → Fin n → Prop
  bad : ∀ u : Fin m → Bits (Fin n), (∀ a b c, part b c → u a b = u a c) →
    ∃ a b, ∀ x y : ZMod 2, ∃ l, f (row a) (col l) - u a l = x ∧ f (row b) (col l) - u b l = y

def later (p q : Sample f m n) :=
  (∀ a b, p.row a ≠ q.row b) ∧ (∀ a b, p.col a ≠ q.col b) ∧
    ∀ a b c, q.part b c → f (p.row a) (q.col b) = f (p.row a) (q.col c)

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Small samples certifying failure of compatible complements -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def taken (p : Sample f m n) (R : Set J) (P : Set (Set I)) :=
  (∀ a, p.row a ∈ R) ∧ (∀ b, p.col b ∈ ⋃₀ P) ∧
    ∀ b c, p.part b c → ∃ A ∈ P, p.col b ∈ A ∧ p.col c ∈ A

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Refining parts by sampled rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def child (p : Sample f m n) (A : Set I) (z : Bits (Fin m)) :=
  {x ∈ A | x ∉ Set.range p.col ∧ ∀ i, f (p.row i) x = z i}

def divide (p : Sample f m n) (P : Set (Set I)) :=
  {B | ∃ A ∈ P, ∃ z, B = child p A z ∧ B.Nonempty}

def remove (p : Sample f m n) (R : Set J) := R \ Set.range p.row

def initial (f : J → Bits I) (R : Set J) (P : Set (Set I)) :=
  ∀ A ∈ P, compatible f R A

def restricted (f : J → Bits I) (R : Set J) (P : Set (Set I)) :=
  initial f R P ∧ twice f R P

def refines (f : J → Bits I) (R S : Set J) (P Q : Set (Set I)) :=
  S ⊆ R ∧ ∀ B ∈ Q, (∃ A ∈ P, B ⊆ A) ∧ ∀ i ∈ R \ S, constant (f i) B

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Refinement by the readings of a sample -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations
open scoped Classical

/-- Each surviving column belongs to the child indexed by its readings.
Two children meeting it have the same parent and the same index. -/
theorem division :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I} {m n : ℕ}
      (p : Sample f m n) (P : Set (Set I)), parts P →
      parts (divide p P) ∧ (divide p P).ncard ≤ P.ncard * 2^m ∧
      ⋃₀ divide p P = (⋃₀ P) \ Set.range p.col := by
  intro I J _ _ f m n p P dis
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨A,ha,z,rfl,_⟩ _ ⟨B,hb,w,rfl,_⟩ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have ab : A = B := by_contra fun diff ↦
      Set.disjoint_left.mp (dis ha hb diff) hx.1 hy.1
    have zw : z = w := funext fun i ↦ (hx.2.2 i).symm.trans (hy.2.2 i)
    exact ne (by rw [ab,zw])
  · let F (t : Set I × Bits (Fin m)) := child p t.1 t.2
    have sub : divide p P ⊆ F '' (P ×ˢ Set.univ) := by
      rintro _ ⟨A,ha,z,rfl,_⟩
      exact ⟨(A,z),⟨ha,Set.mem_univ _⟩,rfl⟩
    refine ((Set.ncard_le_ncard sub).trans Set.ncard_image_le).trans_eq ?_
    rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,
      Fintype.card_fin,ZMod.card]
  ext x
  constructor
  · rintro ⟨_,⟨A,ha,z,rfl,_⟩,hx⟩
    exact ⟨Set.mem_sUnion.mpr ⟨A,ha,hx.1⟩,hx.2.1⟩
  rintro ⟨⟨A,ha,hx⟩,out⟩
  let z := fun i ↦ f (p.row i) x
  have hit : x ∈ child p A z := ⟨hx,out,fun _ ↦ rfl⟩
  exact Set.mem_sUnion.mpr ⟨_,⟨A,ha,z,rfl,x,hit⟩,hit⟩

theorem refineStep :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I} {m n : ℕ}
      (p : Sample f m n) (R : Set J) (P : Set (Set I)),
      refines f R (remove p R) P (divide p P) := by
  intro I J _ _ f m n p R P
  refine ⟨Set.sdiff_subset,?_⟩
  rintro _ ⟨A,ha,z,rfl,_⟩
  refine ⟨⟨A,ha,fun _ h ↦ h.1⟩,?_⟩
  intro i hi
  obtain ⟨a,rfl⟩ : i ∈ Set.range p.row := by_contra fun out ↦ hi.2 ⟨hi.1,out⟩
  exact fun x hx y hy ↦ (hx.2.2 a).trans (hy.2.2 a).symm

/-- Any later sample avoids all removed rows and columns. Its columns
from a common part still agree on every earlier sampled row. -/
theorem laterStep :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I} {m n : ℕ}
      (p q : Sample f m n) (R S : Set J) (P Q : Set (Set I)),
      taken p R P → refines f (remove p R) S (divide p P) Q → taken q S Q → later p q := by
  intro I J _ _ f m n p q R S P Q _ ref takeQ
  refine ⟨fun a b eq ↦ (ref.1 (takeQ.1 b)).2 ⟨a,eq⟩,?_,?_⟩
  · intro a b eq
    obtain ⟨B,hb,hx⟩ := Set.mem_sUnion.mp (takeQ.2.1 b)
    obtain ⟨_,⟨A,ha,z,rfl,_⟩,sub⟩ := (ref.2 B hb).1
    exact (sub hx).2.1 ⟨a,eq⟩
  intro a b c h
  obtain ⟨B,hb,hx,hy⟩ := takeQ.2.2 b c h
  obtain ⟨_,⟨A,ha,z,rfl,_⟩,sub⟩ := (ref.2 B hb).1
  exact ((sub hx).2.2 a).trans ((sub hy).2.2 a).symm

end GroupOptimization.DeltaModularIP.Shared.Laminar

/-! # Running either refinement for boundedly many steps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def walk (f : J → Bits I) (R : Set J) (P : Set (Set I)) (m n t : ℕ) :=
  ∃ s : Fin t → Sample f m n, (∀ i, taken (s i) R P) ∧
    ∀ i j, i < j → later (s i) (s j)

structure Stage (f : J → Bits I) (R S : Set J) (P Q : Set (Set I)) (m n t : ℕ) : Prop where
  apart : parts Q
  fine : refines f R S P Q
  size : Q.ncard ≤ P.ncard * (2^m)^t
  rows : (R \ S).ncard ≤ m*t
  cols : ((⋃₀ P) \ (⋃₀ Q)).ncard ≤ n*t

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Finitely many merges under exclusion at rank-dependent lengths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def shrink (P : Set (Set I)) (A B : Set I) := insert (A ∪ B) (P \ {A,B})

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Three independent readings of the kernel of an ordered block system -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def stair (q : Fin n → Bool → Bits I) (v : Fin n → Fin 3 → I) :=
  (∀ i a b, q i a (v i b) = triple a b) ∧ (∀ i j, i < j → ∀ a b, q i a (v j b) = 0)

def equations (q : Fin n → Bool → Bits I) := rows (uncurry q) Set.univ

def window [Fintype I] (q : Fin n → Bool → Bits I) (v : Fin n → Fin 3 → I) :=
  center (dual (equations q)) (Set.range (uncurry v))ᶜ

def nearPins [Fintype I] (f : J → Bits I) (e : ℕ) :=
  ∀ R : Set J, closePairs (Interpolation.parity (rows f R)) e

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Restriction and complementation of compatible splits -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem constant.restrict {a : Bits I} (h : constant a A) (sub : B ⊆ A) : constant a B :=
  fun _ hx _ hy ↦ h _ (sub hx) _ (sub hy)

theorem active.pair (h : active f i A) : ∃ x ∈ A, ∃ y ∈ A, f i x ≠ f i y := by
  unfold active constant at h
  push Not at h
  exact h

theorem active.mono (h : active f i A) (sub : A ⊆ B) : active f i B :=
  fun no ↦ h (no.restrict sub)

theorem compatible.restrict (c : compatible f R A) (sub : S ⊆ R) (inc : B ⊆ A) :
    compatible f S B := by
  intro i hi j hj full
  apply c i (sub hi) j (sub hj)
  intro a b
  obtain ⟨x,hx,h⟩ := full a b
  exact ⟨x,inc hx,h⟩

theorem flips.restrict (c : flips f g R P) (sub : S ⊆ R) (inc : Q ⊆ P) :
    flips f g S Q := fun i hi A ha ↦ c i (sub hi) A (inc ha)

theorem localFit.restrict (c : localFit f R P) (sub : S ⊆ R) (inc : Q ⊆ P) :
    localFit f S Q := by
  intro T ts num
  obtain ⟨g,fg,good⟩ := c T (ts.trans sub) num
  exact ⟨g,fg.restrict Set.Subset.rfl inc,good.restrict Set.Subset.rfl (Set.sUnion_mono inc)⟩

theorem flips.agree (c : flips f g R P) (hi : i ∈ R) (ha : A ∈ P) (hx : x ∈ A) (hy : y ∈ A) :
    f i x = f i y ↔ g i x = g i y := by
  have eq : f i x - g i x = f i y - g i y := c i hi A ha x hx y hy
  constructor
  · intro e
    rw [e] at eq
    exact sub_right_inj.mp eq
  intro e
  rw [e] at eq
  exact sub_left_inj.mp eq

theorem flips.active_iff (c : flips f g R P) (hi : i ∈ R) (ha : A ∈ P) :
    active f i A ↔ active g i A :=
  not_congr (forall_congr' fun _ ↦ forall_congr' fun hx ↦ forall_congr' fun _ ↦
    forall_congr' fun hy ↦ c.agree hi ha hx hy)

theorem flips.compatible_iff (c : flips f g R {A}) :
    compatible f R A ↔ compatible g R A := by
  have step {f g : J → Bits I} (c : flips f g R {A}) (good : compatible f R A) :
      compatible g R A := by
    intro i hi j hj full
    obtain ⟨x,hx,_⟩ := full 0 0
    apply good i hi j hj
    intro a b
    obtain ⟨y,hy,u,v⟩ := full (a - (f i x - g i x)) (b - (f j x - g j x))
    have ei : f i y - g i y = f i x - g i x := c i hi A rfl y hy x hx
    have ej : f j y - g j y = f j x - g j x := c j hj A rfl y hy x hx
    rw [← ei,eq_sub_iff_add_eq] at u
    rw [← ej,eq_sub_iff_add_eq] at v
    exact ⟨y,hy,by rw [← u]; abel,by rw [← v]; abel⟩
  refine ⟨step c,step ?_⟩
  intro i hi X hX x hx y hy
  rw [← neg_sub,Pi.neg_apply,Pi.neg_apply,c i hi X hX x hx y hy]

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Root a compatible split system at a common zero column -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem rootCompatible :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (A : Set I),
      compatible f R A → ∃ g, flips f g R {A} ∧
        (∀ i ∈ R, support (g i) ⊆ A) ∧ Interpolation.laminar g R := by
  intro I J _ _ f R A good
  rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · refine ⟨0,?_,by simp,?_⟩
    · rintro i hi B (rfl : B = ∅) _ h
      exact h.elim
    intro i hi j hj
    exact .inl Set.Subset.rfl
  let g (i) := A.indicator (fun y ↦ f i y - f i x)
  have change : flips f g R {A} := by
    rintro i hi B (rfl : B = A) y hy z hz
    simp [g,hy,hz]
  have inside (i) (y) (hy : y ∈ support (g i)) : y ∈ A :=
    by_contra fun off ↦ hy (Set.indicator_of_notMem off _)
  refine ⟨g,change,fun i _ y hy ↦ inside i y hy,?_⟩
  intro i hi j hj
  by_cases ij : support (g i) ⊆ support (g j)
  · exact .inl ij
  by_cases ji : support (g j) ⊆ support (g i)
  · exact .inr (.inl ji)
  right
  right
  apply Set.disjoint_left.mpr
  intro w wi wj
  obtain ⟨y,yi,yj⟩ := Set.not_subset.mp ij
  obtain ⟨z,zj,zi⟩ := Set.not_subset.mp ji
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have zero (l) : g l x = 0 := by simp [g,hx]
  apply (change.compatible_iff.mp good) i hi j hj
  intro a b
  rcases eq_or_ne a 0 with rfl|ha <;> rcases eq_or_ne b 0 with rfl|hb
  · exact ⟨x,hx,zero i,zero j⟩
  · exact ⟨z,inside j z zj,of_not_not zi,(one _ zj).trans (one b hb).symm⟩
  · exact ⟨y,inside i y yi,(one _ yi).trans (one a ha).symm,of_not_not yj⟩
  exact ⟨w,inside i w wi,(one _ wi).trans (one a ha).symm,(one _ wj).trans (one b hb).symm⟩

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Simultaneous row complements on two linked parts -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations
open scoped Classical

namespace Joint

variable {I J : Type} {A B : Set I} {S R : Set J} {f g h : J → Bits I} {i j : J}

theorem common_offset {x y z : Bits I} (p : constant (x-y) A)
    (q : constant (x-z) A) : constant (y-z) A := by
  intro a ha b hb
  rw [show y-z = (x-z)-(x-y) by abel]
  exact congrArg₂ (· - ·) (q a ha b hb) (p a ha b hb)

/-- At most one of the three witnesses can agree up to complement on
each part, so there is a witness different on both. -/
theorem witness (u : Fin 3 → J)
    (apart : Pairwise (fun a b ↦ separated f A B (u a) (u b))) (i : J) :
    ∃ a, separated f A B i (u a) := by
  have left (a b) (ne : a ≠ b) :
      ¬(constant (f i - f (u a)) A ∧ constant (f i - f (u b)) A) :=
    fun ab ↦ (apart ne).1 (common_offset ab.1 ab.2)
  have right (a b) (ne : a ≠ b) :
      ¬(constant (f i - f (u a)) B ∧ constant (f i - f (u b)) B) :=
    fun ab ↦ (apart ne).2 (common_offset ab.1 ab.2)
  by_contra none
  have either (a) : constant (f i - f (u a)) A ∨ constant (f i - f (u a)) B := by
    by_contra! bad
    exact none ⟨a,bad⟩
  rcases either 0 with l|r
  · have b := (either 1).resolve_left (fun h ↦ left 0 1 (by decide) ⟨l,h⟩)
    have c := (either 2).resolve_left (fun h ↦ left 0 2 (by decide) ⟨l,h⟩)
    exact right 1 2 (by decide) ⟨b,c⟩
  have b := (either 1).resolve_right (fun h ↦ right 0 1 (by decide) ⟨r,h⟩)
  have c := (either 2).resolve_right (fun h ↦ right 0 2 (by decide) ⟨r,h⟩)
  exact left 1 2 (by decide) ⟨b,c⟩

/-- The witness varies on at least one bit class of the given row. -/
theorem split (act : active f j A) (diff : ¬ constant (f i - f j) A) :
    ∃ x ∈ A, ∃ y ∈ A, f i x = f i y ∧ f j x ≠ f j y := by
  by_contra fail
  have eq (x) (hx : x ∈ A) (y) (hy : y ∈ A) (ne : f j x ≠ f j y) :
      (f i - f j) x = (f i - f j) y := by
    have other : f i x ≠ f i y := fun same ↦ fail ⟨x,hx,y,hy,same,ne⟩
    exact (by decide : ∀ a b c d : ZMod 2, a ≠ b → c ≠ d → a-c = b-d) _ _ _ _ other ne
  apply diff
  intro x hx y hy
  by_cases same : f j x = f j y
  · obtain ⟨z,hz,ne⟩ : ∃ z ∈ A, f j x ≠ f j z := by
      by_contra! flat
      exact act (fun a ha b hb ↦ (flat a ha).symm.trans (flat b hb))
    exact (eq x hx z hz ne).trans (eq y hy z hz (same ▸ ne)).symm
  exact eq x hx y hy same

theorem both {x y : I} (hx : x ∈ A) (hy : y ∈ A) (eq : f i x = f i y)
    (ne : f j x ≠ f j y) (ci : constant (f i - g i) A) (cj : constant (f j - g j) A)
    (b : ZMod 2) : ∃ z ∈ A, g i z = g i x ∧ g j z = b := by
  have same := ci x hx y hy
  rw [Pi.sub_apply,Pi.sub_apply,eq,sub_right_inj] at same
  have diff : g j x ≠ g j y := by
    intro h
    have t := cj x hx y hy
    rw [Pi.sub_apply,Pi.sub_apply,h,sub_left_inj] at t
    exact ne t
  rcases (by decide : ∀ a b c : ZMod 2, a ≠ b → a = c ∨ b = c) _ _ b diff with t|t
  · exact ⟨x,hx,rfl,t⟩
  exact ⟨y,hy,same.symm,t⟩

/-- In any compatible local solution the two varying classes have
the same row bit. Otherwise all four pairs occur. -/
theorem forced {x y z w : I}
    (hx : x ∈ A) (hy : y ∈ A) (xy : f i x = f i y) (dx : f j x ≠ f j y)
    (hz : z ∈ B) (hw : w ∈ B) (zw : f i z = f i w) (dz : f j z ≠ f j w)
    (flip : flips f g S {A,B}) (ok : compatible g S (⋃₀ ({A,B} : Set (Set I))))
    (hi : i ∈ S) (hj : j ∈ S) : g i x = g i z := by
  by_contra ne
  apply ok i hi j hj
  intro a b
  rcases (by decide : ∀ a b c : ZMod 2, a ≠ b → a = c ∨ b = c) _ _ a ne with t|t
  · obtain ⟨v,hv,e,l⟩ := both hx hy xy dx (flip i hi A (by simp)) (flip j hj A (by simp)) b
    exact ⟨v,Set.mem_sUnion.mpr ⟨A,by simp,hv⟩,e.trans t,l⟩
  obtain ⟨v,hv,e,l⟩ := both hz hw zw dz (flip i hi B (by simp)) (flip j hj B (by simp)) b
  exact ⟨v,Set.mem_sUnion.mpr ⟨B,by simp,hv⟩,e.trans t,l⟩

theorem agreement (actA : active f j A) (actB : active f j B) (diff : separated f A B i j)
    (fg : flips f g R {A,B}) (cg : compatible g R (⋃₀ ({A,B} : Set (Set I))))
    (ir : i ∈ R) (jr : j ∈ R)
    (fh : flips f h S {A,B}) (ch : compatible h S (⋃₀ ({A,B} : Set (Set I))))
    (is : i ∈ S) (js : j ∈ S) :
    ∃ c, ∀ a ∈ ⋃₀ ({A,B} : Set (Set I)), g i a - h i a = c := by
  obtain ⟨x,hx,y,hy,xy,dx⟩ := split actA diff.1
  obtain ⟨z,hz,w,hw,zw,dz⟩ := split actB diff.2
  have eg := forced hx hy xy dx hz hw zw dz fg cg ir jr
  have eh := forced hx hy xy dx hz hw zw dz fh ch is js
  refine ⟨g i x - h i x,?_⟩
  rw [Set.sUnion_insert,Set.sUnion_singleton]
  rintro a (ha|ha)
  · exact common_offset (fg i ir A (by simp)) (fh i is A (by simp)) a ha x hx
  rw [eg,eh]
  exact common_offset (fg i ir B (by simp)) (fh i is B (by simp)) a ha z hz

end Joint

theorem jointFlips :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (A B : Set I),
      Disjoint A B → linked f R A B → localFit f R {A,B} → fits f R {A,B} := by
  rintro I J _ _ f R A B _ ⟨u,inGroup,apart⟩ loc
  choose t diff using Joint.witness u apart
  let P (i) : Set J := {i,u (t i)}
  have sub (i) (hi : i ∈ R) : P i ⊆ R :=
    Set.insert_subset hi (Set.singleton_subset_iff.mpr (inGroup _).1)
  have small (i) : (P i).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  choose! g flip good using fun i hi ↦ loc (P i) (sub i hi) ((small i).trans (by decide))
  refine ⟨fun i ↦ g i i,fun i hi ↦ flip i hi i (Set.mem_insert _ _),?_⟩
  intro i hi j hj bad
  let S := P i ∪ P j
  have few : S.ncard ≤ 4 := (Set.ncard_union_le _ _).trans (Nat.add_le_add (small i) (small j))
  obtain ⟨h,fh,ch⟩ := loc S (Set.union_subset (sub i hi) (sub j hj)) few
  have agree (k) (hk : k ∈ R) (inc : P k ⊆ S) :=
    Joint.agreement (inGroup (t k)).2.1 (inGroup (t k)).2.2 (diff k)
      (flip k hk) (good k hk) (Set.mem_insert _ _) (by simp [P]) fh ch
      (inc (Set.mem_insert _ _)) (inc (by simp [P]))
  obtain ⟨c,ci⟩ := agree i hi Set.subset_union_left
  obtain ⟨d,dj⟩ := agree j hj Set.subset_union_right
  apply ch i (.inl (Set.mem_insert _ _)) j (.inr (Set.mem_insert _ _))
  intro a b
  obtain ⟨v,hv,l,r⟩ := bad (c+a) (d+b)
  change g i i v = c + a at l
  change g j j v = d + b at r
  have left := ci v hv
  have right := dj v hv
  rw [l,add_sub_assoc,add_eq_left,sub_eq_zero] at left
  rw [r,add_sub_assoc,add_eq_left,sub_eq_zero] at right
  exact ⟨v,hv,left.symm,right.symm⟩

end GroupOptimization.DeltaModularIP.Shared.Laminar

/-! # Two incident groups cannot both distinguish the same triple -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations
open scoped Classical

namespace IncidentProof

variable {I J : Type} {A B C : Set I} {R S T : Set J} {P : Set (Set I)}
    {f g : J → Bits I} {i j : J} {x y z : I}

private theorem eitherBit {a b : ZMod 2} (h : a ≠ b) (t : ZMod 2) :
    a = t ∨ b = t :=
  (by decide : ∀ a b t : ZMod 2, a ≠ b → a = t ∨ b = t) a b t h

private def isolates (f : J → Bits I) (S : Set J) (x y z : I) :=
  ∃ i ∈ S, f i x ≠ f i y ∧ f i y = f i z

private theorem reverse (h : isolates f S x y z) : isolates f S x z y := by
  obtain ⟨i, hi, diff, eq⟩ := h
  exact ⟨i, hi, eq ▸ diff, eq.symm⟩

private theorem isolate_pair (h : distinguish f S x y) (z : I) :
    isolates f S x y z ∨ isolates f S y x z := by
  obtain ⟨i, hi, diff⟩ := h
  rcases eitherBit diff (f i z) with eq | eq
  · exact .inr ⟨i, hi, diff.symm, eq⟩
  exact .inl ⟨i, hi, diff, eq⟩

private theorem common_slot
    (sxy : distinguish f S x y) (sxz : distinguish f S x z) (syz : distinguish f S y z)
    (txy : distinguish f T x y) (txz : distinguish f T x z) (tyz : distinguish f T y z) :
    (isolates f S x y z ∧ isolates f T x y z) ∨
    (isolates f S y x z ∧ isolates f T y x z) ∨
    (isolates f S z x y ∧ isolates f T z x y) := by
  have s₁ := isolate_pair sxy z
  have s₂ := (isolate_pair sxz y).imp_left reverse
  have s₃ := (isolate_pair syz x).imp reverse reverse
  have t₁ := isolate_pair txy z
  have t₂ := (isolate_pair txz y).imp_left reverse
  have t₃ := (isolate_pair tyz x).imp reverse reverse
  tauto

private theorem same (h : flips f g S P) (hi : i ∈ S) (ha : A ∈ P)
    (hx : x ∈ A) (hy : y ∈ A) : g i x = g i y ↔ f i x = f i y := by
  have eq := h i hi A ha x hx y hy
  rw [Pi.sub_apply, Pi.sub_apply] at eq
  constructor
  · intro e
    rw [e] at eq
    exact sub_left_inj.mp eq
  intro e
  rw [e] at eq
  exact sub_right_inj.mp eq

private theorem flipped (h : flips f g S P) (hi : i ∈ S) (ha : A ∈ P) :
    constant (g i) A ↔ constant (f i) A :=
  ⟨fun c x hx y hy ↦ (same h hi ha hx hy).mp (c x hx y hy),
   fun c x hx y hy ↦ (same h hi ha hx hy).mpr (c x hx y hy)⟩

private theorem takes (h : active g i B) (t : ZMod 2) : ∃ b ∈ B, g i b = t := by
  unfold active constant at h
  push Not at h
  obtain ⟨u, hu, v, hv, diff⟩ := h
  rcases eitherBit diff t with eq | eq
  · exact ⟨u, hu, eq⟩
  exact ⟨v, hv, eq⟩

/-- If the second row varies both on a pair and on another part, the
first row must take the same constant on the pair and the part. -/
private theorem forced (ok : compatible g S (⋃₀ P)) (hi : i ∈ S) (hj : j ∈ S)
    (ha : A ∈ P) (hb : B ∈ P) (hy : y ∈ A) (hz : z ∈ A)
    (eq : g i y = g i z) (diff : g j y ≠ g j z)
    (fixed : constant (g i) B) (varies : active g j B) :
    ∀ b ∈ B, g i b = g i y := by
  intro b hit
  by_contra ne
  apply ok i hi j hj
  intro u v
  rcases eitherBit ne u with h | h
  · obtain ⟨c, hc, read⟩ := takes varies v
    exact ⟨c, ⟨B, hb, hc⟩, (fixed c hc b hit).trans h, read⟩
  rcases eitherBit diff v with e | e
  · exact ⟨y, ⟨A, ha, hy⟩, h, e⟩
  exact ⟨z, ⟨A, ha, hz⟩, eq.symm.trans h, e⟩

private theorem conflict [Fintype J] (two : twice f R P) (fit : localFit f R P)
    (ha : A ∈ P) (hb : B ∈ P) (hc : C ∈ P) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (s : isolates f (group f R A B) x y z) (t : isolates f (group f R A C) x y z)
    (d : distinguish f (group f R A B) y z) (e : distinguish f (group f R A C) y z) :
    False := by
  obtain ⟨i, hi, ix, iy⟩ := s
  obtain ⟨j, hj, jx, jy⟩ := t
  obtain ⟨k, hk, kd⟩ := d
  obtain ⟨l, hl, ld⟩ := e
  let S : Set J := {i,j,k,l}
  have sub : S ⊆ R := by
    rintro m (rfl | rfl | rfl | rfl)
    · exact hi.1
    · exact hj.1
    · exact hk.1
    exact hl.1
  have size : S.ncard ≤ 4 := by
    have a := Set.ncard_insert_le i ({j,k,l} : Set J)
    have b := Set.ncard_insert_le j ({k,l} : Set J)
    have c := Set.ncard_insert_le k ({l} : Set J)
    rw [Set.ncard_singleton] at c
    unfold S
    omega
  obtain ⟨g, flip, ok⟩ := fit S sub size
  have si : i ∈ S := by simp [S]
  have sj : j ∈ S := by simp [S]
  have sk : k ∈ S := by simp [S]
  have sl : l ∈ S := by simp [S]
  have fixedI : constant (g i) C := by
    apply (flipped flip si hc).mpr
    by_contra h
    exact (two i hi.1 A ha B hb C hc hi.2.1 hi.2.2 h).elim ab (fun q ↦ q.elim ac bc)
  have fixedJ : constant (g j) B := by
    apply (flipped flip sj hb).mpr
    by_contra h
    exact (two j hj.1 A ha B hb C hc hj.2.1 h hj.2.2).elim ab (fun q ↦ q.elim ac bc)
  have onC := forced ok si sl ha hc hy hz ((same flip si ha hy hz).mpr iy)
    (mt (same flip sl ha hy hz).mp ld) fixedI (mt (flipped flip sl hc).mp hl.2.2)
  have onB := forced ok sj sk ha hb hy hz ((same flip sj ha hy hz).mpr jy)
    (mt (same flip sk ha hy hz).mp kd) fixedJ (mt (flipped flip sk hb).mp hk.2.2)
  apply ok i si j sj
  intro u v
  rcases eitherBit (mt (same flip si ha hx hy).mp ix) u with u' | u'
  · rcases eitherBit (mt (same flip sj ha hx hy).mp jx) v with v' | v'
    · exact ⟨x, ⟨A, ha, hx⟩, u', v'⟩
    obtain ⟨b, hit, eq⟩ := takes (g := g) (i := i) (B := B)
      (mt (flipped flip si hb).mp hi.2.2) u
    exact ⟨b, ⟨B, hb, hit⟩, eq, (onB b hit).trans v'⟩
  obtain ⟨c, hit, eq⟩ := takes (g := g) (i := j) (B := C)
    (mt (flipped flip sj hc).mp hj.2.2) v
  exact ⟨c, ⟨C, hc, hit⟩, (onC c hit).trans u', eq⟩

end IncidentProof

open IncidentProof in
theorem incident :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (P : Set (Set I)),
      twice f R P → localFit f R P → ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → A ≠ C → B ≠ C →
      ∀ u : Fin 3 → I, (∀ a, u a ∈ A) →
      Pairwise (fun a b ↦ distinguish f (group f R A B) (u a) (u b)) →
      ¬Pairwise (fun a b ↦ distinguish f (group f R A C) (u a) (u b)) := by
  intro I J _ _ f R P two fit A ha B hb C hc ab ac bc u inside s t
  have bad {x y z : I} := conflict (x := x) (y := y) (z := z) two fit ha hb hc ab ac bc
  rcases common_slot (@s 0 1 (by decide)) (@s 0 2 (by decide)) (@s 1 2 (by decide))
      (@t 0 1 (by decide)) (@t 0 2 (by decide)) (@t 1 2 (by decide)) with h | h | h
  · exact bad (inside 0) (inside 1) (inside 2) h.1 h.2 (s (by decide)) (t (by decide))
  · exact bad (inside 1) (inside 0) (inside 2) h.1 h.2 (s (by decide)) (t (by decide))
  exact bad (inside 2) (inside 0) (inside 1) h.1 h.2 (s (by decide)) (t (by decide))

end GroupOptimization.DeltaModularIP.Shared.Laminar

/-! # A row not detected by the bounded tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

variable {U : Set J} {K : Set I}

theorem linked.symm (h : linked f R A B) : linked f R B A := by
  obtain ⟨u,mem,diff⟩ := h
  exact ⟨u,fun a ↦ ⟨(mem a).1,(mem a).2.2,(mem a).2.1⟩,
    fun _ _ ne ↦ ⟨(diff ne).2,(diff ne).1⟩⟩

theorem varies.large (v : varies f R U P K i A x) : large f U i A := by
  obtain ⟨hx,y,hy,eq,ne⟩ := v
  refine ⟨fun h ↦ ne (h x hx y hy),?_⟩
  intro j hj c
  have e : f i x - f j x = f i y - f j y := c x hx y hy
  rw [eq.2.1 _ hj] at e
  exact ne (sub_left_inj.mp e)

theorem varies.own (v : varies f R U P K i A x) (hi : i ∈ R)
    (hb : B ∈ P) (activeB : active f i B) (link : linked f R A B) :
    B ∈ tag f R P K A x := by
  have mem : i ∈ group f R A B := ⟨hi,v.large.1,activeB⟩
  obtain ⟨_,y,_,eq,ne⟩ := v
  refine .inr ⟨hb,link,?_⟩
  rintro ⟨z,hz,same⟩
  have same' := mt (eq.2.2 B hb z hz).mpr same
  have left : f i x = f i z := by_contra fun no ↦ same ⟨i,mem,no⟩
  have right : f i y = f i z := by_contra fun no ↦ same' ⟨i,mem,no⟩
  exact ne (left.trans right.symm)

theorem four_of_variation {a b : ZMod 2} (hab : a ≠ b)
    (first : ∃ x ∈ A, ∃ y ∈ A, f i x = a ∧ f i y = a ∧ f j x ≠ f j y)
    (second : ∃ x ∈ A, ∃ y ∈ A, f i x = b ∧ f i y = b ∧ f j x ≠ f j y) :
    four f i j A := by
  have either : ∀ c d e : ZMod 2, c ≠ d → c = e ∨ d = e := by decide
  intro u v
  have get {c} (val : c = u)
      (var : ∃ x ∈ A, ∃ y ∈ A, f i x = c ∧ f i y = c ∧ f j x ≠ f j y) :
      ∃ x ∈ A, f i x = u ∧ f j x = v := by
    obtain ⟨x,hx,y,hy,ex,ey,ne⟩ := var
    rcases either _ _ v ne with eq|eq
    · exact ⟨x,hx,ex.trans val,eq⟩
    exact ⟨y,hy,ey.trans val,eq⟩
  rcases either _ _ u hab with eq|eq
  · exact get eq first
  exact get eq second

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Where a private row can vary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

variable {U : Set J} {K : Set I}

theorem samePattern (fg : flips f g R {A,B}) (good : compatible g R (⋃₀ ({A,B} : Set (Set I))))
    (hi : i ∈ R) (inactive : ¬active f i B) {b : I} (hb : b ∈ B) (hx : x ∈ A) (hy : y ∈ A)
    (diff : g i x ≠ g i b) (eq : g i y = g i x) :
    ¬distinguish f (group f R A B) x y := by
  rintro ⟨j,⟨hj,_,live⟩,ne⟩
  have memA : A ∈ ({A,B} : Set (Set I)) := by simp
  have memB : B ∈ ({A,B} : Set (Set I)) := by simp
  obtain ⟨u,hu,v,hv,uv⟩ := ((fg.active_iff hj memB).mp live).pair
  have fixed : constant (g i) B := of_not_not (mt (fg.active_iff hi memB).mpr inactive)
  apply good i hi j hj
  apply four_of_variation diff
  · exact ⟨x,Set.mem_sUnion_of_mem hx memA,y,Set.mem_sUnion_of_mem hy memA,rfl,eq,
      mt (fg.agree hj memA hx hy).mpr ne⟩
  exact ⟨u,Set.mem_sUnion_of_mem hu memB,v,Set.mem_sUnion_of_mem hv memB,
    fixed u hu b hb,fixed v hv b hb,uv⟩

theorem opposite (fg : flips f g R {A,B}) (hi : i ∈ R) {b : I}
    (v : varies f R U P K i A x) :
    ∃ z ∈ A, tag f R P K A x = tag f R P K A z ∧ g i z ≠ g i b := by
  obtain ⟨hx,y,hy,code,ne⟩ := v
  by_cases d : g i x = g i b
  · exact ⟨y,hy,code.1,fun eq ↦ ne ((fg.agree hi (by simp) hx hy).mpr (d.trans eq.symm))⟩
  exact ⟨x,hx,rfl,d⟩

theorem tag_of_pair [Fintype I] [Fintype J] (spl : parts P) (fit : localFit f R P)
    (hi : i ∈ R) (ha : A ∈ P) (v : varies f R U P K i A x)
    (hw : B ∈ tag f R P K A x) (diff : B ≠ A)
    (v' : varies f R U P K i A y) :
    B ∈ tag f R P K A y := by
  obtain ⟨hb,link,_⟩ := (Set.mem_insert_iff.mp hw).resolve_left diff
  by_cases live : active f i B
  · exact v'.own hi hb live link
  have pair : ({A,B} : Set (Set I)) ⊆ P := by
    rintro X (rfl | eq)
    · exact ha
    change X = B at eq
    exact eq.symm ▸ hb
  obtain ⟨g,fg,good⟩ := jointFlips f R A B (spl ha hb diff.symm) link
    (fit.restrict Set.Subset.rfl pair)
  obtain ⟨u,mem,_⟩ := show linked f R A B from link
  obtain ⟨b,hb',_,_,_⟩ := (mem 0).2.2.pair
  obtain ⟨s,hs,es,ds⟩ := opposite (b := b) fg hi v
  obtain ⟨t,ht,et,dt⟩ := opposite (b := b) fg hi v'
  rw [es] at hw
  rw [et]
  have same := samePattern fg good hi live hb' hs ht ds
    ((by decide : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → b = a) _ _ _ ds dt)
  refine .inr ⟨hb,link,?_⟩
  rintro ⟨z,hz,agree⟩
  apply ((Set.mem_insert_iff.mp hw).resolve_left diff).2.2
  refine ⟨z,hz,?_⟩
  rintro ⟨j,hj,ne⟩
  by_cases eq : f j s = f j t
  · exact agree ⟨j,hj,eq ▸ ne⟩
  exact same ⟨j,hj,eq⟩

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # A uniform forbidden pattern from ordered samples -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations Function

namespace Thinning

variable {I J : Type} {m n k : ℕ} {f : J → Bits I}

/-- The three nonzero column types remain after an admissible correction. -/
theorem slots (p : Sample f m n) (u : Fin m → Bits (Fin n))
    (ok : ∀ a b c, p.part b c → u a b = u a c) :
    ∃ (r : Bool → Fin m) (s : Fin 3 → Fin n), ∀ a b,
      f (p.row (r a)) (p.col (s b)) - u (r a) (s b) = triple a b := by
  obtain ⟨a, b, all⟩ := p.bad u ok
  choose s left right using fun i ↦ all (triple false i) (triple true i)
  refine ⟨fun t ↦ if t then b else a, s, ?_⟩
  rintro (_ | _) i
  · exact left i
  exact right i

theorem separate {L K : Type} (w : Fin k → L → K)
    (inside : ∀ i, Injective (w i))
    (apart : ∀ i j, i < j → ∀ a b, w i a ≠ w j b) :
    Injective (uncurry w) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ eq
  change w i a = w j b at eq
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact (apart i j lt a b eq).elim
  · rw [inside i eq]
  exact (apart j i gt b a eq.symm).elim

end Thinning

theorem thinSamples :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block PairRepair in
    ∀ m n k : ℕ, 2 ≤ k → ∃ t : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J]
      (f : J → Bits I) (p : Fin t → Sample f m n),
      (∀ i j, i < j → later (p i) (p j)) → forbidden f k := by
  intro m n k hk
  let L := Fin m → Bits (Fin n)
  let C := L × L × L
  refine ⟨Elementary.pairs (Fintype.card C) (k+2), ?_⟩
  intro I J _ _ f p order
  let block (s t : Sample f m n) : L := fun a b ↦ f (s.row a) (t.col b)
  let color i j : C := (block (p i) (p i), block (p i) (p j), block (p j) (p i))
  obtain ⟨e, ⟨D, U, B⟩, mono⟩ := Clique.Extraction.select (n := k+1) color le_rfl
  let q (i : Fin (k+2)) := p (e i)
  have pattern (i j : Fin (k+2)) (lt : i < j) :
      block (q i) (q i) = D ∧ block (q i) (q j) = U ∧ block (q j) (q i) = B := by
    have eq := mono i j lt
    exact ⟨congrArg Prod.fst eq, congrArg (fun x ↦ x.2.1) eq,
      congrArg (fun x ↦ x.2.2) eq⟩
  have laterQ (i j : Fin (k+2)) (lt : i < j) : later (q i) (q j) :=
    order _ _ (e.strictMono lt)
  -- Retain only middle samples so both rows and columns see the upper block.
  let mid (i : Fin k) : Fin (k+2) := i.succ.castSucc
  let last := Fin.last (k+1)
  have before (i) : 0 < mid i := Fin.succ_pos i
  have after (i) : mid i < last := Fin.castSucc_lt_last _
  have inc {i j} (lt : i < j) : mid i < mid j :=
    Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr lt)
  let start : Fin k := ⟨0, by omega⟩
  have flip (a b c) (same : (q (mid start)).part b c) : U a b = U a c := by
    rw [← (pattern 0 _ (before start)).2.1]
    exact (laterQ 0 _ (before start)).2.2 a b c same
  obtain ⟨r, s, hit⟩ := Thinning.slots (q (mid start)) U flip
  let u (i : Fin k) (a : Bool) := (q (mid i)).row (r a)
  let v (i : Fin k) (b : Fin 3) := (q (mid i)).col (s b)
  have read (i : Fin k) (a : Bool) (b : Fin 3) :
      f (u i a) (v i b) - U (r a) (s b) = triple a b := by
    change block (q (mid i)) (q (mid i)) (r a) (s b) - _ = _
    rw [(pattern _ _ (after i)).1, ← (pattern _ _ (after start)).1]
    exact hit a b
  refine ⟨u, v, fun a b ↦ U (r a) (s b), fun a b ↦ B (r a) (s b), ?_, ?_, ?_, ?_, ?_⟩
  · apply Thinning.separate u _ (fun i j lt a b ↦ (laterQ _ _ (inc lt)).1 (r a) (r b))
    intro i a a' eq
    have same : U (r a) (s 0) = U (r a') (s 0) := by
      rw [← (pattern _ _ (after i)).2.1]
      exact congrArg (fun j ↦ f j ((q last).col (s 0))) eq
    apply (by decide : ∀ a a', triple a 0 = triple a' 0 → a = a') a a'
    rw [← read i a 0, ← read i a' 0, eq, same]
  · apply Thinning.separate v _ (fun i j lt a b ↦ (laterQ _ _ (inc lt)).2.1 (s a) (s b))
    intro i b b' eq
    have matchCol (a) : triple a b = triple a b' := by
      have same : U (r a) (s b) = U (r a) (s b') := by
        rw [← (pattern _ _ (before i)).2.1]
        exact congrArg (f ((q 0).row (r a))) eq
      rw [← read i a b, ← read i a b', eq, same]
    exact (by decide : ∀ b b', triple false b = triple false b' →
      triple true b = triple true b' → b = b') b b' (matchCol false) (matchCol true)
  · intro i a b
    exact (sub_eq_iff_eq_add.mp (read i a b)).trans (add_comm _ _)
  · intro i j lt a b
    exact congrFun (congrFun (pattern _ _ (inc lt)).2.1 (r a)) (s b)
  intro i j lt a b
  exact congrFun (congrFun (pattern _ _ (inc lt)).2.2 (r a)) (s b)

end GroupOptimization.DeltaModularIP.Shared.Laminar

/-! # A compatible array rooted separately in each zone -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations Function
open scoped Classical

theorem tagShape :
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} (f : J → Bits I) (R : Set J) (P : Set (Set I)) (K : Set I),
      testCols f R P K → ∀ A ∈ P, ∀ x ∈ A, ∀ B ∈ tag f R P K A x,
      B ≠ A → tag f R P K A x = {A,B} := by
  intro I J f R P K tests A ha x hx B hb ne
  have b := (Set.mem_insert_iff.mp hb).resolve_left ne
  apply Set.Subset.antisymm
  · rintro C (rfl|hc)
    · exact Set.mem_insert _ _
    by_cases ca : C = A
    · exact .inl ca
    by_cases cb : C = B
    · exact .inr cb
    exact ((tests A ha B b.1 C hc.1 ne.symm (Ne.symm ca) (Ne.symm cb) x hx).elim b.2.2 hc.2.2).elim
  exact Set.insert_subset (Set.mem_insert _ _) (Set.singleton_subset_iff.mpr hb)

namespace ArrayProof

variable {I J : Type} {f : J → Bits I} {R : Set J} {P Q : Set (Set I)} {K A : Set I}

/-- The part containing a point is unique, and its tag contains that part. -/
theorem member (dis : parts P) (ha : A ∈ P) {x : I}
    (hx : x ∈ A ∩ zone f R P K Q) : A ∈ Q := by
  obtain ⟨inside,B,hb,xb,rfl⟩ := hx
  have eq : A = B := by_contra fun ne ↦ Set.disjoint_left.mp (dis ha hb ne) inside xb
  exact .inl eq

theorem fit [Fintype I] [Fintype J] (dis : parts P)
    (each : ∀ A ∈ P, compatible f R A) (loc : localFit f R P) (tests : testCols f R P K)
    (live : (zone f R P K Q).Nonempty) : fits f R Q := by
  obtain ⟨x,A,ha,hx,rfl⟩ := live
  by_cases more : ∃ B ∈ tag f R P K A x, B ≠ A
  · obtain ⟨B,hb,ne⟩ := more
    have b := (Set.mem_insert_iff.mp hb).resolve_left ne
    rw [tagShape f R P K tests A ha x hx B hb ne]
    exact jointFlips f R A B (dis ha b.1 ne.symm) b.2.1
      (loc.restrict Set.Subset.rfl (Set.insert_subset ha (Set.singleton_subset_iff.mpr b.1)))
  have eq : tag f R P K A x = {A} := Set.Subset.antisymm
    (fun B hb ↦ by_contra fun ne ↦ more ⟨B,hb,ne⟩)
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  rw [eq]
  refine ⟨f,?_,by rw [Set.sUnion_singleton]; exact each A ha⟩
  intro i _ B _ x _ y _
  simp

end ArrayProof

theorem zoneArray :
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J)
      (P : Set (Set I)) (K : Set I), parts P → (∀ A ∈ P, compatible f R A) →
      localFit f R P → testCols f R P K → ∀ Q : Set (Set I),
      ∃ g, Interpolation.laminar g R ∧ (∀ i ∈ R, support (g i) ⊆ zone f R P K Q) ∧
        ∀ i ∈ R, ∀ A ∈ P, constant (f i - g i) (A ∩ zone f R P K Q) := by
  intro I J _ _ f R P K dis each loc tests Q
  let Z := zone f R P K Q
  rcases Z.eq_empty_or_nonempty with empty|live
  · refine ⟨0,fun _ _ _ _ ↦ .inl Set.Subset.rfl,by simp,?_⟩
    intro i _ A _ x hx
    exact (Set.notMem_empty x (empty ▸ hx.2)).elim
  obtain ⟨h,flip,ok⟩ := ArrayProof.fit dis each loc tests live
  have sub : Z ⊆ ⋃₀ Q := by
    intro x hx
    obtain ⟨A,_,xa,eq⟩ := hx
    rw [← eq]
    exact Set.mem_sUnion.mpr ⟨A,Set.mem_insert _ _,xa⟩
  obtain ⟨g,root,supp,lam⟩ := rootCompatible h R Z (ok.restrict Set.Subset.rfl sub)
  refine ⟨g,lam,supp,?_⟩
  intro i hi A ha x hx y hy
  have p := flip i hi A (ArrayProof.member dis ha hx) x hx.1 y hy.1
  have q := root i hi Z rfl x hx.2 y hy.2
  rw [show f i - g i = (f i - h i) + (h i - g i) by abel]
  exact congrArg₂ (· + ·) p q

end GroupOptimization.DeltaModularIP.Shared.Laminar

/-! # Initial four-type samples and preservation under refinement -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations

private theorem same_child {I J : Type} {f : J → Bits I} {R : Set J} {P : Set (Set I)}
    {m n : ℕ} {p : Sample f m n} {A : Set I} {i : J} {u v : Bits (Fin m)}
    (ok : taken p R P) (good : compatible f R A) (hi : i ∈ R)
    (left : active f i (child p A u)) (right : active f i (child p A v)) :
    child p A u = child p A v := by
  suffices u = v from congrArg (child p A) this
  funext j
  by_contra diff
  apply good (p.row j) (ok.1 j) i hi
  apply four_of_variation diff
  · obtain ⟨x, hx, y, hy, ne⟩ := left.pair
    exact ⟨x, hx.1, y, hy.1, hx.2.2 j, hy.2.2 j, ne⟩
  obtain ⟨x, hx, y, hy, ne⟩ := right.pair
  exact ⟨x, hx.1, y, hy.1, hx.2.2 j, hy.2.2 j, ne⟩

theorem preserve :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I} {m n : ℕ}
      (p : Sample f m n) (R : Set J) (P : Set (Set I)),
      taken p R P → restricted f R P → restricted f (remove p R) (divide p P) := by
  intro I J _ _ f m n p R P ok old
  constructor
  · rintro _ ⟨A, ha, u, rfl, _⟩
    exact (old.1 A ha).restrict Set.sdiff_subset (fun _ h ↦ h.1)
  rintro i hi _ ⟨A, ha, u, rfl, _⟩ _ ⟨B, hb, v, rfl, _⟩ _ ⟨C, hc, w, rfl, _⟩ a b c
  rcases old.2 i hi.1 A ha B hb C hc (a.mono (fun _ h ↦ h.1))
      (b.mono (fun _ h ↦ h.1)) (c.mono (fun _ h ↦ h.1)) with rfl | rfl | rfl
  · exact .inl (same_child ok (old.1 _ ha) hi.1 a b)
  · exact .inr (.inl (same_child ok (old.1 _ ha) hi.1 a c))
  exact .inr (.inr (same_child ok (old.1 _ hb) hi.1 b c))

theorem firstSample :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J)
      (P : Set (Set I)), ¬(∀ A ∈ P, compatible f R A) → ∃ p : Sample f 2 4, taken p R P := by
  intro I J _ _ f R P bad
  unfold compatible at bad
  push Not at bad
  obtain ⟨A, ha, i, hi, j, hj, all⟩ := bad
  let e := Fintype.equivFinOfCardEq (α := ZMod 2 × ZMod 2) (n := 4) (by decide)
  choose c inside read using all
  let col (b : Fin 4) := c (e.symm b).1 (e.symm b).2
  let row : Fin 2 → J := ![i, j]
  have fails (u : Fin 2 → Bits (Fin 4)) (fixed : ∀ a b d, True → u a b = u a d) :
      ∃ a b, ∀ x y : ZMod 2, ∃ l, f (row a) (col l) - u a l = x ∧
        f (row b) (col l) - u b l = y := by
    refine ⟨0, 1, fun x y ↦ ?_⟩
    let t := (x + u 0 0, y + u 1 0)
    refine ⟨e t, ?_⟩
    change f i (col (e t)) - u 0 (e t) = x ∧ f j (col (e t)) - u 1 (e t) = y
    rw [fixed 0 _ 0 trivial, fixed 1 _ 0 trivial]
    simp only [col, e.symm_apply_apply, t, (read _ _).1, (read _ _).2,
      add_sub_cancel_right, and_self]
  refine ⟨⟨row, col, fun _ _ ↦ True, fails⟩, ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    · exact hi
    exact hj
  · exact fun b ↦ ⟨A, ha, inside _ _⟩
  exact fun b d _ ↦ ⟨A, ha, inside _ _, inside _ _⟩

end GroupOptimization.DeltaModularIP.Shared.Laminar

/-! # Sampling a failure of local compatibility on the active parts -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations Function
open scoped Classical

theorem activeSet :
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R S : Set J)
      (P : Set (Set I)), twice f R P → S ⊆ R → S.ncard ≤ 4 →
      {A ∈ P | ∃ i ∈ S, active f i A}.ncard ≤ 8 := by
  intro I J _ _ f R S P twiceR sub size
  let F (i) := {A ∈ P | active f i A}
  have small (i) (hi : i ∈ S) : (F i).ncard ≤ 2 := by
    by_contra! many
    obtain ⟨T,inc,card⟩ := Set.exists_subset_card_eq (show 3 ≤ (F i).ncard from many)
    obtain ⟨A,B,C,ab,ac,bc,rfl⟩ := Set.ncard_eq_three.mp card
    have ha := inc (show A ∈ ({A,B,C} : Set (Set I)) by simp)
    have hb := inc (show B ∈ ({A,B,C} : Set (Set I)) by simp)
    have hc := inc (show C ∈ ({A,B,C} : Set (Set I)) by simp)
    exact (twiceR i (sub hi) A ha.1 B hb.1 C hc.1 ha.2 hb.2 hc.2).elim ab
      (fun h ↦ h.elim ac bc)
  have inc : {A ∈ P | ∃ i ∈ S, active f i A} ⊆ ⋃ i ∈ S, F i := by
    rintro A ⟨ha,i,hi,act⟩
    exact Set.mem_iUnion₂.mpr ⟨i,hi,ha,act⟩
  exact (Set.ncard_le_ncard inc).trans ((Interpolation.unionBound S F 2 small).trans (by omega))

namespace Sampling

variable {I J : Type} {P D : Set (Set I)} {S : Set J} {f : J → Bits I}

theorem enumerate [Fintype J] (live : S.Nonempty) (size : S.ncard ≤ 4) :
    ∃ (row : Fin 4 → J) (idx : J → Fin 4), (∀ a, row a ∈ S) ∧ ∀ i ∈ S, row (idx i) = i := by
  let _ : Nonempty S := live.to_subtype
  obtain ⟨p⟩ : Nonempty (S ↪ Fin 4) := by
    apply Embedding.nonempty_of_card_le
    rwa [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  refine ⟨fun a ↦ (invFun p a).val,extend Subtype.val p 0,fun a ↦ (invFun p a).property,?_⟩
  intro i hi
  have eq : extend Subtype.val p 0 i = p ⟨i,hi⟩ :=
    Subtype.val_injective.extend_apply p 0 ⟨i,hi⟩
  rw [eq]
  exact congrArg Subtype.val (leftInverse_invFun p.injective ⟨i,hi⟩)

/-- Enumerate one column for each realised joint reading in each active part.
Unused slots may all point to the same column. -/
theorem columns [Fintype I] (f : J → Bits I) (row : Fin 4 → J)
    (dis : parts P) (sub : D ⊆ P) (size : D.ncard ≤ 8) (live : (⋃₀ D).Nonempty) :
    ∃ (col : Fin 128 → I) (pick : I → Fin 128),
      (∀ b, col b ∈ ⋃₀ P) ∧
      (∀ A ∈ D, ∀ x ∈ A, col (pick x) ∈ A ∧ ∀ a, f (row a) (col (pick x)) = f (row a) x) ∧
      (∀ A ∈ P, A ∉ D → ∀ x ∈ A, pick x = 0) := by
  obtain ⟨x₀,h₀⟩ := live
  let U := ⋃₀ D
  choose owner inside belongs using fun x : U ↦ Set.mem_sUnion.mp x.property
  let key : U → D × Bits (Fin 4) := fun x ↦
    (⟨owner x,inside x⟩,fun a ↦ f (row a) x.val)
  obtain ⟨slot⟩ : Nonempty (D × Bits (Fin 4) ↪ Fin 128) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    omega
  let _ : Nonempty U := ⟨⟨x₀,h₀⟩⟩
  let keySlot := slot ∘ key
  let col := fun b ↦ (invFun keySlot b).val
  let pick := fun x ↦ if h : x ∈ U then keySlot ⟨x,h⟩ else 0
  refine ⟨col,pick,fun b ↦ Set.sUnion_mono sub (invFun keySlot b).property,?_,?_⟩
  · intro A ha x hx
    have mem : x ∈ U := Set.mem_sUnion.mpr ⟨A,ha,hx⟩
    let t : U := ⟨x,mem⟩
    let v := invFun keySlot (keySlot t)
    have eq : key v = key t :=
      slot.injective (invFun_eq (show keySlot t ∈ Set.range keySlot from Set.mem_range_self t))
    have orig : owner t = A := by_contra fun ne ↦
      Set.disjoint_left.mp (dis (sub (inside t)) (sub ha) ne) (belongs t) hx
    have same : owner v = A := (congrArg (fun k ↦ k.1.val) eq).trans orig
    simp only [pick,dite_eq_left mem]
    exact ⟨same ▸ belongs v,congrFun (congrArg Prod.snd eq)⟩
  intro A ha out x hx
  have miss : x ∉ U := by
    intro mem
    obtain ⟨B,hb,xb⟩ := Set.mem_sUnion.mp mem
    have ne : A ≠ B := fun eq ↦ out (eq.symm ▸ hb)
    exact Set.disjoint_left.mp (dis ha (sub hb) ne) hx xb
  exact dite_eq_right miss

end Sampling

theorem activeSample :
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J)
      (P : Set (Set I)), parts P → twice f R P → ¬localFit f R P →
        ∃ p : Sample f 4 128, taken p R P := by
  intro I J _ _ f R P dis tw fail
  unfold localFit at fail
  push Not at fail
  obtain ⟨S,sub,small,bad⟩ := fail
  let D := {A ∈ P | ∃ i ∈ S, active f i A}
  have live : D.Nonempty := by
    by_contra none
    apply bad
    refine ⟨0,?_,?_⟩
    · intro i hi A ha
      have flat : constant (f i) A := by_contra fun act ↦ none ⟨A,ha,i,hi,act⟩
      simpa using flat
    intro i _ j _ full
    obtain ⟨x,_,eq,_⟩ := full 1 0
    exact zero_ne_one eq
  obtain ⟨A,ha,i,hi,act⟩ := live
  obtain ⟨x,hx,_⟩ := act.pair
  have activeCol : (⋃₀ D).Nonempty := ⟨x,Set.mem_sUnion.mpr ⟨A,⟨ha,i,hi,act⟩,hx⟩⟩
  obtain ⟨row,idx,inside,back⟩ := Sampling.enumerate ⟨i,hi⟩ small
  obtain ⟨col,pick,within,sample,idle⟩ := Sampling.columns f row dis
    (show D ⊆ P from fun _ h ↦ h.1) (activeSet f R S P tw sub small) activeCol
  let part (b c) := ∃ A ∈ P, col b ∈ A ∧ col c ∈ A
  refine ⟨⟨row,col,part,?_⟩,fun a ↦ sub (inside a),within,fun _ _ h ↦ h⟩
  intro u fixed
  by_contra good
  -- A successful assignment on the sample would extend to the whole array.
  let g (j : J) (y : I) := f j (col (pick y)) - u (idx j) (pick y)
  apply bad
  refine ⟨g,?_,?_⟩
  · intro j hj B hb y hy z hz
    by_cases hit : B ∈ D
    · obtain ⟨my,ey⟩ := sample B hit y hy
      obtain ⟨mz,ez⟩ := sample B hit z hz
      have same := fixed (idx j) (pick y) (pick z) ⟨B,hb,my,mz⟩
      have atY := ey (idx j)
      have atZ := ez (idx j)
      rw [back j hj] at atY atZ
      simp only [Pi.sub_apply,g,atY,atZ,sub_sub_cancel,same]
    have flat : constant (f j) B := by_contra fun act ↦ hit ⟨hb,j,hj,act⟩
    simp only [Pi.sub_apply,g,idle B hb hit y hy,idle B hb hit z hz,flat y hy z hz]
  intro j hj k hk full
  apply good
  refine ⟨idx j,idx k,?_⟩
  intro a b
  obtain ⟨y,_,l,r⟩ := full a b
  rw [back j hj,back k hk]
  exact ⟨pick y,l,r⟩

end GroupOptimization.DeltaModularIP.Shared.Laminar

/-! # Combining laminar arrays supported on disjoint zones -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations Function
open scoped Classical

private theorem tag_of_mem_zone {I J : Type} {f : J → Bits I} {R : Set J}
    {P Q : Set (Set I)} {K A : Set I} {x : I} (apart : parts P) (ha : A ∈ P)
    (hx : x ∈ A) (hit : x ∈ zone f R P K Q) : tag f R P K A x = Q := by
  obtain ⟨B, hb, bx, eq⟩ := hit
  have same : A = B := by
    by_contra ne
    exact Set.disjoint_left.mp (apart ha hb ne) hx bx
  exact same.symm ▸ eq

theorem paint_of_zones (one : (
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R U : Set J)
      (P : Set (Set I)) (K : Set I), parts P → localFit f R P → testRows f R P U →
      testCols f R P K → ∀ i ∈ R, ∀ A ∈ P, ∀ x, varies f R U P K i A x →
        ∀ B ∈ P, ∀ y, varies f R U P K i B y → tag f R P K A x = tag f R P K B y)) (arrays : (
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J)
      (P : Set (Set I)) (K : Set I), parts P → (∀ A ∈ P, compatible f R A) →
      localFit f R P → testCols f R P K → ∀ Q : Set (Set I),
      ∃ g, Interpolation.laminar g R ∧ (∀ i ∈ R, support (g i) ⊆ zone f R P K Q) ∧
        ∀ i ∈ R, ∀ A ∈ P, constant (f i - g i) (A ∩ zone f R P K Q))) :
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R U : Set J)
      (P : Set (Set I)) (K : Set I), parts P → (∀ A ∈ P, compatible f R A) →
      localFit f R P → testRows f R P U → testCols f R P K →
      ∃ g, Interpolation.laminar g R ∧ (∀ i ∈ R, support (g i) ⊆ ⋃₀ P) ∧
        ∀ i ∈ R, ∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ A, sameCode f R U P K A x y →
          f i x - g i x = f i y - g i y := by
  intro I J _ _ f R U P K apart good fit rows cols
  have select (i) (hi : i ∈ R) :
      ∃ Q, ∀ A ∈ P, ∀ x, varies f R U P K i A x → tag f R P K A x = Q := by
    by_cases hit : ∃ B ∈ P, ∃ y, varies f R U P K i B y
    · obtain ⟨B, hb, y, hy⟩ := hit
      exact ⟨tag f R P K B y, fun A ha x hx ↦
        one f R U P K apart fit rows cols i hi A ha x hx B hb y hy⟩
    exact ⟨∅, fun A ha x hx ↦ (hit ⟨A, ha, x, hx⟩).elim⟩
  choose! q assigned using select
  choose g lam inside fixed using arrays f R P K apart good fit cols
  refine ⟨fun i ↦ g (q i) i, ?_, ?_, ?_⟩
  · intro i hi j hj
    change Interpolation.nested (g (q i) i) (g (q j) j)
    by_cases same : q i = q j
    · rw [same]
      exact lam (q j) i hi j hj
    right
    right
    apply Set.disjoint_left.mpr
    intro x xi xj
    obtain ⟨A, ha, hx, eq⟩ := inside (q i) i hi xi
    exact same (eq.symm.trans (tag_of_mem_zone apart ha hx (inside (q j) j hj xj)))
  · intro i hi x hx
    obtain ⟨A, ha, hit, _⟩ := inside (q i) i hi hx
    exact ⟨A, ha, hit⟩
  intro i hi A ha x hx y hy code
  by_cases hit : tag f R P K A x = q i
  · exact fixed (q i) i hi A ha x ⟨hx, A, ha, hx, hit⟩
      y ⟨hy, A, ha, hy, code.1.symm.trans hit⟩
  have eq : f i x = f i y := by
    by_contra diff
    exact hit (assigned i hi A ha x ⟨hx, y, hy, code, diff⟩)
  have zeroX : g (q i) i x = 0 := by
    by_contra nz
    exact hit (tag_of_mem_zone apart ha hx (inside (q i) i hi nz))
  have zeroY : g (q i) i y = 0 := by
    by_contra nz
    exact hit (code.1.trans (tag_of_mem_zone apart ha hy (inside (q i) i hi nz)))
  simp only [eq, zeroX, zeroY]

end GroupOptimization.DeltaModularIP.Shared.Laminar

/-! # A prefix of the refinement process -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

variable {P' : Set (Set I)}

theorem refines.trans (step : refines f R S P Q) (tail : refines f S T Q P') :
    refines f R T P P' := by
  refine ⟨tail.1.trans step.1,?_⟩
  intro A ha
  obtain ⟨⟨B,hb,ab⟩,lost⟩ := tail.2 A ha
  obtain ⟨⟨C,hc,bc⟩,early⟩ := step.2 B hb
  refine ⟨⟨C,hc,ab.trans bc⟩,?_⟩
  rintro i ⟨hr,off⟩
  by_cases mid : i ∈ S
  · exact lost i ⟨mid,off⟩
  exact (early i ⟨hr,mid⟩).restrict ab

theorem taken.transfer {p : Sample f m n} (h : taken p S Q) (refine' : refines f R S P Q) :
    taken p R P := by
  refine ⟨fun i ↦ refine'.1 (h.1 i),?_,?_⟩
  · intro i
    obtain ⟨A,ha,hx⟩ := Set.mem_sUnion.mp (h.2.1 i)
    obtain ⟨B,hb,ab⟩ := (refine'.2 A ha).1
    exact Set.mem_sUnion_of_mem (ab hx) hb
  intro i j part
  obtain ⟨A,ha,hx,hy⟩ := h.2.2 i j part
  obtain ⟨B,hb,ab⟩ := (refine'.2 A ha).1
  exact ⟨B,hb,ab hx,ab hy⟩

private theorem count_loss [Fintype I] {A B C : Set I} {p : Fin m → I}
    (sub : A \ B ⊆ Set.range p) (card : (B \ C).ncard ≤ m*t) :
    (A \ C).ncard ≤ m*(t+1) := by
  have cover : A \ C ⊆ (B \ C) ∪ Set.range p := by
    rintro x ⟨hx,off⟩
    by_cases h : x ∈ B
    · exact .inl ⟨h,off⟩
    exact .inr (sub ⟨hx,h⟩)
  rw [Nat.mul_succ]
  refine (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le ..).trans (Nat.add_le_add card ?_))
  rw [← Set.image_univ]
  exact le_trans Set.ncard_image_le (by simp)

theorem advance :
    ∀ {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I} {m n : ℕ}
      (p : Sample f m n) (R : Set J) (P : Set (Set I)) (t : ℕ),
      parts P → taken p R P →
      (walk f (remove p R) (divide p P) m n t → walk f R P m n (t+1)) ∧
      ∀ S Q, Stage f (remove p R) S (divide p P) Q m n t → Stage f R S P Q m n (t+1) := by
  intro I J _ _ f m n p R P t split taken'
  have first := refineStep p R P
  constructor
  · rintro ⟨s,old,next⟩
    refine ⟨Fin.cons p s,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact taken'
      | succ i => exact (old i).transfer first
    intro i j lt
    cases j using Fin.cases with
    | zero => exact False.elim ((Fin.not_lt_zero i) lt)
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        exact laterStep p (s j) R (remove p R) P (divide p P) taken'
          ⟨Set.Subset.rfl,fun A ha ↦ ⟨⟨A,ha,Set.Subset.rfl⟩,by simp⟩⟩ (old j)
      | succ i => exact next i j (Fin.succ_lt_succ_iff.mp lt)
  intro S Q stage
  obtain ⟨_,bound,cover⟩ := division p P split
  refine ⟨stage.apart,first.trans stage.fine,?_,?_,?_⟩
  · refine stage.size.trans ((Nat.mul_le_mul_right _ bound).trans_eq ?_)
    rw [pow_succ',Nat.mul_assoc]
  · apply count_loss (p := p.row) _ stage.rows
    rintro i ⟨hi,h⟩
    exact by_contra fun off ↦ h ⟨hi,off⟩
  apply count_loss (p := p.col) _ stage.cols
  rw [cover]
  rintro i ⟨hi,h⟩
  exact by_contra fun off ↦ h ⟨hi,off⟩

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Bounding the length of both refinements by exclusion -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem run :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (m n : ℕ)
      (ok done : Set J → Set (Set I) → Prop),
      (∀ R P, parts P → ok R P → ¬done R P → ∃ p : Sample f m n,
        taken p R P ∧ ok (remove p R) (divide p P)) →
      ∀ t R P, parts P → ok R P →
      walk f R P m n t ∨ ∃ S Q, Stage f R S P Q m n t ∧ ok S Q ∧ done S Q := by
  intro I J _ _ f m n ok done step t
  induction t with
  | zero =>
    intro R P spl start
    exact .inl ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ t ih =>
    intro R P spl start
    by_cases stop : done R P
    · right
      refine ⟨R,P,⟨spl,?_,?_,by simp,by simp⟩,start,stop⟩
      · exact ⟨Set.Subset.rfl,fun A ha ↦ ⟨⟨A,ha,Set.Subset.rfl⟩,by simp⟩⟩
      exact Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨p,taken',keep⟩ := step R P spl start stop
    have adv := advance p R P t spl taken'
    rcases ih _ _ (division p P spl).1 keep with walk'|⟨S,Q,h,good,fin⟩
    · exact .inl (adv.1 walk')
    exact .inr ⟨S,Q,adv.2 S Q h,good,fin⟩

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # A bounded partition into compatible sets of columns -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Relations

private theorem restore_initial {I J : Type} {f : J → Bits I} {R S : Set J}
    {P Q : Set (Set I)} (fine : refines f R S P Q) (done : initial f S Q) :
    initial f R Q := by
  intro A ha i hi j hj all
  obtain ⟨x, hx, ix, jx⟩ := all 0 0
  obtain ⟨y, hy, iy, jy⟩ := all 1 1
  have kept {l} (hl : l ∈ R) (zero : f l x = 0) (one : f l y = 1) : l ∈ S := by
    by_contra off
    have eq := (fine.2 A ha).2 l ⟨hl, off⟩ x hx y hy
    exact zero_ne_one (zero.symm.trans (eq.trans one))
  exact done A ha i (kept hi ix iy) j (kept hj jx jy) all

theorem firstPartition_of_run (run : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (m n : ℕ)
      (ok done : Set J → Set (Set I) → Prop),
      (∀ R P, parts P → ok R P → ¬done R P → ∃ p : Sample f m n,
        taken p R P ∧ ok (remove p R) (divide p P)) →
      ∀ t R P, parts P → ok R P →
      walk f R P m n t ∨ ∃ S Q, Stage f R S P Q m n t ∧ ok S Q ∧ done S Q)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair in
    ∀ k : ℕ, 2 ≤ k → ∃ l : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I),
      ¬forbidden f k → ∃ P, parts P ∧ P.ncard ≤ l ∧ ⋃₀ P = Set.univ ∧ initial f Set.univ P := by
  intro k hk
  obtain ⟨t, force⟩ := thinSamples 2 4 k hk
  refine ⟨(2^2)^t + 4*t, ?_⟩
  intro I J _ _ f avoid
  have apart : parts ({Set.univ} : Set (Set I)) := Set.pairwise_singleton _ _
  have step (R : Set J) (P : Set (Set I)) (_ : parts P) (_ : True)
      (bad : ¬initial f R P) : ∃ p : Sample f 2 4, taken p R P ∧ True := by
    obtain ⟨p, hp⟩ := firstSample f R P bad
    exact ⟨p, hp, trivial⟩
  rcases run f 2 4 (fun _ _ ↦ True) (initial f) step t Set.univ {Set.univ} apart trivial
      with ⟨s, _, laterS⟩ | ⟨S, Q, stage, _, done⟩
  · exact (avoid (force f s laterS)).elim
  let X := Set.univ \ (⋃₀ Q)
  let extras := (fun x ↦ ({x} : Set I)) '' X
  have missing (x : I) (hx : x ∈ X) (A : Set I) (ha : A ∈ Q) : x ∉ A :=
    fun hit ↦ hx.2 ⟨A, ha, hit⟩
  refine ⟨Q ∪ extras, ?_, ?_, ?_, ?_⟩
  · intro A ha B hb ne
    rcases ha with ha | ⟨x, hx, rfl⟩ <;> rcases hb with hb | ⟨y, hy, rfl⟩
    · exact stage.apart ha hb ne
    · exact Set.disjoint_singleton_right.mpr (missing y hy A ha)
    · exact Set.disjoint_singleton_left.mpr (missing x hx B hb)
    exact Set.disjoint_singleton.mpr (fun eq ↦ ne (eq ▸ rfl))
  · have small : Q.ncard ≤ (2^2)^t := by simpa using stage.size
    have few : X.ncard ≤ 4*t := by simpa only [Set.sUnion_singleton] using stage.cols
    exact (Set.ncard_union_le Q extras).trans
      (Nat.add_le_add small (le_trans Set.ncard_image_le few))
  · apply Set.eq_univ_of_forall
    intro x
    by_cases h : x ∈ ⋃₀ Q
    · obtain ⟨A, ha, hx⟩ := h
      exact ⟨A, .inl ha, hx⟩
    exact ⟨{x}, .inr ⟨x, ⟨Set.mem_univ _, h⟩, rfl⟩, rfl⟩
  intro A ha
  rcases ha with ha | ⟨x, _, rfl⟩
  · exact restore_initial stage.fine done A ha
  intro i _ j _ all
  obtain ⟨_, rfl, zero, _⟩ := all 0 0
  obtain ⟨_, rfl, one, _⟩ := all 1 1
  exact zero_ne_one (zero.symm.trans one)

end GroupOptimization.DeltaModularIP.Shared.Laminar

/-! # One region per row and the rank cost of merging the parts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem oneZone :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R U : Set J)
      (P : Set (Set I)) (K : Set I), parts P → localFit f R P → testRows f R P U →
      testCols f R P K → ∀ i ∈ R, ∀ A ∈ P, ∀ x, varies f R U P K i A x →
        ∀ B ∈ P, ∀ y, varies f R U P K i B y → tag f R P K A x = tag f R P K B y := by
  intro I J _ _ f R U P K spl fit sr sc i hi A ha x vx B hb y vy
  by_cases eq : A = B
  · subst B
    ext C
    by_cases ne : C = A
    · subst C
      simp [tag]
    exact ⟨fun m ↦ tag_of_pair spl fit hi ha vx m ne vy,
      fun m ↦ tag_of_pair spl fit hi ha vy m ne vx⟩
  have link := sr A ha B hb i hi vx.large vy.large
  have b := vx.own hi hb vy.large.1 link
  have a := vy.own hi ha vx.large.1 link.symm
  rw [tagShape f R P K sc A ha x vx.1 B b (Ne.symm eq),tagShape f R P K sc B hb y vy.1 A a eq]
  exact Set.pair_comm _ _

theorem pickCols :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (P : Set (Set I)),
      twice f R P → localFit f R P →
      ∃ K : Set I, K.ncard ≤ 2 * P.ncard^3 ∧ testCols f R P K := pickCols_of_incident incident

theorem paint :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R U : Set J)
      (P : Set (Set I)) (K : Set I), parts P → (∀ A ∈ P, compatible f R A) →
      localFit f R P → testRows f R P U → testCols f R P K →
      ∃ g, Interpolation.laminar g R ∧ (∀ i ∈ R, support (g i) ⊆ ⋃₀ P) ∧
        ∀ i ∈ R, ∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ A, sameCode f R U P K A x y →
          f i x - g i x = f i y - g i y := paint_of_zones oneZone zoneArray

theorem mergeParts :
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J)
      (P : Set (Set I)), parts P → (∀ A ∈ P, compatible f R A) →
      twice f R P → localFit f R P →
      ∃ g, Interpolation.laminar g R ∧ (∀ i ∈ R, support (g i) ⊆ ⋃₀ P) ∧
        edit (fun i ↦ (⋃₀ P).indicator (f i)) g R (colorBound P.ncard) := by
  intro I J _ _ f R P spl good two fit
  obtain ⟨U,ru,sr⟩ := pickRows f R P
  obtain ⟨K,ck,sc⟩ := pickCols f R P two fit
  obtain ⟨g,lam,sub,same⟩ := paint f R U P K spl good fit sr sc
  exact ⟨g,lam,sub,byColors f g R U P K ru ck sub same⟩

end GroupOptimization.DeltaModularIP.Shared.Laminar

end

/-! # Merging two compatible parts -/

namespace GroupOptimization.DeltaModularIP.Shared.Laminar

open scoped Classical

/-- The untouched parts remain compatible because they are disjoint
from the region on which entries may have changed. -/
theorem shrink_eq :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Block PairRepair in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I)
      (P : Set (Set I)) (A B : Set I), parts P → initial f Set.univ P →
      A ∈ P → B ∈ P → A ≠ B → (∀ i, ∀ x ∉ A ∪ B, g i x = f i x) →
      compatible g Set.univ (A ∪ B) →
      parts (shrink P A B) ∧ (shrink P A B).ncard < P.ncard ∧
      ⋃₀ shrink P A B = ⋃₀ P ∧ initial g Set.univ (shrink P A B) := by
  intro I J _ _ f g P A B dis init ha hb ne fixed good
  have pair : ({A,B} : Set (Set I)) ⊆ P :=
    Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
  have apart (C) (hc : C ∈ P \ {A,B}) : Disjoint (A ∪ B) C := by
    have ac : A ≠ C := fun eq ↦ hc.2 (.inl eq.symm)
    have bc : B ≠ C := fun eq ↦ hc.2 (.inr eq.symm)
    exact Set.disjoint_union_left.mpr ⟨dis ha hc.1 ac,dis hb hc.1 bc⟩
  unfold shrink
  refine ⟨?_,?_,?_,?_⟩
  · rintro C (rfl|hc) D (rfl|hd) diff
    · exact (diff rfl).elim
    · exact apart _ hd
    · exact (apart _ hc).symm
    exact dis hc.1 hd.1 diff
  · have count := Set.ncard_sdiff_add_ncard_of_subset pair
    rw [Set.ncard_pair ne] at count
    exact (Set.ncard_insert_le _ _).trans_lt (by omega)
  · rw [Set.sUnion_insert]
    ext x
    constructor
    · rintro ((xa|xb)|⟨C,hc,xc⟩)
      · exact Set.mem_sUnion.mpr ⟨A,ha,xa⟩
      · exact Set.mem_sUnion.mpr ⟨B,hb,xb⟩
      exact Set.mem_sUnion.mpr ⟨C,hc.1,xc⟩
    rintro ⟨C,hc,xc⟩
    by_cases hit : C ∈ ({A,B} : Set (Set I))
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hit
      rcases hit with rfl|rfl
      · exact .inl (.inl xc)
      exact .inl (.inr xc)
    exact .inr (Set.mem_sUnion.mpr ⟨C,⟨hc,hit⟩,xc⟩)
  rintro C (rfl|hc)
  · exact good
  intro i hi j hj full
  apply init C hc.1 i hi j hj
  intro a b
  obtain ⟨x,hx,ia,jb⟩ := full a b
  have out : x ∉ A ∪ B := fun h ↦ Set.disjoint_left.mp (apart C hc) h hx
  exact ⟨x,hx,(fixed i x out).symm.trans ia,(fixed j x out).symm.trans jb⟩

end GroupOptimization.DeltaModularIP.Shared.Laminar
