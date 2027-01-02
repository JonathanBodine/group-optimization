import GroupOptimization.DeltaModularIP.Shared.PathBundle.Combine
import GroupOptimization.DeltaModularIP.Shared.PathMarks.PathJoin
import GroupOptimization.DeltaModularIP.Shared.TwoChoice.TwoArrows

/-! # Independent path tests with two options and shared marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

structure Trial (r n m : ℕ) where
  allowed : Prop
  U : Matrix (Fin r) (Fin n) (ZMod 2)
  z : Fin m → Bits r

abbrev Task (s r n m : ℕ) := Fin s → Bool → Trial r n m

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

def agrees (g : Fin m → Fin k) (z y : Fin m → Bits r) :=
  ∀ j l, g j = g l → y j - y l = z j - z l

def fits (g : Fin m → Fin k) (t : Trial r n m) (y : Fin m → Bits r) :=
  t.allowed ∧ agrees g t.z y ∧ ∃ X : Finset (Bits r),
    Shape univ X ∧ (∀ j, link X (t.U.col j)) ∧ ∀ j, y j ∈ X

def accepts (g : Fin m → Fin k) (T : Task s r n m) (b : Fin s → Bool)
    (x : Fin s → Fin m → Bits r) :=
  (∀ i, fits g (T i (b i)) (x i)) ∧ compatible univ x

def possible (g : Fin m → Fin k) (T : Task s r n m) := ∃ b x, accepts g T b x

def trial (t : Trial r n m) := Value.pair (.bit (decide t.allowed))
  (.pair (BinaryCode.matrix t.U) (BinaryCode.matrix (Matrix.of t.z)))

def data (T : Task s r n m) (a : Bool) := Value.vec s fun i ↦ trial (T i a)

def input (g : Fin m → Fin k) (T : Task s r n m) :=
  Value.pair (.pair (.idx 1) (.rat 1))
    (.pair (.pair (.idx r) (.idx n)) (.pair (points g) (.pair (data T false) (data T true))))

def positions (x : Fin s → Fin m → Bits r) :=
  Value.vec s fun i ↦ BinaryCode.matrix (Matrix.of (x i))

def reply (g : Fin m → Fin k) (T : Task s r n m) (y : Value) :=
  (¬ possible g T ∧ y = noResult) ∨
    ∃ b x, accepts g T b x ∧ y = withResult (.pair (TwoChoice.bits b) (positions x))

def Solve (k : ℕ) := ∃ (q : ICode) (a d : ℕ),
  ∀ {s r n m : ℕ} (g : Fin m → Fin k) (T : Task s r n m), 0 < m →
    Runs q a d (s+r+n+m) (input g T) (reply g T)

def Program : Prop := ∀ k, Solve k

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Testing a table of candidate realizations by Boolean implications -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

def merges {M α β : Type} (x : M → α) (y : M → β) := ∀ j l, x j = x l → y j = y l

structure Candidate (r m : ℕ) where
  ok : Prop
  y : Fin m → Bits r

abbrev Table (s r m : ℕ) := Fin s → Bool → Candidate r m

variable {Y : Table s r m}

def Candidate.encode (a : Candidate r m) :=
  Value.pair (.bit (decide a.ok)) (BinaryCode.matrix (Matrix.of a.y))

def tables (Y : Table s r m) (b : Bool) := Value.vec s fun i ↦ (Y i b).encode

def found (Y : Table s r m) (b : Fin s → Bool) :=
  (∀ i, (Y i (b i)).ok) ∧ compatible univ (fun i ↦ (Y i (b i)).y)

def ban (Y : Table s r m) (i j : Stable.Node (Fin s)) :=
  ¬ (Y i.1 i.2).ok ∨ (i.1 ≠ j.1 ∧ ¬ covers (Y i.1 i.2).y (Y j.1 j.2).y)

def chosen (Y : Table s r m) := TwoChoice.pick (ban Y)

def result (Y : Table s r m) :=
  if found Y (chosen Y) then withResult (.pair (TwoChoice.bits (chosen Y))
    (positions fun i ↦ (Y i (chosen Y i)).y)) else noResult

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Activity patterns and the directions of inactive groups -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s m k : ℕ} {g : Fin m → Fin k} {α : Type} {x : Fin s → Fin m → α}
    {A : Finset (Fin k)} {u : Fin k} {i j : Fin s}

def active (g : Fin m → Fin k) (v : Fin m → α) : Finset (Fin k) :=
  {u | ∃ j l, g j = u ∧ g l = u ∧ v j ≠ v l}

def carrier (g : Fin m → Fin k) (A : Finset (Fin k)) := univ.filter fun j ↦ g j ∈ A

def occurs (g : Fin m → Fin k) (x : Fin s → Fin m → α) (A : Finset (Fin k)) :=
  univ.filter fun i ↦ active g (x i) = A

def varies (B : Finset (Fin m)) (y : Fin m → α) :=
  ∃ a ∈ B, ∃ b ∈ B, y a ≠ y b

def aimed (B : Finset (Fin m)) (y z : Fin m → α) (p : α) :=
  ∃ q, ∀ a ∈ B, y a = p ∨ z a = q

def toward (g : Fin m → Fin k) (x : Fin s → Fin m → α) (A : Finset (Fin k)) (u : Fin k) :=
  (∃ a ∈ carrier g A, ∀ i ∈ occurs g x A, ∀ j, g j = u → x i j = x i a) ∨
  ∃ L, varies (carrier g A) (x L) ∧ ∀ i ∈ occurs g x A,
    ∀ j, g j = u → aimed (carrier g A) (x i) (x L) (x i j)

def directed (g : Fin m → Fin k) (x : Fin s → Fin m → α) :=
  ∀ A : Finset (Fin k), A.Nonempty → (occurs g x A).Nonempty → ∀ u, u ∉ A → toward g x A u

def move (g : Fin m → Fin k) (y z : Fin m → α) :=
  (∀ j, ∃ a, z j = y a) ∧ (∀ j, g j ∈ active g y → z j = y j) ∧
    ∀ j l, g j = g l → y j = y l → z j = z l

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Disambiguating covers with a repeated bipartition -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s m k : ℕ} {g : Fin m → Fin k} {α : Type} {x : Fin s → Fin m → α}
    {A : Finset (Fin k)} {u : Fin k} {i j : Fin s}

def sameOn {β : Type} (B : Finset (Fin m)) (y : Fin m → α) (z : Fin m → β) :=
  ∀ a ∈ B, ∀ b ∈ B, y a = y b ↔ z a = z b

def splitOn (B : Finset (Fin m)) (y : Fin m → α) :=
  varies B y ∧ ∃ p q, ∀ t ∈ B, y t = p ∨ y t = q

def pointsTo (B : Finset (Fin m)) (R S : Fin m → Fin m → Prop) (a : Fin m) :=
  ∃ q ∈ B, ∀ j ∈ B, R j a ∨ S j q

def copies (B : Finset (Fin m)) (R S : Fin m → Fin m → Prop) (d : Fin m) :=
  let C := B.filter (pointsTo B R S)
  if d ∈ C then d else if h : C.Nonempty then C.min' h else d

def ker (y : Fin m → α) (a b : Fin m) := y a = y b

def resolved (g : Fin m → Fin k) (x y : Fin s → Fin m → α)
    (A : Finset (Fin k)) (u : Fin k) :=
  (∃ a ∈ carrier g A, ∀ i ∈ occurs g x A, ∀ j, g j = u → y i j = x i a) ∨
  ∃ L : Fin s, ∃ d ∈ carrier g A, ∀ i ∈ occurs g x A, ∀ j, g j = u →
    y i j = x i (copies (carrier g A) (ker (x i)) (ker (x L)) d)

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Preserving coincidences at an exceptional occurrence -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

structure Links (k m : ℕ) where
  cls : Fin k → Fin k
  root : Fin k → Fin m
  used : Fin k → Finset (Fin k × Fin k)
  first : Fin k × Fin k → Fin m
  last : Fin k × Fin k → Fin m

def Links.offset (h : Links k m) (z : Fin m → Bits r) (u : Fin k) :=
  z (h.root u) + ∑ e ∈ h.used u, (z (h.first e) - z (h.last e))

def Links.relative (h : Links k m) (g : Fin m → Fin k) (z : Fin m → Bits r) (j : Fin m) :=
  z j - h.offset z (g j)

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Recording coincidences by group offsets -/

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix PathCube
open scoped Classical

variable {r k m : ℕ}

private theorem representatives (d : Fin k → Bits r) (z : Fin m → Bits r)
    (pos : 0 < m) :
    ∃ (c : Fin k → Fin k) (U : Fin k → Finset (Fin k × Fin k))
      (a b : Fin k × Fin k → Fin m),
      (∀ u, d (c u) - d u = ∑ e ∈ U u, (z (a e) - z (b e))) ∧
      ∀ u v j l, d u - d v = z j - z l → c u = c v := by
  have pick (e : Fin k × Fin k) : ∃ j l, (∃ x y, d e.1 - d e.2 = z x - z y) →
      d e.1 - d e.2 = z j - z l := by
    by_cases h : ∃ x y, d e.1 - d e.2 = z x - z y
    · obtain ⟨x,y,eq⟩ := h
      exact ⟨x,y,fun _ ↦ eq⟩
    exact ⟨⟨0,pos⟩,⟨0,pos⟩,fun t ↦ (h t).elim⟩
  choose a b hit using pick
  let w := fun e ↦ z (a e) - z (b e)
  let R := fun u v ↦ ∃ S : Finset (Fin k × Fin k), d u - d v = ∑ e ∈ S, w e
  have symm {u v} (h : R u v) : R v u := by
    obtain ⟨S,hS⟩ := h
    exact ⟨S,by rw [← hS,← neg_sub,PathCube.minus]⟩
  have trans {u v t} (h : R u v) (g : R v t) : R u t := by
    obtain ⟨S,hS⟩ := h
    obtain ⟨T,hT⟩ := g
    let I := S ∩ T
    have dis : Disjoint (S \ I) (T \ I) := by
      refine disjoint_left.mpr fun i hs ht ↦ (mem_sdiff.mp hs).2 ?_
      exact mem_inter.mpr ⟨(mem_sdiff.mp hs).1,(mem_sdiff.mp ht).1⟩
    refine ⟨(S \ I) ∪ (T \ I),?_⟩
    rw [sum_union dis,sum_sdiff_eq_sub (show I ⊆ S from inter_subset_left),
      sum_sdiff_eq_sub (show I ⊆ T from inter_subset_right),← hS,← hT,
      sub_eq_add_neg (d u - d v),PathCube.minus]
    abel
  let s : Setoid (Fin k) := ⟨R,⟨fun _ ↦ ⟨∅,by simp⟩,symm,trans⟩⟩
  let q := Quotient.mk s
  let c := fun u ↦ (q u).out
  have related (u) : R (c u) u := Quotient.exact (show q (c u) = q u from (q u).out_eq)
  unfold R at related
  choose U eq using related
  refine ⟨c,U,a,b,eq,fun u v j l h ↦ ?_⟩
  have rel : R u v := ⟨{(u,v)},by rw [sum_singleton]; exact hit (u,v) ⟨j,l,h⟩⟩
  exact congrArg Quotient.out (show q u = q v from Quotient.sound rel)

theorem exceptional :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode PathMarks in
    ∀ {r n m k : ℕ} {g : Fin m → Fin k} {t : Trial r n m} {y : Fin m → Bits r},
      0 < m → fits g t y → ∃ h : Links k m,
        PathBundle.valid t.U (Matrix.of (h.relative g t.z))ᵀ (h.cls ∘ g) ∧
        ∀ v : Fin k → Bits r, merges y (fun j ↦ v (h.cls (g j)) + h.relative g t.z j) := by
  intro r n m k g t y pos fit
  obtain ⟨_,agree,X,shape,paths,marks⟩ := fit
  have select (u : Fin k) : ∃ j, (∃ l, g l = u) → g j = u := by
    by_cases h : ∃ l, g l = u
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun _ ↦ hj⟩
    exact ⟨⟨0,pos⟩,fun a ↦ (h a).elim⟩
  choose o ho using select
  let d := fun u ↦ y (o u) - t.z (o u)
  have atMark (j) : d (g j) = y j - t.z j := by
    unfold d
    rw [← sub_eq_zero,sub_sub_sub_comm,agree _ j (ho (g j) ⟨j,rfl⟩),sub_self]
  obtain ⟨c,U,a,b,offset,identify⟩ := representatives d t.z pos
  let h : Links k m := ⟨c,o ∘ c,U,a,b⟩
  have read (j) : h.relative g t.z j = y j - y (o (c (g j))) := by
    change t.z j - (t.z (o (c (g j))) + ∑ e ∈ U (g j), (t.z (a e) - t.z (b e))) = _
    rw [← offset,atMark]
    unfold d
    abel
  refine ⟨h,⟨y ∘ o,X,shape,paths,fun _ ↦ marks _,?_⟩,?_⟩
  · intro j
    change y (o (c (g j))) + h.relative g t.z j ∈ X
    rw [read,add_sub_cancel]
    exact marks j
  intro v j l eq
  have same : c (g j) = c (g l) := by
    apply identify _ _ l j
    rw [atMark,atMark,eq]
    abel
  change v (c (g j)) + h.relative g t.z j = v (c (g l)) + h.relative g t.z l
  rw [read,read,same,eq]

end GroupOptimization.DeltaModularIP.Shared.PathSlots

/-! # Bounded advice for a repeated pattern -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

abbrev Pair (k : ℕ) := Fin k × Fin k

structure Contacts (k m : ℕ) where
  meet : Finset (Pair k)
  a : Pair k → Fin m
  b : Pair k → Fin m

def Contacts.ker (p : Contacts k m) (g : Fin m → Fin k) (z : Fin m → Bits r)
    (j l : Fin m) :=
  let e := (g j,g l)
  e ∈ p.meet ∧ z j - z (p.a e) = z l - z (p.b e)

structure Hint (s k m : ℕ) where
  ref : Fin s
  side : Bool
  pairs : Contacts k m
  guess : Fin m
  fixed : Bool

structure Advice (s k m : ℕ) where
  lone : Fin s
  ties : Links k m
  o : Fin m
  base : Fin k → Fin m
  hint : Fin k → Hint s k m

abbrev Guide (s k m : ℕ) := Finset (Fin k) → Advice s k m

def rel (g : Fin m → Fin k) (z : Fin m → Bits r) (a : Fin k → Fin m) (j : Fin m) :=
  z j - z (a (g j))

def Hint.read (p : Hint s k m) (g : Fin m → Fin k) (T : Task s r n m)
    (B : Finset (Fin m)) (R : Fin m → Fin m → Prop) :=
  if p.fixed then p.guess else copies B R (p.pairs.ker g (T p.ref p.side).z) p.guess

def Advice.origin (p : Advice s k m) (g : Fin m → Fin k) (T : Task s r n m)
    (A : Finset (Fin k)) (z : Fin m → Bits r) (j : Fin m) :=
  if g j ∈ A then j else
    (p.hint (g j)).read g T (carrier g A) (ker (rel g z p.base))

structure Schema (r k m : ℕ) where
  group : Fin m → Fin k
  w : Fin m → Bits r

def Advice.chart (p : Advice s k m) (g : Fin m → Fin k) (T : Task s r n m)
    (A : Finset (Fin k)) (i : Fin s) (z : Fin m → Bits r) : Schema r k m :=
  if A = ∅ then ⟨fun _ ↦ g p.o,0⟩
  else if i = p.lone then ⟨p.ties.cls ∘ g,p.ties.relative g z⟩
  else ⟨fun _ ↦ g p.o,rel g z p.base ∘ p.origin g T A z⟩

def design (g : Fin m → Fin k) (T : Task s r n m) (G : Guide s k m)
    (i : Fin s) (a : Bool) :=
  let z := (T i a).z
  let A := active g z
  (G A).chart g T A i z

def Schema.apply (p : Schema r k m) (v : Fin k → Bits r) (j : Fin m) :=
  v (p.group j) + p.w j

def Schema.ready (p : Schema r k m) (t : Trial r n m) :=
  PathBundle.valid t.U (Matrix.of p.w)ᵀ p.group

def Schema.good (p : Schema r k m) (g : Fin m → Fin k) (t : Trial r n m) (y : Fin m → Bits r) :=
  p.ready t ∧ ∀ v, merges y (p.apply v) ∧ agrees g t.z (p.apply v)

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Group differences, cross-group coincidences and common anchors -/

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset PathCube PathMarks
open scoped Classical

theorem move_fits {r n m k : ℕ} {g : Fin m → Fin k} {t : Trial r n m}
    {x y : Fin m → Bits r} (h : fits g t x) (mv : move g x y) : fits g t y := by
  obtain ⟨ok,eq,X,shape,links,mem⟩ := h
  refine ⟨ok,?_,X,shape,links,?_⟩
  · intro j l same
    rw [← eq j l same]
    by_cases fixed : x j = x l
    · rw [mv.2.2 j l same fixed,fixed,sub_self,sub_self]
    have live : g j ∈ active g x := by
      simp only [active,mem_filter,mem_univ,true_and]
      exact ⟨j,l,rfl,same.symm,fixed⟩
    rw [mv.2.1 j live,mv.2.1 l (same ▸ live)]
  intro j
  obtain ⟨a,ha⟩ := mv.1 j
  exact ha.symm ▸ mem a

theorem sameActive {r m k : ℕ} {g : Fin m → Fin k} {x y : Fin m → Bits r}
    (h : agrees g x y) : active g x = active g y := by
  have same (j l) (eq : g j = g l) : x j ≠ x l ↔ y j ≠ y l := by
    exact sub_ne_zero.symm.trans ((by rw [h j l eq] : x j - x l ≠ 0 ↔ y j - y l ≠ 0).trans
      sub_ne_zero)
  ext u
  simp only [active,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,l,a,b,d⟩
    exact ⟨j,l,a,b,(same j l (a.trans b.symm)).mp d⟩
  rintro ⟨j,l,a,b,d⟩
  exact ⟨j,l,a,b,(same j l (a.trans b.symm)).mpr d⟩

theorem trace_ok :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {r m k : ℕ} {g : Fin m → Fin k} {y z : Fin m → Bits r},
      0 < m → agrees g z y → ∃ p : Contacts k m, p.ker g z = ker y := by
  intro r m k g y z pos eq
  let C : Finset (Pair k) := univ.filter fun e ↦
    ∃ j l, g j = e.1 ∧ g l = e.2 ∧ y j = y l
  have pair (e : Pair k) : ∃ j l, e ∈ C → g j = e.1 ∧ g l = e.2 ∧ y j = y l := by
    by_cases h : e ∈ C
    · obtain ⟨j,l,hj⟩ := (mem_filter.mp h).2
      exact ⟨j,l,fun _ ↦ hj⟩
    exact ⟨⟨0,pos⟩,⟨0,pos⟩,fun he ↦ (h he).elim⟩
  choose a b hit using pair
  refine ⟨⟨C,a,b⟩,?_⟩
  funext j l
  apply propext
  let e := (g j,g l)
  change e ∈ C ∧ z j - z (a e) = z l - z (b e) ↔ y j = y l
  by_cases he : e ∈ C
  · obtain ⟨left,right,same⟩ := hit e he
    rw [and_iff_right he,← eq j _ left.symm,← eq l _ right.symm,same,sub_left_inj]
  exact ⟨fun h ↦ (he h.1).elim,fun h ↦ (he
    (mem_filter.mpr ⟨mem_univ _,j,l,rfl,rfl,h⟩)).elim⟩

theorem anchors :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode in
    ∀ {s m k : ℕ} {α : Type} {g : Fin m → Fin k} {x : Fin s → Fin m → α},
      compatible univ x → ∀ A, (occurs g x A).Nonempty → A.Nonempty →
      ∃ L ∈ occurs g x A, ∃ a : Fin k → Fin m,
        (∀ u ∈ A, g (a u) = u) ∧
        ∀ i ∈ occurs g x A, i ≠ L → ∀ u ∈ A, ∀ v ∈ A, x i (a u) = x i (a v) := by
  intro s m k α g x ok A occ live
  obtain ⟨i,hi⟩ := occ
  obtain ⟨u,hu⟩ := live
  have activeAt (j) (hj : j ∈ occurs g x A) (v) (hv : v ∈ A) :
      ∃ a b, g a = v ∧ g b = v ∧ x j a ≠ x j b := by
    have mem : v ∈ active g (x j) := by rw [(mem_filter.mp hj).2]; exact hv
    exact (mem_filter.mp mem).2
  obtain ⟨o,_⟩ := activeAt i hi u hu
  obtain ⟨L,hL,leaf⟩ := exists_leaf _ x ⟨i,hi⟩
    (fun j _ l _ ↦ ok j (mem_univ _) l (mem_univ _)) o
  have pick (v) : ∃ a, v ∈ A → g a = v ∧ a ∈ off o (x L) := by
    by_cases hv : v ∈ A
    · obtain ⟨a,b,ha,hb,ne⟩ := activeAt L hL v hv
      by_cases eq : x L a = x L o
      · exact ⟨b,fun _ ↦ ⟨hb,mem_filter.mpr ⟨mem_univ _,
          fun e ↦ ne (eq.trans e.symm)⟩⟩⟩
      exact ⟨a,fun _ ↦ ⟨ha,mem_filter.mpr ⟨mem_univ _,eq⟩⟩⟩
    exact ⟨o,fun h ↦ (hv h).elim⟩
  choose a good using pick
  exact ⟨L,hL,a,fun v hv ↦ (good v hv).1,fun j hj ne v hv w hw ↦
    leaf j hj ne _ (good v hv).2 _ (good w hw).2⟩

end GroupOptimization.DeltaModularIP.Shared.PathSlots

/-! # Extra coincidences of marks preserve covers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

private theorem factor {M α β : Type} [Nonempty β] {x : M → α} {y : M → β}
    (h : merges x y) (c : α) : ∃ b, ∀ j, x j = c → y j = b := by
  by_cases ex : ∃ i, x i = c
  · obtain ⟨i,hi⟩ := ex
    exact ⟨y i,fun j hj ↦ h _ _ (hj.trans hi.symm)⟩
  exact ⟨Classical.arbitrary β,fun j hj ↦ (ex ⟨j,hj⟩).elim⟩

theorem preserve :
    ∀ {M α β : Type} [Nonempty β] (x y : M → α) (p q : M → β),
      covers x y → merges x p → merges y q → covers p q := by
  rintro M α β inst x y p q ⟨a,b,cov⟩ hp hq
  obtain ⟨u,hu⟩ := factor hp a
  obtain ⟨v,hv⟩ := factor hq b
  exact ⟨u,v,fun j ↦ (cov j).imp (hu j) (hv j)⟩

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Synchronizing copies of the same active bipartition -/

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset PathMarks
open scoped Classical

theorem ambiguity :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode in
    ∀ {m : ℕ} {α : Type} {B : Finset (Fin m)} {y z : Fin m → α} {p p' : α},
      varies B y → varies B z → aimed B y z p → aimed B y z p' → p ≠ p' →
      splitOn B y ∧ sameOn B y z := by
  rintro m α B y z p p' vy ⟨a,ha,b,hb,ne⟩ ⟨q,h⟩ ⟨q',h'⟩ diff
  have other : q ≠ q' := by
    rintro rfl
    have fixed (t) (ht : t ∈ B) : z t = q := by
      rcases h t ht with e|e
      · exact (h' t ht).resolve_left (e.symm ▸ diff)
      exact e
    exact ne ((fixed a ha).trans (fixed b hb).symm)
  have prop (t) (ht : t ∈ B) :
      (y t = p ∧ z t = q') ∨ (y t = p' ∧ z t = q) := by
    rcases h t ht with e|e
    · exact .inl ⟨e,(h' t ht).resolve_left (fun e' ↦ diff (e.symm.trans e'))⟩
    exact .inr ⟨(h' t ht).resolve_right (fun e' ↦ other (e.symm.trans e')),e⟩
  refine ⟨⟨vy,p,p',fun t ht ↦ (prop t ht).imp And.left And.left⟩,?_⟩
  intro i hi j hj
  rcases prop i hi with ⟨u,v⟩|⟨u,v⟩ <;> rcases prop j hj with ⟨w,t⟩|⟨w,t⟩ <;>
    simp [u,v,w,t,diff,diff.symm,other,other.symm]

variable {s m k : ℕ} {α : Type} {g : Fin m → Fin k} {x : Fin s → Fin m → α}
    {A : Finset (Fin k)} {B : Finset (Fin m)} {i : Fin s}

private theorem variation (hi : i ∈ occurs g x A) (ha : A.Nonempty) :
    varies (carrier g A) (x i) := by
  obtain ⟨u,hu⟩ := ha
  have hit : u ∈ active g (x i) := by rwa [(mem_filter.mp hi).2]
  obtain ⟨j,l,hj,hl,ne⟩ := (mem_filter.mp hit).2
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj.symm ▸ hu⟩,l,
    mem_filter.mpr ⟨mem_univ _,hl.symm ▸ hu⟩,ne⟩

private theorem aim_hits {y z : Fin m → α} {p : α} (var : varies B z)
    (aim : aimed B y z p) : ∃ j ∈ B, y j = p := by
  obtain ⟨a,ha,b,hb,ne⟩ := var
  obtain ⟨q,h⟩ := aim
  rcases h a ha with e|e
  · exact ⟨a,ha,e⟩
  exact ⟨b,hb,(h b hb).resolve_right (fun f ↦ ne (e.trans f.symm))⟩

private theorem carrier_positions (dir : directed g x) :
    ∃ f : Fin s → Fin m → Fin m, (∀ i j, x i j = x i (f i j)) ∧
      ∀ i j, (active g (x i)).Nonempty → f i j ∈ carrier g (active g (x i)) := by
  have pick (i j) : ∃ a, x i j = x i a ∧
      ((active g (x i)).Nonempty → a ∈ carrier g (active g (x i))) := by
    let A := active g (x i)
    have hi : i ∈ occurs g x A := mem_filter.mpr ⟨mem_univ _,rfl⟩
    by_cases ha : A.Nonempty
    · by_cases hj : g j ∈ A
      · exact ⟨j,rfl,fun _ ↦ mem_filter.mpr ⟨mem_univ _,hj⟩⟩
      rcases dir A ha ⟨i,hi⟩ _ hj with ⟨a,mem,eq⟩|⟨L,var,aim⟩
      · exact ⟨a,eq i hi j rfl,fun _ ↦ mem⟩
      obtain ⟨a,mem,eq⟩ := aim_hits var (aim i hi j rfl)
      exact ⟨a,eq.symm,fun _ ↦ mem⟩
    exact ⟨j,rfl,fun h ↦ (ha h).elim⟩
  choose f eq mem using pick
  exact ⟨f,eq,mem⟩

private structure Leaders (g : Fin m → Fin k) (x : Fin s → Fin m → α)
    (c : Fin s → Fin s) : Prop where
  active_eq : ∀ i, active g (x (c i)) = active g (x i)
  fixed : ∀ i, ¬ (active g (x (c i))).Nonempty → c i = i
  same : ∀ i, sameOn (carrier g (active g (x i))) (x (c i)) (x i)
  repeated : ∀ i j, i ≠ j → c i = c j →
    splitOn (carrier g (active g (x (c i)))) (x (c i))
  together : ∀ A, ∀ i ∈ occurs g x A, ∀ j ∈ occurs g x A,
    splitOn (carrier g A) (x i) → splitOn (carrier g A) (x j) →
    sameOn (carrier g A) (x i) (x j) → c i = c j

private theorem leaders (g : Fin m → Fin k) (x : Fin s → Fin m → α) :
    ∃ c, Leaders g x c := by
  let key := fun i ↦
    let A := active g (x i)
    let B := carrier g A
    (A, if splitOn B (x i) then none else some i, fun a b ↦ a ∈ B ∧ b ∈ B ∧ x i a = x i b)
  let q := Quotient.mk (Setoid.ker key)
  let c := fun i ↦ (q i).out
  have eq (i) : key (c i) = key i :=
    Quotient.exact (show q (c i) = q i from (q i).out_eq)
  have ae (i) : active g (x (c i)) = active g (x i) := congrArg Prod.fst (eq i)
  refine ⟨c,ae,?_,?_,?_,?_⟩
  · intro i ne
    have no : ¬ splitOn (carrier g (active g (x (c i)))) (x (c i)) := by
      rintro ⟨⟨a,ha,_⟩,_⟩
      exact ne ⟨_,(mem_filter.mp ha).2⟩
    have h := congrArg (fun t ↦ t.2.1) (eq i)
    simp only [key,ite_eq_right no] at h
    split at h
    · simp at h
    exact Option.some.inj h
  · intro i a ha b hb
    have h := congrArg (fun t ↦ t.2.2 a b) (eq i)
    simpa [key,ae,ha,hb] using h
  · intro i j ne same
    have h (l) := congrArg (fun t ↦ t.2.1) (eq l)
    by_contra no
    have hi := h i
    have hj := h j
    rw [← same] at hj
    simp only [key,ite_eq_right no] at hi hj
    split at hi <;> split at hj <;> simp_all only [reduceCtorEq,Option.some.injEq]
  intro A i hi j hj si sj same
  apply congrArg Quotient.out
  apply Quotient.sound
  change key i = key j
  simp only [key,(mem_filter.mp hi).2,(mem_filter.mp hj).2,ite_eq_left si,ite_eq_left sj]
  congr 2
  funext a b
  exact propext ⟨fun ⟨ha,hb,e⟩ ↦ ⟨ha,hb,(same a ha b hb).mp e⟩,
    fun ⟨ha,hb,e⟩ ↦ ⟨ha,hb,(same a ha b hb).mpr e⟩⟩

variable {c : Fin s → Fin s}

private theorem inactive {y : Fin m → α} {j l : Fin m}
    (off : g j ∉ active g y) (eq : g j = g l) : y j = y l := by
  by_contra ne
  exact off (mem_filter.mpr ⟨mem_univ _,j,l,rfl,eq.symm,ne⟩)

private theorem copy_positions (cov : compatible univ x) (dir : directed g x)
    (rep : Leaders g x c) :
    ∃ y, compatible univ y ∧ (∀ i, move g (x i) (y i)) ∧
      ∀ A, ∀ i ∈ occurs g x A, ∀ j, ∀ a ∈ carrier g A, x (c i) j = x (c i) a →
        y i j = x i a := by
  obtain ⟨f,eq,mem⟩ := carrier_positions dir
  let y := fun i j ↦ x i (f (c i) j)
  have send (i j a) (ha : a ∈ carrier g (active g (x i))) (e : x (c i) j = x (c i) a) :
      y i j = x i a := by
    have ne : (active g (x (c i))).Nonempty := by
      rw [rep.active_eq]
      exact ⟨_,(mem_filter.mp ha).2⟩
    have hf := mem (c i) j ne
    rw [rep.active_eq] at hf
    exact (rep.same i _ hf a ha).mp ((eq _ _).symm.trans e)
  have keep (i j) (hj : g j ∈ active g (x i)) : y i j = x i j :=
    send i j j (mem_filter.mpr ⟨mem_univ _,hj⟩) rfl
  have merge (i) : merges (x (c i)) (y i) := by
    intro j l h
    by_cases ne : (active g (x (c i))).Nonempty
    · have hl := mem (c i) l ne
      rw [rep.active_eq] at hl
      exact send _ _ _ hl (h.trans (eq _ _))
    have single : c i = i := rep.fixed i ne
    unfold y
    rw [single] at h ⊢
    exact (eq i j).symm.trans (h.trans (eq i l))
  refine ⟨y,?_,?_,?_⟩
  · intro i hi j hj ne
    obtain ⟨a,_,_⟩ := cov i hi j hj ne
    let : Nonempty α := ⟨a⟩
    apply preserve _ _ _ _ _ (merge i) (merge j)
    by_cases same : c i = c j
    · rw [← same]
      obtain ⟨⟨u,hu,_⟩,p,q,h⟩ := rep.repeated i j ne same
      have ha : (active g (x (c i))).Nonempty := ⟨_,(mem_filter.mp hu).2⟩
      exact ⟨p,q,fun l ↦ by rw [eq (c i) l]; exact h _ (mem _ _ ha)⟩
    exact cov _ (mem_univ _) _ (mem_univ _) same
  · intro i
    refine ⟨fun _ ↦ ⟨_,rfl⟩,keep i,fun j l e h ↦ ?_⟩
    by_cases hj : g j ∈ active g (x i)
    · rw [keep i j hj,keep i l (e ▸ hj),h]
    exact merge i j l (inactive (by rwa [rep.active_eq]) e)
  intro A i hi j a ha
  rw [← (mem_filter.mp hi).2] at ha
  exact send _ _ _ ha

private theorem points_iff {y z : Fin m → α} {a : Fin m} (var : varies B y) :
    pointsTo B (ker y) (ker z) a ↔ aimed B y z (y a) := by
  constructor
  · rintro ⟨q,_,h⟩
    exact ⟨z q,h⟩
  rintro ⟨w,h⟩
  have hit : ∃ q ∈ B, z q = w :=
    aim_hits var ⟨y a,fun j hj ↦ (h j hj).symm⟩
  obtain ⟨q,hq,eq⟩ := hit
  subst w
  exact ⟨q,hq,h⟩

private theorem chosen_point {y z : Fin m → α} {a : Fin m}
    (var : varies B y) (varZ : varies B z) (ha : a ∈ B) (aim : aimed B y z (y a))
    (d : Fin m) (force : splitOn B y → sameOn B y z → d ∈ B ∧ y a = y d) :
    y a = y (copies B (ker y) (ker z) d) := by
  let C := B.filter (pointsTo B (ker y) (ker z))
  have ne : C.Nonempty := ⟨a,mem_filter.mpr ⟨ha,(points_iff var).mpr aim⟩⟩
  let v := copies B (ker y) (ker z) d
  have mem : v ∈ C := by
    change (if d ∈ C then d else if h : C.Nonempty then C.min' h else d) ∈ C
    by_cases hd : d ∈ C
    · rwa [ite_eq_left hd]
    rw [ite_eq_right hd,dite_eq_left ne]
    exact min'_mem _ _
  by_contra bad
  have second : aimed B y z (y v) := (points_iff var).mp (mem_filter.mp mem).2
  obtain ⟨split,same⟩ := ambiguity var varZ aim second bad
  obtain ⟨hd,eq⟩ := force split same
  have h : d ∈ C := mem_filter.mpr ⟨hd,(points_iff var).mpr (eq ▸ aim)⟩
  unfold copies at bad
  rw [ite_eq_left h] at bad
  exact bad eq

theorem uniform :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode in
    ∀ {s m k : ℕ} {α : Type} (g : Fin m → Fin k) (x : Fin s → Fin m → α),
      compatible univ x → directed g x →
      ∃ y, compatible univ y ∧ (∀ i, move g (x i) (y i)) ∧
        ∀ A : Finset (Fin k), A.Nonempty → (occurs g x A).Nonempty →
          ∀ u, u ∉ A → resolved g x y A u := by
  intro s m k α g x cov dir
  obtain ⟨c,rep⟩ := leaders g x
  obtain ⟨y,pair,moves,send⟩ := copy_positions cov dir rep
  refine ⟨y,pair,moves,?_⟩
  intro A ne occ u off
  let B := carrier g A
  have leader (i) (hi : i ∈ occurs g x A) : c i ∈ occurs g x A :=
    mem_filter.mpr ⟨mem_univ _,(rep.active_eq i).trans (mem_filter.mp hi).2⟩
  have agree (i) (hi : i ∈ occurs g x A) : sameOn B (x (c i)) (x i) := by
    have h := rep.same i
    rw [(mem_filter.mp hi).2] at h
    exact h
  rcases dir A ne occ u off with ⟨a,ha,eq⟩ | ⟨L,var,aim⟩
  · exact .inl ⟨a,ha,fun i hi j hj ↦ send A i hi j a ha (eq _ (leader i hi) j hj)⟩
  have real (i) (hi : i ∈ occurs g x A) (j) (hj : g j = u) :
      ∃ a ∈ B, x (c i) j = x (c i) a := by
    obtain ⟨a,ha,h⟩ := aim_hits var (aim _ (leader i hi) _ hj)
    exact ⟨a,ha,h.symm⟩
  let special := fun i ↦ splitOn B (x i) ∧ sameOn B (x i) (x L)
  have common : ∃ d ∈ B, ∀ i ∈ occurs g x A, special i →
      ∀ j, g j = u → x (c i) j = x (c i) d := by
    by_cases ex : ∃ i ∈ occurs g x A, special i ∧ ∃ j, g j = u
    · obtain ⟨i,hi,si,j,hj⟩ := ex
      obtain ⟨d,hd,h⟩ := real i hi j hj
      refine ⟨d,hd,fun l hl sl a ha ↦ ?_⟩
      have eq := rep.together A l hl i hi sl.1 si.1
        (fun t ht w hw ↦ (sl.2 t ht w hw).trans (si.2 t ht w hw).symm)
      rw [eq]
      have inactive_a : g a ∉ active g (x (c i)) := by
        rwa [(mem_filter.mp (leader i hi)).2,ha]
      exact (inactive inactive_a (ha.trans hj.symm)).trans h
    obtain ⟨d,hd,_⟩ := var
    exact ⟨d,hd,fun i hi si j hj ↦ (ex ⟨i,hi,si,j,hj⟩).elim⟩
  obtain ⟨d,hd,all⟩ := common
  refine .inr ⟨L,d,hd,?_⟩
  intro i hi j hj
  obtain ⟨a,ha,eq⟩ := real i hi j hj
  rw [send A i hi j a ha eq]
  have target : aimed B (x i) (x L) (x i a) := by
    obtain ⟨q,hq⟩ := aim _ (leader i hi) _ hj
    rw [eq] at hq
    exact ⟨q,fun t ht ↦ (hq t ht).imp_left (agree i hi t ht a ha).mp⟩
  refine chosen_point (variation hi ne) var ha target d (fun split same ↦ ⟨hd,?_⟩)
  exact (agree i hi a ha d hd).mp (eq.symm.trans (all i hi ⟨split,same⟩ j hj))

end GroupOptimization.DeltaModularIP.Shared.PathSlots

/-! # Computing an exceptional chart and testing group differences -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

def Schema.encode (p : Schema r k m) := Value.pair (points p.group) (matrix (Matrix.of p.w))

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Computing, checking and applying group charts -/

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset GroupSFM GroupSFM.Machine BinaryCode PathCube PathTest
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}

private theorem plusCode {x y : ∀ i, Bits (r i)}
    (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ vector (x i + y i)) :=
  (difference a b).congr fun i ↦ by rw [sub_eq_add_neg,minus]

private theorem sumCode {ι : Type} {x : ∀ i, ι → Bits (r i)}
    (size : SP E (fun i ↦ .idx (r i))) (terms : ∀ u, SP E (fun i ↦ vector (x i u)))
    (S : Finset ι) : SP E (fun i ↦ vector (∑ u ∈ S, x i u)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact size.vec fun D _ _ ↦ (Run.no D).congr fun _ ↦ by simp
  | @insert u S hu ih =>
    exact (plusCode (terms u) ih).congr fun _ ↦ by rw [sum_insert hu]

private theorem offsetCode {z : ∀ i, Fin (m i) → Bits (r i)} {h : ∀ i, Links k (m i)}
    (size : SP E (fun i ↦ .idx (r i))) (mat : SP E (fun i ↦ matrix (Matrix.of (z i))))
    (root : ∀ u, SP E (fun i ↦ .idx ((h i).root u).val))
    (used : ∀ u e, SP E (fun i ↦ .bit (decide (e ∈ (h i).used u))))
    (first : ∀ e, SP E (fun i ↦ .idx ((h i).first e).val))
    (last : ∀ e, SP E (fun i ↦ .idx ((h i).last e).val)) (u : Fin k) :
    SP E (fun i ↦ vector ((h i).offset (z i) u)) := by
  let term := fun i e ↦ if e ∈ (h i).used u then
    z i ((h i).first e) - z i ((h i).last e) else (0 : Bits (r i))
  have zero : SP E (fun i ↦ vector (0 : Bits (r i))) :=
    size.vec fun D _ _ ↦ (Run.no D).congr fun _ ↦ by simp
  have terms (e) : SP E (fun i ↦ vector (term i e)) := by
    have a := mat.get (i := fun i ↦ (h i).first e) (first e)
    have b := mat.get (i := fun i ↦ (h i).last e) (last e)
    refine ((used u e).ite (difference a b) zero).congr fun i ↦ ?_
    unfold term
    split <;> rfl
  have init := mat.get (i := fun i ↦ (h i).root u) (root u)
  refine (plusCode init (sumCode (x := term) size terms univ)).congr fun i ↦ ?_
  simp only [term,← sum_filter,Links.offset]
  rw [show univ.filter (fun e ↦ e ∈ (h i).used u) = (h i).used u by ext; simp]
  rfl

theorem linksCode :
    open Matrix Module Function in
    open GroupConstrainedIP PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {z : ∀ i, Fin (m i) → Bits (r i)}
      {h : ∀ i, Links k (m i)},
      SP E (fun i ↦ .idx (r i)) →
      SP E (fun i ↦ points (g i)) → SP E (fun i ↦ matrix (Matrix.of (z i))) →
      (∀ u, SP E (fun i ↦ .idx ((h i).cls u).val)) →
      (∀ u, SP E (fun i ↦ .idx ((h i).root u).val)) →
      (∀ u e, SP E (fun i ↦ .bit (decide (e ∈ (h i).used u)))) →
      (∀ e, SP E (fun i ↦ .idx ((h i).first e).val)) →
      (∀ e, SP E (fun i ↦ .idx ((h i).last e).val)) →
      SP E (fun i ↦ Schema.encode ⟨(h i).cls ∘ g i,(h i).relative (g i) (z i)⟩) := by
  intro Ω E r m k g z h size grp mat cls root used first last
  have names : SP E (fun i ↦ points ((h i).cls)) := Run.fixedVector cls
  have offsets : SP E (fun i ↦ .vec k fun u ↦ vector ((h i).offset (z i) u)) :=
    Run.fixedVector (offsetCode (h := h) size mat root used first last)
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine grp.len.vec fun _ l j ↦ ?_
    have u := (grp.pull l).get (i := fun i ↦ i.2) j
    exact (names.pull l).get (i := fun i ↦ g i.1 i.2) u
  refine grp.len.vec fun _ l j ↦ ?_
  have u := (grp.pull l).get (i := fun i ↦ i.2) j
  exact difference ((mat.pull l).get (i := fun i ↦ i.2) j)
    ((offsets.pull l).get (i := fun i ↦ g i.1 i.2) u)

private theorem eqBits {x y : ∀ i, Bits (r i)}
    (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  have d := difference a b
  refine (d.len.all (R := fun i j ↦ ¬ (x i - y i) j ≠ 0)
    (fun _ l j ↦ ((d.pull l).get (i := fun i ↦ i.2) j).neg)).iff fun i ↦ ?_
  simp [funext_iff,sub_eq_zero]

theorem agreesCode :
    open Matrix Module Function in
    open GroupConstrainedIP PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {z y : ∀ i, Fin (m i) → Bits (r i)},
      SP E (fun i ↦ points (g i)) → SP E (fun i ↦ matrix (Matrix.of (z i))) →
      SP E (fun i ↦ matrix (Matrix.of (y i))) →
      SP E (fun i ↦ .bit (decide (agrees (g i) (z i) (y i)))) := by
  intro Ω E r m k g z y grp a b
  refine (grp.len.all (R := fun i j ↦ ∀ l, g i j = g i l →
      y i j - y i l = z i j - z i l) ?_).iff fun _ ↦ Iff.rfl
  intro _ l j
  have gj := (grp.pull l).get (i := fun i ↦ i.2) j
  have zj := (a.pull l).get (i := fun i ↦ i.2) j
  have yj := (b.pull l).get (i := fun i ↦ i.2) j
  refine (grp.len.pull l).all fun _ q u ↦ ?_
  have gu := (grp.pull (q.trans l)).get (i := fun i ↦ i.2) u
  have zu := (a.pull (q.trans l)).get (i := fun i ↦ i.2) u
  have yu := (b.pull (q.trans l)).get (i := fun i ↦ i.2) u
  have eq := eqBits (difference (yj.pull q) yu) (difference (zj.pull q) zu)
  exact (((gj.pull q).eqFin gu).neg.disj eq).iff fun _ ↦ imp_iff_not_or.symm

theorem applyCode :
    open Matrix Module Function in
    open GroupConstrainedIP PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
      {p : ∀ i, Schema (r i) k (m i)} {v : ∀ i, Fin k → Bits (r i)},
      SP E (fun i ↦ (p i).encode) → SP E (fun i ↦ matrix (Matrix.of (v i))) →
      SP E (fun i ↦ matrix (Matrix.of ((p i).apply (v i)))) := by
  intro Ω E r m k p v schema vals
  refine schema.fst.len.vec fun _ l j ↦ ?_
  have u := (schema.fst.pull l).get (i := fun i ↦ i.2) j
  exact plusCode ((vals.pull l).get (i := fun i ↦ (p i.1).group i.2) u)
    ((schema.snd.pull l).get (i := fun i ↦ i.2) j)

end GroupOptimization.DeltaModularIP.Shared.PathSlots

/-! # Producing a candidate by testing a proposed arrangement of the marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

def assesses (g : Fin m → Fin k) (t : Trial r n m) (p : Schema r k m) (a : Candidate r m) :=
  (a.ok → fits g t a.y) ∧ ∀ y, fits g t y → p.good g t y → a.ok ∧ merges y a.y

def trialInput (g : Fin m → Fin k) (t : Trial r n m) (p : Schema r k m) :=
  Value.pair (.pair (.idx 1) (.rat 1)) (.pair (.pair (.idx r) (.idx n))
    (.pair (points g) (.pair (trial t) p.encode)))

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open GroupSFM GroupSFM.Machine

theorem power :
    open Finset Matrix Module Function in
    open GroupConstrainedIP PathCube PathTest BinaryCode PathMarks in
    open scoped Classical in
    ∀ (a : ℕ) {Ω : Type} {E : Env Ω} {n : Ω → ℕ},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .idx (n i ^ a)) := by
  intro a Ω E n size
  induction a with
  | zero => exact Run.one E
  | succ a ih => exact ih.mul size

private def digits (n : ℕ) : (a : ℕ) → Fin (n ^ a) → Fin a → Fin n
  | 0, _ => Fin.elim0
  | a+1, j => Fin.cons (Graphic.Grid.col j) (digits n a (Graphic.Grid.row j))

private theorem digits_inj (n a : ℕ) : Function.Injective (digits n a) := by
  induction a with
  | zero => exact fun _ _ _ ↦ Subsingleton.elim (α := Fin 1) _ _
  | succ a ih =>
    intro i j eq
    have first : Graphic.Grid.col i = Graphic.Grid.col j := by
      simpa only [digits,Fin.cons_zero] using congrFun eq 0
    have rest : Graphic.Grid.row i = Graphic.Grid.row j := by
      apply ih
      funext t
      simpa only [digits,Fin.cons_succ] using congrFun eq t.succ
    exact (finProdFinEquiv (m := n^a) (n := n)).symm.injective (Prod.ext rest first)

private theorem digitCode (a : ℕ) {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {j : ∀ i, Fin (n i ^ a)} (size : SP E (fun i ↦ .idx (n i)))
    (idx : SP E (fun i ↦ .idx (j i).val)) (t : Fin a) :
    SP E (fun i ↦ .idx (digits (n i) a (j i) t).val) := by
  induction a with
  | zero => exact Fin.elim0 t
  | succ a ih =>
    have count := power a size
    cases t using Fin.cases with
    | zero =>
      simp only [digits,Fin.cons_zero]
      exact size.unpackVertex count idx
    | succ t =>
      simp only [digits,Fin.cons_succ]
      exact ih (j := fun i ↦ Graphic.Grid.row (j i)) (count.gridRow size idx) t

theorem roster :
    open Finset Matrix Module Function in
    open GroupConstrainedIP PathCube PathTest BinaryCode PathMarks in
    open scoped Classical in
    ∀ (I : Type) [Fintype I], ∃ e : ∀ n, Fin (n ^ Fintype.card I) ≃ (I → Fin n),
      ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {j : ∀ i, Fin (n i ^ Fintype.card I)},
        SP E (fun i ↦ .idx (n i)) →
        SP E (fun i ↦ .idx (j i).val) →
        ∀ a, SP E (fun i ↦ .idx (e (n i) (j i) a).val) := by
  classical
  intro I _
  let f := fun (n : ℕ) (j : Fin (n ^ Fintype.card I)) (t : I) ↦
    digits n (Fintype.card I) j (Fintype.equivFin I t)
  have bij (n) : Function.Bijective (f n) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩
    intro i j eq
    apply digits_inj
    funext t
    obtain ⟨u,rfl⟩ := (Fintype.equivFin I).surjective t
    exact congrFun eq u
  refine ⟨fun n ↦ Equiv.ofBijective (f n) (bij n),?_⟩
  intro Ω E n j size idx t
  exact digitCode _ size idx (Fintype.equivFin I t)

end GroupOptimization.DeltaModularIP.Shared.PathSlots

/-! # Reading mark coincidences and choosing a covering position -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

def grid {m : ℕ} (R : Fin m → Fin m → Prop) :=
  Value.vec m fun i ↦ .vec m fun j ↦ .bit (decide (R i j))

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset GroupSFM GroupSFM.Machine PathCube BinaryCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r m : Ω → ℕ}

private theorem testEq {x y : ∀ i, Bits (r i)}
    (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  have d := difference a b
  refine (d.len.all (R := fun i j ↦ ¬ (x i - y i) j ≠ 0)
    (fun _ l j ↦ ((d.pull l).get (i := fun i ↦ i.2) j).neg)).iff fun i ↦ ?_
  simp [funext_iff,sub_eq_zero]

theorem contactsCode :
    open Matrix Module Function in
    open GroupConstrainedIP PathTest PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {z : ∀ i, Fin (m i) → Bits (r i)}
      {p : ∀ i, Contacts k (m i)},
      SP E (fun i ↦ points (g i)) → SP E (fun i ↦ matrix (Matrix.of (z i))) →
      (∀ e, SP E (fun i ↦ .bit (decide (e ∈ (p i).meet)))) →
      (∀ e, SP E (fun i ↦ .idx ((p i).a e).val)) →
      (∀ e, SP E (fun i ↦ .idx ((p i).b e).val)) →
      SP E (fun i ↦ grid ((p i).ker (g i) (z i))) := by
  intro Ω E r m k g z p labels vals meet left right
  refine labels.len.vec fun _ l j ↦ ?_
  have x := (labels.pull l).get (i := fun i ↦ i.2) j
  have first := (vals.pull l).get (i := fun i ↦ i.2) j
  refine (labels.len.pull l).vec fun F q t ↦ ?_
  have y := (labels.pull (q.trans l)).get (i := fun i ↦ i.2) t
  have last := (vals.pull (q.trans l)).get (i := fun i ↦ i.2) t
  let key (i : Steps (fun j : Steps m ↦ m j.1)) := (g i.1.1 i.1.2, g i.1.1 i.2)
  let pred (e : Pair k) (i : Steps (fun j : Steps m ↦ m j.1)) :=
    e ∈ (p i.1.1).meet ∧ z i.1.1 i.1.2 - z i.1.1 ((p i.1.1).a e) =
      z i.1.1 i.2 - z i.1.1 ((p i.1.1).b e)
  refine (Run.finiteBranch (E := F) (key := key)
    (body := fun e i ↦ .bit (decide (pred e i))) ?_ ?_).iff fun _ ↦ Iff.rfl
  · intro e
    refine (((x.pull q).eq (Run.const F e.1.val)).conj (y.eq (Run.const F e.2.val))).iff
      fun i ↦ ?_
    exact ⟨fun h ↦ Prod.ext (Fin.ext h.1) (Fin.ext h.2),fun h ↦
      ⟨congrArg (fun e : Pair k ↦ e.1.val) h,congrArg (fun e : Pair k ↦ e.2.val) h⟩⟩
  · intro e
    have a := vals.get (i := fun i ↦ (p i).a e) (left e)
    have b := vals.get (i := fun i ↦ (p i).b e) (right e)
    have ok := testEq (difference (first.pull q) (a.pull (q.trans l)))
      (difference last (b.pull (q.trans l)))
    exact (((meet e).pull (q.trans l)).conj ok).iff fun _ ↦ Iff.rfl

private theorem choices {B : ∀ i, Finset (Fin (m i))}
    {R S : ∀ i, Fin (m i) → Fin (m i) → Prop}
    (mask : SP E (fun i ↦ .mask (B i))) (a : SP E (fun i ↦ grid (R i)))
    (b : SP E (fun i ↦ grid (S i))) :
    SP E (fun i ↦ .mask ((B i).filter (pointsTo (B i) (R i) (S i)))) := by
  refine mask.len.mask fun _ l x ↦ ?_
  have test := (mask.len.pull l).any (R := fun (i : Steps m) q ↦ q ∈ B i.1 ∧
    ∀ j ∈ B i.1, R i.1 j i.2 ∨ S i.1 j q) ?_
  · exact (((mask.pull l).mem x).conj test).iff fun _ ↦ by rw [mem_filter]; rfl
  intro _ t q
  have here := mask.pull (t.trans l)
  refine (here.mem q).conj (Q := fun _ _ ↦ True) ?_
  refine here.len.all fun _ u j ↦ ?_
  have rowA := (a.pull (u.trans (t.trans l))).get (i := fun i ↦ i.2) j
  have rowB := (b.pull (u.trans (t.trans l))).get (i := fun i ↦ i.2) j
  have left := rowA.get (i := fun i ↦ i.1.1.2) (x.pull (u.trans t))
  have right := rowB.get (i := fun i ↦ i.1.2) (q.pull u)
  exact ((here.pull u).mem j).imp (left.disj right)

private theorem firstOr {C : ∀ i, Finset (Fin (m i))} {d : ∀ i, Fin (m i)}
    (mask : SP E (fun i ↦ .mask (C i))) (idx : SP E (fun i ↦ .idx (d i).val)) :
    SP E (fun i ↦ .idx (if h : (C i).Nonempty then (C i).min' h else d i).val) := by
  have live := (mask.len.any (R := fun i j ↦ j ∈ C i) (fun _ l j ↦ (mask.pull l).mem j)).iff
    (B := fun i ↦ (C i).Nonempty) (fun _ ↦ Iff.rfl)
  refine live.branchOn ?_ (fun _ l ↦ (idx.pull l).congr fun i ↦ by simp [i.property])
  intro F l
  have selected := mask.pull l
  let good (i : {i // (C i).Nonempty}) (j : Fin (m i.1)) :=
    j ∈ C i.1 ∧ ∀ k ∈ C i.1, j ≤ k
  have existsMin (i) : ∃ j, good i j :=
    ⟨(C i.1).min' i.2,min'_mem _ _,fun _ hk ↦ min'_le _ _ hk⟩
  refine (selected.len.selectIndex (R := good) existsMin ?_).congr fun i ↦ ?_
  · intro _ t j
    have all := (selected.len.pull t).all
      (R := fun (i : Steps (fun u : {i // (C i).Nonempty} ↦ m u.1)) k ↦ k ∈ C i.1.1 → i.2 ≤ k)
      (fun _ u k ↦ ((selected.pull (u.trans t)).mem k).imp ((j.pull u).le k))
    exact (((selected.pull t).mem j).conj all).iff fun _ ↦ Iff.rfl
  · have picked := pick_spec (existsMin i)
    have eq : Machine.pick (existsMin i) = (C i.1).min' i.2 :=
      le_antisymm (picked.2 _ (min'_mem _ _)) (min'_le _ _ picked.1)
    rw [eq,dite_eq_left i.property]

theorem copiesCode :
    open Matrix Module Function in
    open GroupConstrainedIP PathTest PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {m : Ω → ℕ} {B : ∀ i, Finset (Fin (m i))}
      {R S : ∀ i, Fin (m i) → Fin (m i) → Prop} {d : ∀ i, Fin (m i)},
      SP E (fun i ↦ .mask (B i)) → SP E (fun i ↦ grid (R i)) → SP E (fun i ↦ grid (S i)) →
      SP E (fun i ↦ .idx (d i).val) →
      SP E (fun i ↦ .idx (copies (B i) (R i) (S i) (d i)).val) := by
  intro Ω E m B R S d mask a b idx
  have candidates := choices mask a b
  refine ((candidates.mem idx).ite idx (firstOr candidates idx)).congr fun i ↦ ?_
  simp only [copies]
  split <;> rfl

end GroupOptimization.DeltaModularIP.Shared.PathSlots

/-! # Propagating a direction between groups active at the same slot -/

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset PathMarks
open scoped Classical

namespace Direction

variable {s m k : ℕ} {g : Fin m → Fin k} {α : Type} {x y : Fin s → Fin m → α}
    {A : Finset (Fin k)} {u v : Fin k} {i L : Fin s}

def closed (g : Fin m → Fin k) (x : Fin s → Fin m → α) (C : Set (Fin k)) :=
  ∀ L u v, u ∈ active g (x L) → v ∈ active g (x L) → u ∈ C → v ∈ C

def component (g : Fin m → Fin k) (x : Fin s → Fin m → α) (A : Finset (Fin k)) :
    Set (Fin k) := {u | ∀ C, closed g x C → (A : Set (Fin k)) ⊆ C → u ∈ C}

theorem inclusion (h : u ∈ A) : u ∈ component g x A := fun _ _ sub ↦ sub h

private theorem propagate {C : Set (Fin k)} (h : closed g x C)
    (hit : u ∈ component g x (active g (x i))) (inside : u ∈ C) :
    component g x (active g (x i)) ⊆ C := by
  intro v hv
  apply hv C h
  intro w hw
  by_contra out
  apply (show u ∉ C from hit Cᶜ (fun j a b ha hb aout bin ↦ aout (h j b a hb ha bin))
    (fun a ha ain ↦ out (h i a w ha hw ain))) inside

private theorem component_closed (g : Fin m → Fin k) (x : Fin s → Fin m → α)
    (A : Finset (Fin k)) : closed g x (component g x A) := by
  intro j a b ha hb h C hc sub
  exact hc j a b ha hb (h C hc sub)

theorem component_eq {j : Fin s} (hi : u ∈ component g x (active g (x i)))
    (hj : u ∈ component g x (active g (x j))) :
    component g x (active g (x i)) = component g x (active g (x j)) :=
  Set.Subset.antisymm (propagate (component_closed g x _) hi hj)
    (propagate (component_closed g x _) hj hi)

theorem witness {w : Fin m → α} (h : u ∈ active g w) :
    ∃ j l, g j = u ∧ g l = u ∧ w j ≠ w l := (mem_filter.mp h).2

/-- An active group at the second slot that is inactive at the first
must take the first cover value throughout. -/
private theorem forced {p q : α} (cover : ∀ a, x i a = p ∨ x L a = q)
    (inactive : u ∉ active g (x i)) (live : u ∈ active g (x L)) :
    ∀ j, g j = u → x i j = p := by
  intro j hj
  have fixed (a) (ha : g a = u) : x i a = x i j := by
    by_contra ne
    exact inactive (mem_filter.mpr ⟨mem_univ _,a,j,ha,hj,ne⟩)
  obtain ⟨a,b,ha,hb,diff⟩ := witness live
  by_contra ne
  have val (l) (hl : g l = u) : x L l = q :=
    (cover l).resolve_left (fun e ↦ ne ((fixed l hl).symm.trans e))
  exact diff ((val a ha).trans (val b hb).symm)

private theorem face {C : Finset (Fin k)} (h : i ∈ occurs g x C) :
    active g (x i) = C := (mem_filter.mp h).2

private theorem cover_at (ok : compatible univ x) (hi : i ∈ occurs g x A)
    (outside : v ∉ A) (live : v ∈ active g (x L)) :
    ∃ p q, (∀ a, x i a = p ∨ x L a = q) ∧
      ∀ w, w ∉ A → w ∈ active g (x L) → ∀ j, g j = w → x i j = p := by
  have ne : i ≠ L := by
    rintro rfl
    exact outside (face hi ▸ live)
  obtain ⟨p,q,h⟩ := ok i (mem_univ _) L (mem_univ _) ne
  exact ⟨p,q,h,fun w off hw ↦ forced h (by rwa [face hi]) hw⟩

theorem copyToward {a : Fin m} (source : g a ∈ A ∨ toward g x A (g a))
    (same : ∀ i ∈ occurs g x A, ∀ j, g j = u → x i j = x i a) : toward g x A u := by
  rcases source with inside | ⟨b,hb,fixed⟩ | ⟨J,var,aim⟩
  · exact Or.inl ⟨a,mem_filter.mpr ⟨mem_univ _,inside⟩,same⟩
  · exact Or.inl ⟨b,hb,fun i hi j hj ↦ (same i hi j hj).trans (fixed i hi a rfl)⟩
  refine Or.inr ⟨J,var,fun i hi j hj ↦ ?_⟩
  rw [same i hi j hj]
  exact aim i hi a rfl

theorem directs (ok : compatible univ x) (A : Finset (Fin k)) :
    closed g x {u | u ∈ A ∨ toward g x A u} := by
  intro L u v hu hv step
  change v ∈ A ∨ toward g x A v
  by_cases h : v ∈ A
  · exact Or.inl h
  right
  obtain ⟨a,b,ha,hb,diff⟩ := witness hu
  by_cases hit : u ∈ A
  · have mem (j) (hj : g j = u) : j ∈ carrier g A :=
      mem_filter.mpr ⟨mem_univ _,hj.symm ▸ hit⟩
    refine Or.inr ⟨L,⟨a,mem a ha,b,mem b hb,diff⟩,fun i hi j hj ↦ ?_⟩
    obtain ⟨p,q,cover,read⟩ := cover_at ok hi h hv
    rw [read v h hv j hj]
    exact ⟨q,fun l _ ↦ cover l⟩
  apply copyToward (a := a) (by rw [ha]; exact step)
  intro i hi j hj
  obtain ⟨p,_,_,read⟩ := cover_at ok hi h hv
  exact (read v h hv j hj).trans (read u hit hu a ha).symm

end Direction

end GroupOptimization.DeltaModularIP.Shared.PathSlots

/-! # Moving marks outside a component to a common representative -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset PathMarks
open scoped Classical

namespace Direction

variable {s m k : ℕ} {g : Fin m → Fin k} {α : Type} {x y : Fin s → Fin m → α}
    {A : Finset (Fin k)} {u v : Fin k} {i L : Fin s}

private theorem move_active {z w : Fin m → α} (h : move g z w) :
    active g w = active g z := by
  ext u
  constructor
  · intro hu
    obtain ⟨a,b,ha,hb,diff⟩ := witness hu
    exact mem_filter.mpr ⟨mem_univ _,a,b,ha,hb,fun eq ↦ diff (h.2.2 a b (ha.trans hb.symm) eq)⟩
  intro hu
  obtain ⟨a,b,ha,hb,diff⟩ := witness hu
  refine mem_filter.mpr ⟨mem_univ _,a,b,ha,hb,?_⟩
  rw [h.2.1 a (by rwa [ha]),h.2.1 b (by rwa [hb])]
  exact diff

private def anchor (g : Fin m → Fin k) (o : Fin m) (C : Set (Fin k)) :=
  if h : ∃ j, g j ∈ C then h.choose else o

private def redirect (g : Fin m → Fin k) (o : Fin m) (C : Set (Fin k)) (j : Fin m) :=
  if g j ∈ C then j else anchor g o C

private theorem adjust (g : Fin m → Fin k) (o : Fin m) (x : Fin s → Fin m → α)
    (ok : compatible univ x) : ∃ y, compatible univ y ∧ directed g y ∧ ∀ i, move g (x i) (y i) := by
  let C := fun i ↦ component g x (active g (x i))
  let y := fun i j ↦ x i (redirect g o (C i) j)
  have moved (i) : move g (x i) (y i) := by
    refine ⟨fun j ↦ ⟨_,rfl⟩,?_,?_⟩
    · intro j live
      have mem : g j ∈ C i := inclusion live
      simp [y,redirect,mem]
    intro j l same eq
    by_cases h : g l ∈ C i <;> simp [y,redirect,same,h,eq]
  have compat : compatible univ y := by
    intro i hi j hj ne
    by_cases eq : C i = C j
    · obtain ⟨p,q,cover⟩ := ok i hi j hj ne
      refine ⟨p,q,fun l ↦ ?_⟩
      simp only [y,eq]
      exact cover _
    refine ⟨x i (anchor g o (C i)),x j (anchor g o (C j)),fun l ↦ ?_⟩
    by_cases h : g l ∈ C i
    · have out : g l ∉ C j := fun e ↦ eq (component_eq h e)
      exact Or.inr (by simp [y,redirect,out])
    exact Or.inl (by simp [y,redirect,h])
  refine ⟨y,compat,?_,moved⟩
  intro A live occursA u out
  have eqC (i) (hi : i ∈ occurs g y A) : C i = component g x A := by
    have eq : active g (y i) = A := (mem_filter.mp hi).2
    rw [move_active (moved i)] at eq
    unfold C
    rw [eq]
  have closedX : closed g x {v | v ∈ A ∨ toward g y A v} := by
    intro L a b ha hb
    rw [← move_active (moved L)] at ha hb
    exact directs compat A L a b ha hb
  have inside (v) (hv : v ∈ component g x A) : v ∈ A ∨ toward g y A v :=
    hv _ closedX (fun _ h ↦ Or.inl h)
  by_cases hu : u ∈ component g x A
  · exact (inside u hu).resolve_left out
  obtain ⟨v,hv⟩ := live
  obtain ⟨L,hL⟩ := occursA
  have liveY : v ∈ active g (y L) := by rw [(mem_filter.mp hL).2]; exact hv
  obtain ⟨j,_,hj,_,_⟩ := witness liveY
  have existsMark : ∃ l, g l ∈ component g x A := ⟨j,by rw [hj]; exact inclusion hv⟩
  let a := anchor g o (component g x A)
  have ha : g a ∈ component g x A := by
    unfold a anchor
    rw [dite_eq_left existsMark]
    exact existsMark.choose_spec
  apply copyToward (a := a) (inside _ ha)
  intro i hi l hl
  change x i (redirect g o (C i) l) = x i (redirect g o (C i) a)
  rw [eqC i hi,redirect,redirect,hl,ite_eq_right hu,ite_eq_left ha]

end Direction

theorem direct :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode in
    ∀ {s m k : ℕ} {α : Type} (g : Fin m → Fin k) (x : Fin s → Fin m → α),
      compatible univ x → ∃ y, compatible univ y ∧ directed g y ∧ ∀ i, move g (x i) (y i) := by
  intro s m k α g x ok
  by_cases h : Nonempty (Fin m)
  · exact Direction.adjust g (Classical.choice h) x ok
  refine ⟨x,ok,?_,fun _ ↦ ⟨fun j ↦ ⟨j,rfl⟩,fun _ _ ↦ rfl,fun _ _ _ eq ↦ eq⟩⟩
  intro A live occ
  obtain ⟨u,hu⟩ := live
  obtain ⟨i,hi⟩ := occ
  rw [← (mem_filter.mp hi).2] at hu
  obtain ⟨j,_⟩ := Direction.witness hu
  exact (h ⟨j⟩).elim

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Reading all inactive positions using one comparison per group -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}
    {y : Fin s → Fin m → Bits r} {A : Finset (Fin k)} {B : Finset (Fin m)}
    {a : Fin k → Fin m} {i L : Fin s}

theorem copies_congr {R S U : Fin m → Fin m → Prop} {d : Fin m}
    (eq : ∀ j ∈ B, ∀ l ∈ B, R j l ↔ S j l) :
    copies B R U d = copies B S U d := by
  have h : B.filter (pointsTo B R U) = B.filter (pointsTo B S U) := by
    ext l
    simp only [mem_filter,pointsTo]
    constructor
    · rintro ⟨hl,q,hq,cover⟩
      exact ⟨hl,q,hq,fun j hj ↦ (cover j hj).imp_left (eq j hj l hl).mp⟩
    rintro ⟨hl,q,hq,cover⟩
    exact ⟨hl,q,hq,fun j hj ↦ (cover j hj).imp_left (eq j hj l hl).mpr⟩
  unfold copies
  rw [h]

theorem copies_mem (R S : Fin m → Fin m → Prop) {d : Fin m} (hd : d ∈ B) :
    copies B R S d ∈ B := by
  unfold copies
  dsimp only
  split
  · exact hd
  split
  · exact (mem_filter.mp (min'_mem _ _)).1
  exact hd

def constantHint (L : Fin s) (o : Fin m) : Hint s k m :=
  ⟨L,false,⟨∅,fun _ ↦ o,fun _ ↦ o⟩,o,true⟩

theorem chooseHints (hs : 0 < s) (hm : 0 < m) (src : accepts g T b x)
    (h : ∀ u, u ∉ A → resolved g x y A u) :
    ∃ f : Fin k → Hint s k m,
      ∀ i ∈ occurs g x A, ∀ j, g j ∉ A → ∀ R,
        (∀ v ∈ carrier g A, ∀ w ∈ carrier g A, R v w ↔ x i v = x i w) →
        let u := (f (g j)).read g T (carrier g A) R
        u ∈ carrier g A ∧ y i j = x i u := by
  have ex (u : Fin k) : ∃ p : Hint s k m, u ∉ A → ∀ i ∈ occurs g x A,
      ∀ j, g j = u → ∀ R, (∀ v ∈ carrier g A, ∀ w ∈ carrier g A, R v w ↔ x i v = x i w) →
        p.read g T (carrier g A) R ∈ carrier g A ∧ y i j = x i (p.read g T (carrier g A) R) := by
    by_cases ha : u ∈ A
    · exact ⟨constantHint ⟨0,hs⟩ ⟨0,hm⟩,fun q ↦ (q ha).elim⟩
    rcases h _ ha with ⟨d,hd,copy⟩|⟨L,d,hd,copy⟩
    · exact ⟨constantHint ⟨0,hs⟩ d,fun _ i hi j hj _ _ ↦ ⟨hd,copy i hi j hj⟩⟩
    obtain ⟨p,hp⟩ := trace_ok hm (src.1 L).2.1
    refine ⟨⟨L,b L,p,d,false⟩,?_⟩
    intro _ i hi j hj R eq
    simp only [Hint.read,Bool.false_eq_true,↓reduceIte,hp]
    rw [copies_congr (S := ker (x i)) eq]
    exact ⟨copies_mem _ _ hd,copy i hi j hj⟩
  choose f ok using ex
  exact ⟨f,fun i hi j hj ↦ ok (g j) hj i hi j rfl⟩

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Machine access to a bounded number of sample marks and trials -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}

structure Available (E : Env Ω) (p : ∀ i, Advice (s i) k (m i)) : Prop where
  lone : SP E (fun i ↦ .idx (p i).lone.val)
  cls : ∀ u, SP E (fun i ↦ .idx ((p i).ties.cls u).val)
  root : ∀ u, SP E (fun i ↦ .idx ((p i).ties.root u).val)
  used : ∀ u e, SP E (fun i ↦ .bit (decide (e ∈ (p i).ties.used u)))
  first : ∀ e, SP E (fun i ↦ .idx ((p i).ties.first e).val)
  last : ∀ e, SP E (fun i ↦ .idx ((p i).ties.last e).val)
  origin : SP E (fun i ↦ .idx (p i).o.val)
  base : ∀ u, SP E (fun i ↦ .idx ((p i).base u).val)
  ref : ∀ u, SP E (fun i ↦ .idx ((p i).hint u).ref.val)
  side : ∀ u, SP E (fun i ↦ .bit ((p i).hint u).side)
  meet : ∀ u e, SP E (fun i ↦ .bit (decide (e ∈ ((p i).hint u).pairs.meet)))
  left : ∀ u e, SP E (fun i ↦ .idx (((p i).hint u).pairs.a e).val)
  right : ∀ u e, SP E (fun i ↦ .idx (((p i).hint u).pairs.b e).val)
  guess : ∀ u, SP E (fun i ↦ .idx ((p i).hint u).guess.val)
  fixed : ∀ u, SP E (fun i ↦ .bit ((p i).hint u).fixed)

def designs {s r n m k : ℕ} (g : Fin m → Fin k) (T : Task s r n m) (G : Guide s k m) (b : Bool) :=
  Value.vec s fun i ↦ trialInput g (T i b) (design g T G i b)

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Enumerating all bounded tables of advice -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

def batch {s r n m k : ℕ} (g : Fin m → Fin k) (T : Task s r n m) (G : Guide s k m) :=
  Value.pair (designs g T G false) (designs g T G true)

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Splitting advice into fixed data, slot indices and mark indices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open GroupSFM GroupSFM.Machine Graphic.Grid
open scoped Classical

namespace RosterData

variable {s m k : ℕ}

abbrev Mode (k : ℕ) := Finset (Fin k) → (Fin k → Fin k) ×
  (Fin k → Finset (Pair k)) × (Fin k → Bool) × (Fin k → Finset (Pair k)) × (Fin k → Bool)

abbrev Row (k : ℕ) := Finset (Fin k) × Option (Fin k)

abbrev Mark (k : ℕ) := Finset (Fin k) × Option
  ((Fin k × Option Bool) ⊕ (Option (Fin k) × Pair k × Bool))

def build (w : Mode k) (x : Row k → Fin s) (y : Mark k → Fin m) : Guide s k m :=
  fun A ↦
    { lone := x (A,none)
      ties :=
        { cls := (w A).1
          root := fun u ↦ y (A,some (.inl (u,none)))
          used := (w A).2.1
          first := fun e ↦ y (A,some (.inr (none,e,false)))
          last := fun e ↦ y (A,some (.inr (none,e,true))) }
      o := y (A,none)
      base := fun u ↦ y (A,some (.inl (u,some false)))
      hint := fun u ↦
        { ref := x (A,some u)
          side := (w A).2.2.1 u
          pairs :=
            { meet := (w A).2.2.2.1 u
              a := fun e ↦ y (A,some (.inr (some u,e,false)))
              b := fun e ↦ y (A,some (.inr (some u,e,true))) }
          guess := y (A,some (.inl (u,some true)))
          fixed := (w A).2.2.2.2 u } }

theorem complete (G : Guide s k m) : ∃ w x y, build w x y = G := by
  let w : Mode k := fun A ↦ ((G A).ties.cls,(G A).ties.used,
    fun u ↦ ((G A).hint u).side,fun u ↦ ((G A).hint u).pairs.meet,fun u ↦ ((G A).hint u).fixed)
  let x : Row k → Fin s
    | (A,none) => (G A).lone
    | (A,some u) => ((G A).hint u).ref
  let y : Mark k → Fin m
    | (A,none) => (G A).o
    | (A,some (.inl (u,none))) => (G A).ties.root u
    | (A,some (.inl (u,some false))) => (G A).base u
    | (A,some (.inl (u,some true))) => ((G A).hint u).guess
    | (A,some (.inr (none,e,false))) => (G A).ties.first e
    | (A,some (.inr (none,e,true))) => (G A).ties.last e
    | (A,some (.inr (some u,e,false))) => ((G A).hint u).pairs.a e
    | (A,some (.inr (some u,e,true))) => ((G A).hint u).pairs.b e
  exact ⟨w,x,y,rfl⟩

private theorem bit {Ω : Type} (E : Env Ω) (b : Bool) : SP E (fun _ ↦ .bit b) := by
  cases b
  · exact Run.no E
  exact Run.yes E

theorem available {Ω : Type} {E : Env Ω} {s m : Ω → ℕ}
    (w : Mode k) {x : ∀ i, Row k → Fin (s i)} {y : ∀ i, Mark k → Fin (m i)}
    (hx : ∀ u, SP E (fun i ↦ .idx (x i u).val))
    (hy : ∀ u, SP E (fun i ↦ .idx (y i u).val)) (A : Finset (Fin k)) :
    Available E (fun i ↦ build w (x i) (y i) A) where
  lone := hx (A,none)
  cls u := Run.const E ((w A).1 u).val
  root u := hy (A,some (.inl (u,none)))
  used u e := bit E (decide (e ∈ (w A).2.1 u))
  first e := hy (A,some (.inr (none,e,false)))
  last e := hy (A,some (.inr (none,e,true)))
  origin := hy (A,none)
  base u := hy (A,some (.inl (u,some false)))
  ref u := hx (A,some u)
  side u := bit E ((w A).2.2.1 u)
  meet u e := bit E (decide (e ∈ (w A).2.2.2.1 u))
  left u e := hy (A,some (.inr (some u,e,false)))
  right u e := hy (A,some (.inr (some u,e,true)))
  guess u := hy (A,some (.inl (u,some true)))
  fixed u := bit E ((w A).2.2.2.2 u)

end RosterData

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Listing the designs encoded by every guide -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open GroupSFM GroupSFM.Machine Graphic.Grid RosterData
open scoped Classical

private theorem batchCode (dc : (
    open Finset Matrix Module Function in
    open GroupConstrainedIP PathCube PathTest BinaryCode PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}
      {G : ∀ i, Guide (s i) k (m i)},
      SP E (fun i ↦ input (g i) (T i)) → (∀ A, Available E (fun i ↦ G i A)) →
      ∀ b, SP E (fun i ↦ designs (g i) (T i) (G i) b)))
    {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}
    {j : Ω → Fin (Fintype.card (Mode k))}
    {x : ∀ i, Row k → Fin (s i)} {y : ∀ i, Mark k → Fin (m i)}
    (src : SP E (fun i ↦ input (g i) (T i))) (idx : SP E (fun i ↦ .idx (j i).val))
    (hx : ∀ u, SP E (fun i ↦ .idx (x i u).val))
    (hy : ∀ u, SP E (fun i ↦ .idx (y i u).val)) :
    SP E (fun i ↦ batch (g i) (T i) (build ((Fintype.equivFin (Mode k)).symm (j i)) (x i) (y i))) := by
  refine Run.finiteBranch (key := j)
    (body := fun a i ↦ batch (g i) (T i)
      (build ((Fintype.equivFin (Mode k)).symm a) (x i) (y i))) ?_ ?_
  · exact fun a ↦ (idx.eq (Run.const E a.val)).iff fun _ ↦ Fin.ext_iff.symm
  intro a
  have code := dc src (available ((Fintype.equivFin (Mode k)).symm a) hx hy)
  exact (code false).both (code true)

theorem listAdvice_of (dc : (
    open Finset Matrix Module Function in
    open GroupConstrainedIP PathCube PathTest BinaryCode PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}
      {G : ∀ i, Guide (s i) k (m i)},
      SP E (fun i ↦ input (g i) (T i)) → (∀ A, Available E (fun i ↦ G i A)) →
      ∀ b, SP E (fun i ↦ designs (g i) (T i) (G i) b))) :
    open Finset Matrix Module Function in
    open GroupConstrainedIP PathCube PathTest BinaryCode PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)},
      SP E (fun i ↦ input (g i) (T i)) →
      ∃ (d : Ω → ℕ) (G : ∀ i, Fin (d i) → Guide (s i) k (m i)),
        (∀ i, Surjective (G i)) ∧
        SP E (fun i ↦ .vec (d i) fun j ↦ batch (g i) (T i) (G i j)) := by
  intro Ω E s r n m k g T src
  obtain ⟨rows,rx⟩ := roster (Row k)
  obtain ⟨marks,ry⟩ := roster (Mark k)
  let d := fun i ↦ s i ^ Fintype.card (Row k) * m i ^ Fintype.card (Mark k) *
    Fintype.card (Mode k)
  let G := fun i (j : Fin (d i)) ↦ build ((Fintype.equivFin (Mode k)).symm (col j))
    (rows (s i) (row (row j))) (marks (m i) (col (row j)))
  refine ⟨d,G,?_,?_⟩
  · intro i guide
    obtain ⟨w,x,y,rfl⟩ := complete guide
    refine ⟨pack (pack ((rows (s i)).symm x) ((marks (m i)).symm y))
      ((Fintype.equivFin (Mode k)) w),?_⟩
    simp only [G,row_pack,col_pack,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  have ns : SP E (fun i ↦ .idx (s i)) := src.snd.snd.snd.fst.len
  have nm : SP E (fun i ↦ .idx (m i)) := src.snd.snd.fst.len
  have a := power (Fintype.card (Row k)) ns
  have b := power (Fintype.card (Mark k)) nm
  have pair := a.mul b
  have c := Run.const E (Fintype.card (Mode k))
  have count : SP E (fun i ↦ .idx (d i)) := pair.mul c
  refine count.vec fun D l j ↦ ?_
  have both := (pair.pull l).gridRow (c.pull l) j
  have slot := (a.pull l).gridRow (b.pull l) both
  have mark := (b.pull l).unpackVertex (a.pull l) both
  exact batchCode dc (Ω := Steps d) (E := D) (j := fun i ↦ col i.2)
    (s := fun i ↦ s i.1) (m := fun i ↦ m i.1) (r := fun i ↦ r i.1) (n := fun i ↦ n i.1)
    (g := fun i ↦ g i.1) (T := fun i ↦ T i.1)
    (x := fun i ↦ rows (s i.1) (row (row i.2)))
    (y := fun i ↦ marks (m i.1) (col (row i.2)))
    (src.pull l) ((c.pull l).unpackVertex (pair.pull l) j)
    (rx (Ω := Steps d) (n := fun i ↦ s i.1) (j := fun i ↦ row (row i.2)) (ns.pull l) slot)
    (ry (Ω := Steps d) (n := fun i ↦ m i.1) (j := fun i ↦ col (row i.2)) (nm.pull l) mark)

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Three sufficient forms for the local schema -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}
    {y : Fin s → Fin m → Bits r} {A : Finset (Fin k)} {B : Finset (Fin m)}
    {a : Fin k → Fin m} {i L : Fin s}

variable {t : Trial r n m} {u : Fin m → Bits r}

private theorem varies_self {α : Type} {w : Fin m → α} {j l : Fin m} (eq : g j = g l)
    (ne : w j ≠ w l) : g j ∈ active g w :=
  mem_filter.mpr ⟨mem_univ _,j,l,rfl,eq.symm,ne⟩

theorem empty_good (h : fits g t u) (o : Fin m) (none : active g t.z = ∅) :
    Schema.good ⟨fun _ ↦ g o,0⟩ g t u := by
  obtain ⟨_,_,X,sh,paths,_⟩ := h
  refine ⟨⟨fun _ ↦ 0,X,sh,paths,fun _ ↦ sh.root,?_⟩,?_⟩
  · intro j
    change (0 : Bits r) + 0 ∈ X
    rw [add_zero]
    exact sh.root
  intro v
  refine ⟨fun j l _ ↦ rfl,fun j l eq ↦ ?_⟩
  have same : t.z j = t.z l := by
    by_contra ne
    have mem : g j ∈ active g t.z := varies_self eq ne
    rw [none] at mem
    exact notMem_empty _ mem
  simp only [Schema.apply,Pi.zero_apply,same,sub_self]

theorem lone_good (hm : 0 < m) (h : fits g t u) :
    ∃ tie : Links k m, Schema.good ⟨tie.cls ∘ g,tie.relative g t.z⟩ g t u := by
  obtain ⟨tie,valid,preserve⟩ := exceptional hm h
  refine ⟨tie,valid,fun v ↦ ⟨preserve v,?_⟩⟩
  intro j l eq
  simp only [Schema.apply,Function.comp_apply,Links.relative,eq]
  abel

theorem common_good (h : fits g t u) (o : Fin m) (w : Fin m → Bits r)
    (base : ∃ j, ∀ l, w l = u l - u j) :
    Schema.good ⟨fun _ ↦ g o,w⟩ g t u := by
  obtain ⟨j,eq⟩ := base
  obtain ⟨_,agr,X,sh,paths,marks⟩ := h
  refine ⟨⟨fun _ ↦ u j,X,sh,paths,fun _ ↦ marks _,?_⟩,?_⟩
  · intro l
    change u j + w l ∈ X
    rw [eq,add_sub_cancel]
    exact marks _
  intro v
  refine ⟨fun a b e ↦ ?_,fun a b e ↦ ?_⟩
  · simp only [Schema.apply,eq,e]
  simp only [Schema.apply,eq]
  rw [← agr _ _ e]
  abel

def defaultAdvice (L : Fin s) (o : Fin m) : Advice s k m :=
  ⟨L,⟨id,fun _ ↦ o,fun _ ↦ ∅,fun _ ↦ o,fun _ ↦ o⟩,o,fun _ ↦ o,fun _ ↦ constantHint L o⟩

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube BinaryCode PathMarks
open scoped Classical

private theorem found_iff {s r m : ℕ} (Y : Table s r m) (b : Fin s → Bool) :
    found Y b ↔ TwoChoice.avoids (ban Y) b := by
  constructor
  · rintro ⟨good,pair⟩ i j (no | ⟨ne,no⟩)
    · exact no (good i)
    · exact no (pair i (Finset.mem_univ _) j (Finset.mem_univ _) ne)
  intro ok
  exact ⟨fun i ↦ by_contra fun no ↦ ok i i (.inl no),
    fun i _ j _ ne ↦ by_contra fun no ↦ ok i j (.inr ⟨ne,no⟩)⟩

theorem tableCorrect :
    open Finset Matrix Module Function in
    open PathTest in
    ∀ {s r m : ℕ} (Y : Table s r m), (∃ b, found Y b) ↔ found Y (chosen Y) := by
  intro s r m Y
  simp only [found_iff,chosen]
  exact TwoChoice.correct (ban Y)

private theorem marked {r m : ℕ} (x y : Fin m → Bits r) :
    (m = 0 ∨ ∃ a b, ∀ j, x j = x a ∨ y j = y b) ↔ covers x y := by
  constructor
  · rintro (rfl | ⟨a,b,h⟩)
    · exact ⟨0,0,fun j ↦ Fin.elim0 j⟩
    exact ⟨_,_,h⟩
  rintro ⟨u,v,h⟩
  by_cases zero : m = 0
  · exact Or.inl zero
  have replace (f : Fin m → Bits r) (w : Bits r) : ∃ a, ∀ j, f j = w → f j = f a := by
    by_cases present : ∃ a, f a = w
    · obtain ⟨a,ha⟩ := present
      exact ⟨a,fun _ hj ↦ hj.trans ha.symm⟩
    exact ⟨⟨0,Nat.pos_of_ne_zero zero⟩,fun j hj ↦ (present ⟨j,hj⟩).elim⟩
  obtain ⟨a,ha⟩ := replace x u
  obtain ⟨b,hb⟩ := replace y v
  exact Or.inr ⟨a,b,fun j ↦ (h j).imp (ha j) (hb j)⟩

private theorem equalCode {Ω : Type} {E : Env Ω} {r : Ω → ℕ} {x y : ∀ i, Bits (r i)}
    (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  have d := difference a b
  refine (d.len.all (R := fun i j ↦ ¬ (x i - y i) j ≠ 0)
    (fun _ l j ↦ ((d.pull l).get (i := fun i ↦ i.2) j).neg)).iff fun i ↦ ?_
  simp [funext_iff,sub_eq_zero]

theorem coversCode :
    open Finset Matrix Module Function in
    open PathTest in
    ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ}
      {x y : ∀ i, Fin (m i) → Bits (r i)},
      SP E (fun i ↦ BinaryCode.matrix (Matrix.of (x i))) →
      SP E (fun i ↦ BinaryCode.matrix (Matrix.of (y i))) →
      SP E (fun i ↦ .bit (decide (covers (x i) (y i)))) := by
  intro Ω E r m x y a b
  have pair : SP E (fun i ↦ .bit (decide (∃ u v, ∀ j, x i j = x i u ∨ y i j = y i v))) := by
    refine a.len.any fun _ p u ↦ ?_
    have xu := (a.pull p).get (i := fun i ↦ i.2) u
    refine (a.len.pull p).any fun _ q v ↦ ?_
    have yv := (b.pull (q.trans p)).get (i := fun i ↦ i.2) v
    refine (a.len.pull (q.trans p)).all fun _ l j ↦ ?_
    have xj := (a.pull (l.trans (q.trans p))).get (i := fun i ↦ i.2) j
    have yj := (b.pull (l.trans (q.trans p))).get (i := fun i ↦ i.2) j
    exact (equalCode xj (xu.pull (l.trans q))).disj (equalCode yj (yv.pull l))
  exact ((a.len.eq (Run.zero E)).disj pair).iff fun _ ↦ marked _ _

variable {Ω : Type} {E : Env Ω} {s r m : Ω → ℕ} {Y : ∀ i, Table (s i) (r i) (m i)}

private theorem conflicts (data : ∀ b, SP E (fun i ↦ tables (Y i) b)) (a b : Bool) :
    SP E (fun i ↦ TwoChoice.table (ban (Y i)) a b) := by
  refine (data a).len.vec fun _ l j ↦ ?_
  have x := ((data a).pull l).get (i := fun i ↦ i.2) j
  refine ((data b).len.pull l).vec fun _ p k ↦ ?_
  have y := ((data b).pull (p.trans l)).get (i := fun i ↦ i.2) k
  have no := (x.fst.pull p).neg
  have ne := ((j.pull p).eqFin k).neg
  have cover := coversCode (x.snd.pull p) y.snd
  exact (no.disj (ne.conj cover.neg)).iff fun _ ↦ Iff.rfl

private theorem picked (data : ∀ b, SP E (fun i ↦ tables (Y i) b))
    (answer : SP E (fun i ↦ TwoChoice.bits (chosen (Y i)))) :
    SP E (fun i ↦ positions fun j ↦ (Y i j (chosen (Y i) j)).y) := by
  refine answer.len.vec fun _ l j ↦ ?_
  have opt (b) := (((data b).pull l).get (i := fun i ↦ i.2) j).snd
  have bit := (answer.pull l).get (i := fun i ↦ i.2) j
  refine (bit.holds.ite (opt true) (opt false)).congr fun i ↦ ?_
  cases h : chosen (Y i.1) i.2 <;> simp [h]

theorem tableCode :
    open Finset Matrix Module Function in
    open PathTest in
    ∀ {Ω : Type} {E : Env Ω} {s r m : Ω → ℕ} {Y : ∀ i, Table (s i) (r i) (m i)},
      (∀ b, SP E (fun i ↦ tables (Y i) b)) → SP E (fun i ↦ result (Y i)) := by
  intro Ω E s r m Y data
  obtain ⟨answer,existsChoice⟩ := TwoChoice.program (conflicts data)
  have success : SP E (fun i ↦ .bit (decide (found (Y i) (chosen (Y i))))) :=
    existsChoice.iff fun i ↦ (TwoChoice.correct _).trans (found_iff _ _).symm
  have good := (Run.yes E).both (answer.both (picked data answer))
  have bad := (Run.no E).both (Run.no E)
  exact success.ite good bad

end GroupOptimization.DeltaModularIP.Shared.PathSlots

/-! # Reading a chart from bounded advice -/

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset GroupSFM GroupSFM.Machine PathCube PathTest BinaryCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}
    {p : ∀ i, Advice (s i) k (m i)} {z : ∀ i, Fin (m i) → Bits (r i)}

private theorem carrierCode (grp : SP E (fun i ↦ points (g i))) (A : Finset (Fin k)) :
    SP E (fun i ↦ .mask (carrier (g i) A)) := by
  have fixed : SP E (fun _ ↦ .mask A) := by
    refine Run.fixedVector fun u ↦ ?_
    cases decide (u ∈ A)
    · exact Run.no E
    · exact Run.yes E
  refine grp.len.mask fun _ l j ↦ ?_
  have key := (grp.pull l).get (i := fun i ↦ i.2) j
  exact ((fixed.pull l).mem key).iff fun _ ↦ by simp [carrier]

private theorem relCode (grp : SP E (fun i ↦ points (g i)))
    (mat : SP E (fun i ↦ matrix (Matrix.of (z i)))) (av : Available E p) :
    SP E (fun i ↦ matrix (Matrix.of (rel (g i) (z i) (p i).base))) := by
  have bases : SP E (fun i ↦ points (p i).base) := Run.fixedVector av.base
  refine grp.len.vec fun _ l j ↦ ?_
  have key := (grp.pull l).get (i := fun i ↦ i.2) j
  have pos := (bases.pull l).get (i := fun i ↦ g i.1 i.2) key
  exact difference ((mat.pull l).get (i := fun i ↦ i.2) j)
    ((mat.pull l).get (i := fun i ↦ (p i.1).base (g i.1 i.2)) pos)

private theorem kerCode (mat : SP E (fun i ↦ matrix (Matrix.of (z i)))) :
    SP E (fun i ↦ grid (ker (z i))) := by
  refine mat.len.vec fun _ l j ↦ ?_
  have a := (mat.pull l).get (i := fun i ↦ i.2) j
  refine (mat.len.pull l).vec fun _ q u ↦ ?_
  have b := (mat.pull (q.trans l)).get (i := fun i ↦ i.2) u
  have d := difference (a.pull q) b
  refine (d.len.all (R := fun i j ↦ ¬ (z i.1.1 i.1.2 - z i.1.1 i.2) j ≠ 0)
    (fun _ t j ↦ ((d.pull t).get (i := fun i ↦ i.2) j).neg)).iff fun i ↦ ?_
  simp [ker,funext_iff,sub_eq_zero]

private theorem readCode (arg : SP E (fun i ↦ input (g i) (T i))) (av : Available E p)
    {B : ∀ i, Finset (Fin (m i))} {R : ∀ i, Fin (m i) → Fin (m i) → Prop}
    (mask : SP E (fun i ↦ .mask (B i))) (rel : SP E (fun i ↦ grid (R i))) (u : Fin k) :
    SP E (fun i ↦ .idx (((p i).hint u).read (g i) (T i) (B i) (R i)).val) := by
  have a := (arg.snd.snd.snd.fst.get (i := fun i ↦ ((p i).hint u).ref) (av.ref u)).snd.snd
  have b := (arg.snd.snd.snd.snd.get (i := fun i ↦ ((p i).hint u).ref) (av.ref u)).snd.snd
  have chosen : SP E (fun i ↦ matrix (Matrix.of
      (T i ((p i).hint u).ref ((p i).hint u).side).z)) := by
    refine ((av.side u).holds.ite b a).congr fun i ↦ ?_
    cases ((p i).hint u).side <;> simp
  have contacts := contactsCode (p := fun i ↦ ((p i).hint u).pairs)
    arg.snd.snd.fst chosen (av.meet u) (av.left u) (av.right u)
  have alt := copiesCode mask rel contacts (av.guess u)
  refine ((av.fixed u).holds.ite (av.guess u) alt).congr fun i ↦ ?_
  simp only [Hint.read]
  split <;> rfl

private theorem originCode (arg : SP E (fun i ↦ input (g i) (T i))) (av : Available E p)
    (mat : SP E (fun i ↦ matrix (Matrix.of (z i)))) (A : Finset (Fin k)) :
    SP E (fun i ↦ points ((p i).origin (g i) (T i) A (z i))) := by
  have grp := arg.snd.snd.fst
  have mask := carrierCode grp A
  have eq := kerCode (relCode grp mat av)
  have reads := Run.fixedVector (readCode arg av mask eq)
  refine grp.len.vec fun _ l j ↦ ?_
  have key := (grp.pull l).get (i := fun i ↦ i.2) j
  have pos := (reads.pull l).get (i := fun i ↦ g i.1 i.2) key
  refine (((mask.pull l).mem j).ite j pos).congr fun i ↦ ?_
  simp only [carrier,mem_filter,mem_univ,true_and,Advice.origin]
  split <;> rfl

theorem chartCode :
    open Matrix Module Function in
    open GroupConstrainedIP PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}
      {p : ∀ i, Advice (s i) k (m i)} {j : ∀ i, Fin (s i)}
      {z : ∀ i, Fin (m i) → Bits (r i)},
      SP E (fun i ↦ input (g i) (T i)) → Available E p →
      SP E (fun i ↦ .idx (j i).val) → SP E (fun i ↦ matrix (Matrix.of (z i))) →
      ∀ A, SP E (fun i ↦ ((p i).chart (g i) (T i) A (j i) (z i)).encode) := by
  intro Ω E s r n m k g T p j z arg av idx mat A
  have grp := arg.snd.snd.fst
  have size := arg.snd.fst.fst
  have names : SP E (fun i ↦ points (fun _ : Fin (m i) ↦ g i (p i).o)) :=
    grp.len.vec fun _ l _ ↦ (grp.get (i := fun i ↦ (p i).o) av.origin).pull l
  by_cases empty : A = ∅
  · have zero : SP E (fun i ↦ matrix (Matrix.of (0 : Fin (m i) → Bits (r i)))) :=
      grp.len.vec fun _ l _ ↦ (size.pull l).vec fun F _ _ ↦ (Run.no F).congr fun _ ↦ by simp
    simp only [Advice.chart,ite_eq_left empty]
    exact names.both zero
  have lone := linksCode (h := fun i ↦ (p i).ties) size grp mat
    av.cls av.root av.used av.first av.last
  have orig := originCode arg av mat A
  have rows := relCode grp mat av
  have computed : SP E (fun i ↦ matrix (Matrix.of
      (rel (g i) (z i) (p i).base ∘ (p i).origin (g i) (T i) A (z i)))) := by
    refine grp.len.vec fun _ l x ↦ ?_
    have src := (orig.pull l).get (i := fun i ↦ i.2) x
    exact (rows.pull l).get (i := fun i ↦ (p i.1).origin (g i.1) (T i.1) A (z i.1) i.2) src
  refine ((idx.eqFin av.lone).ite lone (names.both computed)).congr fun i ↦ ?_
  simp only [Advice.chart,ite_eq_right empty]
  split <;> rfl

end GroupOptimization.DeltaModularIP.Shared.PathSlots

/-! # Recovering every repeated occurrence relative to one active mark -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}
    {y : Fin s → Fin m → Bits r} {A : Finset (Fin k)} {B : Finset (Fin m)}
    {a : Fin k → Fin m} {i L : Fin s}

theorem adviseAt (hs : 0 < s) (hm : 0 < m) (src : accepts g T b x)
    (mv : ∀ i, move g (x i) (y i))
    (h : A.Nonempty → (occurs g x A).Nonempty → ∀ u, u ∉ A → resolved g x y A u) :
    ∃ p : Advice s k m, ∀ i ∈ occurs g x A,
      (p.chart g T A i (T i (b i)).z).good g (T i (b i)) (y i) := by
  have ok (i) := move_fits (src.1 i) (mv i)
  let o : Fin m := ⟨0,hm⟩
  by_cases zero : A = ∅
  · refine ⟨defaultAdvice ⟨0,hs⟩ o,?_⟩
    intro i hi
    rw [Advice.chart,ite_eq_left zero]
    exact empty_good (ok i) _ ((sameActive (src.1 i).2.1).trans ((mem_filter.mp hi).2.trans zero))
  have live := nonempty_iff_ne_empty.mpr zero
  by_cases occ : (occurs g x A).Nonempty
  swap
  · exact ⟨defaultAdvice ⟨0,hs⟩ o,fun i hi ↦ (occ ⟨i,hi⟩).elim⟩
  obtain ⟨L,_,a,ha,join⟩ := anchors (g := g) src.2 A occ live
  obtain ⟨tie,good⟩ := lone_good hm (ok L)
  obtain ⟨f,read⟩ := chooseHints hs hm src (h live occ)
  let p : Advice s k m := ⟨L,tie,o,a,f⟩
  refine ⟨p,?_⟩
  intro i hi
  rw [Advice.chart,ite_eq_right zero]
  by_cases ne : i = L
  · subst i
    rw [ite_eq_left (show L = p.lone from rfl)]
    exact good
  rw [ite_eq_right (show i ≠ p.lone from ne)]
  obtain ⟨u,hu⟩ := live
  let z := (T i (b i)).z
  have agree := (src.1 i).2.1
  have off (j) (hj : j ∈ carrier g A) : rel g z a j = x i j - x i (a u) := by
    have hj' := (mem_filter.mp hj).2
    unfold rel z
    rw [← agree _ _ (ha _ hj').symm,join i hi ne _ hj' _ hu]
  have same (j) (hj : j ∈ carrier g A) (l) (hl : l ∈ carrier g A) :
      ker (rel g z a) j l ↔ x i j = x i l := by
    rw [ker,off j hj,off l hl,sub_left_inj]
  have fixed (j) (hj : g j ∈ A) : y i j = x i j :=
    (mv i).2.1 j (by rwa [(mem_filter.mp hi).2])
  have atOrigin (j) : p.origin g T A z j ∈ carrier g A ∧
      y i j = x i (p.origin g T A z j) := by
    unfold Advice.origin
    by_cases hj : g j ∈ A
    · rw [ite_eq_left hj]
      exact ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,fixed j hj⟩
    rw [ite_eq_right hj]
    exact read i hi j hj _ same
  apply common_good (ok i)
  refine ⟨a u,fun j ↦ ?_⟩
  change rel g z a (p.origin g T A z j) = _
  rw [off _ (atOrigin j).1,← (atOrigin j).2,fixed (a u) (by rwa [ha _ hu])]

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # Choosing the chart indexed by the active groups -/

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix GroupSFM GroupSFM.Machine PathTest PathCube BinaryCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r m s : Ω → ℕ} {k : ℕ}

theorem Available.pull {Ξ : Type} {F : Env Ξ} {π : Ξ → Ω}
    {p : ∀ i, Advice (s i) k (m i)} (h : Available E p) (l : Lift F E π) :
    Available F (fun i ↦ p (π i)) :=
  ⟨h.lone.pull l,fun u ↦ (h.cls u).pull l,fun u ↦ (h.root u).pull l,
    fun u e ↦ (h.used u e).pull l,fun e ↦ (h.first e).pull l,fun e ↦ (h.last e).pull l,
    h.origin.pull l,fun u ↦ (h.base u).pull l,fun u ↦ (h.ref u).pull l,
    fun u ↦ (h.side u).pull l,fun u e ↦ (h.meet u e).pull l,fun u e ↦ (h.left u e).pull l,
    fun u e ↦ (h.right u e).pull l,fun u ↦ (h.guess u).pull l,fun u ↦ (h.fixed u).pull l⟩

private theorem different {x y : ∀ i, Bits (r i)}
    (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ .bit (decide (x i ≠ y i))) := by
  have d := difference a b
  refine (d.len.any (R := fun i j ↦ (x i - y i) j ≠ 0)
    (fun _ l j ↦ (d.pull l).get (i := fun i ↦ i.2) j)).iff fun i ↦ ?_
  simp [Function.ne_iff,sub_eq_zero]

private theorem activeAt {g : ∀ i, Fin (m i) → Fin k} {z : ∀ i, Fin (m i) → Bits (r i)}
    (labels : SP E (fun i ↦ points (g i))) (values : SP E (fun i ↦ matrix (Matrix.of (z i))))
    (u : Fin k) : SP E (fun i ↦ .bit (decide (u ∈ active (g i) (z i)))) := by
  refine (labels.len.any (R := fun i j ↦ ∃ t, g i j = u ∧ g i t = u ∧ z i j ≠ z i t) ?_).iff
    fun _ ↦ by simp [active]
  intro _ l j
  have first := (labels.pull l).get (i := fun i ↦ i.2) j
  have x := (values.pull l).get (i := fun i ↦ i.2) j
  refine (labels.len.pull l).any fun F q t ↦ ?_
  have last := (labels.pull (q.trans l)).get (i := fun i ↦ i.2) t
  have y := (values.pull (q.trans l)).get (i := fun i ↦ i.2) t
  have a := (first.pull q).eqFin (j := fun _ ↦ u) (Run.const F u.val)
  have b := last.eqFin (j := fun _ ↦ u) (Run.const F u.val)
  exact a.conj (b.conj (different (x.pull q) y))

theorem activeCode :
    open Module Function in
    open GroupConstrainedIP PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {z : ∀ i, Fin (m i) → Bits (r i)},
      SP E (fun i ↦ points (g i)) → SP E (fun i ↦ matrix (Matrix.of (z i))) →
      ∀ A, SP E (fun i ↦ .bit (decide (active (g i) (z i) = A))) := by
  intro Ω E r m k g z labels values A
  refine (Run.fixedAll (P := fun i u ↦ u ∈ active (g i) (z i) ↔ u ∈ A) ?_).iff
    (fun _ ↦ Finset.ext_iff.symm)
  intro u
  have test := activeAt labels values u
  by_cases h : u ∈ A
  · exact test.iff fun _ ↦ by simp [h]
  exact test.neg.iff fun _ ↦ by simp [h]

theorem designsCode_of (charts : (
    open Module Function in
    open GroupConstrainedIP PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}
      {p : ∀ i, Advice (s i) k (m i)} {j : ∀ i, Fin (s i)}
      {z : ∀ i, Fin (m i) → Bits (r i)},
      SP E (fun i ↦ input (g i) (T i)) → Available E p →
      SP E (fun i ↦ .idx (j i).val) → SP E (fun i ↦ matrix (Matrix.of (z i))) →
      ∀ A, SP E (fun i ↦ ((p i).chart (g i) (T i) A (j i) (z i)).encode))) :
    open Module Function in
    open GroupConstrainedIP PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}
      {G : ∀ i, Guide (s i) k (m i)},
      SP E (fun i ↦ input (g i) (T i)) → (∀ A, Available E (fun i ↦ G i A)) →
      ∀ b, SP E (fun i ↦ designs (g i) (T i) (G i) b) := by
  intro Ω E s r n m k g T G arg avail b
  have entries : SP E (fun i ↦ data (T i) b) := by
    cases b
    · exact arg.snd.snd.snd.fst
    exact arg.snd.snd.snd.snd
  refine entries.len.vec fun F l j ↦ ?_
  have test := (entries.pull l).get (i := fun i ↦ i.2) j
  have labels := arg.snd.snd.fst.pull l
  let z (i : Steps s) := (T i.1 i.2 b).z
  let key (i : Steps s) := active (g i.1) (z i)
  have chart : SP F (fun i ↦ (design (g i.1) (T i.1) (G i.1) i.2 b).encode) := by
    refine Run.finiteBranch (key := key) (body := fun A i ↦
      ((G i.1 A).chart (g i.1) (T i.1) A i.2 (z i)).encode)
      (activeCode (Ω := Steps s) (g := fun i ↦ g i.1) (z := z) labels test.snd.snd) ?_
    intro A
    exact charts (Ω := Steps s) (g := fun i ↦ g i.1) (T := fun i ↦ T i.1)
      (j := fun i ↦ i.2) (z := z)
      (arg.pull l) ((avail A).pull l) j test.snd.snd A
  exact (arg.fst.pull l).both ((arg.snd.fst.pull l).both (labels.both (test.both chart)))

end GroupOptimization.DeltaModularIP.Shared.PathSlots

/-! # A table of candidate placements associated with one proposed guide -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

def planned (g : Fin m → Fin k) (T : Task s r n m) (G : Guide s k m) :=
  ∃ b x, accepts g T b x ∧ ∀ i, (design g T G i (b i)).good g (T i (b i)) (x i)

def handles (g : Fin m → Fin k) (T : Task s r n m) (G : Guide s k m) (Y : Table s r m) :=
  ∀ i a, assesses g (T i a) (design g T G i a) (Y i a)

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # A feasible guide survives the Boolean selection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

theorem answer :
    ∀ {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m} {G : Guide s k m}
      {Y : Table s r m}, handles g T G Y →
      (¬ planned g T G ∧ result Y = noResult) ∨
      ∃ z, reply g T (withResult z) ∧ result Y = withResult z := by
  intro s r n m k g T G Y h
  unfold result
  split
  · rename_i done
    have ok : accepts g T (chosen Y) (fun i ↦ (Y i (chosen Y i)).y) :=
      ⟨fun i ↦ (h _ _).1 (done.1 i),done.2⟩
    exact .inr ⟨_,.inr ⟨_,_,ok,rfl⟩,rfl⟩
  rename_i bad
  refine .inl ⟨?_,rfl⟩
  rintro ⟨b,x,ok,good⟩
  have close (i) := (h i (b i)).2 _ (ok.1 i) (good i)
  refine bad ((tableCorrect Y).mp ⟨b,fun i ↦ (close i).1,?_⟩)
  intro i hi j hj ne
  exact preserve _ _ _ _ (ok.2 i hi j hj ne) (close i).2 (close j).2

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # A bounded table suffices for all local choices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

theorem adviceExists :
    ∀ {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m},
      0 < s → 0 < m → possible g T →
      ∃ G : Guide s k m, ∃ b x, accepts g T b x ∧
        ∀ i, (design g T G i (b i)).good g (T i (b i)) (x i) := by
  rintro s r n m k g T hs hm ⟨b,x,hx⟩
  obtain ⟨y,ok,dir,mv⟩ := direct g x hx.2
  have src : accepts g T b y := ⟨fun i ↦ move_fits (hx.1 i) (mv i),ok⟩
  obtain ⟨z,done,mv',rule⟩ := uniform g y ok dir
  choose G read using fun A ↦ adviseAt hs hm src mv' (rule A)
  refine ⟨G,b,z,⟨fun i ↦ move_fits (src.1 i) (mv' i),done⟩,?_⟩
  intro i
  exact read _ i (mem_filter.mpr ⟨mem_univ _,(sameActive (src.1 i).2.1).symm⟩)

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end
