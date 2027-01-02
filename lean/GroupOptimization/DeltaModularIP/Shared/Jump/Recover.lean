import GroupOptimization.DeltaModularIP.Shared.Packet.Bracket

/-! # Shortest paths in an incidence relation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def touch (w : I → J → Prop) (x y : I) := ∃ c, w x c ∧ w y c

def chain (w : I → J → Prop) (p : Fin (d+1) → I) (q : Fin d → J) :=
  ∀ i, w (p i.castSucc) (q i) ∧ w (p i.succ) (q i)

def straight (w : I → J → Prop) (p : Fin (d+1) → I) (q : Fin d → J) :=
  Injective p ∧ Injective q ∧ ∀ i j, w (p i) (q j) ↔ i = j.castSucc ∨ i = j.succ

def levels (w : I → J → Prop) (p : Fin (d+1) → I) (f : I → ℕ) :=
  (∀ i, f (p i) = i.val) ∧ ∀ x y, touch w x y → f x ≤ f y + 1

end GroupOptimization.DeltaModularIP.Shared.Jump

end

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open scoped Classical

private def walk {I J : Type} (w : I → J → Prop) (a : I) : ℕ → I → Prop
  | 0, b => b = a
  | d+1, b => ∃ y, walk w a d y ∧ touch w y b

theorem distance :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Border Track Packet in
    ∀ {I J : Type} (w : I → J → Prop) (a b : I), Relation.ReflTransGen (touch w) a b →
      ∃ (d : ℕ) (p : Fin (d+1) → I) (q : Fin d → J) (f : I → ℕ),
        p 0 = a ∧ p (Fin.last d) = b ∧ chain w p q ∧ levels w p f := by
  intro I J w a b reach
  let ok (x : I) := ∃ d, walk w a d x
  let f (x : I) := if h : ok x then Nat.find h else 0
  have spec (x : I) (h : ok x) : walk w a (f x) x := by
    rw [show f x = Nat.find h from dite_eq_left h]
    exact Nat.find_spec h
  have least (x : I) (d : ℕ) (h : walk w a d x) : f x ≤ d := by
    have hx : ok x := ⟨d, h⟩
    rw [show f x = Nat.find hx from dite_eq_left hx]
    exact Nat.find_min' hx h
  have bound (x y : I) (adj : touch w x y) : f x ≤ f y + 1 := by
    by_cases hx : ok x
    · have hy : ok y := ⟨f x + 1, x, spec x hx, adj⟩
      obtain ⟨c, xc, yc⟩ := adj
      exact least x _ ⟨y, spec y hy, c, yc, xc⟩
    · rw [show f x = 0 from dite_eq_right hx]
      exact Nat.zero_le _
  have path (d : ℕ) (z : I) (h : walk w a d z) (eq : f z = d) :
      ∃ (p : Fin (d+1) → I) (q : Fin d → J),
        p 0 = a ∧ p (Fin.last d) = z ∧ chain w p q ∧ ∀ i, f (p i) = i.val := by
    induction d generalizing z with
    | zero =>
      refine ⟨fun _ ↦ z, Fin.elim0, h, rfl, fun i ↦ Fin.elim0 i, ?_⟩
      intro i
      exact eq.trans (by omega)
    | succ d ih =>
      obtain ⟨y, prev, c, yc, zc⟩ := h
      have dist : f y = d := by
        have low := bound z y ⟨c, zc, yc⟩
        have up := least y d prev
        omega
      obtain ⟨p, q, first, last, edges, pos⟩ := ih y prev dist
      let P : Fin (d+1+1) → I := Fin.snoc p z
      let Q : Fin (d+1) → J := Fin.snoc q c
      have old (i : Fin (d+1)) : P i.castSucc = p i := Fin.snoc_castSucc ..
      have endP : P (Fin.last (d+1)) = z := Fin.snoc_last ..
      refine ⟨P, Q, (old 0).trans first, endP, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases with
        | last =>
          change w (P (Fin.last d).castSucc) (Q (Fin.last d)) ∧
            w (P (Fin.last (d+1))) (Q (Fin.last d))
          rw [old, last, endP, show Q (Fin.last d) = c from Fin.snoc_last ..]
          exact ⟨yc, zc⟩
        | cast i =>
          change w (P i.castSucc.castSucc) (Q i.castSucc) ∧ w (P i.succ.castSucc) (Q i.castSucc)
          rw [old, old, show Q i.castSucc = q i from Fin.snoc_castSucc ..]
          exact edges i
      · intro i
        cases i using Fin.lastCases with
        | last => rw [endP]; exact eq
        | cast i => rw [old]; exact pos i
  have hb : ok b := by
    induction reach with
    | refl => exact ⟨0, rfl⟩
    | @tail x y _ adj ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨d+1, x, hd, adj⟩
  obtain ⟨p, q, first, last, edges, pos⟩ := path (f b) b (spec b hb) rfl
  exact ⟨f b, p, q, f, first, last, edges, pos, bound⟩

end GroupOptimization.DeltaModularIP.Shared.Jump

/-! # Extracting a repeated jump path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def arc (B : Band I J S T) (i : I) (j : J) := B.upper i j ≠ B.lower i j

def path (B : Band (Fin (d+1)) (Fin d) S T) :=
  ∀ i j, arc B i j ↔ i = j.castSucc ∨ i = j.succ

def contains (A : Chart R C S T) (d t : ℕ) :=
  ∃ (p : Fin t → Fin (d+1) → R) (q : Fin t → Fin d → C) (B : Band (Fin (d+1)) (Fin d) S T),
    Injective (uncurry p) ∧ Injective (uncurry q) ∧ recurring A B p q ∧ path B

def Extraction : Prop :=
  ∀ h d t : ℕ, 2 ≤ d → ∃ w : ℕ, ∀ {R C S T : Type}
    [Fintype R] [Fintype C] [Fintype S] [Fintype T] (A : Chart R C S T),
    Fintype.card S ≤ h → Fintype.card T ≤ h → valid A → w < linearWidth (normalized A) →
    contains A d t

end GroupOptimization.DeltaModularIP.Shared.Jump

end

/-! # Sampling the visits of a parallel family -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def loc (L : Plan A K n) (z : Fin k → I → R) (i : I) :=
  fun u ↦ L.pos (z u i)

structure Visits (L : Plan A K n) (p : Fin (m+2) → K)
    (x : Fin k → Fin (m+1) → C) (z : Fin k → Fin (m+2) → R) (b : Bool) : Prop where
  atRole : ∀ u i, L.place (z u i) = p i
  ordered : ∀ i, Injective (loc L z i)
  apart : crosses b (loc L z 0) (loc L z (Fin.last (m+1)))
  test : ∀ (i : Fin (m+2)) (j : Fin (m+1)), i = j.castSucc ∨ i = j.succ →
    ∀ u v, u ≠ v →
      (L.pos (z u i) < L.gap (p i) (x v j) ↔ L.pos (z u i) < L.pos (z v i))

end GroupOptimization.DeltaModularIP.Shared.Jump

end

/-! # Uniform samples of a parallel family -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def progress (L : Plan A K n) (z : Fin k → I → R) :=
  ∀ i, StrictMono (loc L z i) ∨ StrictAnti (loc L z i)

end GroupOptimization.DeltaModularIP.Shared.Jump

end

/-! # Recovering switch positions from a jump -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def zone [LinearOrder P] (a b : P) := Set.Ioc (min a b) (max a b)

structure Window (k r : ℕ) where
  prev : Fin r → Fin k
  mid : Fin r → Fin k
  post : Fin r → Fin k
  low : ∀ i, prev i < mid i
  high : ∀ i, mid i < post i
  sep : ∀ i j, i < j → post i < prev j

end GroupOptimization.DeltaModularIP.Shared.Jump

end

/-! # Reading jumps on disjoint windows of three copies -/

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Track Packet Border

theorem thirds :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ k r : ℕ, 3*r ≤ k → Nonempty (Window k r) := by
  intro k r large
  refine ⟨⟨fun i ↦ ⟨3*i.val,by omega⟩,fun i ↦ ⟨3*i.val+1,by omega⟩,
    fun i ↦ ⟨3*i.val+2,by omega⟩,?_,?_,?_⟩⟩
  · exact fun i ↦ Nat.lt_succ_self _
  · exact fun i ↦ Nat.lt_succ_self _
  intro i j ij
  simp only [Fin.lt_def]
  omega

private theorem opposite : ∀ x y b : ZMod 2, x ≠ y →
    (x = b ∧ y ≠ b) ∨ (y = b ∧ x ≠ b) := by decide

theorem recover :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T K I J : Type} {n k : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (B : Band I J S T) (z : Fin k → I → R) (x : Fin k → J → C) (p : I → K),
      recurring A B z x → (∀ u i, L.place (z u i) = p i) →
      ∀ i j, arc B i j → ∀ u v w, u < v → v < w →
        contacts L (p i) (x v j) ∧ L.gap (p i) (x v j) ∈ zone (loc L z i u) (loc L z i w) := by
  intro R C S T K I J n k A L B z x p rep places i j diff u v w uv vw
  have up : A.entry (z u i) (x v j) = B.upper i j := by
    have h := congrArg (fun M ↦ M.entry (u,i) (v,j)) rep
    simpa [tile,pick,uv] using h
  have down : A.entry (z w i) (x v j) = B.lower i j := by
    have h := congrArg (fun M ↦ M.entry (w,i) (v,j)) rep
    simpa [tile,pick,vw,vw.not_gt] using h
  have ne : A.entry (z u i) (x v j) ≠ A.entry (z w i) (x v j) := by
    rw [up,down]
    exact diff
  have split := opposite _ _ (L.base (p i) (x v j)) ne
  simp only [ne_eq, L.read _ _ _ (places u i), L.read _ _ _ (places w i), not_lt] at split
  rcases split with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · exact ⟨⟨⟨_,places u i,lo⟩,⟨_,places w i,hi⟩⟩,
      (min_le_left _ _).trans_lt lo,hi.trans (le_max_right _ _)⟩
  exact ⟨⟨⟨_,places w i,lo⟩,⟨_,places u i,hi⟩⟩,
    (min_le_right _ _).trans_lt lo,hi.trans (le_max_left _ _)⟩

variable {P : Type} [LinearOrder P]

private theorem zone_cmp {a b c d x y : P} (hx : x ∈ zone a b) (hy : y ∈ zone c d)
    (ac : a < c) (ad : a < d) (bc : b < c) (bd : b < d) : x < y :=
  hx.2.trans_lt ((max_lt (lt_min ac ad) (lt_min bc bd)).trans hy.1)

theorem separated :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {P : Type} [LinearOrder P] {k r : ℕ} (f : Fin k → P) (W : Window k r)
      (x y : Fin r → P), (StrictMono f ∨ StrictAnti f) →
      (∀ i, x i ∈ zone (f (W.prev i)) (f (W.post i))) →
      (∀ i, y i ∈ zone (f (W.prev i)) (f (W.post i))) →
      Injective x ∧ spaced x y := by
  intro P _ k r f W x y dir hx hy
  have cmp (i j : Fin r) (ij : i < j) :
      max (x i) (y i) < min (x j) (y j) ∨ max (x j) (y j) < min (x i) (y i) := by
    have sep := W.sep i j ij
    have hi := (W.low i).trans (W.high i)
    have hj := (W.low j).trans (W.high j)
    rcases dir with inc | dec
    · left
      calc
        _ ≤ max (f (W.prev i)) (f (W.post i)) := max_le (hx i).2 (hy i).2
        _ < min (f (W.prev j)) (f (W.post j)) := by
          rw [max_eq_right (inc hi).le, min_eq_left (inc hj).le]
          exact inc sep
        _ ≤ _ := le_min (hx j).1.le (hy j).1.le
    right
    calc
      _ ≤ max (f (W.prev j)) (f (W.post j)) := max_le (hx j).2 (hy j).2
      _ < min (f (W.prev i)) (f (W.post i)) := by
        rw [max_eq_left (dec hj).le, min_eq_right (dec hi).le]
        exact dec sep
      _ ≤ _ := le_min (hx i).1.le (hy i).1.le
  have space : spaced x y := by
    intro i j ne
    exact (lt_or_gt_of_ne ne).elim (cmp i j) (fun h ↦ (cmp j i h).symm)
  refine ⟨?_,space⟩
  intro i j same
  by_contra ne
  rcases space i j ne with h | h
  · exact ((le_max_left _ _).trans_lt (h.trans_le (min_le_left _ _))).ne same
  exact ((le_max_left _ _).trans_lt (h.trans_le (min_le_left _ _))).ne same.symm

theorem stillCross :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {P : Type} [LinearOrder P] {k r : ℕ} (f g : Fin k → P) (W : Window k r)
      (x y : Fin r → P) (b : Bool), crosses b f g →
      (∀ i, x i ∈ zone (f (W.prev i)) (f (W.post i))) →
      (∀ i, y i ∈ zone (g (W.prev i)) (g (W.post i))) →
      crosses b x y := by
  intro P _ k r f g W x y b cross hx hy i j
  cases b
  · exact zone_cmp (hy j) (hx i) (cross _ _) (cross _ _) (cross _ _) (cross _ _)
  exact zone_cmp (hx i) (hy j) (cross _ _) (cross _ _) (cross _ _) (cross _ _)

end GroupOptimization.DeltaModularIP.Shared.Jump

/-! # A repeated track at distinct roles occurs only at the two ends -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

theorem overlap :
    ∀ {K : Type} {m : ℕ} (p : Fin (m+2) → K), simple p →
      ∀ i j, p i = p j → i = j ∨ (i = 0 ∧ j = Fin.last (m+1)) ∨ (i = Fin.last (m+1) ∧ j = 0) := by
  intro K m p hs i j eq
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact Or.inl rfl
  · rename_i j
    exact Or.inr (Or.inr ⟨rfl,congrArg Fin.castSucc
      (hs.2 (show p j.castSucc = p ((0 : Fin (m+1)).castSucc) from eq.symm.trans hs.1.symm))⟩)
  · rename_i i
    exact Or.inr (Or.inl ⟨congrArg Fin.castSucc
      (hs.2 (show p i.castSucc = p ((0 : Fin (m+1)).castSucc) from eq.trans hs.1.symm)),rfl⟩)
  · exact Or.inl (congrArg Fin.castSucc (hs.2 eq))

theorem distinctRows :
    ∀ {R C S T K : Type} {n k m : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (z : Fin k → Fin (m+2) → R) (b : Bool),
      simple p → Visits L p x z b → clean z := by
  intro R C S T K n k m A L p x z b hp vz
  refine ⟨?_,fun i _ _ e ↦ vz.ordered i (congrArg L.pos e)⟩
  intro u i j eq
  have diff : z u 0 ≠ z u (Fin.last (m+1)) := by
    have lt := vz.apart u u
    intro e
    unfold loc at lt
    rw [e] at lt
    split at lt <;> exact lt_irrefl _ lt
  have same := (vz.atRole u i).symm.trans ((congrArg L.place eq).trans (vz.atRole u j))
  rcases overlap p hp i j same with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact e
  · exact (diff eq).elim
  · exact (diff eq.symm).elim

end GroupOptimization.DeltaModularIP.Shared.Jump

end

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Border Track Packet Function

theorem crossing :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T K : Type} {n k m : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (z : Fin k → Fin (m+2) → R)
      (b : Bool) (B : Band (Fin (m+2)) (Fin (m+1)) S T), 3 ≤ k →
      Visits L p x z b → progress L z → recurring A B z x → chain (arc B) id id := by
  intro R C S T K n k m A L p x z b B size visit prog recurs
  let u : Fin k := ⟨0, by omega⟩
  let v : Fin k := ⟨1, by omega⟩
  let w : Fin k := ⟨2, by omega⟩
  have uv : u < v := Nat.zero_lt_one
  have vw : v < w := by exact Nat.lt_succ_self 1
  have adjacent (i : Fin (m+2)) (j : Fin (m+1)) (h : i = j.castSucc ∨ i = j.succ) :
      arc B i j := by
    have test (a : Fin k) (ne : a ≠ v) :
        A.entry (z a i) (x v j) = L.base (p i) (x v j) ↔ loc L z i a < loc L z i v :=
      (L.read _ _ _ (visit.atRole a i)).trans (visit.test i j h a v ne)
    have read (a : Fin k) : A.entry (z a i) (x v j) =
        if a < v then B.upper i j else if v < a then B.lower i j else B.middle.entry i j :=
      congrArg (fun Z ↦ Z.entry (a, i) (v, j)) recurs
    intro eq
    have left := test u uv.ne
    have right := test w vw.ne'
    rw [read, ite_eq_left uv, eq] at left
    rw [read, ite_eq_right vw.not_gt, ite_eq_left vw] at right
    rcases prog i with inc | dec
    · exact (inc vw).not_gt (right.mp (left.mpr (inc uv)))
    · exact (dec uv).not_gt (left.mp (right.mpr (dec vw)))
  exact fun j ↦ ⟨adjacent _ j (.inl rfl), adjacent _ j (.inr rfl)⟩

theorem uniformVisits_of_rows (rows : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T K : Type} {n k m : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool),
      tight L → Family L p x b → ∃ z, Visits L p x z b)) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ h m t : ℕ, 3 ≤ t → ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T]
      {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (p : Fin (m+2) → K)
      (x : Fin k → Fin (m+1) → C) (b : Bool),
      valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → simple p →
      Family L p x b → (∀ u, Injective (x u)) → r ≤ k →
      ∃ (q : Fin t → Fin (m+1) → C) (z : Fin t → Fin (m+2) → R)
        (B : Band (Fin (m+2)) (Fin (m+1)) S T), Injective (uncurry z) ∧ Injective (uncurry q) ∧
        recurring A B z q ∧ Visits L p q z b ∧ progress L z ∧ chain (arc B) id id := by
  intro h m t size
  let Color := Fin (m+2) → Bool
  obtain ⟨r, select⟩ := sample (I := Fin (m+2)) (J := Fin (m+1)) h
    (Fintype.card Color) t size
  refine ⟨r, ?_⟩
  intro R C S T K _ _ n k A L p x b valid smallS smallT tight hs fam inj big
  obtain ⟨z, vz⟩ := rows L p x b tight fam
  have cleanX : clean x :=
    ⟨inj, fun j u v eq ↦ by_contra fun ne ↦ fam.separate u v ne j j eq⟩
  let col (u v : Fin k) : Color := fun i ↦ decide (loc L z i u < loc L z i v)
  obtain ⟨e, B, recurs, _, iz, ix, uniform⟩ := select smallS smallT (le_refl (Fintype.card Color))
    big A z x col valid (distinctRows L p x z b hs vz) cleanX
  have visit : Visits L p (x ∘ e) (z ∘ e) b :=
    { atRole := fun u ↦ vz.atRole (e u)
      ordered := fun i ↦ (vz.ordered i).comp e.injective
      apart := fun u v ↦ vz.apart (e u) (e v)
      test := fun i j adj u v ne ↦ vz.test i j adj (e u) (e v) (e.injective.ne ne) }
  have prog : progress L (z ∘ e) := by
    intro i
    let f := loc L (z ∘ e) i
    by_cases inc : ∃ u v, u < v ∧ f u < f v
    · obtain ⟨u, v, uv, lt⟩ := inc
      left
      intro a d ad
      have same : decide (f a < f d) = decide (f u < f v) := congrFun (uniform a d u v ad uv) i
      exact of_decide_eq_true (same.trans (decide_eq_true lt))
    · right
      intro u v uv
      exact lt_of_le_of_ne (le_of_not_gt fun lt ↦ inc ⟨u, v, uv, lt⟩)
        ((visit.ordered i).ne uv.ne')
  exact ⟨x ∘ e, z ∘ e, B, iz, ix, recurs, visit, prog,
    crossing L p _ _ b B size visit prog recurs⟩

end GroupOptimization.DeltaModularIP.Shared.Jump

/-! # Shortest incidence chains and their repeated prefixes -/

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Function Border Track

theorem geodesic :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Packet in
    ∀ {I J : Type} {d : ℕ} (w : I → J → Prop) (p : Fin (d+1) → I) (q : Fin d → J)
      (f : I → ℕ), chain w p q → levels w p f → straight w p q := by
  rintro I J d w p q f adj ⟨rank,bound⟩
  have dist (i j : Fin (d+1)) (c : J) (hi : w (p i) c) (hj : w (p j) c) :
      i.val ≤ j.val + 1 := by
    simpa only [rank] using bound (p i) (p j) ⟨c,hi,hj⟩
  have near (i : Fin (d+1)) (j : Fin d) (h : w (p i) (q j)) :
      j.val ≤ i.val ∧ i.val ≤ j.val+1 := by
    have l := dist j.succ i (q j) (adj j).2 h
    have r := dist i j.castSucc (q j) h (adj j).1
    simp only [Fin.val_succ,Fin.val_castSucc] at l r
    omega
  refine ⟨?_,?_,?_⟩
  · intro i j eq
    exact Fin.ext ((rank i).symm.trans ((congrArg f eq).trans (rank j)))
  · intro i j eq
    have a := (near i.castSucc j (eq ▸ (adj i).1)).1
    have b := (near j.castSucc i (eq.symm ▸ (adj j).1)).1
    exact Fin.ext (Nat.le_antisymm b a)
  intro i j
  constructor
  · intro hit
    have h := near i j hit
    simp only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
    omega
  rintro (rfl | rfl)
  · exact (adj j).1
  exact (adj j).2

theorem reach :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Packet in
    ∀ {I J : Type} {d : ℕ} (w : I → J → Prop) (p : Fin (d+1) → I) (q : Fin d → J),
      chain w p q → Relation.ReflTransGen (touch w) (p 0) (p (Fin.last d)) := by
  intro I J d w p q adj
  suffices ∀ i, Relation.ReflTransGen (touch w) (p 0) (p i) from this _
  intro i
  induction i using Fin.induction with
  | zero => exact .refl
  | succ i ih => exact ih.tail ⟨q i,adj i⟩

private theorem cast_inj {d l : ℕ} (h : d ≤ l) : Injective (Fin.castLE h) :=
  fun _ _ eq ↦ Fin.ext (congrArg (@Fin.val l) eq)

theorem pathPrefix :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Packet in
    ∀ {R C S T I J : Type} {k d t l : ℕ} (A : Chart R C S T) (B : Band I J S T)
      (p : Fin k → I → R) (q : Fin k → J → C), Injective (uncurry p) → Injective (uncurry q) →
      recurring A B p q → ∀ (u : Fin (l+1) → I) (v : Fin l → J), straight (arc B) u v →
      d ≤ l → t ≤ k → contains A d t := by
  rintro R C S T I J k d t l A B p q ip iq rep u v ⟨iu,iv,adj⟩ dl tk
  let a := u ∘ Fin.castLE (Nat.succ_le_succ dl)
  let b := v ∘ Fin.castLE dl
  let P := fun i : Fin t ↦ p (Fin.castLE tk i) ∘ a
  let Q := fun i : Fin t ↦ q (Fin.castLE tk i) ∘ b
  refine ⟨P,Q,narrow B a b,?_,?_,?_,?_⟩
  · exact ip.comp ((cast_inj tk).prodMap (iu.comp (cast_inj (Nat.succ_le_succ dl))))
  · exact iq.comp ((cast_inj tk).prodMap (iv.comp (cast_inj dl)))
  · have eq : tile (narrow B a b) t =
        pick (tile B k) (Prod.map (Fin.castLE tk) a) (Prod.map (Fin.castLE tk) b) := by
      simp [tile, narrow, pick, Function.comp_def]
    unfold recurring
    rw [eq, ← rep]
    rfl
  intro i j
  change arc B (u (Fin.castLE (Nat.succ_le_succ dl) i)) (v (Fin.castLE dl j)) ↔ _
  rw [adj]
  simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ,Fin.val_castLE]

end GroupOptimization.DeltaModularIP.Shared.Jump

/-! # Rows immediately preceding the contacts of a family -/

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Track Packet Function

private theorem before_test {n : ℕ} {a b x y : Fin (n+1)}
    (ha : a.val + 1 = x.val) (hb : b.val + 1 = y.val) (ne : x ≠ y) :
    a < y ↔ a < b := by omega

theorem sampleRows :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T K : Type} {n k m : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool),
      tight L → Family L p x b → ∃ z, Visits L p x z b := by
  intro R C S T K n k m A L p x b tightL fam
  let link : Fin (m+2) → Fin (m+1) := Fin.lastCases (Fin.last m) id
  have step (i : Fin (m+1)) : link i.castSucc = i := by simp [link]
  have last : link (Fin.last (m+1)) = Fin.last m := by simp [link]
  have select (u : Fin k) (i : Fin (m+2)) :
      ∃ r, L.place r = p i ∧ (L.pos r).val + 1 = (L.gap (p i) (x u (link i))).val := by
    apply tightL
    cases i using Fin.lastCases with
    | last => rw [last]; exact (fam.visit (Fin.last m) u).2
    | cast j => rw [step]; exact (fam.visit j u).1
  choose z place prior using select
  have depart (u : Fin k) (i : Fin (m+1)) :
      (L.pos (z u i.castSucc)).val + 1 = (L.gap (p i.castSucc) (x u i)).val := by
    simpa only [step] using prior u i.castSucc
  have arrive (u : Fin k) :
      (L.pos (z u (Fin.last (m+1)))).val + 1 = (finish L p x u).val := by
    simpa only [last,finish] using prior u (Fin.last (m+1))
  have distinct (i : Fin (m+2)) : Injective (fun u ↦ L.gap (p i) (x u (link i))) := by
    cases i using Fin.lastCases with
    | last => simp only [last]; exact fam.last
    | cast j => simp only [step]; exact (ends L p x b fam j).1
  refine ⟨z,place,?_,?_,?_⟩
  · intro i u v eq
    apply distinct i
    apply Fin.ext
    rw [← prior,← prior]
    exact congrArg (fun j : Fin (n+1) ↦ j.val + 1) eq
  · intro u v
    have first : (loc L z 0 u).val + 1 = (start L p x u).val := depart u 0
    have final : (loc L z (Fin.last (m+1)) v).val + 1 = (finish L p x v).val := arrive v
    have cross := fam.cross u v
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at cross ⊢ <;> omega
  rintro i j (rfl | rfl) u v ne
  · exact before_test (depart u j) (depart v j) (fun eq ↦ ne ((ends L p x b fam j).1 eq))
  cases j using Fin.lastCases with
  | last => exact before_test (arrive u) (arrive v) (fun eq ↦ ne (fam.last eq))
  | cast j =>
    have a := depart u j.succ
    have d := depart v j.succ
    have h := fam.spans j u v ne
    change L.pos (z u j.succ.castSucc) < L.gap (p j.succ.castSucc) (x v j.castSucc) ↔
      L.pos (z u j.succ.castSucc) < L.pos (z v j.succ.castSucc)
    simp only [max_lt_iff,lt_min_iff] at h
    omega

end GroupOptimization.DeltaModularIP.Shared.Jump

/-! # Homogeneous sampling along a return itinerary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem uniformVisits :
    open Relations Border Track Packet in
    ∀ h m t : ℕ, 3 ≤ t → ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T]
      {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (p : Fin (m+2) → K)
      (x : Fin k → Fin (m+1) → C) (b : Bool),
      valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → simple p →
      Family L p x b → (∀ u, Injective (x u)) → r ≤ k →
      ∃ (q : Fin t → Fin (m+1) → C) (z : Fin t → Fin (m+2) → R)
        (B : Band (Fin (m+2)) (Fin (m+1)) S T), Injective (uncurry z) ∧ Injective (uncurry q) ∧
        recurring A B z q ∧ Visits L p q z b ∧ progress L z ∧ chain (arc B) id id := uniformVisits_of_rows sampleRows

end GroupOptimization.DeltaModularIP.Shared.Jump

end

/-! # An induced path between two connected roles -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem shortest :
    open Relations Border Track Packet in
    ∀ {I J : Type} (w : I → J → Prop) (a b : I), Relation.ReflTransGen (touch w) a b →
      ∃ (d : ℕ) (p : Fin (d+1) → I) (q : Fin d → J),
        p 0 = a ∧ p (Fin.last d) = b ∧ straight w p q := by
  intro I J w a b connected
  obtain ⟨d,p,q,f,first,last,steps,dist⟩ := distance w a b connected
  exact ⟨d,p,q,first,last,geodesic w p q f steps dist⟩

end GroupOptimization.DeltaModularIP.Shared.Jump

end

/-! # A short induced path gives a forbidden parallel family -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

theorem longPath_of_restore (takeThirds : (
    ∀ k r : ℕ, 3*r ≤ k → Nonempty (Window k r))) (simpPath : (
    ∀ {K : Type} {m l : ℕ} (p : Fin (m+2) → K) (u : Fin (l+2) → Fin (m+2)),
      simple p → Injective u → u 0 = 0 → u (Fin.last (l+1)) = Fin.last (m+1) → simple (p ∘ u)))
    (retry : (
    ∀ {R C S T K : Type} {n k m l r : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (z : Fin k → Fin (m+2) → R)
      (b : Bool) (B : Band (Fin (m+2)) (Fin (m+1)) S T), Injective (uncurry x) →
      recurring A B z x → Visits L p x z b → progress L z →
      ∀ (u : Fin (l+2) → Fin (m+2)) (v : Fin (l+1) → Fin (m+1)), chain (arc B) u v →
        u 0 = 0 → u (Fin.last (l+1)) = Fin.last (m+1) →
        ∀ W : Window k r, Family L (p ∘ u) (fun a ↦ x (W.mid a) ∘ v) b)) :
    ∀ {R C S T K : Type} {n k m d t : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (z : Fin k → Fin (m+2) → R)
      (b : Bool) (B : Band (Fin (m+2)) (Fin (m+1)) S T),
      Injective (uncurry z) → Injective (uncurry x) → recurring A B z x →
      Visits L p x z b → progress L z → chain (arc B) id id →
      simple p → restrained L d → 3 * count d ≤ k → t ≤ k → contains A d t := by
  intro R C S T K n k m d t A L p x z b B iz ix same visits prog steps cleanP small large size
  obtain ⟨l,u,v,first,last,line⟩ :=
    shortest (arc B) _ _ (reach (arc B) id id steps)
  by_cases len : d ≤ l
  · exact pathPrefix A B z x iz ix same u v line len size
  change u 0 = 0 at first
  change u (Fin.last l) = Fin.last (m+1) at last
  cases l with
  | zero =>
    have bad : (0 : Fin (m+2)) = Fin.last (m+1) := first.symm.trans last
    have eq : 0 = m+1 := congrArg Fin.val bad
    omega
  | succ l =>
    obtain ⟨W⟩ := takeThirds k (count d) large
    have ch : chain (arc B) u v := fun i ↦
      ⟨(line.2.2 _ _).mpr (Or.inl rfl),(line.2.2 _ _).mpr (Or.inr rfl)⟩
    have fam := retry L p x z b B ix same visits prog u v ch first last W
    have loop := simpPath p u cleanP line.1 first last
    have tooFew := small (m := l) (by omega) _ _ _ loop fam
    unfold count at tooFew
    omega

theorem boundedFamily_of_path (long : (
    ∀ {R C S T K : Type} {n k m d t : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (z : Fin k → Fin (m+2) → R)
      (b : Bool) (B : Band (Fin (m+2)) (Fin (m+1)) S T),
      Injective (uncurry z) → Injective (uncurry x) → recurring A B z x →
      Visits L p x z b → progress L z → chain (arc B) id id →
      simple p → restrained L d → 3 * count d ≤ k → t ≤ k → contains A d t)) :
    ∀ h d t m : ℕ, ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T]
      {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (p : Fin (m+2) → K)
      (x : Fin k → Fin (m+1) → C) (b : Bool),
      valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → simple p →
      Family L p x b → (∀ u, Injective (x u)) → restrained L d → ¬contains A d t → k ≤ r := by
  intro h d t m
  let s := 3 * count d + t
  have size : 3 ≤ s := by unfold s count; omega
  obtain ⟨r,extract⟩ := uniformVisits h m s size
  refine ⟨r,?_⟩
  intro R C S T K _ _ n k A L p x b good hs ht htight loop fam inside small none
  by_contra! many
  obtain ⟨q,z,B,iz,iq,same,vz,prog,ch⟩ :=
    extract L p x b good hs ht htight loop fam inside many.le
  exact none (long L p q z b B iz iq same vz prog ch loop small (Nat.le_add_right _ _)
    (Nat.le_add_left _ _))

end GroupOptimization.DeltaModularIP.Shared.Jump

end

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Function Border Track Packet

theorem simpleSubpath :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {K : Type} {m l : ℕ} (p : Fin (m+2) → K) (u : Fin (l+2) → Fin (m+2)),
      simple p → Injective u → u 0 = 0 → u (Fin.last (l+1)) = Fin.last (m+1) → simple (p ∘ u) := by
  intro K m l p u hp inj first last
  refine ⟨by rw [comp_apply, comp_apply, first, last, hp.1], ?_⟩
  have off (i : Fin (l+1)) : u i.castSucc ≠ Fin.last (m+1) := by
    rw [← last]
    exact inj.ne (Fin.castSucc_lt_last i).ne
  intro i j eq
  rcases overlap p hp _ _ eq with same | ⟨_, bad⟩ | ⟨bad, _⟩
  · exact Fin.castSucc_injective _ (inj same)
  · exact (off j bad).elim
  · exact (off i bad).elim

theorem restore :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T K : Type} {n k m l r : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (z : Fin k → Fin (m+2) → R)
      (b : Bool) (B : Band (Fin (m+2)) (Fin (m+1)) S T), Injective (uncurry x) →
      recurring A B z x → Visits L p x z b → progress L z →
      ∀ (u : Fin (l+2) → Fin (m+2)) (v : Fin (l+1) → Fin (m+1)), chain (arc B) u v →
        u 0 = 0 → u (Fin.last (l+1)) = Fin.last (m+1) →
        ∀ W : Window k r, Family L (p ∘ u) (fun a ↦ x (W.mid a) ∘ v) b := by
  intro R C S T K n k m l r A L p x z b B inj rep visits prog u v edges first last W
  have read (i j) (adj : arc B (u i) (v j)) (a : Fin r) :=
    recover L B z x p rep visits.atRole _ _ adj _ _ _ (W.low a) (W.high a)
  let q := fun a ↦ x (W.mid a) ∘ v
  have left (a) : start L (p ∘ u) q a ∈
      zone (loc L z (u 0) (W.prev a)) (loc L z (u 0) (W.post a)) :=
    (read _ _ (edges 0).1 a).2
  have right (a) : finish L (p ∘ u) q a ∈
      zone (loc L z (u (Fin.last (l+1))) (W.prev a)) (loc L z (u (Fin.last (l+1))) (W.post a)) :=
    (read _ _ (edges (Fin.last l)).2 a).2
  refine ⟨?_, ?_, (separated _ W _ _ (prog _) left left).1,
    (separated _ W _ _ (prog _) right right).1, ?_, ?_⟩
  · exact fun i a ↦ ⟨(read _ _ (edges i).1 a).1, (read _ _ (edges i).2 a).1⟩
  · have inc : StrictMono W.mid := fun i j lt ↦
      (W.high i).trans ((W.sep i j lt).trans (W.low j))
    intro i j ne s t eq
    have same : (W.mid i, v s) = (W.mid j, v t) := inj eq
    exact ne (inc.injective (congrArg Prod.fst same))
  · have cross : crosses b (loc L z (u 0)) (loc L z (u (Fin.last (l+1)))) := by
      rw [first, last]
      exact visits.apart
    exact stillCross _ _ W _ _ b cross left right
  · intro i
    exact (separated _ W _ _ (prog (u i.succ.castSucc))
      (fun a ↦ (read _ _ (edges i.castSucc).2 a).2)
      (fun a ↦ (read _ _ (edges i.succ).1 a).2)).2

end GroupOptimization.DeltaModularIP.Shared.Jump

/-! # Bounding arbitrary parallel families by excluding a jump path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem longPath :
    open Relations Border Track Packet in
    ∀ {R C S T K : Type} {n k m d t : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (z : Fin k → Fin (m+2) → R)
      (b : Bool) (B : Band (Fin (m+2)) (Fin (m+1)) S T),
      Injective (uncurry z) → Injective (uncurry x) → recurring A B z x →
      Visits L p x z b → progress L z → chain (arc B) id id →
      simple p → restrained L d → 3 * count d ≤ k → t ≤ k → contains A d t := longPath_of_restore thirds simpleSubpath restore

theorem boundedFamily :
    open Relations Border Track Packet in
    ∀ h d t m : ℕ, ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T]
      {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (p : Fin (m+2) → K)
      (x : Fin k → Fin (m+1) → C) (b : Bool),
      valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → simple p →
      Family L p x b → (∀ u, Injective (x u)) → restrained L d → ¬contains A d t → k ≤ r := boundedFamily_of_path longPath

end GroupOptimization.DeltaModularIP.Shared.Jump

end
