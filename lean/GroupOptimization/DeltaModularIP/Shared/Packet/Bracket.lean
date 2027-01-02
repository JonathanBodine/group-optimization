import GroupOptimization.DeltaModularIP.Shared.Track.Cells

/-! # Disjoint homogeneous row and column samples -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def clean (q : I → J → C) :=
  (∀ i, Injective (q i)) ∧ (∀ j, Injective (fun i ↦ q i j))

end GroupOptimization.DeltaModularIP.Shared.Packet

end

/-! # Removing collisions from homogeneous samples -/

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Function Border Track
open scoped Classical

theorem cleanUp :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations in
    ∀ {J C : Type} {t : ℕ} (q : Fin t → J → C), 3 ≤ t → clean q →
      (∀ i j u v, i < j → u < v → ∀ a b, (q i a = q j b ↔ q u a = q v b)) →
      Injective (uncurry q) := by
  intro J C t q large cq same
  let u : Fin t := ⟨0,by omega⟩
  let v : Fin t := ⟨1,by omega⟩
  let w : Fin t := ⟨2,by omega⟩
  have cross (i j : Fin t) (ij : i < j) (a b : J) : q i a ≠ q j b := by
    intro eq
    have h₁ := (same i j u v ij (by simp [u,v,Fin.lt_def]) a b).mp eq
    have h₂ := (same i j u w ij (by simp [u,w,Fin.lt_def]) a b).mp eq
    have vw : v < w := by simp [v,w,Fin.lt_def]
    exact vw.ne (cq.2 b (h₁.symm.trans h₂))
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact (cross i j lt a b eq).elim
  · exact Prod.ext rfl (cq.1 i eq)
  exact (cross j i gt b a eq.symm).elim

private noncomputable def collisions {I R : Type} {m : ℕ} (p : Fin m → I → R)
    (i j : Fin m) (a b : I) : Bool := decide (p i a = p j b)

private theorem extract {I R : Type} {m t : ℕ} (e : Fin t ↪o Fin m) (large : 3 ≤ t)
    {p : Fin m → I → R} (cp : clean p)
    (same : ∀ i j u v, i < j → u < v →
      collisions p (e i) (e j) = collisions p (e u) (e v)) :
    Injective (uncurry (p ∘ e)) := by
  apply cleanUp _ large ⟨fun i ↦ cp.1 (e i),fun a ↦ (cp.2 a).comp e.injective⟩
  intro i j u v ij uv a b
  simpa [collisions] using congrFun (congrFun (same i j u v ij uv) a) b

theorem sample :
    open Finset Matrix Module Binary Cap Saturation in
    open Relations in
    ∀ {I J : Type} [Fintype I] [Fintype J] (h k t : ℕ), 3 ≤ t →
      ∃ n : ℕ, ∀ {R C S T L : Type} [Fintype S] [Fintype T] [Fintype L] {m : ℕ},
      Fintype.card S ≤ h → Fintype.card T ≤ h → Fintype.card L ≤ k → n ≤ m →
      ∀ (A : Chart R C S T) (p : Fin m → I → R) (q : Fin m → J → C) (col : Fin m → Fin m → L),
      valid A → clean p → clean q →
      ∃ (e : Fin t ↪o Fin m) (B : Band I J S T), recurring A B (p ∘ e) (q ∘ e) ∧
        valid (tile B t) ∧ Injective (uncurry (p ∘ e)) ∧ Injective (uncurry (q ∘ e)) ∧
        (∀ i j u v, i < j → u < v → col (e i) (e j) = col (e u) (e v)) := by
  intro I J _ _ h k t large
  let Extra := (I → I → Bool) × (J → J → Bool)
  obtain ⟨n,select⟩ := uniform (I := I) (J := J) h (k * Fintype.card Extra) t (by omega)
  refine ⟨n,?_⟩
  intro R C S T L _ _ _ m hs ht small big A p q col good cp cq
  let color (i j : Fin m) : L × Extra := (col i j,collisions p i j,collisions q i j)
  have count : Fintype.card (L × Extra) ≤ k * Fintype.card Extra := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_right _ small
  obtain ⟨e,B,recurs,same⟩ := select hs ht count big A p q color
  have ip := extract e large cp fun i j u v ij uv ↦
    congrArg (fun c ↦ c.2.1) (same i j u v ij uv)
  have iq := extract e large cq fun i j u v ij uv ↦
    congrArg (fun c ↦ c.2.2) (same i j u v ij uv)
  exact ⟨e,B,recurs,uniformValid A B _ _ good ip iq recurs,ip,iq,
    fun i j u v ij uv ↦ congrArg Prod.fst (same i j u v ij uv)⟩

end GroupOptimization.DeltaModularIP.Shared.Packet

/-! # An alternating cycle in a sequence of samples -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def flips (A : Chart R C S T) (p : Fin n → R) (q : Fin n → C) (b : Bool) :=
  ∀ i j, (if b then i < j else j < i) → A.entry (p i) (q j) ≠ A.entry (p j) (q j)

def turns (A : Chart R C S T) (p : Fin n → I → R) (q : Fin n → I → C)
    (f : I → I) (b : Bool) :=
  ∀ i, flips A (fun u ↦ p u i) (fun u ↦ q u i) b ∧
    flips A (fun u ↦ p u (f i)) (fun u ↦ q u i) (!b)

end GroupOptimization.DeltaModularIP.Shared.Packet

end

/-! # Bracketing two contacts at one track occurrence -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def directs [LinearOrder P] (f : P → ℤ) := StrictMono f ∨ StrictAnti f

def before (b : Bool) (x y : ℤ) := if b then x < y else y < x

def betweenCopies (x y : Fin t → ℤ) :=
  ∀ i j, i < j → max (x i) (y i) < min (x j) (y j)

def brackets (L : Plan A K n) (a : K) (x y : Fin t → C) (b : Bool) :=
  (∀ i, contacts L a (x i) ∧ contacts L a (y i)) ∧
  ∃ f : Fin (n+1) → ℤ, directs f ∧
    betweenCopies (f ∘ L.gap a ∘ x) (f ∘ L.gap a ∘ y) ∧
    ∀ i, before b (f (L.gap a (x i))) (f (L.gap a (y i)))

end GroupOptimization.DeltaModularIP.Shared.Packet

end

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Border Track Function

variable {I K R C S T : Type} {A : Chart R C S T} {n t : ℕ}

private theorem bracket_true (L : Plan A K n) (a : K) (x y : Fin t → C)
    (h : tight L) (br : brackets L a x y true) :
    ∃ p : Fin t → R, (∀ u, L.place (p u) = a) ∧
      flips A p x true ∧ flips A p y false := by
  obtain ⟨meet, f, dir, sep, inside⟩ := br
  have cmp (i j : Fin t) (lt : i < j) : f (L.gap a (y i)) < f (L.gap a (x j)) :=
    lt_of_le_of_lt (le_max_right _ _) ((sep i j lt).trans_le (min_le_left _ _))
  have order (i : Fin t) : f (L.gap a (x i)) < f (L.gap a (y i)) := inside i
  have different (i j : R) (c : C) (hi : L.place i = a) (hj : L.place j = a)
      (lo : L.pos i < L.gap a c) (up : L.gap a c ≤ L.pos j) :
      A.entry i c ≠ A.entry j c := by
    intro eq
    exact up.not_gt ((L.read a j c hj).mp (eq.symm.trans ((L.read a i c hi).mpr lo)))
  rcases dir with mono | anti
  · choose p hp pos using fun i ↦ h a (y i) (meet i).2
    have diag (i) : L.gap a (x i) < L.gap a (y i) := mono.lt_iff_lt.mp (order i)
    have off (i j) (lt : i < j) : L.gap a (y i) < L.gap a (x j) :=
      mono.lt_iff_lt.mp (cmp i j lt)
    refine ⟨p, hp, ?_, ?_⟩
    · intro i j lt
      have lower := off i j lt
      have upper := diag j
      have pi := pos i
      have pj := pos j
      exact different _ _ _ (hp i) (hp j) (by omega) (by omega)
    · intro i j lt
      have lower := off j i lt
      have upper := diag i
      have pi := pos i
      have pj := pos j
      exact (different _ _ _ (hp j) (hp i) (by omega) (by omega)).symm
  · choose p hp pos using fun i ↦ h a (x i) (meet i).1
    have diag (i) : L.gap a (y i) < L.gap a (x i) := anti.lt_iff_gt.mp (order i)
    have off (i j) (lt : i < j) : L.gap a (x j) < L.gap a (y i) :=
      anti.lt_iff_gt.mp (cmp i j lt)
    refine ⟨p, hp, ?_, ?_⟩
    · intro i j lt
      have lower := off i j lt
      have upper := diag i
      have pi := pos i
      have pj := pos j
      exact (different _ _ _ (hp j) (hp i) (by omega) (by omega)).symm
    · intro i j lt
      have lower := off j i lt
      have upper := diag j
      have pi := pos i
      have pj := pos j
      exact different _ _ _ (hp i) (hp j) (by omega) (by omega)

private theorem flips_inj {p : Fin t → R} {x : Fin t → C} (h : flips A p x true) :
    Injective p := by
  intro i j eq
  rcases lt_trichotomy i j with lt | same | gt
  · exact (h i j lt (congrArg (fun r ↦ A.entry r (x j)) eq)).elim
  · exact same
  · exact (h j i gt (congrArg (fun r ↦ A.entry r (x i)) eq.symm)).elim

theorem bracket :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T K : Type} {n t : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (a : K) (x y : Fin t → C) (b : Bool), tight L → brackets L a x y b →
      ∃ p : Fin t → R, Injective p ∧ (∀ u, L.place (p u) = a) ∧
        flips A p x b ∧ flips A p y (!b) := by
  intro R C S T K n t A L a x y b h br
  cases b
  · obtain ⟨meet, f, dir, sep, inside⟩ := br
    have rev : brackets L a y x true := by
      refine ⟨fun i ↦ (meet i).symm, f, dir, ?_, inside⟩
      intro i j lt
      rw [max_comm, min_comm]
      exact sep i j lt
    obtain ⟨p, hp, hy, hx⟩ := bracket_true L a y x h rev
    exact ⟨p, flips_inj hy, hp, hx, hy⟩
  · obtain ⟨p, hp, hx, hy⟩ := bracket_true L a x y h br
    exact ⟨p, flips_inj hx, hp, hx, hy⟩

theorem turnSamples :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T K I : Type} {n t : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (a : I → K) (q : Fin t → I → C) (f : Equiv.Perm I) (b : Bool),
      tight L → Injective a → (∀ i, brackets L (a i) (fun u ↦ q u i)
        (fun u ↦ q u (f.symm i)) b) →
      ∃ p : Fin t → I → R, clean p ∧ turns A p q f b := by
  intro R C S T K I n t A L a q f b h inj br
  choose p distinct place left right using fun i ↦ bracket L (a i) _ _ b h (br i)
  refine ⟨fun u i ↦ p i u, ⟨?_, distinct⟩, fun i ↦ ⟨left i, ?_⟩⟩
  · intro u i j eq
    exact inj ((place i u).symm.trans ((congrArg L.place eq).trans (place j u)))
  · simpa only [Equiv.symm_apply_apply] using right (f i)

end GroupOptimization.DeltaModularIP.Shared.Packet

/-! # Propagating strict separation after trimming the extremes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def live (r : Fin k) (d : ℕ) := d ≤ r.val ∧ r.val + d < k

def sorted (x : Fin t → Fin k → ℤ) (d : ℕ) :=
  (∀ u i j, live i d → live j d → i < j → x u i < x u j) ∧
    ∀ u v, u < v → ∀ i j, live i d → live j d → x u i < x v j

def spaced [LinearOrder P] (x y : Fin k → P) :=
  ∀ i j, i ≠ j →
    max (x i) (y i) < min (x j) (y j) ∨ max (x j) (y j) < min (x i) (y i)

def delivered (x y : Fin t → Fin k → ℤ) (d : ℕ) :=
  (∀ u i j, live i d → live j d → i < j →
      max (x u i) (y u i) < min (x u j) (y u j)) ∧
    ∀ u v, u < v → ∀ i j, live i (d+1) → live j (d+1) →
      max (x u i) (y u i) < min (x v j) (y v j)

end GroupOptimization.DeltaModularIP.Shared.Packet

end

/-! # Separation within and between copies -/

namespace GroupOptimization.DeltaModularIP.Shared.Packet

theorem scaled :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Track in
    ∀ {P : Type} [LinearOrder P] {k : ℕ} (f : P → ℤ) (x y : Fin k → P),
      directs f → spaced x y → spaced (f ∘ x) (f ∘ y) := by
  intro P _ k f x y dir space i j ne
  have h := space i j ne
  simp only [Function.comp_apply, max_lt_iff, lt_min_iff] at h ⊢
  rcases dir with inc | dec
  · exact h.imp (fun ⟨⟨a,b⟩,c,d⟩ ↦ ⟨⟨inc a, inc b⟩, inc c, inc d⟩)
      (fun ⟨⟨a,b⟩,c,d⟩ ↦ ⟨⟨inc a, inc b⟩, inc c, inc d⟩)
  exact h.symm.imp (fun ⟨⟨a,b⟩,c,d⟩ ↦ ⟨⟨dec a, dec c⟩, dec b, dec d⟩)
    (fun ⟨⟨a,b⟩,c,d⟩ ↦ ⟨⟨dec a, dec c⟩, dec b, dec d⟩)

private theorem live_down {k d : ℕ} {i : Fin k} (h : live i (d+1)) : live i d := by
  unfold live at *
  omega

theorem trim :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Track in
    ∀ {t k : ℕ} (x y : Fin t → Fin k → ℤ) (d : ℕ), (∀ u, spaced (x u) (y u)) →
      (∀ u i j, live i d → live j d → i < j → x u i ≤ x u j) →
      (∀ u v, u < v → ∀ i j, live i d → live j d → x u i ≤ x v j) →
      delivered x y d := by
  intro t k x y d sep within across
  have strict (u : Fin t) (i j : Fin k) (hi : live i d) (hj : live j d) (lt : i < j) :
      max (x u i) (y u i) < min (x u j) (y u j) := by
    refine (sep u i j lt.ne).resolve_right ?_
    intro rev
    exact rev.not_ge ((min_le_left _ _).trans ((within u i j hi hj lt).trans (le_max_left _ _)))
  refine ⟨strict,?_⟩
  intro u v uv i j hi hj
  have li := live_down hi
  have lj := live_down hj
  unfold live at hi hj
  let a : Fin k := ⟨i.val+1,by omega⟩
  let b : Fin k := ⟨j.val-1,by omega⟩
  have ha : live a d := by simp only [live,a]; omega
  have hb : live b d := by simp only [live,b]; omega
  calc
    max (x u i) (y u i) < min (x u a) (y u a) := strict u i a li ha (Nat.lt_succ_self _)
    _ ≤ x u a := min_le_left _ _
    _ ≤ x v b := across u v uv a b ha hb
    _ ≤ max (x v b) (y v b) := le_max_left _ _
    _ < min (x v j) (y v j) := strict v b j hb lj (by simp only [Fin.lt_def,b]; omega)

theorem depart :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Track in
    ∀ {t k : ℕ} (x y : Fin t → Fin k → ℤ) (d : ℕ), delivered x y d → sorted y (d+1) := by
  rintro t k x y d ⟨within,across⟩
  constructor
  · intro u i j hi hj lt
    exact (le_max_right _ _).trans_lt
      ((within u i j (live_down hi) (live_down hj) lt).trans_le (min_le_right _ _))
  intro u v uv i j hi hj
  exact (le_max_right _ _).trans_lt ((across u v uv i j hi hj).trans_le (min_le_right _ _))

end GroupOptimization.DeltaModularIP.Shared.Packet

/-! # Transporting ordered departures to the next track -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def measure (L : Plan A K n) (a : K) (f : Fin (n+1) → ℤ)
    (x : Fin t → Fin k → C) := fun i j ↦ f (L.gap a (x i j))

end GroupOptimization.DeltaModularIP.Shared.Packet

end

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Track

theorem orientLink :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T K : Type} {n : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (a b : K) (f : Fin (n+1) → ℤ), compatible L → directs f →
      ∃ g : Fin (n+1) → ℤ, directs g ∧ together (f ∘ L.gap a) (g ∘ L.gap b) (shared L a b) := by
  intro R C S T K n A L a b f comp dir
  rcases comp a b with same | opp
  · refine ⟨f, dir, ?_⟩
    intro i hi j hj lt
    rcases dir with inc | dec
    · exact inc.monotone (same i hi j hj (inc.lt_iff_lt.mp lt))
    · exact dec.antitone (same j hj i hi (dec.lt_iff_gt.mp lt))
  · refine ⟨fun u ↦ -f u, ?_, ?_⟩
    · rcases dir with inc | dec
      · exact .inr fun _ _ lt ↦ neg_lt_neg (inc lt)
      · exact .inl fun _ _ lt ↦ neg_lt_neg (dec lt)
    · intro i hi j hj lt
      rcases dir with inc | dec
      · exact neg_le_neg (inc.monotone (opp i hi j hj (inc.lt_iff_lt.mp lt)))
      · exact neg_le_neg (dec.antitone (opp j hj i hi (dec.lt_iff_gt.mp lt)))

theorem transfer :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T K : Type} {n t k : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (a b : K) (f : Fin (n+1) → ℤ) (x y : Fin t → Fin k → C) (d : ℕ),
      compatible L → directs f → sorted (measure L a f x) d →
      (∀ i j, x i j ∈ shared L a b) →
      (∀ i, spaced (L.gap b ∘ x i) (L.gap b ∘ y i)) →
      ∃ g : Fin (n+1) → ℤ, directs g ∧ delivered (measure L b g x) (measure L b g y) d := by
  intro R C S T K n t k A L a b f x y d comp dir order meet sep
  obtain ⟨g, dg, same⟩ := orientLink L a b f comp dir
  refine ⟨g, dg, trim _ _ _ ?_ ?_ ?_⟩
  · exact fun u ↦ scaled g _ _ dg (sep u)
  · exact fun u i j hi hj lt ↦ same _ (meet u i) _ (meet u j) (order.1 u i j hi hj lt)
  · exact fun u v lt i j hi hj ↦ same _ (meet u i) _ (meet v j) (order.2 u v lt i j hi hj)

theorem readBrackets :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T K : Type} {n t k : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (a : K) (f : Fin (n+1) → ℤ) (x y : Fin t → Fin k → C) (d : ℕ),
      directs f → delivered (measure L a f x) (measure L a f y) d →
      (∀ i j, contacts L a (x i j) ∧ contacts L a (y i j)) →
      ∀ (i j : Fin k) (b : Bool), live i (d+1) → live j (d+1) → (if b then j < i else i < j) →
        brackets L a (fun u ↦ y u j) (fun u ↦ x u i) b := by
  intro R C S T K n t k A L a f x y d dir order meet i j b hi hj lt
  refine ⟨fun u ↦ ⟨(meet u j).2, (meet u i).1⟩, f, dir, ?_, ?_⟩
  · intro u v uv
    have sep := order.2 u v uv
    simp only [max_lt_iff, lt_min_iff] at sep ⊢
    exact ⟨⟨(sep j j hj hj).2.2, (sep i j hi hj).2.1⟩,
      (sep j i hj hi).1.2, (sep i i hi hi).1.1⟩
  · intro u
    have li : live i d := by unfold live at hi ⊢; omega
    have lj : live j d := by unfold live at hj ⊢; omega
    cases b
    · exact (le_max_left _ _).trans_lt ((order.1 u i j li lj lt).trans_le (min_le_right _ _))
    · exact (le_max_right _ _).trans_lt ((order.1 u j i lj li lt).trans_le (min_le_left _ _))

end GroupOptimization.DeltaModularIP.Shared.Packet

/-! # Parallel returns on a fixed itinerary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

/-- With m intermediate occurrences there are m+1 links. The last track
is given separately to allow restriction to any contiguous subwalk. -/
def simple (p : Fin (m+2) → K) :=
  p 0 = p (Fin.last (m+1)) ∧ Injective (fun i : Fin (m+1) ↦ p i.castSucc)

def start (L : Plan A K n) (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) :=
  fun j ↦ L.gap (p 0) (x j 0)

def finish (L : Plan A K n) (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) :=
  fun j ↦ L.gap (p (Fin.last (m+1))) (x j (Fin.last m))

def crosses [LinearOrder P] (b : Bool) (x y : Fin k → P) :=
  ∀ i j, if b then x i < y j else y j < x i

structure Family (L : Plan A K n) (p : Fin (m+2) → K)
    (x : Fin k → Fin (m+1) → C) (b : Bool) : Prop where
  visit : ∀ i j, x j i ∈ shared L (p i.castSucc) (p i.succ)
  separate : ∀ i j, i ≠ j → ∀ s t, x i s ≠ x j t
  first : Injective (start L p x)
  last : Injective (finish L p x)
  cross : crosses b (start L p x) (finish L p x)
  spans : ∀ i : Fin m, spaced (fun j ↦ L.gap (p i.succ.castSucc) (x j i.castSucc))
    (fun j ↦ L.gap (p i.succ.castSucc) (x j i.succ))

def column (X : Fin t → Fin k → Fin (m+1) → C) (i : Fin (m+1)) :=
  fun u j ↦ X u j i

def along (L : Plan A K n) (p : Fin (m+2) → K)
    (X : Fin t → Fin k → Fin (m+1) → C) :=
  ∀ u v, u < v → ∀ i j,
    max (start L p (X u) i) (finish L p (X u) i) <
    min (start L p (X v) j) (finish L p (X v) j)

end GroupOptimization.DeltaModularIP.Shared.Packet

end

/-! # Selecting a different return at every link -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def count (m : ℕ) := 3 * (m+1) + 2

def picked (X : Fin t → Fin k → Fin (m+1) → C) (r : Fin (m+1) → Fin k) :=
  fun u i ↦ X u (r i) i

end GroupOptimization.DeltaModularIP.Shared.Packet

end

/-! # Hitting the hull of every packet with a fixed itinerary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def blocked [LinearOrder P] (H : Set P) (x y : Fin k → P) :=
  ∃ c ∈ H, (∃ i, min (x i) (y i) ≤ c) ∧ (∃ j, c ≤ max (x j) (y j))

end GroupOptimization.DeltaModularIP.Shared.Packet

end

/-! # An interval of gaps containing the two ends of a large family -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

private def hulls (L : Plan A K n) (p : Fin (m+2) → K) (b : Bool) :
    Set (Fin (n+1) × Fin (n+1)) :=
  {e | e.1 ≤ e.2 ∧ ∃ x : Fin (count m) → Fin (m+1) → C,
    Family L p x b ∧ StrictMono (start L p x) ∧
    ∀ i, e.1 ≤ min (start L p x i) (finish L p x i) ∧
      max (start L p x i) (finish L p x i) ≤ e.2}

private theorem block_hull (sort : (
    ∀ {R C S T K : Type} {n k m s : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool),
      Family L p x b → s ≤ k → ∃ e : Fin s → Fin k,
      Injective e ∧ Family L p (x ∘ e) b ∧ StrictMono (start L p (x ∘ e))))
    (L : Plan A K n) (p : Fin (m+2) → K) (b : Bool) (H : Set (Fin (n+1)))
    (hit : ∀ e ∈ hulls L p b, ∃ c ∈ H, e.1 ≤ c ∧ c ≤ e.2)
    (x : Fin k → Fin (m+1) → C) (fam : Family L p x b) (large : count m ≤ k) :
    blocked H (start L p x) (finish L p x) := by
  obtain ⟨g,_,fam',mono⟩ := sort L p x b fam large
  let lo := fun i ↦ min (start L p (x ∘ g) i) (finish L p (x ∘ g) i)
  let hi := fun i ↦ max (start L p (x ∘ g) i) (finish L p (x ∘ g) i)
  have pos : 0 < count m := by unfold count; omega
  have ne : (univ : Finset (Fin (count m))).Nonempty := ⟨⟨0,pos⟩,mem_univ _⟩
  obtain ⟨i,_,lower⟩ := exists_min_image univ lo ne
  obtain ⟨j,_,upper⟩ := exists_max_image univ hi ne
  have le : lo i ≤ hi j := min_le_max.trans (upper i (mem_univ _))
  have ok : (lo i, hi j) ∈ hulls L p b := ⟨le,x ∘ g,fam',mono,
    fun v ↦ ⟨lower v (mem_univ _),upper v (mem_univ _)⟩⟩
  obtain ⟨c,hc,l,r⟩ := hit _ ok
  exact ⟨c,hc,⟨g i,l⟩,⟨g j,r⟩⟩

theorem barrier_of_sequence (seqBound : (
    ∀ h m : ℕ, ∃ t : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T]
      {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (p : Fin (m+2) → K)
      (X : Fin t → Fin k → Fin (m+1) → C) (b : Bool),
      valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → compatible L →
      simple p → count m ≤ k → (∀ u, Family L p (X u) b) →
      (∀ u, StrictMono (start L p (X u))) → ¬ along L p X)) (sort : (
    ∀ {R C S T K : Type} {n k m s : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool),
      Family L p x b → s ≤ k → ∃ e : Fin s → Fin k,
      Injective e ∧ Family L p (x ∘ e) b ∧ StrictMono (start L p (x ∘ e)))) (hit : (
    ∀ {P : Type} [LinearOrder P] [Fintype P] (D : Set (P × P)) (t : ℕ),
      (∀ p ∈ D, p.1 ≤ p.2) →
      (¬ ∃ e : Fin t → P × P, (∀ i, e i ∈ D) ∧ ∀ i j, i < j → (e i).2 < (e j).1) →
      ∃ H : Set P, H.ncard ≤ t ∧ ∀ p ∈ D, ∃ x ∈ H, p.1 ≤ x ∧ x ≤ p.2)) :
    ∀ h m : ℕ, ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T]
      {n : ℕ} {A : Chart R C S T} (L : Plan A K n) (p : Fin (m+2) → K),
      valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → compatible L →
      simple p → ∃ H : Set (Fin (n+1)), H.ncard ≤ r ∧
        ∀ {k : ℕ} (x : Fin k → Fin (m+1) → C) (b : Bool),
          Family L p x b → count m ≤ k → blocked H (start L p x) (finish L p x) := by
  intro h m
  obtain ⟨t,forbid⟩ := seqBound h m
  refine ⟨t+t,?_⟩
  intro R C S T K _ _ n A L p good hs ht htight agree loop
  have pierce (b : Bool) : ∃ H : Set (Fin (n+1)), H.ncard ≤ t ∧
      ∀ e ∈ hulls L p b, ∃ c ∈ H, e.1 ≤ c ∧ c ≤ e.2 := by
    apply hit (hulls L p b) t (fun _ he ↦ he.1)
    rintro ⟨e,inside,ordered⟩
    choose X fam mono enc using fun i ↦ (inside i).2
    apply forbid L p X b good hs ht htight agree loop le_rfl fam mono
    intro u v uv i j
    exact lt_of_le_of_lt (enc u i).2 (lt_of_lt_of_le (ordered u v uv) (enc v j).1)
  obtain ⟨U,hu,hitu⟩ := pierce true
  obtain ⟨V,hv,hitv⟩ := pierce false
  refine ⟨U ∪ V,(Set.ncard_union_le U V).trans (Nat.add_le_add hu hv),?_⟩
  intro k x b fam big
  apply block_hull sort L p b _ _ x fam big
  intro e he
  cases b with
  | false =>
    obtain ⟨c,hc,le⟩ := hitv e he
    exact ⟨c,Or.inr hc,le⟩
  | true =>
    obtain ⟨c,hc,le⟩ := hitu e he
    exact ⟨c,Or.inl hc,le⟩

end GroupOptimization.DeltaModularIP.Shared.Packet

end

/-! # Subwalks and repetitions after projecting to a coarser plan -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

structure Segment (i : Fin (r+2) → Fin (m+2)) (j : Fin (r+1) → Fin (m+1)) : Prop where
  left : ∀ l, i l.castSucc = (j l).castSucc
  right : ∀ l, i l.succ = (j l).succ

end GroupOptimization.DeltaModularIP.Shared.Packet

end

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Function

private theorem spaced_inj {P : Type} [LinearOrder P] {k : ℕ} {x y : Fin k → P}
    (sep : spaced x y) : Injective x ∧ Injective y := by
  have diff (i j) (ne : i ≠ j) : x i ≠ x j ∧ y i ≠ y j := by
    rcases sep i j ne with lt | gt
    · exact ⟨((le_max_left _ _).trans_lt (lt.trans_le (min_le_left _ _))).ne,
        ((le_max_right _ _).trans_lt (lt.trans_le (min_le_right _ _))).ne⟩
    · exact ⟨((le_max_left _ _).trans_lt (gt.trans_le (min_le_left _ _))).ne',
        ((le_max_right _ _).trans_lt (gt.trans_le (min_le_right _ _))).ne'⟩
  exact ⟨fun i j eq ↦ by_contra fun ne ↦ (diff i j ne).1 eq,
    fun i j eq ↦ by_contra fun ne ↦ (diff i j ne).2 eq⟩

theorem ends :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border Track in
    ∀ {R C S T K : Type} {n k m : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool), Family L p x b →
      ∀ i : Fin (m+1), Injective (fun u ↦ L.gap (p i.castSucc) (x u i)) ∧
        Injective (fun u ↦ L.gap (p i.succ) (x u i)) := by
  intro R C S T K n k m A L p x b fam i
  constructor
  · cases i using Fin.cases with
    | zero => exact fam.first
    | succ j => exact (spaced_inj (fam.spans j)).2
  · cases i using Fin.lastCases with
    | last => exact fam.last
    | cast j => exact (spaced_inj (fam.spans j)).1

private theorem consecutive {m r : ℕ} {i : Fin (r+2) → Fin (m+2)}
    {j : Fin (r+1) → Fin (m+1)} (seg : Segment i j) (l : Fin r) :
    ∃ u : Fin m, j l.castSucc = u.castSucc ∧ j l.succ = u.succ := by
  have eq := (seg.right l.castSucc).symm.trans (seg.left l.succ)
  have step : (j l.castSucc).val + 1 = (j l.succ).val := congrArg Fin.val eq
  exact ⟨⟨(j l.castSucc).val, by omega⟩, rfl, Fin.ext step.symm⟩

theorem restrict :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border Track in
    ∀ {R C S T K : Type} {n k m r : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool), Family L p x b →
      ∀ (i : Fin (r+2) → Fin (m+2)) (j : Fin (r+1) → Fin (m+1)), Segment i j →
      ∀ e : Bool, crosses e (start L (p ∘ i) (fun u ↦ x u ∘ j))
        (finish L (p ∘ i) (fun u ↦ x u ∘ j)) → Family L (p ∘ i) (fun u ↦ x u ∘ j) e := by
  intro R C S T K n k m r A L p x b fam i j seg e cross
  refine ⟨?_, ?_, ?_, ?_, cross, ?_⟩
  · intro l u
    simp only [comp_apply, seg.left, seg.right]
    exact fam.visit (j l) u
  · exact fun u v ne s t ↦ fam.separate u v ne (j s) (j t)
  · have fst : i 0 = (j 0).castSucc := seg.left 0
    change Injective (fun u ↦ L.gap (p (i 0)) (x u (j 0)))
    rw [fst]
    exact (ends L p x b fam (j 0)).1
  · have lst : i (Fin.last (r+1)) = (j (Fin.last r)).succ := seg.right (Fin.last r)
    change Injective (fun u ↦ L.gap (p (i (Fin.last (r+1)))) (x u (j (Fin.last r))))
    rw [lst]
    exact (ends L p x b fam (j (Fin.last r))).2
  · intro l
    obtain ⟨u, left, right⟩ := consecutive seg l
    simp only [comp_apply, seg.left, left, right]
    exact fam.spans u

end GroupOptimization.DeltaModularIP.Shared.Packet

/-! # Cutting all itineraries in stages -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def restrained (L : Plan A K n) (s : ℕ) :=
  ∀ {m k : ℕ}, m < s → ∀ (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool),
    simple p → Family L p x b → k < count m

def shield (L : Plan A K n) (s : ℕ) (H : K → Set (Fin (n+1))) :=
  ∀ (p : Fin (s+2) → K), simple p → ∀ {k : ℕ} (x : Fin k → Fin (s+1) → C) (b : Bool),
    Family L p x b → count s ≤ k → blocked (H (p 0)) (start L p x) (finish L p x)

end GroupOptimization.DeltaModularIP.Shared.Packet

end

/-! # Propagating the order of a family through its intermediate tracks -/

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Track Border

private theorem carry {R C S T K : Type} {n k t m : ℕ} {A : Chart R C S T}
    {L : Plan A K n} {p : Fin (m+2) → K} {X : Fin t → Fin k → Fin (m+1) → C}
    {b : Bool} (comp : compatible L) (fam : ∀ u, Family L p (X u) b) (i : Fin m)
    (prev : ∃ f, directs f ∧ sorted
      (measure L (p i.castSucc.castSucc) f (column X i.castSucc)) i.castSucc.val) :
    ∃ g, directs g ∧ delivered
      (measure L (p i.succ.castSucc) g (column X i.castSucc))
      (measure L (p i.succ.castSucc) g (column X i.succ)) i.val := by
  obtain ⟨f,dir,order⟩ := prev
  exact transfer L _ _ f _ _ _ comp dir order
    (fun u j ↦ (fam u).visit i.castSucc j) (fun u ↦ (fam u).spans i)

theorem position :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T K : Type} {n k t m : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (X : Fin t → Fin k → Fin (m+1) → C) (b : Bool),
      compatible L → (∀ u, Family L p (X u) b) → along L p X →
      (∀ u, StrictMono (start L p (X u))) →
      ∀ i : Fin (m+1), ∃ f : Fin (n+1) → ℤ, directs f ∧
        sorted (measure L (p i.castSucc) f (column X i)) i.val := by
  intro R C S T K n k t m A L p X b comp fam sep inc i
  induction i using Fin.induction with
  | zero =>
    let f (v : Fin (n+1)) := (v.val : ℤ)
    have mono : StrictMono f := fun _ _ lt ↦ Int.ofNat_lt.mpr lt
    refine ⟨f,.inl mono,?_,?_⟩
    · exact fun u i j _ _ lt ↦ mono (inc u lt)
    intro u v uv i j _ _
    exact mono ((le_max_left _ _).trans_lt ((sep u v uv i j).trans_le (min_le_left _ _)))
  | succ i ih =>
    obtain ⟨g,dir,arrival⟩ := carry comp fam i ih
    exact ⟨g,dir,depart _ _ _ arrival⟩

theorem inner :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {R C S T K : Type} {n k t m : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (X : Fin t → Fin k → Fin (m+1) → C) (b : Bool),
      compatible L → (∀ u, Family L p (X u) b) → along L p X →
      (∀ u, StrictMono (start L p (X u))) →
      ∀ (i : Fin m) (j l : Fin k), live j (i.val+1) → live l (i.val+1) →
      (if b then l < j else j < l) →
        brackets L (p i.succ.castSucc)
          (fun u ↦ X u l i.succ) (fun u ↦ X u j i.castSucc) b := by
  intro R C S T K n k t m A L p X b comp fam sep inc i j l hj hl lt
  obtain ⟨g,dir,arrival⟩ := carry comp fam i (position L p X b comp fam sep inc i.castSucc)
  exact readBrackets L (p i.succ.castSucc) g (column X i.castSucc) (column X i.succ) i.val
    dir arrival (fun u r ↦ ⟨((fam u).visit i.castSucc r).2,((fam u).visit i.succ r).1⟩)
    j l b hj hl lt

end GroupOptimization.DeltaModularIP.Shared.Packet

/-! # The first repetition in a projected itinerary -/

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Function Finset
open scoped Classical

private theorem first_repeat {K : Type} {n : ℕ} (f : Fin n → K) (bad : ¬Injective f) :
    ∃ a b : Fin n, a < b ∧ f a = f b ∧ Set.InjOn f (Set.Iio b) := by
  let D := univ.filter (fun b ↦ ∃ a, a < b ∧ f a = f b)
  have hit (i j : Fin n) (lt : i < j) (eq : f i = f j) : j ∈ D :=
    mem_filter.mpr ⟨mem_univ j,i,lt,eq⟩
  have live : D.Nonempty := by
    by_contra empty
    apply bad
    intro i j eq
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (empty ⟨j,hit i j lt eq⟩).elim
    · rfl
    exact (empty ⟨i,hit j i gt eq.symm⟩).elim
  obtain ⟨a,lt,eq⟩ := (mem_filter.mp (D.min'_mem live)).2
  refine ⟨a,D.min' live,lt,eq,?_⟩
  intro i hi j hj same
  rcases lt_trichotomy i j with ij | rfl | ji
  · exact (not_le.mpr (Set.mem_Iio.mp hj) (D.min'_le _ (hit i j ij same))).elim
  · rfl
  exact (not_le.mpr (Set.mem_Iio.mp hi) (D.min'_le _ (hit j i ji same.symm))).elim

theorem shorter :
    open Matrix Module Binary Cap Saturation in
    open Relations Border Track in
    ∀ {K J : Type} {m : ℕ} (g : J → K) (p : Fin (m+2) → J), simple p → ¬simple (g ∘ p) →
      ∃ r < m, ∃ (i : Fin (r+2) → Fin (m+2)) (j : Fin (r+1) → Fin (m+1)),
        Segment i j ∧ p (i 0) ≠ p (i (Fin.last (r+1))) ∧ simple (g ∘ p ∘ i) := by
  intro K J m g p good bad
  let f (i : Fin (m+1)) := g (p i.castSucc)
  obtain ⟨a,b,lt,eq,inj⟩ := first_repeat f (fun h ↦ bad ⟨congrArg g good.1,h⟩)
  let r := b.val - a.val - 1
  have len : a.val + (r+1) = b.val := by unfold r; omega
  let i (l : Fin (r+2)) : Fin (m+2) := ⟨a.val + l.val,by omega⟩
  let j (l : Fin (r+1)) : Fin (m+1) := ⟨a.val + l.val,by omega⟩
  have first : i 0 = a.castSucc := rfl
  have last : i (Fin.last (r+1)) = b.castSucc := Fin.ext len
  have early (l : Fin (r+1)) : j l ∈ Set.Iio b := by
    change a.val + l.val < b.val
    omega
  refine ⟨r,by omega,i,j,⟨fun _ ↦ rfl,fun _ ↦ rfl⟩,?_,?_,?_⟩
  · rw [first,last]
    exact fun h ↦ lt.ne (good.2 h)
  · simp only [comp_apply, first, last]
    exact eq
  intro l s same
  have e := congrArg Fin.val (inj (early l) (early s) same)
  exact Fin.ext (Nat.add_left_cancel e)

end GroupOptimization.DeltaModularIP.Shared.Packet

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Function
open scoped Classical

private theorem increasing {I P : Type} [LinearOrder P] (D : Finset I) (f : I → P)
    (inj : Set.InjOn f D) {s : ℕ} (le : s ≤ D.card) :
    ∃ e : Fin s → I, (∀ i, e i ∈ D) ∧ StrictMono (f ∘ e) := by
  let E := D.image f
  have card : E.card = D.card := card_image_iff.mpr inj
  let g := E.orderEmbOfFin card
  have pick (i : Fin s) : ∃ u ∈ D, f u = g (Fin.castLE le i) :=
    mem_image.mp (E.orderEmbOfFin_mem card _)
  choose e he eq using pick
  refine ⟨e, he, ?_⟩
  intro i j lt
  simp only [comp_apply, eq]
  exact g.strictMono lt

theorem endpointHits :
    open Matrix Module Binary Cap Saturation in
    open Relations Border Track in
    ∀ {P : Type} [LinearOrder P] [Fintype P] (D : Set (P × P)) (t : ℕ),
      (∀ p ∈ D, p.1 ≤ p.2) →
      (¬ ∃ e : Fin t → P × P, (∀ i, e i ∈ D) ∧ ∀ i j, i < j → (e i).2 < (e j).1) →
      ∃ H : Set P, H.ncard ≤ t ∧ ∀ p ∈ D, ∃ x ∈ H, p.1 ≤ x ∧ x ≤ p.2 := by
  intro P _ _ D t valid no
  obtain ⟨R, sub, sep, hit⟩ := Piercing.earliest Prod.fst Prod.snd D.toFinset
    (fun i hi ↦ valid i (Set.mem_toFinset.mp hi))
  have good (i) (hi : i ∈ R) := valid i (Set.mem_toFinset.mp (sub hi))
  have inj : Set.InjOn Prod.fst (R : Set (P × P)) := by
    intro i hi j hj eq
    by_contra ne
    exact Set.disjoint_left.mp (sep hi hj ne)
      (Set.left_mem_Icc.mpr (good i hi)) (by rw [eq]; exact Set.left_mem_Icc.mpr (good j hj))
  have small : R.card ≤ t := by
    by_contra! large
    obtain ⟨e, mem, inc⟩ := increasing R Prod.fst inj large.le
    apply no
    refine ⟨e, fun i ↦ Set.mem_toFinset.mp (sub (mem i)), ?_⟩
    intro i j lt
    have diff : e i ≠ e j := fun eq ↦ lt.ne (inc.injective (congrArg Prod.fst eq))
    apply lt_of_not_ge
    intro le
    exact Set.disjoint_left.mp (sep (mem i) (mem j) diff)
      ⟨(inc lt).le, le⟩ (Set.left_mem_Icc.mpr (good _ (mem j)))
  refine ⟨Prod.snd '' (R : Set (P × P)), le_trans Set.ncard_image_le ?_, ?_⟩
  · simpa using small
  · intro i hi
    obtain ⟨j, hj, h⟩ := hit i (Set.mem_toFinset.mpr hi)
    exact ⟨j.2, ⟨j, hj, rfl⟩, h⟩

theorem reindex :
    open Matrix Module Binary Cap Saturation in
    open Relations Border Track in
    ∀ {R C S T K : Type} {n k m s : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool),
      Family L p x b → s ≤ k → ∃ e : Fin s → Fin k,
      Injective e ∧ Family L p (x ∘ e) b ∧ StrictMono (start L p (x ∘ e)) := by
  intro R C S T K n k m s A L p x b fam le
  obtain ⟨e, _, inc⟩ := increasing univ (start L p x) fam.first.injOn
    (show s ≤ (univ : Finset (Fin k)).card by simpa using le)
  have inj : Injective e := fun _ _ eq ↦ inc.injective (congrArg (start L p x) eq)
  refine ⟨e, inj, ?_, inc⟩
  exact {
    visit := fun i j ↦ fam.visit i (e j)
    separate := fun i j ne ↦ fam.separate (e i) (e j) (inj.ne ne)
    first := fam.first.comp inj
    last := fam.last.comp inj
    cross := fun i j ↦ fam.cross (e i) (e j)
    spans := fun u i j ne ↦ fam.spans u (e i) (e j) (inj.ne ne) }

end GroupOptimization.DeltaModularIP.Shared.Packet

/-! # A shorter return after projection of a packet -/

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Track

theorem collapse_of_project (proj : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T K J : Type} {A : Chart R C S T} {n m k : ℕ} (L : Plan A K n)
      (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
      ∀ (p : Fin (m+2) → J) (x : Fin k → Fin (m+1) → C) (b : Bool),
      Family M p x b → Family L (g ∘ p) x b)) (sub : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T K : Type} {n k m r : ℕ} {A : Chart R C S T} (L : Plan A K n)
      (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool), Family L p x b →
      ∀ (i : Fin (r+2) → Fin (m+2)) (j : Fin (r+1) → Fin (m+1)), Segment i j →
      ∀ e : Bool, crosses e (start L (p ∘ i) (fun u ↦ x u ∘ j))
        (finish L (p ∘ i) (fun u ↦ x u ∘ j)) → Family L (p ∘ i) (fun u ↦ x u ∘ j) e)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T K J : Type} {A : Chart R C S T} {n m k : ℕ} (L : Plan A K n)
      (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
      ∀ (p : Fin (m+2) → J) (x : Fin k → Fin (m+1) → C) (b : Bool),
      simple p → Family M p x b → ¬simple (g ∘ p) →
      ∃ r < m, ∃ (a : Fin (r+2) → K) (y : Fin k → Fin (r+1) → C) (e : Bool),
        simple a ∧ Family L a y e := by
  intro R C S T K J A n m k L M g H ref p x b good family bad
  obtain ⟨r,lt,i,j,seg,ne,loop⟩ := shorter g p good bad
  let y := fun u ↦ x u ∘ j
  have left (u : Fin k) : contacts M (p (i 0)) (y u 0) := by
    have h := (family.visit (j 0) u).1
    rw [← seg.left] at h
    exact h
  have right (u : Fin k) : contacts M (p (i (Fin.last (r+1)))) (y u (Fin.last r)) := by
    have h := (family.visit (j (Fin.last r)) u).2
    rw [← seg.right] at h
    exact h
  have cross : ∃ e, crosses e (start M (p ∘ i) y) (finish M (p ∘ i) y) := by
    by_cases has : Nonempty (Fin k)
    · obtain ⟨u⟩ := has
      obtain ⟨a,ha,_⟩ := (left u).1
      obtain ⟨z,hz,_⟩ := (right u).1
      obtain ⟨t,_,⟨low,high⟩ | ⟨high,low⟩⟩ :=
        distinctPieces L M g H ref _ _ ne loop.1 ⟨a,ha⟩ ⟨z,hz⟩
      · exact ⟨true,fun s v ↦ (low _ (left s)).trans (high _ (right v))⟩
      exact ⟨false,fun s v ↦ (low _ (right v)).trans (high _ (left s))⟩
    exact ⟨false,fun s ↦ (has ⟨s⟩).elim⟩
  obtain ⟨e,he⟩ := cross
  exact ⟨r,lt,g ∘ p ∘ i,y,e,loop,
    proj L M g H ref (p ∘ i) y e (sub M p x b family i j seg e he)⟩

end GroupOptimization.DeltaModularIP.Shared.Packet

/-! # Projecting a family of links through a refinement -/

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Track Function

theorem project :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T K J : Type} {A : Chart R C S T} {n m k : ℕ} (L : Plan A K n)
      (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
      ∀ (p : Fin (m+2) → J) (x : Fin k → Fin (m+1) → C) (b : Bool),
      Family M p x b → Family L (g ∘ p) x b := by
  intro R C S T K J A n m k L M g H ref p x b fam
  have keep := (retain L M g H ref).1
  have first : start L (g ∘ p) x = start M p x :=
    funext fun i ↦ (ref.gap _ _).symm
  have last : finish L (g ∘ p) x = finish M p x :=
    funext fun i ↦ (ref.gap _ _).symm
  refine ⟨?_,fam.separate,first.symm ▸ fam.first,last.symm ▸ fam.last,?_,?_⟩
  · intro i j
    have hit := fam.visit i j
    exact ⟨(keep _ _ hit.1).1,(keep _ _ hit.2).1⟩
  · rw [first,last]
    exact fam.cross
  intro i
  simpa only [ref.gap,comp_apply] using fam.spans i

theorem survive :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T K J : Type} {A : Chart R C S T} {n m k : ℕ} (L : Plan A K n)
      (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
      ∀ (p : Fin (m+2) → J) (x : Fin k → Fin (m+1) → C) (b : Bool),
      simple p → Family M p x b →
      ¬blocked (H (g (p 0))) (start L (g ∘ p) x) (finish L (g ∘ p) x) := by
  rintro R C S T K J A n m k L M g H ref p x b loop fam ⟨c,hc,⟨i,low⟩,⟨j,high⟩⟩
  have first (u : Fin k) : contacts M (p 0) (x u 0) := (fam.visit 0 u).1
  have last (u : Fin k) : contacts M (p 0) (x u (Fin.last m)) := by
    rw [loop.1]
    exact (fam.visit (Fin.last m) u).2
  simp only [start,finish,comp_apply,← loop.1,← ref.gap] at low high
  obtain ⟨u,hu,le⟩ : ∃ u, contacts M (p 0) u ∧ M.gap (p 0) u ≤ c := by
    rcases min_le_iff.mp low with h | h
    · exact ⟨_,first i,h⟩
    exact ⟨_,last i,h⟩
  obtain ⟨v,hv,ge⟩ : ∃ v, contacts M (p 0) v ∧ c ≤ M.gap (p 0) v := by
    rcases le_max_iff.mp high with h | h
    · exact ⟨_,first j,h⟩
    exact ⟨_,last j,h⟩
  have eq := le_antisymm ((oneSide L M g H ref _ u v hu hv c hc).1.mp le) ge
  exact ((retain L M g H ref).1 _ v hv).2 (eq.symm ▸ hc)

end GroupOptimization.DeltaModularIP.Shared.Packet

/-! # Projecting an itinerary that repeats a parent track -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem collapse :
    open Relations Border Track in
    ∀ {R C S T K J : Type} {A : Chart R C S T} {n m k : ℕ} (L : Plan A K n)
      (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
      ∀ (p : Fin (m+2) → J) (x : Fin k → Fin (m+1) → C) (b : Bool),
      simple p → Family M p x b → ¬simple (g ∘ p) →
      ∃ r < m, ∃ (a : Fin (r+2) → K) (y : Fin k → Fin (r+1) → C) (e : Bool),
        simple a ∧ Family L a y e := collapse_of_project project restrict

end GroupOptimization.DeltaModularIP.Shared.Packet

end
