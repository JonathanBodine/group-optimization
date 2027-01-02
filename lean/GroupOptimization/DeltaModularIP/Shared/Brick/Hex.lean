import GroupOptimization.DeltaModularIP.Shared.Tracks.TrackMesh

/-! # The majority colour in an array of overlapping brick boundaries -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

def mixed (b : J → Set E) (S : Set E) :=
  {j | ¬ b j ⊆ S ∧ ¬ b j ⊆ Sᶜ}

structure ArrayOn (b : Fin m × Fin n → Set E) : Prop where
  live : ∀ i, (b i).Nonempty
  across : ∀ (i : Fin m) (j l : Fin n), j.val + 1 = l.val → (b (i,j) ∩ b (i,l)).Nonempty
  down : ∀ (i k : Fin m) (j : Fin n), i.val + 1 = k.val → (b (i,j) ∩ b (k,j)).Nonempty

def Sparse (b : Fin m × Fin n → Set E) (S : Set E) (k : ℕ) :=
  ∃ A : Set (Fin m), ∃ B : Set (Fin n), A.ncard ≤ k ∧ B.ncard ≤ k ∧
    ∀ i j, ¬ b (i,j) ⊆ Sᶜ → i ∈ A ∧ j ∈ B

def hit (p : I → Set E) (S : Set E) := {i | (p i ∩ S).Nonempty}

structure Paths (p : I → Set E) (b : J → Set E) (d : ℕ) : Prop where
  live : ∀ i, (p i).Nonempty
  separate : Pairwise (fun i j ↦ Disjoint (p i) (p j))
  cover : ∀ i, ∃ j, p i ⊆ b j
  length : ∀ j, (hit p (b j)).ncard ≤ d

def Small (p : I → Set E) (L : ℕ) (S : Set E) := (hit p S).ncard ≤ L

end GroupOptimization.DeltaModularIP.Shared.Brick

end

/-! # Independent tests on disjoint brick boundaries -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

def Detects [Fintype E] (U : Space E) (b : J → Set E) (c : J → C) :=
  ∀ S, ∀ j ∈ mixed b S, ∃ z ∈ dual U, support z ⊆ b j ∧
    ∃ x ∈ U, z ⬝ᵥ S.indicator x = 1 ∧
      ∀ l, c l = c j → l ≠ j → ∀ e ∈ b l, x e = 0

def limit (w c d : ℕ) := (c*w)*(c*w)*d

end GroupOptimization.DeltaModularIP.Shared.Brick

end

/-! # Recognizing separate brick cycles in the dual space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

def zone (b : J → Set E) (c : J → C) (t : C) := {e | ∃ j, c j = t ∧ e ∈ b j}

structure Cycles [Fintype E] (U : Space E) (b : J → Set E) (c : J → C) : Prop where
  sum : ∀ j, (b j).indicator (1 : Bits E) ∈ dual U
  apart : ∀ i j, i ≠ j → c i = c j → Disjoint (b i) (b j)
  flat : ∀ j, ∀ z ∈ dual U, support z ⊆ zone b c (c j) →
    ∀ e ∈ b j, ∀ f ∈ b j, z e = z f

end GroupOptimization.DeltaModularIP.Shared.Brick

end

/-! # Six-edge cycles separated by their vertex colours -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision

structure Hexagons (a z : I → V) (e : J → Fin 6 → I) (v : J → Fin 6 → V)
    (c : J → C) : Prop where
  edges : ∀ j, Injective (e j)
  vertices : ∀ j, Injective (v j)
  around : ∀ j i, (a (e j i) = v j i ∧ z (e j i) = v j (i+1)) ∨
    (a (e j i) = v j (i+1) ∧ z (e j i) = v j i)
  apart : ∀ j l, c j = c l → ∀ i k, v j i = v l k → j = l

end GroupOptimization.DeltaModularIP.Shared.Brick

end

/-! # Binary cycles on vertex-separated hexagons -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Binary Relations Function Finset Subdivision
open scoped Classical

variable {I J V C : Type} {a z : I → V} {e : J → Fin 6 → I} {v : J → Fin 6 → V}
    {c : J → C} (h : Hexagons a z e v c)

include h

private theorem edge (j : J) (u : Bits V) (i : Fin 6) :
    diff (ZMod 2) a z u (e j i) = u (v j (i+1)) - u (v j i) := by
  change u (z (e j i)) - u (a (e j i)) = _
  rcases h.around j i with ⟨ha,hz⟩ | ⟨ha,hz⟩
  · rw [ha,hz]
  rw [ha,hz]
  exact (by decide : ∀ x y : ZMod 2, x - y = y - x) _ _

variable [Fintype I]

private theorem six (j : J) (g : Bits I) (zero : ∀ x ∉ Set.range (e j), g x = 0) :
    (∑ x, g x) = ∑ i, g (e j i) := by
  rw [← sum_image (h.edges j).injOn]
  apply (sum_subset (subset_univ _) _).symm
  exact fun x _ hx ↦ zero x fun ⟨i,eq⟩ ↦ hx (mem_image.mpr ⟨i,mem_univ _,eq⟩)

private theorem cycle_sum (j : J) :
    (Set.range (e j)).indicator (1 : Bits I) ∈ dual (tension (ZMod 2) a z) := by
  apply mem_dual.mpr
  rintro _ ⟨u,rfl⟩
  rw [dotProduct,six h j _ (by intro x hx; simp [hx])]
  have one (k) : (Set.range (e j)).indicator (1 : Bits I) (e j k) = 1 :=
    Set.indicator_of_mem (Set.mem_range_self k) _
  simp only [one,mul_one,edge h,sum_sub_distrib,sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin 6)) (fun i ↦ u (v j i))

private theorem consecutive (j : J) (y : Bits I) (hy : y ∈ dual (tension (ZMod 2) a z))
    (sub : support y ⊆ zone (fun l ↦ Set.range (e l)) c (c j)) (i : Fin 6) :
    y (e j i) = y (e j (i+1)) := by
  let u : Bits V := Pi.single (v j (i+1)) 1
  have zero (x) (hx : x ∉ Set.range (e j)) :
      diff (ZMod 2) a z u x * y x = 0 := by
    by_cases vanish : y x = 0
    · rw [vanish,mul_zero]
    obtain ⟨l,same,k,rfl⟩ := sub vanish
    have ne (r) : v l r ≠ v j (i+1) := by
      intro eq
      have hit := h.apart l j same r (i+1) eq
      exact hx ⟨k,by rw [hit]⟩
    rw [edge h]
    simp [u,ne]
  have test := mem_dual.mp hy _ ⟨u,rfl⟩
  rw [dotProduct,six h j _ zero] at test
  simp [edge h,u,Pi.single_apply,(h.vertices j).eq_iff,sub_mul,sum_sub_distrib] at test
  exact sub_eq_zero.mp test

omit h in
theorem hex :
    open Matrix Module Cap Saturation in
    open Replication Block in
    ∀ {I J V C : Type} [Fintype I] (a z : I → V) (e : J → Fin 6 → I)
      (v : J → Fin 6 → V) (c : J → C), Hexagons a z e v c →
        Cycles (tension (ZMod 2) a z) (fun j ↦ Set.range (e j)) c := by
  intro I J V C _ a z e v c h
  refine ⟨cycle_sum h,?_,?_⟩
  · intro j l ne same
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨k,eq⟩
    have hit := congrArg a eq
    rcases h.around j i with ⟨hj,_⟩|⟨hj,_⟩ <;>
      rcases h.around l k with ⟨hl,_⟩|⟨hl,_⟩ <;>
      exact ne (h.apart j l same _ _ (hj.symm.trans (hit.symm.trans hl)))
  rintro j y hy sub _ ⟨i,rfl⟩ _ ⟨k,rfl⟩
  have same (r : Fin 6) : y (e j 0) = y (e j r) := by
    induction r using Fin.induction with
    | zero => rfl
    | succ r ih =>
      have step := consecutive h j y hy sub r.castSucc
      rw [(by decide : ∀ q : Fin 5, q.castSucc + 1 = q.succ) r] at step
      exact ih.trans step
  exact (same i).symm.trans (same k)

end GroupOptimization.DeltaModularIP.Shared.Brick

/-! # Transferring rectangular arrays through arbitrarily long paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision

def strands {d : I → ℕ} (f : Steps d → E) (i : I) := f '' (Sigma.fst ⁻¹' {i})

def expanded {d : I → ℕ} (f : Steps d → E) (b : J → Set I) (j : J) :=
  f '' (Sigma.fst ⁻¹' b j)

end GroupOptimization.DeltaModularIP.Shared.Brick

end

/-! # Coordinates of brick boundaries on the trimmed wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision Tracks Wall

variable {r : ℕ}

abbrev Tile (r : ℕ) := Fin (r-1) × Fin (r-1)

def shade (j : Tile r) : Fin 2 × Fin 2 :=
  (⟨j.1.val % 2, by omega⟩, ⟨j.2.val % 2, by omega⟩)

def x (j : Tile r) := 2 * j.2.val + 2 - j.1.val % 2
def y (j : Tile r) := j.1.val + 1

def dx (i : Fin 6) : ℕ := if i.val ≤ 2 then i.val else 5-i.val
def dy (i : Fin 6) : ℕ := if i.val ≤ 2 then 0 else 1

def start (i : Fin 6) := if i.val ≤ 2 then i else i+1
def finish (i : Fin 6) := if i.val ≤ 2 then i+1 else i

def Placed (v : Tile r → Fin 6 → Site r) :=
  ∀ j i, col (v j i) = x j + dx i ∧ row (v j i) = y j + dy i

def Drawn (v : Tile r → Fin 6 → Site r) (e : Tile r → Fin 6 → Link r) :=
  ∀ j i, lo r (e j i) = v j (start i) ∧ hi r (e j i) = v j (finish i)

end GroupOptimization.DeltaModularIP.Shared.Brick

end

/-! # An explicit wall height for the small-shore orientation and width bound -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision Tracks Wall

variable {r : ℕ}

def height (w : ℕ) := 20*w + 2
def allowance (w : ℕ) := limit w 4 6

end GroupOptimization.DeltaModularIP.Shared.Brick

end

/-! # An ordered pair of wall vertices determines at most one link -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision Tracks Wall

variable {r : ℕ}

theorem unique :
    ∀ r (e f : Link r), lo r e = lo r f → hi r e = hi r f → e = f := by
  rintro r ⟨e,_⟩ ⟨f,_⟩ left right
  apply Subtype.ext
  have l : Interior.left e = Interior.left f := congrArg Subtype.val left
  have h : Interior.right e = Interior.right f := congrArg Subtype.val right
  change e = f
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;> rcases f with ⟨a,b⟩|⟨a,b⟩ <;>
    simp only [Interior.left,Interior.right,Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq,
      Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at l h ⊢ <;>
    omega

end GroupOptimization.DeltaModularIP.Shared.Brick

end

/-! # Counting paths touching sparse shores and orienting the cuts -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

private theorem bounded_hits {E I J : Type} [Fintype I] [Fintype J]
    {p : I → Set E} {b : J → Set E} {d : ℕ} (paths : Paths p b d) (S : Set J) :
    (⋃ j ∈ S, hit p (b j)).ncard ≤ S.ncard * d := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => simp
  | @insert j S hj _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem hj,Nat.succ_mul,add_comm (S.ncard * d)]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (paths.length j) ih)

theorem fewHits :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Block in
    ∀ {E I : Type} [Fintype I] (m n d : ℕ) (p : I → Set E)
      (b : Fin m × Fin n → Set E), Paths p b d → ∀ (S : Set E) (k : ℕ),
      Sparse b S k → (hit p S).ncard ≤ k*k*d := by
  intro E I _ m n d p b paths S k sparse
  obtain ⟨A,B,ha,hb,loc⟩ := sparse
  have cover : hit p S ⊆ ⋃ j ∈ A ×ˢ B, hit p (b j) := by
    rintro i ⟨x,hx,inS⟩
    obtain ⟨⟨r,c⟩,sub⟩ := paths.cover i
    have pos : (r,c) ∈ A ×ˢ B := loc r c fun h ↦ h (sub hx) inS
    exact Set.mem_biUnion pos ⟨x,hx,sub hx⟩
  refine (Set.ncard_le_ncard cover).trans ((bounded_hits paths _).trans ?_)
  rw [Set.ncard_prod]
  exact Nat.mul_le_mul_right d (Nat.mul_le_mul ha hb)

theorem tangle :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Block in
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (w L : ℕ) (p : I → Set E),
      (∀ i, (p i).Nonempty) → Pairwise (fun i j ↦ Disjoint (p i) (p j)) → 1 ≤ L →
      3*L < Nat.card I → (∀ S, cutOrder U S ≤ w → Small p L S ∨ Small p L Sᶜ) →
      Flag.Tangle U w (Small p L) := by
  intro E I _ _ U w L p live sep pos many orient
  have avoid (X Y Z : Set E) (hx : Small p L X) (hy : Small p L Y) (hz : Small p L Z) :
      X ∪ Y ∪ Z ≠ Set.univ := by
    intro cover
    have sub : Set.univ ⊆ hit p X ∪ hit p Y ∪ hit p Z := by
      intro i _
      obtain ⟨x,hx⟩ := live i
      have mem : x ∈ X ∪ Y ∪ Z := cover.symm ▸ Set.mem_univ x
      rcases mem with (h|h)|h
      · exact .inl (.inl ⟨x,hx,h⟩)
      · exact .inl (.inr ⟨x,hx,h⟩)
      exact .inr ⟨x,hx,h⟩
    have bound := (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add hx hy)) hz))
    rw [Set.ncard_univ] at bound
    omega
  refine ⟨?_,fun X Y Z _ _ _ ↦ avoid X Y Z,?_⟩
  · intro S order
    constructor
    · intro small other
      exact avoid S S Sᶜ small small other (by simp)
    intro other
    exact (orient S order).resolve_right other
  intro x
  apply (Set.ncard_le_one_iff_subsingleton.mpr ?_).trans pos
  rintro i ⟨_,hi,rfl⟩ j ⟨_,hj,rfl⟩
  by_contra ne
  exact Set.disjoint_left.mp (sep ne) hi hj

end GroupOptimization.DeltaModularIP.Shared.Brick

/-! # Propagation along rows and columns free of mixed bricks -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

variable {E : Type} {n : ℕ}

private theorem outside {A : Set (Fin n)} (small : A.ncard < n) : ∃ i, i ∉ A := by
  by_contra! all
  have eq : A = Set.univ := Set.eq_univ_of_forall all
  simp [eq] at small

private theorem line (b : Fin n → Set E) (S : Set E)
    (pure : ∀ j, ¬ b j ⊆ S → b j ⊆ Sᶜ)
    (meet : ∀ j l : Fin n, j.val + 1 = l.val → (b j ∩ b l).Nonempty)
    (i j : Fin n) : b i ⊆ S ↔ b j ⊆ S := by
  let o : Fin n := ⟨0,(Nat.zero_le i.val).trans_lt i.isLt⟩
  have all (k : ℕ) (hk : k < n) : b o ⊆ S ↔ b ⟨k,hk⟩ ⊆ S := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      let l : Fin n := ⟨k,by omega⟩
      obtain ⟨x,hx,hy⟩ := meet l ⟨k+1,hk⟩ rfl
      exact (ih l.isLt).trans ⟨fun h ↦ Classical.byContradiction fun bad ↦
        pure _ bad hy (h hx),fun h ↦ Classical.byContradiction fun bad ↦
        pure _ bad hx (h hy)⟩
  exact (all i i.isLt).symm.trans (all j j.isLt)

theorem majority :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Block in
    ∀ {E : Type} (m n : ℕ) (b : Fin m × Fin n → Set E), ArrayOn b →
      ∀ (S : Set E) (k : ℕ), (mixed b S).ncard ≤ k → k < m → k < n →
      Sparse b S k ∨ Sparse b Sᶜ k := by
  intro E m n b arr S k few hm hn
  let A := Prod.fst '' mixed b S
  let B := Prod.snd '' mixed b S
  have ma : A.ncard ≤ k := le_trans Set.ncard_image_le few
  have mb : B.ncard ≤ k := le_trans Set.ncard_image_le few
  obtain ⟨r,hr⟩ := outside (ma.trans_lt hm)
  obtain ⟨c,hc⟩ := outside (mb.trans_lt hn)
  have pure (i j) (good : i ∉ A ∨ j ∉ B) (bad : ¬ b (i,j) ⊆ S) : b (i,j) ⊆ Sᶜ := by
    by_contra other
    have mix : (i,j) ∈ mixed b S := ⟨bad,other⟩
    exact good.elim (fun h ↦ h ⟨_,mix,rfl⟩) (fun h ↦ h ⟨_,mix,rfl⟩)
  have row (i) (hi : i ∉ A) (j) : b (i,j) ⊆ S ↔ b (i,c) ⊆ S :=
    line (fun l ↦ b (i,l)) S (fun l ↦ pure i l (.inl hi)) (arr.across i) j c
  have col (j) (hj : j ∉ B) (i) : b (i,j) ⊆ S ↔ b (r,j) ⊆ S :=
    line (fun l ↦ b (l,j)) S (fun l ↦ pure l j (.inr hj)) (fun a d ↦ arr.down a d j) i r
  have same (i j) (good : i ∉ A ∨ j ∉ B) : b (i,j) ⊆ S ↔ b (r,c) ⊆ S := by
    rcases good with hi | hj
    · exact (row i hi j).trans (col c hc i)
    exact (col j hj i).trans (row r hr j)
  by_cases h : b (r,c) ⊆ S
  · right
    refine ⟨A,B,ma,mb,fun i j bad ↦ ?_⟩
    rw [compl_compl] at bad
    exact ⟨Classical.byContradiction fun hi ↦ bad ((same i j (.inl hi)).mpr h),
      Classical.byContradiction fun hj ↦ bad ((same i j (.inr hj)).mpr h)⟩
  left
  refine ⟨A,B,ma,mb,fun i j bad ↦ ?_⟩
  have hit (good : i ∉ A ∨ j ∉ B) : False :=
    bad (pure i j good (fun sub ↦ h ((same i j good).mp sub)))
  exact ⟨Classical.byContradiction fun hi ↦ hit (.inl hi),
    Classical.byContradiction fun hj ↦ hit (.inr hj)⟩

end GroupOptimization.DeltaModularIP.Shared.Brick

/-! # Placing six-edge bricks and separating equal shades -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Tracks Wall

private theorem offsets : ∀ i, dx i ≤ 2 ∧ dy i ≤ 1 := by decide

private theorem corner {r : ℕ} (j : Tile r) (i : Fin 6) :
    Point r (x j + dx i) (y j + dy i) := by
  have := offsets i
  unfold Point x y
  split <;> omega

private theorem stride : ∀ i,
    (dx (start i) + 1 = dx (finish i) ∧ dy (start i) = dy (finish i)) ∨
    (dx (start i) = dx (finish i) ∧ dy (start i) + 1 = dy (finish i) ∧
      dx (start i) % 2 = 0 ∧ dy (start i) = 0) := by decide

theorem place :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Block in
    open Subdivision in
    ∀ r, ∃ (v : Tile r → Fin 6 → Site r) (e : Tile r → Fin 6 → Link r),
      Placed v ∧ Drawn v e := by
  intro r
  choose v placed using fun (j : Tile r) i ↦ (wallPoints r).2.1 _ _ (corner j i)
  have step (j : Tile r) (i : Fin 6) :
      ∃ e, lo r e = v j (start i) ∧ hi r e = v j (finish i) := by
    rw [wallSteps,(placed j (start i)).1,(placed j (start i)).2,
      (placed j (finish i)).1,(placed j (finish i)).2]
    rcases stride i with h|h
    · exact .inl (by omega)
    right
    unfold x y
    omega
  choose e drawn using step
  exact ⟨v,e,placed,drawn⟩

theorem colour :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Block in
    open Subdivision in
    ∀ r (v : Tile r → Fin 6 → Site r) (e : Tile r → Fin 6 → Link r),
      Placed v → Drawn v e → Hexagons (lo r) (hi r) e v shade := by
  intro r v e placed drawn
  have corners (j : Tile r) : Function.Injective (v j) := by
    intro i k eq
    have X := congrArg col eq
    have Y := congrArg row eq
    rw [(placed j i).1,(placed j k).1] at X
    rw [(placed j i).2,(placed j k).2] at Y
    exact (by decide : ∀ i k, dx i = dx k → dy i = dy k → i = k)
      i k (Nat.add_left_cancel X) (Nat.add_left_cancel Y)
  refine ⟨?_,corners,?_,?_⟩
  · intro j i k eq
    have low := (drawn j i).1.symm.trans ((congrArg (lo r) eq).trans (drawn j k).1)
    have high := (drawn j i).2.symm.trans ((congrArg (hi r) eq).trans (drawn j k).2)
    exact (by decide : ∀ i k, start i = start k → finish i = finish k → i = k)
      i k (corners j low) (corners j high)
  · intro j i
    by_cases h : i.val ≤ 2
    · exact .inl (by simpa [start,finish,h] using drawn j i)
    exact .inr (by simpa [start,finish,h] using drawn j i)
  intro j l same i k eq
  have X := congrArg col eq
  have Y := congrArg row eq
  rw [(placed j i).1,(placed l k).1] at X
  rw [(placed j i).2,(placed l k).2] at Y
  have rows : j.1.val % 2 = l.1.val % 2 := congrArg (fun t ↦ t.1.val) same
  have cols : j.2.val % 2 = l.2.val % 2 := congrArg (fun t ↦ t.2.val) same
  have := offsets i
  have := offsets k
  unfold x y at *
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

end GroupOptimization.DeltaModularIP.Shared.Brick

/-! # Every link of the trimmed wall belongs to a brick -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Tracks Wall

variable {r : ℕ}

private theorem horizontal_side {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    ∃ i : Fin 6, dx (start i) = a ∧ dy (start i) = b ∧
      dx (finish i) = a+1 ∧ dy (finish i) = b := by
  interval_cases a <;> interval_cases b <;> decide

private theorem vertical_side {a : ℕ} (ha : a = 0 ∨ a = 2) :
    ∃ i : Fin 6, dx (start i) = a ∧ dy (start i) = 0 ∧
      dx (finish i) = a ∧ dy (finish i) = 1 := by
  rcases ha with rfl | rfl <;> decide

/- On the top row only the preceding strip is available. In an interior
row the two strips have opposite parity, so one covers each end. -/
private theorem strip {p q : ℕ} (left : Point r p q) (right : Point r (p+1) q) :
    ∃ u : ℕ, u < r-1 ∧ u+1 ≤ q ∧ q ≤ u+2 ∧ 2 ≤ p + u%2 ∧ p + u%2 < 2*r := by
  unfold Point at left right
  by_cases h : q < r ∧ 2 ≤ p + (q-1)%2 ∧ p + (q-1)%2 < 2*r
  · exact ⟨q-1,by omega⟩
  refine ⟨q-2,?_⟩
  split_ifs at left right <;> omega

private theorem horizontal {p q : ℕ} (left : Point r p q) (right : Point r (p+1) q) :
    ∃ j : Tile r, x j ≤ p ∧ p ≤ x j+1 ∧ y j ≤ q ∧ q ≤ y j+1 := by
  obtain ⟨u,hu,hq,hq',hp,hp'⟩ := strip left right
  let d := (p + u%2 - 2)/2
  have bound : d < r-1 := by unfold d; omega
  refine ⟨(⟨u,hu⟩,⟨d,bound⟩),?_⟩
  dsimp only [x,y,d]
  omega

private theorem vertical {p q : ℕ} (hr : 2 ≤ r) (low : Point r p q)
    (high : Point r p (q+1)) (odd : (p+q)%2 = 1) :
    ∃ j : Tile r, (p = x j ∨ p = x j+2) ∧ q = y j := by
  unfold Point at low high
  let u := q-1
  have hu : u < r-1 := by unfold u; omega
  let d := min ((p + u%2 - 2)/2) (r-2)
  have bound : d < r-1 := by unfold d; omega
  refine ⟨(⟨u,hu⟩,⟨d,bound⟩),?_⟩
  dsimp only [x,y,d,u]
  omega

theorem cover :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Block in
    open Subdivision in
    ∀ r, 2 ≤ r → ∀ (v : Tile r → Fin 6 → Site r) (e : Tile r → Fin 6 → Link r),
      Placed v → Drawn v e → ∀ l, ∃ j, l ∈ Set.range (e j) := by
  intro r hr v e placed drawn l
  let P := lo r l
  let Q := hi r l
  have hit (j : Tile r) (i : Fin 6)
      (a : col P = x j + dx (start i)) (b : row P = y j + dy (start i))
      (c : col Q = x j + dx (finish i)) (d : row Q = y j + dy (finish i)) :
      l ∈ Set.range (e j) := by
    refine ⟨i,unique r _ _ ?_ ?_⟩
    · rw [(drawn j i).1]
      exact (wallPoints r).2.2 _ P ((placed _ _).1.trans a.symm) ((placed _ _).2.trans b.symm)
    rw [(drawn j i).2]
    exact (wallPoints r).2.2 _ Q ((placed _ _).1.trans c.symm) ((placed _ _).2.trans d.symm)
  have low := (wallPoints r).1 P
  have high := (wallPoints r).1 Q
  rcases (wallSteps r P Q).mp ⟨l,rfl,rfl⟩ with ⟨a,b⟩ | ⟨a,b,odd⟩
  · rw [← a,← b] at high
    obtain ⟨j,px,xp,py,yp⟩ := horizontal low high
    obtain ⟨i,ax,ay,bx,by'⟩ := horizontal_side (a := col P - x j) (b := row P - y j)
      (by omega) (by omega)
    exact ⟨j,hit j i (by omega) (by omega) (by omega) (by omega)⟩
  rw [← a,← b] at high
  obtain ⟨j,px,py⟩ := vertical hr low high odd
  obtain ⟨i,ax,ay,bx,by'⟩ := vertical_side (a := col P - x j) (by omega)
  exact ⟨j,hit j i (by omega) (by omega) (by omega) (by omega)⟩

end GroupOptimization.DeltaModularIP.Shared.Brick

/-! # Shared sides and a distinct top edge for each wall brick -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Tracks Wall

theorem meet :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Block in
    open Subdivision in
    ∀ r (v : Tile r → Fin 6 → Site r) (e : Tile r → Fin 6 → Link r),
      Placed v → Drawn v e → ArrayOn (fun j ↦ Set.range (e j)) := by
  intro r v e pos draw
  have shared (j k : Tile r) (a b : Fin 6)
      (hx : x j + dx (start a) = x k + dx (start b))
      (hy : y j + dy (start a) = y k + dy (start b))
      (hx' : x j + dx (finish a) = x k + dx (finish b))
      (hy' : y j + dy (finish a) = y k + dy (finish b)) :
      (Set.range (e j) ∩ Set.range (e k)).Nonempty := by
    refine ⟨e j a,⟨a,rfl⟩,b,Eq.symm (unique r _ _ ?_ ?_)⟩
    · rw [(draw j a).1,(draw k b).1]
      apply (wallPoints r).2.2
      · rwa [(pos j _).1,(pos k _).1]
      rwa [(pos j _).2,(pos k _).2]
    rw [(draw j a).2,(draw k b).2]
    apply (wallPoints r).2.2
    · rwa [(pos j _).1,(pos k _).1]
    rwa [(pos j _).2,(pos k _).2]
  refine ⟨fun j ↦ ⟨_,0,rfl⟩,?_,?_⟩
  · intro i j l adj
    apply shared (i,j) (i,l) 2 5 <;>
      norm_num [x,y,dx,dy,start,finish,Fin.val_add] <;> omega
  intro i k j adj
  by_cases parity : i.val % 2 = 0
  · apply shared (i,j) (k,j) 4 1 <;>
      norm_num [x,y,dx,dy,start,finish,Fin.val_add] <;> omega
  apply shared (i,j) (k,j) 3 0 <;>
    norm_num [x,y,dx,dy,start,finish,Fin.val_add] <;> omega

theorem many :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Block in
    open Subdivision in
    ∀ r (v : Tile r → Fin 6 → Site r) (e : Tile r → Fin 6 → Link r),
      Placed v → Drawn v e → (r-1)*(r-1) ≤ Nat.card (Link r) := by
  intro r v e pos draw
  have inj : Function.Injective (fun j ↦ e j 0) := by
    intro i j eq
    have same := congrArg (lo r) eq
    change lo r (e i 0) = lo r (e j 0) at same
    rw [(draw i 0).1,(draw j 0).1] at same
    have rows := congrArg row same
    have cols := congrArg col same
    rw [(pos i _).2,(pos j _).2] at rows
    rw [(pos i _).1,(pos j _).1] at cols
    unfold x at cols
    unfold y at rows
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  simpa only [Tile,Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective _ inj

end GroupOptimization.DeltaModularIP.Shared.Brick
