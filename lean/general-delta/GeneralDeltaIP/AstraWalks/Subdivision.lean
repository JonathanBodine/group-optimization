import GeneralDeltaChallenges.AstraWalksOrderly
import GeneralDeltaIP.AstraWalks.Strips

/-! # Refining a partition into intervals at designated positions -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable {L M : Tracks} {n : ℕ}

theorem Layout.unique (h : Layout n L) {X Y} (x : X ∈ L) (y : Y ∈ L)
    {i : ℕ} (u : i ∈ X) (v : i ∈ Y) : X = Y := by
  by_contra ne
  exact disjoint_left.mp (h.sep _ x _ y ne) u v

theorem Layout.order (h : Layout n L) {X Y} (x : X ∈ L) (y : Y ∈ L) (ne : X ≠ Y) :
    Before X Y ∨ Before Y X := by
  obtain ⟨⟨i,hi⟩,_,a⟩ := h.ok X x
  obtain ⟨⟨j,hj⟩,_,b⟩ := h.ok Y y
  have d := h.sep _ x _ y ne
  rcases lt_or_gt_of_ne (show i ≠ j from fun e ↦ ne (h.unique x y (e ▸ hi) hj)) with t|t
  · exact .inl (a.order b d hi hj t)
  exact .inr (b.order a d.symm hj hi t)

def Isolates (M : Tracks) (Z : Finset ℕ) := ∀ X ∈ M, ∀ i ∈ X, i ∈ Z → ∀ j ∈ X, i = j

private def indexAt (A : Finset ℕ) (i : ℕ) := (A.filter (· ≤ i)).card

private theorem ordered (A : Finset ℕ) : Monotone (indexAt A) :=
  fun _ _ h ↦ card_le_card (fun _ e ↦ mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.trans h⟩)

private theorem strict {A : Finset ℕ} {i j k : ℕ} (u : i < k) (v : k ≤ j) (h : k ∈ A) :
    indexAt A i < indexAt A j := by
  apply card_lt_card
  refine ⟨fun _ e ↦ mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.trans (u.le.trans v)⟩,fun sub ↦ ?_⟩
  exact u.not_ge (mem_filter.mp (sub (mem_filter.mpr ⟨h,v⟩))).2

theorem divide (n : ℕ) (A : Finset ℕ) (hit : ∀ i < n, ∃ j ∈ A, j ≤ i) :
    ∃ M, Layout n M ∧ M.card ≤ A.card ∧
      ∀ X ∈ M, ∀ i ∈ X, ∀ j ∈ X, indexAt A i = indexAt A j := by
  let block r := (range n).filter (fun i ↦ indexAt A i = r)
  let M := (range n).image (fun i ↦ block (indexAt A i))
  have inside {X : Finset ℕ} (m : X ∈ M) :
      ∃ i < n, X = block (indexAt A i) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact ⟨i,mem_range.mp hi,rfl⟩
  have eq {X i j} (m : X ∈ M) (u : i ∈ X) (v : j ∈ X) : indexAt A i = indexAt A j := by
    obtain ⟨k,_,rfl⟩ := inside m
    exact (mem_filter.mp u).2.trans (mem_filter.mp v).2.symm
  refine ⟨M,⟨?_,?_,?_⟩,?_,fun _ m _ u _ v ↦ eq m u v⟩
  · intro X m
    obtain ⟨i,u,rfl⟩ := inside m
    refine ⟨⟨i,mem_filter.mpr ⟨mem_range.mpr u,rfl⟩⟩,filter_subset ..,?_⟩
    intro j hj k hk l jl lk
    have t := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (lk.trans_lt (mem_range.mp t.1)),le_antisymm
      ((ordered A lk).trans t.2.le) ((mem_filter.mp hj).2.ge.trans (ordered A jl))⟩
  · intro X x Y y ne
    obtain ⟨i,_,rfl⟩ := inside x
    obtain ⟨j,_,rfl⟩ := inside y
    exact disjoint_left.mpr fun _ u v ↦ ne (congrArg block
      ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2))
  · intro i hi
    exact ⟨_,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,mem_filter.mpr ⟨mem_range.mpr hi,rfl⟩⟩
  have sub : M ⊆ (Icc 1 A.card).image block := by
    intro X m
    obtain ⟨i,hi,rfl⟩ := inside m
    obtain ⟨j,hj,t⟩ := hit i hi
    refine mem_image.mpr ⟨indexAt A i,mem_Icc.mpr ⟨?_,card_filter_le ..⟩,rfl⟩
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,t⟩⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem subdivide (h : Layout n L) (Z : Finset ℕ) :
    ∃ M, Layout n M ∧ Refines M L ∧ Isolates M Z ∧ M.card ≤ L.card + 2*Z.card := by
  let lo (X : L) := X.val.min' (h.ok _ X.2).1
  let B := L.attach.image lo
  let A := B ∪ Z ∪ Z.image Nat.succ
  have start {X} (m : X ∈ L) : lo ⟨X,m⟩ ∈ A :=
    mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨⟨X,m⟩,mem_attach ..,rfl⟩))
  have hit (i) (u : i < n) : ∃ j ∈ A, j ≤ i := by
    obtain ⟨X,m,v⟩ := h.cover i u
    exact ⟨_,start m,min'_le _ _ v⟩
  obtain ⟨M,lm,bound,eq⟩ := divide n A hit
  refine ⟨M,lm,?_,?_,bound.trans ?_⟩
  · intro X m
    obtain ⟨⟨i,hi⟩,sm,_⟩ := lm.ok X m
    obtain ⟨Y,y,a⟩ := h.cover i (mem_range.mp (sm hi))
    refine ⟨Y,y,?_⟩
    intro j hj
    obtain ⟨W,w,b⟩ := h.cover j (mem_range.mp (sm hj))
    by_cases same : Y = W
    · exact same.symm ▸ b
    have e := eq X m i hi j hj
    rcases h.order y w same with left|right
    · exact ((strict (left i a _ (min'_mem W _)) (min'_le _ _ b) (start w)).ne e).elim
    exact ((strict (right j b _ (min'_mem Y _)) (min'_le _ _ a) (start y)).ne e.symm).elim
  · intro X m i hi z j hj
    have e := eq X m i hi j hj
    rcases lt_trichotomy i j with left|same|right
    · exact ((strict (Nat.lt_succ_self i) left (show i+1 ∈ A from
        mem_union_right _ (mem_image.mpr ⟨i,z,rfl⟩))).ne e).elim
    · exact same
    exact ((strict right le_rfl (show i ∈ A from mem_union_left _ (mem_union_right _ z))).ne e.symm).elim
  have u : B.card ≤ L.card := card_image_le.trans (card_attach ..).le
  have v := card_union_le B Z
  have t := card_union_le (B ∪ Z) (Z.image Nat.succ)
  have z := card_image_le (f := Nat.succ) (s := Z)
  unfold A
  omega

end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
