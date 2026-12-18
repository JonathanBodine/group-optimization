import Mathlib

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset
open scoped Classical

variable {V E G : Type} [DecidableEq E] {S T L M : Finset E} {g : E → V} {a : V}

private theorem restr (h : Set.InjOn g S) (ls : L ⊆ S) :
    (S \ L).image g = S.image g \ L.image g := by
  ext v
  constructor
  · rintro hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ hi,fun hh ↦ ?_⟩
    obtain ⟨j,hj,he⟩ := mem_image.mp hh
    exact hn (h (ls hj) hi he ▸ hj)
  intro hv
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h1
  exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,fun hl ↦ h2 (mem_image_of_mem _ hl)⟩,rfl⟩

private theorem combine {R Q : Finset E}
    (hr : Set.InjOn g R) (hq : Set.InjOn g Q) (hd : Disjoint (R.image g) (Q.image g)) :
    Set.InjOn g (↑(R ∪ Q : Finset E)) ∧ Disjoint R Q := by
  have no {x y} (hx : x ∈ R) (hy : y ∈ Q) (e : g x = g y) : False :=
    disjoint_left.mp hd (mem_image_of_mem _ hx) (mem_image.mpr ⟨y,hy,e.symm⟩)
  refine ⟨fun x hx y hy he ↦ ?_,disjoint_left.mpr fun _ hr hq ↦ no hr hq rfl⟩
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
  · exact hr h k he
  · exact (no h k he).elim
  · exact (no k h he.symm).elim
  exact hq h k he

private theorem swap (hs : Set.InjOn g S) (ht : Set.InjOn g T)
    (ls : L ⊆ S) (mt : M ⊆ T) (miss : a ∉ T.image g)
    (eq : L.image g = insert a (M.image g)) :
    let X := S \ L ∪ M
    let Y := T \ M ∪ L
    Set.InjOn g X ∧ Set.InjOn g Y ∧ X.image g = (S.image g).erase a ∧
      Y.image g = insert a (T.image g) ∧ Disjoint (S \ L) M ∧ Disjoint (T \ M) L := by
  have h1 : a ∈ S.image g := (image_subset_image ls) (by rw [eq]; simp)
  have h2 := image_subset_image (f := g) mt
  have h3 : M.image g ⊆ S.image g := by
    apply Subset.trans _ (image_subset_image ls)
    rw [eq]; exact subset_insert ..
  have d1 : Disjoint ((S \ L).image g) (M.image g) := by
    rw [restr hs ls,eq]
    exact disjoint_left.mpr fun _ h k ↦ (mem_sdiff.mp h).2 (mem_insert_of_mem k)
  have d2 : Disjoint ((T \ M).image g) (L.image g) := by
    rw [restr ht mt,eq]
    refine disjoint_left.mpr fun i h k ↦ ?_
    obtain ⟨hi,hn⟩ := mem_sdiff.mp h
    rcases mem_insert.mp k with rfl|k
    · exact miss hi
    exact hn k
  obtain ⟨i1,e1⟩ := combine (hs.mono sdiff_subset) (ht.mono mt) d1
  obtain ⟨i2,e2⟩ := combine (ht.mono sdiff_subset) (hs.mono ls) d2
  refine ⟨i1,i2,?_,?_,e1,e2⟩
  · rw [image_union,restr hs ls,eq]
    ext i
    by_cases h : i = a
    · subst i
      simp [show a ∉ M.image g from fun h ↦ miss (h2 h)]
    by_cases hi : i ∈ M.image g
    · simp [hi,h3 hi,h]
    simp [h,hi]
  · rw [image_union,restr ht mt,eq]
    ext i
    by_cases hi : i ∈ M.image g
    · simp [hi,h2 hi]
    simp [hi,or_comm]

private theorem gap {U W : Finset V} (sub : W ⊆ U) (card : U.card = W.card + 1) :
    ∃ b, b ∉ W ∧ U = insert b W := by
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (U \ W).card = 1 by
    rw [card_sdiff_of_subset sub,card];omega)
  have h := mem_sdiff.mp (show b ∈ U \ W by rw [hb]; simp)
  exact ⟨b,h.2,(eq_of_subset_of_card_le (insert_subset h.1 sub)
    (by rw [card_insert_of_notMem h.2,card])).symm⟩

/-- Exchange one alternating component between two matchings. The specified
missing first coordinate determines a unique missing second coordinate on
this component. -/
theorem exchange [AddCommGroup G] (u v : E → V) (g : E → G)
    (hs : Set.InjOn u S) (hs' : Set.InjOn v S)
    (ht : Set.InjOn u T) (ht' : Set.InjOn v T)
    (sub : T.image u ⊆ S.image u)
    (ha : a ∈ S.image u) (miss : a ∉ T.image u) :
    ∃ b ∈ S.image v, b ∉ T.image v ∧
      ∃ X Y : Finset E, X ⊆ S ∪ T ∧ Y ⊆ S ∪ T ∧ Set.InjOn u X ∧ Set.InjOn v X ∧
        Set.InjOn u Y ∧ Set.InjOn v Y ∧ X.image u = (S.image u).erase a ∧
        X.image v = (S.image v).erase b ∧ Y.image u = insert a (T.image u) ∧
        Y.image v = insert b (T.image v) ∧
        ∑ e ∈ X, g e + ∑ e ∈ Y, g e = ∑ e ∈ S, g e + ∑ e ∈ T, g e := by
  let R := fun i j ↦ ∃ x ∈ S, ∃ y ∈ T, u x = i ∧ u y = j ∧ v x = v y
  let P := Relation.ReflTransGen R a
  let L := S.filter fun i ↦ P (u i)
  let M := T.filter fun i ↦ P (u i)
  have ls : L ⊆ S := filter_subset ..
  have mt : M ⊆ T := filter_subset ..
  have stepBack (i) (pi : P i) : i = a ∨ ∃ x ∈ L, ∃ y ∈ T, u y = i ∧ v x = v y := by
    cases pi with
    | refl => exact .inl rfl
    | tail prev step =>
      obtain ⟨x,hx,y,hy,hx',hy',e⟩ := step
      exact .inr ⟨x,mem_filter.mpr ⟨hx,hx'.symm ▸ prev⟩,y,hy,hy',e⟩
  have lu : L.image u = insert a (M.image u) := by
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      have path := (mem_filter.mp hx).2
      rcases stepBack _ path with hh|⟨_,_,y,hy,hy',_⟩
      · exact mem_insert.mpr (.inl hh)
      exact mem_insert_of_mem (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hy'.symm ▸ path⟩,hy'⟩)
    intro hi
    rcases mem_insert.mp hi with rfl|hi
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,.refl⟩)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx,hxy⟩ := mem_image.mp (sub (mem_image_of_mem _ (mt hy)))
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hxy.symm ▸ (mem_filter.mp hy).2⟩,hxy⟩
  have lv : M.image v ⊆ L.image v := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    rcases stepBack _ (mem_filter.mp hy).2 with h|⟨x,hx,t,hxt,hyt,e⟩
    · exact (miss (mem_image.mpr ⟨y,mt hy,h⟩)).elim
    exact mem_image.mpr ⟨x,hx,e.trans (congrArg v (ht hxt (mt hy) hyt))⟩
  have mg : a ∉ M.image u := fun h ↦ miss (image_subset_image mt h)
  have card : (L.image v).card = (M.image v).card + 1 := by
    rw [card_image_of_injOn (hs'.mono ls),card_image_of_injOn (ht'.mono mt),
      ← card_image_of_injOn (hs.mono ls),lu,card_insert_of_notMem mg,
      card_image_of_injOn (ht.mono mt)]
  obtain ⟨b,bm,lb⟩ := gap lv card
  have bl : b ∈ L.image v := by rw [lb]; simp
  have bt : b ∉ T.image v := by
    intro hb
    obtain ⟨x,hx,he⟩ := mem_image.mp bl
    obtain ⟨y,hy,he'⟩ := mem_image.mp hb
    have h : P (u y) := Relation.ReflTransGen.tail (mem_filter.mp hx).2
      ⟨x,ls hx,y,hy,rfl,rfl,he.trans he'.symm⟩
    exact bm (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,h⟩,he'⟩)
  obtain ⟨i1,i2,h1,h2,d1,d2⟩ := swap hs ht ls mt miss lu
  obtain ⟨j1,j2,k1,k2,_⟩ := swap hs' ht' ls mt bt lb
  refine ⟨b,image_subset_image ls bl,bt,_,_,
    union_subset_union sdiff_subset mt,?_,i1,j1,i2,j2,h1,k1,h2,k2,?_⟩
  · rw [union_comm]; exact union_subset_union ls sdiff_subset
  · rw [sum_union d1,sum_union d2]
    have hl := sum_sdiff ls (f := g)
    have hm := sum_sdiff mt (f := g)
    rw [← hl,← hm]
    abel

end GroupOptimization.GroupConstrainedIP.Routing
