import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.BrickArray
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.BrickIncidences
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.BricksInRectanglesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {h : ℕ} {I : Type}

private def bricksInRectangles_aux_uniform (P : I → Prop) (D : Set I) :=
  D.Nonempty ∧ ∀ i ∈ D, ∀ j ∈ D, P i ↔ P j

private theorem bricksInRectangles_aux_union {P : I → Prop} {D E : Set I}
    (hd : bricksInRectangles_aux_uniform P D) (he : bricksInRectangles_aux_uniform P E)
    (meet : (D ∩ E).Nonempty) : bricksInRectangles_aux_uniform P (D ∪ E) := by
  obtain ⟨a,ha,hb⟩ := meet
  have eq (i) (hi : i ∈ D ∪ E) : P i ↔ P a :=
    hi.elim (fun h ↦ hd.2 i h a ha) (fun h ↦ he.2 i h a hb)
  exact ⟨⟨a,.inl ha⟩,fun i hi j hj ↦ (eq i hi).trans (eq j hj).symm⟩

private def bricksInRectangles_aux_rect (R : Rectangle h) := sites h ∩ Set.Icc R.lo R.hi

private theorem bricksInRectangles_aux_frame (W : Set Point) (shape : Rectangular h W)
    (F : I → Set Point) (P : I → Prop)
    (box : ∀ i, ∃ a b : Point, F i = Set.Icc a b)
    (rect : ∀ R : Rectangle h, bricksInRectangles_aux_rect R ⊆ W →
      bricksInRectangles_aux_uniform P {i | F i ⊆ bricksInRectangles_aux_rect R}) :
    bricksInRectangles_aux_uniform P {i | F i ⊆ W} := by
  obtain ⟨R,rfl|⟨S,h₁,h₂,rfl⟩⟩ := shape
  · exact rect R Set.Subset.rfl
  have lr := R.lower
  have ur := R.upper
  have sr := R.size
  have ls := S.lower
  have us := S.upper
  have ss := S.size
  change R.lo.1+4 ≤ S.lo.1 ∧ R.lo.2+4 ≤ S.lo.2 at h₁
  change S.hi.1+4 ≤ R.hi.1 ∧ S.hi.2+4 ≤ R.hi.2 at h₂
  let L : Rectangle h := ⟨R.lo,(S.lo.1-1,R.hi.2),lr,by dsimp; omega,by dsimp; omega⟩
  let D : Rectangle h := ⟨R.lo,(R.hi.1,S.lo.2-1),lr,by dsimp; omega,by dsimp; omega⟩
  let T : Rectangle h := ⟨(S.hi.1+1,R.lo.2),R.hi,by dsimp; omega,ur,by dsimp; omega⟩
  let U : Rectangle h := ⟨(R.lo.1,S.hi.2+1),R.hi,by dsimp; omega,ur,by dsimp; omega⟩
  let LD : Rectangle h := ⟨R.lo,(S.lo.1-1,S.lo.2-1),lr,by dsimp; omega,by dsimp; omega⟩
  let DT : Rectangle h := ⟨T.lo,D.hi, T.lower,D.upper,by dsimp [T,D]; omega⟩
  let TU : Rectangle h := ⟨(S.hi.1+1,S.hi.2+1),R.hi,by dsimp; omega,ur,by dsimp; omega⟩
  let good (A : Rectangle h) := bricksInRectangles_aux_rect A ⊆
    (sites h ∩ Set.Icc R.lo R.hi) \ Set.Icc S.lo S.hi
  have inside : good L ∧ good D ∧ good T ∧ good U := by
    refine ⟨?_,?_,?_,?_⟩ <;> rintro x ⟨hx,hx'⟩ <;> refine ⟨⟨hx,?_⟩,?_⟩ <;>
      simp only [Set.mem_Icc,Prod.le_def,L,D,T,U] at hx' ⊢ <;> omega
  obtain ⟨hl,hd,ht,hu⟩ := inside
  let B (A : Rectangle h) := {i | F i ⊆ bricksInRectangles_aux_rect A}
  have overlap (A C M : Rectangle h) (ha : good A)
      (sub : bricksInRectangles_aux_rect M ⊆
        bricksInRectangles_aux_rect A ∩ bricksInRectangles_aux_rect C) :
      (B A ∩ B C).Nonempty := by
    obtain ⟨i,hi⟩ := (rect M ((sub.trans Set.inter_subset_left).trans ha)).1
    exact ⟨i,fun _ h ↦ (sub (hi h)).1,fun _ h ↦ (sub (hi h)).2⟩
  have m₁ := overlap L D LD hl (by
    rintro x ⟨hx,hx'⟩
    refine ⟨⟨hx,?_⟩,⟨hx,?_⟩⟩ <;> simp only [Set.mem_Icc,Prod.le_def,LD,L,D] at hx' ⊢ <;> omega)
  have m₂ := overlap D T DT hd (by
    rintro x ⟨hx,hx'⟩
    refine ⟨⟨hx,?_⟩,⟨hx,?_⟩⟩ <;> simp only [Set.mem_Icc,Prod.le_def,DT,D,T] at hx' ⊢ <;> omega)
  have m₃ := overlap T U TU ht (by
    rintro x ⟨hx,hx'⟩
    refine ⟨⟨hx,?_⟩,⟨hx,?_⟩⟩ <;> simp only [Set.mem_Icc,Prod.le_def,TU,T,U] at hx' ⊢ <;> omega)
  have both := bricksInRectangles_aux_union
    (bricksInRectangles_aux_union (rect L hl) (rect D hd) m₁)
    (bricksInRectangles_aux_union (rect T ht) (rect U hu) m₃)
    (m₂.mono (Set.inter_subset_inter Set.subset_union_right Set.subset_union_left))
  have eq : {i | F i ⊆ (sites h ∩ Set.Icc R.lo R.hi) \ Set.Icc S.lo S.hi} =
      (B L ∪ B D) ∪ (B T ∪ B U) := by
    ext i
    constructor
    · intro hi
      obtain ⟨a,b,hab⟩ := box i
      have sep : b.1 < S.lo.1 ∨ b.2 < S.lo.2 ∨ S.hi.1 < a.1 ∨ S.hi.2 < a.2 ∨ ¬ a ≤ b := by
        by_contra! hn
        let u : Point := (max a.1 S.lo.1,max a.2 S.lo.2)
        have hm : u ∈ F i := by rw [hab,Set.mem_Icc]; simp only [u,Prod.le_def] at *; omega
        exact (hi hm).2 (by simp only [Set.mem_Icc,Prod.le_def,u]; omega)
      rcases sep with hs | hs | hs | hs | hs
      · left; left
        intro x hx
        obtain ⟨h,hx'⟩ := (hi hx).1
        rw [hab] at hx
        exact ⟨h,by simp only [Set.mem_Icc,Prod.le_def,L] at hx hx' ⊢; omega⟩
      · left; right
        intro x hx
        obtain ⟨h,hx'⟩ := (hi hx).1
        rw [hab] at hx
        exact ⟨h,by simp only [Set.mem_Icc,Prod.le_def,D] at hx hx' ⊢; omega⟩
      · right; left
        intro x hx
        obtain ⟨h,hx'⟩ := (hi hx).1
        rw [hab] at hx
        exact ⟨h,by simp only [Set.mem_Icc,Prod.le_def,T] at hx hx' ⊢; omega⟩
      · right; right
        intro x hx
        obtain ⟨h,hx'⟩ := (hi hx).1
        rw [hab] at hx
        exact ⟨h,by simp only [Set.mem_Icc,Prod.le_def,U] at hx hx' ⊢; omega⟩
      · left; left
        intro x hx
        rw [hab] at hx
        exact (hs (hx.1.trans hx.2)).elim
    rintro ((hi|hi)|(hi|hi))
    · exact Set.Subset.trans hi hl
    · exact Set.Subset.trans hi hd
    · exact Set.Subset.trans hi ht
    · exact Set.Subset.trans hi hu
  rw [eq]
  exact both

private theorem bricksInRectangles_aux_interval {m n : ℕ} (P : ℕ → Prop)
    (step : ∀ i, m ≤ i → i < n → (P i ↔ P (i+1))) (hm : m ≤ n) : P m ↔ P n := by
  induction n,hm using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (ih (fun j h h' ↦ step j h (by omega))).trans (step i hi (by omega))

private theorem bricksInRectangles_aux_sites (W : Set Point) (shape : Rectangular h W)
    (P : Point → Prop) (step : ∀ l ∈ links h, l.1 ∈ W → l.2 ∈ W → (P l.1 ↔ P l.2)) :
    bricksInRectangles_aux_uniform P W := by
  have eq (X : Set Point) : {u : Point | ({u} : Set Point) ⊆ X} = X := by ext; simp
  rw [← eq W]
  apply bricksInRectangles_aux_frame W shape (fun u ↦ {u}) P
    (fun u ↦ ⟨u,u,by simp⟩)
  intro R hR
  rw [eq]
  have lr := R.lower
  have ur := R.upper
  have sr := R.size
  let D := bricksInRectangles_aux_rect R
  let x := R.lo.1+1
  have site (i j : ℕ) (hi : x ≤ i ∧ i ≤ x+1) (hj : R.lo.2 ≤ j ∧ j ≤ R.hi.2) :
      (i,j) ∈ D := by
    simp only [D,bricksInRectangles_aux_rect,Set.mem_inter_iff,sites,Set.mem_ofPred_eq,
      ne_eq,Prod.mk.injEq,Set.mem_Icc,Prod.le_def]
    unfold x at hi
    split <;> omega
  have horiz (i k j : ℕ) (hi : (i,j) ∈ D) (hk : (k,j) ∈ D) (le : i ≤ k) :
      P (i,j) ↔ P (k,j) := by
    have mid (n) (hn : i ≤ n ∧ n ≤ k) : (n,j) ∈ D := by
      simp only [D,bricksInRectangles_aux_rect,Set.mem_inter_iff,sites,Set.mem_ofPred_eq,
        ne_eq,Prod.mk.injEq,Set.mem_Icc,Prod.le_def] at hi hk ⊢
      split_ifs at hi hk ⊢ <;> omega
    refine bricksInRectangles_aux_interval (fun n ↦ P (n,j)) (fun n lo up ↦ ?_) le
    have ha := mid n ⟨lo,up.le⟩
    have hb := mid (n+1) ⟨by omega,up⟩
    exact step ((n,j),(n+1,j)) ⟨ha.1,hb.1,.inl rfl⟩ (hR ha) (hR hb)
  have align (u : Point) (hu : u ∈ D) : P (x,u.2) ↔ P u := by
    have hx := site x u.2 ⟨le_rfl,by omega⟩ ⟨hu.2.1.2,hu.2.2.2⟩
    rcases le_total x u.1 with le | le
    · exact horiz x u.1 u.2 hx hu le
    exact (horiz u.1 x u.2 hu hx le).symm
  have base (u : Point) (hu : u ∈ D) : P (x,R.lo.2) ↔ P u := by
    apply Iff.trans _ (align _ hu)
    refine bricksInRectangles_aux_interval (fun j ↦ P (x,j)) ?_ hu.2.1.2
    intro j lo up
    have hi := hu.2.2.2
    let i := x + 1 - (x+j)%2
    have ix : x ≤ i ∧ i ≤ x+1 := by unfold i; omega
    have ha := site i j ix (by omega)
    have hb := site i (j+1) ix (by omega)
    have hor := step ((i,j),(i,j+1))
      ⟨ha.1,hb.1,.inr ⟨rfl,by rw [Nat.odd_iff]; dsimp [i]; omega⟩⟩ (hR ha) (hR hb)
    exact (align _ ha).trans (hor.trans (align _ hb).symm)
  exact ⟨⟨_,site x R.lo.2 (by omega) (by omega)⟩,
    fun a ha b hb ↦ (base a ha).symm.trans (base b hb)⟩

private theorem bricksInRectangles_aux_fits (R : Rectangle h) (a : Brick h) :
    brickSites a ⊆ bricksInRectangles_aux_rect R ↔
      R.lo.1 ≤ 2*a.2.val+2-a.1.val%2 ∧ 2*a.2.val+2-a.1.val%2+2 ≤ R.hi.1 ∧
      R.lo.2 ≤ a.1.val+1 ∧ a.1.val+2 ≤ R.hi.2 := by
  let x := 2*a.2.val+2-a.1.val%2
  let y := a.1.val+1
  constructor
  · intro sub
    have lo := (sub (show (x,y) ∈ brickSites a by simp [brickSites,x,y])).2.1
    have hi := (sub (show (x+2,y+1) ∈ brickSites a by simp [brickSites,x,y])).2.2
    exact ⟨lo.1,hi.1,lo.2,hi.2⟩
  intro he u hu
  refine ⟨brickArray_aux_sites _ hu,?_⟩
  simp only [brickSites,Set.mem_prod,Set.mem_Icc,Prod.le_def] at hu ⊢
  omega

private theorem bricksInRectangles_aux_bricks (W : Set Point) (shape : Rectangular h W)
    (P : Brick h → Prop)
    (step : ∀ a b : Brick h, brickSites a ⊆ W → brickSites b ⊆ W →
      (brickLinks a ∩ brickLinks b).Nonempty → (P a ↔ P b)) :
    bricksInRectangles_aux_uniform P {b | brickSites b ⊆ W} := by
  apply bricksInRectangles_aux_frame W shape brickSites P
  · intro i
    exact ⟨(2*i.2.val+2-i.1.val%2,i.1.val+1),(2*i.2.val+2-i.1.val%2+2,i.1.val+2),
      by ext u; simp [brickSites,Prod.le_def]⟩
  intro R hR
  have lr := R.lower
  have ur := R.upper
  have sr := R.size
  have hh : 2 ≤ h := by omega
  let D := bricksInRectangles_aux_rect R
  let x (a : Brick h) := 2*a.2.val+2-a.1.val%2
  have first (i : ℕ) (lo : R.lo.2 ≤ i+1) (hi : i+2 ≤ R.hi.2) :
      ∃ a : Brick h, a.1.val = i ∧ brickSites a ⊆ D ∧ x a ≤ R.lo.1+1 := by
    let j := (R.lo.1 + i%2 - 1)/2
    refine ⟨(⟨i,by omega⟩,⟨j,by unfold j; omega⟩),rfl,?_,?_⟩
    · apply (bricksInRectangles_aux_fits R _).mpr
      dsimp [j]
      omega
    · dsimp [x,j]
      omega
  have line (a : Brick h) (ha : brickSites a ⊆ D) (n : ℕ) (le : a.2.val ≤ n)
      (hn : n < h-1) (hx : 2*n+2-a.1.val%2+2 ≤ R.hi.1) :
      P a ↔ P (a.1,⟨n,hn⟩) := by
    have fit := (bricksInRectangles_aux_fits R _).mp ha
    induction n, le using Nat.le_induction with
    | base => rfl
    | succ n le ih =>
      let b : Brick h := (a.1,⟨n,by omega⟩)
      let c : Brick h := (a.1,⟨n+1,hn⟩)
      obtain ⟨l,hl,_⟩ := (brickArray h hh b c).1 rfl rfl
      exact (ih b.2.isLt (by omega)).trans (step b c
        (((bricksInRectangles_aux_fits R b).mpr (by dsimp [b]; omega)).trans hR)
        (((bricksInRectangles_aux_fits R c).mpr (by dsimp [c]; omega)).trans hR) ⟨l,hl⟩)
  obtain ⟨a,ai,ha,ax⟩ := first (R.lo.2-1) (by omega) (by omega)
  have down (i : ℕ) (le : R.lo.2-1 ≤ i) (hi : i+2 ≤ R.hi.2) :
      ∃ b : Brick h, b.1.val = i ∧ brickSites b ⊆ D ∧ x b ≤ R.lo.1+1 ∧ (P a ↔ P b) := by
    induction i, le using Nat.le_induction with
    | base => exact ⟨a,ai,ha,ax,Iff.rfl⟩
    | succ i le ih =>
      obtain ⟨b,bi,hb,bx,eq⟩ := ih (by omega)
      obtain ⟨c,ci,hc,cx⟩ := first (i+1) (by omega) hi
      have bf := (bricksInRectangles_aux_fits R _).mp hb
      have cf := (bricksInRectangles_aux_fits R _).mp hc
      obtain ⟨l,hl,_⟩ := brickArray_aux_across b c (by omega) (by
        dsimp only; unfold x at bx cx; omega)
      exact ⟨c,ci,hc,cx,eq.trans (step b c (hb.trans hR) (hc.trans hR) ⟨l,hl⟩)⟩
  have all (c : Brick h) (hc : brickSites c ⊆ D) : P a ↔ P c := by
    have cf := (bricksInRectangles_aux_fits R _).mp hc
    obtain ⟨b,bi,hb,bx,eq⟩ := down c.1.val (by omega) cf.2.2.2
    unfold x at bx
    have e := line b hb c.2.val (by omega) c.2.isLt (by omega)
    rw [Fin.ext bi] at e
    exact eq.trans e
  exact ⟨⟨a,ha⟩,fun b hb c hc ↦ (all b hb).symm.trans (all c hc)⟩

private theorem bricksInRectangles_aux_graph {V E : Type} {G : PlaneWall.Graph V E}
    (H : Wall G) (full : H.omitted = ∅) (W : Set Point) (shape : Rectangular H.h W) :
    let S := {e ∈ H.edges | (H.location e ∩ W).Nonempty}
    Linked G S (ends G S) ∧ (∀ u ∈ W, H.owns u ⊆ ends G S) := by
  intro S
  have valid (l) (hl : l ∈ links H.h) : l ∈ links H.h \ H.omitted := ⟨hl,by simp [full]⟩
  have path (l) (hl : l ∈ links H.h) (u) (hu : u ∈ W) (hm : u ∈ ({l.1,l.2} : Set Point)) :
      H.path l ⊆ S :=
    fun e he ↦ ⟨Set.mem_iUnion₂.mpr ⟨l,hl,he⟩,u,⟨l,hl,he,hm⟩,hu⟩
  have incident (l) (hl : l ∈ links H.h) (hp : H.path l ⊆ S) (i) (hi : i ≤ H.length l) :
      H.atStep l i ∈ ends G S := by
    rcases hi.eq_or_lt with rfl | lt
    · have pos := H.positive _ (valid l hl)
      let j := H.length l-1
      have hj : j < H.length l := by unfold j; omega
      obtain ⟨b,_,hb⟩ := H.incident _ (valid l hl) j hj
      rw [show j+1 = H.length l by unfold j; omega] at hb
      exact Set.mem_iUnion₂.mpr ⟨_,hp ⟨valid l hl,j,hj,rfl⟩,!b,hb⟩
    obtain ⟨b,hb,_⟩ := H.incident _ (valid l hl) i lt
    exact Set.mem_iUnion₂.mpr ⟨_,hp ⟨valid l hl,i,lt,rfl⟩,b,hb⟩
  have owns (u) (hu : u ∈ W) : H.owns u ⊆ ends G S := by
    rintro v ⟨hv,rfl|⟨l,hl,rfl,i,_,hi,rfl⟩⟩
    · obtain ⟨l,hl,hm⟩ := bricksInRectangles_aux_neighbor H.order hv
      have hp := path l hl u hu hm
      rcases hm with rfl|hm
      · rw [← H.start _ (valid _ hl)]
        exact incident l hl hp _ (Nat.zero_le _)
      rw [Set.mem_singleton_iff] at hm
      rw [hm,← H.finish _ (valid _ hl)]
      exact incident l hl hp _ le_rfl
    exact incident l hl.1 (path l hl.1 _ hu (by simp)) _ hi.le
  have sub : W ⊆ sites H.h := by
    obtain ⟨R,rfl|⟨R',_,_,rfl⟩⟩ := shape
    · exact Set.inter_subset_left
    exact Set.sdiff_subset.trans Set.inter_subset_left
  obtain ⟨u,hu⟩ := (bricksInRectangles_aux_sites W shape (fun _ ↦ True)
    (by intros; rfl)).1
  refine ⟨⟨⟨_,owns u hu ⟨sub hu,.inl rfl⟩⟩,?_⟩,owns⟩
  intro v hv w hw
  let P (z) := Joined G S (ends G S) v z
  have along (l) (hl : l ∈ links H.h) (hp : H.path l ⊆ S) (i) (hi : i ≤ H.length l) :
      P (H.vertex l.1) ↔ P (H.atStep l i) := by
    rw [← H.start _ (valid l hl)]
    apply bricksInRectangles_aux_interval (fun j ↦ P (H.atStep l j)) _ (Nat.zero_le i)
    intro j _ hj
    have le := hj.trans_le hi
    obtain ⟨b,hb,hb'⟩ := H.incident _ (valid l hl) j le
    have he : H.edge l j ∈ S := hp ⟨valid l hl,j,le,rfl⟩
    have h₁ := incident l hl hp _ le.le
    have h₂ := incident l hl hp (j+1) le
    exact ⟨fun h ↦ ⟨hv,h₂,h.2.2.tail ⟨h₁,h₂,_,he,b,hb,hb'⟩⟩,
      fun h ↦ ⟨hv,h₁,h.2.2.tail ⟨h₂,h₁,_,he,!b,hb',by simpa using hb⟩⟩⟩
  have conn := bricksInRectangles_aux_sites W shape (fun p ↦ P (H.vertex p)) (by
    intro l hl h₁ _
    have eq := along l hl (path l hl _ h₁ (by simp)) _ le_rfl
    rwa [H.finish _ (valid l hl)] at eq)
  have same (z) (hz : z ∈ ends G S) : P (H.vertex u) ↔ P z := by
    obtain ⟨e,he,hz⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨p,⟨l,hl,hp,hm⟩,hp'⟩ := he.2
    obtain ⟨i,hi,rfl⟩ := brickIncidences_aux_step H hp hz
    have eq := along l hl (path l hl p hp' hm)
    refine (conn.2 u hu p hp').trans (Iff.trans ?_ (eq i hi))
    rcases hm with rfl|hm
    · rfl
    rw [Set.mem_singleton_iff] at hm
    change P (H.vertex p) ↔ _
    rw [hm,← H.finish _ (valid l hl)]
    exact (eq _ le_rfl).symm
  exact (same w hw).mp ((same v hv).mpr ⟨hv,hv,.refl⟩)

end

/-- Appendix D.7 (W3), Rectangles and frames. Subedges meeting W form a
connected graph containing all owned vertices. The bricks in W are connected
by shared wall edges and cover all paths at least three inside W. -/
theorem bricksInRectangles {V E : Type} [Fintype V] [Fintype E] {G : PlaneWall.Graph V E}
    (H : Wall G) (full : H.omitted = ∅) (W : Set Point) (shape : Rectangular H.h W) :
    let S := {e ∈ H.edges | (H.location e ∩ W).Nonempty}
    let B := {b : Brick H.h | brickSites b ⊆ W}
    let T := ⋃ b ∈ B, H.brick b
    Linked G S (ends G S) ∧ (∀ u ∈ W, H.owns u ⊆ ends G S) ∧
    B.Nonempty ∧ (∀ a b : B, Relation.ReflTransGen
      (fun i j : B ↦ (brickLinks i.val ∩ brickLinks j.val).Nonempty) a b) ∧
    ∀ l ∈ links H.h, (∀ v ∈ sites H.h \ W,
      3 ≤ ‖coord l.1 - coord v‖ ∧ 3 ≤ ‖coord l.2 - coord v‖) →
      H.path l ⊆ T ∧ ends G (H.path l) ⊆ ends G T := by
  intro S B T
  obtain ⟨hc,ho⟩ := bricksInRectangles_aux_graph H full W shape
  refine ⟨hc,ho,(bricksInRectangles_aux_bricks W shape (fun _ ↦ True) (by intros; rfl)).1,?_,?_⟩
  · intro a b
    let adj (i j : B) := (brickLinks i.val ∩ brickLinks j.val).Nonempty
    let P (i : Brick H.h) := ∃ h : i ∈ B, Relation.ReflTransGen adj a ⟨i,h⟩
    have conn := bricksInRectangles_aux_bricks W shape P (by
      intro i j hi hj he
      have rev : (brickLinks j ∩ brickLinks i).Nonempty := by rwa [Set.inter_comm]
      exact ⟨fun ⟨_,h⟩ ↦ ⟨hj,h.tail he⟩,fun ⟨_,h⟩ ↦ ⟨hi,h.tail rev⟩⟩)
    exact ((conn.2 a.val a.property b.val b.property).mp ⟨a.property,.refl⟩).choose_spec
  intro l hl far
  obtain ⟨j,hj⟩ := brickIncidences_aux_cover H.order hl
  have hB : j ∈ B := by
    intro v hv
    by_contra hn
    have le := ((brickIncidences H full).2.2 j).2 l.1 hj.2.1 v hv
    have ge := (far v ⟨brickArray_aux_sites j hv,hn⟩).1
    linarith
  have sub : H.path l ⊆ T :=
    fun _ he ↦ Set.mem_iUnion₂.mpr ⟨j,hB,Set.mem_iUnion₂.mpr ⟨l,hj,he⟩⟩
  refine ⟨sub,fun v hv ↦ ?_⟩
  obtain ⟨e,he,hv⟩ := Set.mem_iUnion₂.mp hv
  exact Set.mem_iUnion₂.mpr ⟨e,sub he,hv⟩

end GroupOptimization.DeltaModularIP
end
