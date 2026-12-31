import GeneralDeltaIP.FlowEqualityGeometry.Paint

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

variable {s r c : ℕ} {wrap : Bool}

structure Stage (f : I → Dart V) (γ : I → G) (R : Finset V) (l r c : ℕ) (wrap : Bool) where
  root : ℕ → ℕ → State V
  row : V → ℕ
  col : V → ℕ
  mem : ∀ i j, i < r → j < c → (root i j).1 ∈ R
  row_root : ∀ i j, i < r → j < c → row (root i j).1 = i
  col_root : ∀ i j, i < r → j < c → col (root i j).1 = j
  anchor : ∀ X : Finset V, X.card ≤ l → ∀ T, Hub f (R \ X) T →
    (univ.filter fun j : Fin c ↦ ∃ i, i < r ∧ root i j ∉ T).card ≤ 78*X.card
  path : ∀ i u j k, i < u → u < r → j < c → k < c →
    Track f γ (slice R row col i u j k) (root i j) (root u k) 0
  back : wrap → ∀ i u j, i < r → u < r → j < c →
    Connect f {v | v ∈ R ∧ col v = j} (root i j) (root u j)

def level (e : Fin r → ℕ) (v : ℕ) := (univ.filter fun k ↦ e k < v).card

theorem count (e : Fin r → ℕ) (he : StrictMono e) (i : Fin r) : level e (e i) = i.val := by
  have eq : (univ.filter fun k ↦ e k < e i) = Iio i := by ext; simp [he.lt_iff_lt]
  rw [level,eq,Fin.card_Iio]

theorem level_le (e : Fin r → ℕ) (he : StrictMono e) {i : Fin r} {v : ℕ} :
    level e v ≤ i.val ↔ v ≤ e i := by
  rw [← count e he i]
  constructor
  · intro h
    by_contra! bad
    refine (not_lt_of_ge h) (card_lt_card ⟨?_,?_⟩)
    · exact fun _ k ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp k).2.trans bad⟩
    intro sub
    have hit := sub (mem_filter.mpr ⟨mem_univ i,bad⟩)
    exact (lt_irrefl _) (mem_filter.mp hit).2
  exact fun h ↦ card_le_card (fun _ k ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp k).2.trans_le h⟩)

theorem level_mono (e : Fin r → ℕ) : Monotone (level e) := fun _ _ h ↦
  card_le_card (fun _ k ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp k).2.trans_le h⟩)

theorem Deck.back (M : Deck f γ R l s wrap) (closed : wrap) (i u : Fin (2*s)) (j : Fin s) :
    Connect f {v | v ∈ R ∧ M.col v = j.val} (M.root (i,j)) (M.root (u,j)) := by
  let A := {v | v ∈ R ∧ M.col v = j.val}
  have start (z : Fin (2*s)) : (M.root (z,j)).1 ∈ A := ⟨M.mem _,M.col_root _⟩
  have follow (a b : Fin (2*s)) (ab : a ≤ b) :
      Connect f A (M.root (a,j)) (M.root (b,j)) := by
    rcases ab.eq_or_lt with rfl|lt
    · exact .refl _ (start a)
    obtain ⟨_,path⟩ := M.vertical j
    exact ((path a b lt).within (start a) (fun _ h ↦ ⟨h.1,h.2.2.2⟩)).connect
  have := i.isLt
  let z : Fin (2*s) := ⟨2*s-1,by omega⟩
  let a : Fin (2*s) := ⟨0,by omega⟩
  obtain ⟨g,q⟩ := M.step (z,j) (a,j) (.inr (.inr ⟨by dsimp [z];omega,rfl,closed,rfl⟩))
  exact ((follow i z (by change i.val ≤ 2*s-1;omega)).trans
    (q.within (start z) (fun _ h ↦ ⟨h.1,h.2.2⟩)).connect).trans (follow a u (Nat.zero_le _))

theorem stage [Fintype G] (M : Deck f γ R l s wrap) (bound : Fintype.card G ≤ h)
    (big : span h r c ≤ s) (rr : 0 < r) (rc : 0 < c) :
    Nonempty (Stage f γ R l r c wrap) := by
  obtain ⟨a,b,path⟩ := M.shade bound big rc
  let _ : NeZero r := ⟨rr.ne'⟩
  let _ : NeZero c := ⟨rc.ne'⟩
  let root := fun (i : ℕ) (j : ℕ) ↦ M.root (post (a (Fin.ofNat r i)),b (Fin.ofNat c j))
  have atRoot (i : Fin r) (j : Fin c) : root i j = M.root (post (a i),b j) := by
    simp [root, Fin.ofNat, Nat.mod_eq_of_lt]
  let y (i) := (post (a i)).val
  let x (j) := (b j).val
  have my : StrictMono y := fun i j h ↦ by
    have := a.strictMono h
    simp only [y,post,Fin.lt_def] at *; omega
  have mx : StrictMono x := fun _ _ h ↦ b.strictMono h
  refine ⟨root,level y ∘ M.row,level x ∘ M.col,?_,?_,?_,?_,?_,?_⟩
  · intro i j hi hj
    rw [atRoot ⟨i,hi⟩ ⟨j,hj⟩]; exact M.mem _
  · intro i j hi hj
    rw [atRoot ⟨i,hi⟩ ⟨j,hj⟩,Function.comp_apply,M.row_root]
    exact count _ my _
  · intro i j hi hj
    rw [atRoot ⟨i,hi⟩ ⟨j,hj⟩,Function.comp_apply,M.col_root]
    exact count _ mx _
  · intro X sz T hub
    apply le_trans _ (M.anchor _ sz T hub)
    refine card_le_card_of_injOn b ?_ b.injective.injOn
    intro j hj
    obtain ⟨i,hi,miss⟩ := (mem_filter.mp hj).2
    rw [atRoot ⟨i,hi⟩ j] at miss
    exact mem_filter.mpr ⟨mem_univ _,_,miss⟩
  · intro i u j k iu hu hj hk
    let I : Fin r := ⟨i,iu.trans hu⟩
    let U : Fin r := ⟨u,hu⟩
    let J : Fin c := ⟨j,hj⟩
    let K : Fin c := ⟨k,hk⟩
    rw [atRoot I J,atRoot U K]
    apply (path I U iu J K).mono
    intro v hv
    obtain ⟨mem,lo,up,q,t⟩ := hv
    simp only [slice,Set.mem_ofPred_eq,Function.comp_apply]
    refine ⟨mem,lt_of_not_ge (fun h ↦ lo.not_ge ((level_le y my (i := I)).mp h)),
      (level_le y my (i := U)).mpr up,?_,?_⟩
    · have lm := level_mono x q
      rw [Monotone.map_min (level_mono x),count _ mx J,count _ mx K] at lm
      exact lm
    have lm := level_mono x t
    rw [Monotone.map_max (level_mono x),count _ mx J,count _ mx K] at lm
    exact lm
  intro closed i u j hi hu hj
  let J : Fin c := ⟨j,hj⟩
  rw [atRoot ⟨i,hi⟩ J,atRoot ⟨u,hu⟩ J]
  exact (M.back closed _ _ _).mono (fun _ h ↦ ⟨h.1,by
    rw [Function.comp_apply,h.2];exact count _ mx J⟩)

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
