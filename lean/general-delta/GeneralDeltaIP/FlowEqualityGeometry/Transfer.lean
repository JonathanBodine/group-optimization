import GeneralDeltaIP.FlowEqualityGeometry.Band

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

variable {r c i u j k : ℕ} {wrap : Bool}

theorem fresh (o : V → ℕ) (X : Finset V) (j : ℕ) {w} (size : X.card < w) :
    ∃ a : Fin w, j + a.val ∉ X.image o := by
  by_contra! all
  have bad := card_le_card_of_injOn (s := univ) (t := X.image o) (fun a : Fin w ↦ j + a.val)
    (fun a _ ↦ all a) (fun a _ b _ eq ↦ Fin.ext (Nat.add_left_cancel eq))
  have false := bad.trans card_image_le
  rw [card_univ,Fintype.card_fin] at false
  omega

namespace Stage

variable (M : Stage f γ R l r c wrap)

theorem shaft (le : i ≤ u) (endU : u < r) (col : j < c)
    (safe : ∀ v, v ∈ R → i ≤ M.row v → M.row v ≤ u → M.col v = j → v ∈ A) :
    Trip f γ A Set.univ (M.root i j) (M.root u j) 0 := by
  have start := safe _ (M.mem i j (le.trans_lt endU) col)
    (M.row_root i j (le.trans_lt endU) col).ge
    ((M.row_root i j (le.trans_lt endU) col).le.trans le) (M.col_root _ _ (le.trans_lt endU) col)
  rcases le.eq_or_lt with eq|lt
  · subst u;exact .nil start
  apply (M.path _ _ _ _ lt endU col col).within start
  rintro v ⟨h,l,u,a,b⟩
  exact safe _ h l.le u (by omega)

theorem entry {v : V} (col : M.col v = j) (ok : j ∉ X.image M.col) : v ∉ X :=
  fun h ↦ ok (mem_image.mpr ⟨v,h,col⟩)

theorem transfer (sz : X.card ≤ l) (room : i+l < u) (endU : u < r) (cj : j < c) (ck : k < c)
    (cleanJ : j ∉ X.image M.col) (cleanK : k ∉ X.image M.col)
    (start : (M.root i j).1 ∉ A)
    (free : ∀ v ∈ A, ¬ (i < M.row v ∧ M.row v ≤ u)) :
    Trip f γ (outside R A X) Set.univ (M.root i j) (M.root u k) 0 := by
  obtain ⟨a,clear⟩ := fresh M.row X (i+1) (Nat.lt_succ_of_le sz)
  let b := i+a.val
  have lo : i ≤ b := Nat.le_add_right _ _
  have hi : b+1 ≤ u := by dsimp [b]; omega
  have stop : b+1 < r := hi.trans_lt endU
  have good : (M.root i j).1 ∈ outside R A X :=
    ⟨mem_sdiff.mpr ⟨M.mem _ _ (by omega) cj,
      M.entry (M.col_root _ _ (by omega) cj) cleanJ⟩,start⟩
  have p : Trip f γ (outside R A X) Set.univ (M.root i j) (M.root b j) 0 := by
    rcases lo.eq_or_lt with eq|lt
    · rw [← eq]; exact .nil good
    apply (M.path _ _ _ _ lt (by omega) cj cj).within good
    rintro v ⟨mem,t,g,h₁,h₂⟩
    exact ⟨mem_sdiff.mpr ⟨mem,M.entry (by omega) cleanJ⟩,
      fun h ↦ free v h ⟨t,by omega⟩⟩
  have q : Trip f γ (outside R A X) Set.univ (M.root b j) (M.root (b+1) k) 0 := by
    apply (M.path _ _ _ _ (Nat.lt_succ_self _) stop cj ck).within p.last
    rintro v ⟨mem,t,g,_⟩
    have skip : v ∉ X := fun h ↦ clear (mem_image.mpr ⟨v,h,by dsimp [b] at *;omega⟩)
    exact ⟨mem_sdiff.mpr ⟨mem,skip⟩,fun h ↦ free v h ⟨by omega,by omega⟩⟩
  have endPath : Trip f γ (outside R A X) Set.univ (M.root (b+1) k) (M.root u k) 0 :=
    M.shaft hi endU ck fun v mem t g eq ↦ ⟨mem_sdiff.mpr ⟨mem,M.entry eq cleanK⟩,
      fun h ↦ free v h ⟨by omega,g⟩⟩
  simpa using (p.trans q).trans endPath

def loss (M : Stage f γ R l r c wrap) (n : ℕ) (X : Finset V) :=
  univ.filter fun j : Fin n ↦ j.val ∈ X.image M.col ∨
    ∃ Y ⊆ X, ∃ T, Hub f (R \ Y) T ∧ ∃ i, i < r ∧ M.root i j ∉ T

theorem loss_mono {Y : Finset V} (sub : X ⊆ Y) : M.loss n X ⊆ M.loss n Y := by
  intro j h
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases (mem_filter.mp h).2 with hit|⟨U,s,u⟩
  · exact .inl (image_mono _ sub hit)
  exact .inr ⟨U,s.trans sub,u⟩

theorem loss_col {j : Fin n} (ok : j ∉ M.loss n X) : j.val ∉ X.image M.col :=
  fun hit ↦ ok (mem_filter.mpr ⟨mem_univ _,.inl hit⟩)

theorem loss_hub {j : Fin n} {T} (hub : Hub f (R \ X) T)
    (ok : j ∉ M.loss n X) (hi : i < r) : M.root i j ∈ T := by
  by_contra fail
  exact ok (mem_filter.mpr ⟨mem_univ _,.inr ⟨X,le_rfl,T,hub,i,hi,fail⟩⟩)

theorem loss_card (persistent : HubPersistent f R l) (sz : X.card ≤ l) (hn : n ≤ c) :
    (M.loss n X).card ≤ 100*X.card := by
  obtain ⟨T,hub⟩ := persistent X sz
  let U := univ.filter fun j : Fin n ↦ j.val ∈ X.image M.col
  have first : U.card ≤ X.card :=
    (card_le_card_of_injOn Fin.val (fun j hj ↦ (mem_filter.mp hj).2)
      Fin.val_injective.injOn).trans card_image_le
  have second : (M.loss n X \ U).card ≤ 78*X.card := by
    apply le_trans _ (M.anchor _ sz T hub)
    apply card_le_card_of_injOn (Fin.castLE hn) _ (Fin.castLE_injective _).injOn
    intro j hj
    obtain ⟨hit,ne⟩ := mem_sdiff.mp hj
    rcases (mem_filter.mp hit).2 with h|⟨Y,sy,C,inside,i,hi,fail⟩
    · exact (ne (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
    have le := inside.cover T (hub.sub.trans (sdiff_subset_sdiff (Subset.refl _) sy))
      hub.strong hub.stable
    exact mem_filter.mpr ⟨mem_univ _,i,hi,fun h ↦ fail (le h)⟩
  have bound := card_le_card_sdiff_add_card.trans (Nat.add_le_add second first)
  omega

end Stage

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
