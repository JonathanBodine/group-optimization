import GeneralDeltaIP.Paper3.MengerCut

/-! # Reading disjoint path supports from the matching

From a marker, take its successor and everything reachable from there
without visiting further markers. Injectivity separates these sets. If
one contained no target, its successor map would be an injection into
itself missing the first vertex.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Menger

open GroupSFM GroupSFM.Machine
open scoped Classical

open Relation

variable {n k : ℕ} (F : Table (n+k))

def inner : Table n := fun x y ↦ F (loc k x) (loc k y)

def basin (i : Fin k) : Set (Fin n) :=
  {y | ∃ x, F (mark n i) (loc k x) ∧ ReflTransGen (inner F) x y}

def UniquePred := ∀ {x y z}, F x z → F y z → x = y

theorem separate (inj : UniquePred F) :
    Pairwise (fun i j ↦ Disjoint (basin F i) (basin F j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro v ⟨x,hx,p⟩ ⟨y,hy,q⟩
  induction p with
  | refl =>
    cases q with
    | refl => exact ne (Sum.inr.inj (finSumFinEquiv.injective (inj hx hy)))
    | tail _ e => exact Sum.inr_ne_inl (finSumFinEquiv.injective (inj hx e))
  | tail _ e ih =>
    cases q with
    | refl => exact Sum.inr_ne_inl (finSumFinEquiv.injective (inj hy e))
    | tail r g =>
      have eq := Sum.inl.inj (finSumFinEquiv.injective (inj e g))
      exact ih (eq.symm ▸ r)

variable {G : Table n} {X Y : Set (Fin n)}

theorem meets (inj : UniquePred F) (total : ∀ x, ∃ y, F x y)
    (sub : ∀ x y, F x y → route G X Y k x y) (i : Fin k) :
    ∃ y ∈ Y, y ∈ basin F i := by
  obtain ⟨u,hu⟩ := total (mark n i)
  obtain ⟨x,hx⟩ : ∃ x, F (mark n i) (loc k x) := by
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective u
    cases a with
    | inl x => exact ⟨x,hu⟩
    | inr j => exact False.elim ((route_step G X Y (.inr i) (.inr j)).mp (sub _ _ hu))
  by_contra! miss
  have next (v : basin F i) : ∃ w : basin F i, inner F v w := by
    obtain ⟨z,hz⟩ := total (loc k v.val)
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective z
    cases a with
    | inr j =>
      have hit : v.val ∈ Y := (route_step G X Y (.inl v.val) (.inr j)).mp (sub _ _ hz)
      exact (miss v hit v.property).elim
    | inl w =>
      obtain ⟨s,first,path⟩ := v.property
      exact ⟨⟨w,s,first,path.tail hz⟩,hz⟩
  choose f hf using next
  have one : Function.Injective f := by
    intro a b e
    have edge := hf a
    rw [e] at edge
    exact Subtype.ext (Sum.inl.inj (finSumFinEquiv.injective (inj edge (hf b))))
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective one
    (⟨x,x,hx,.refl⟩ : basin F i)
  have e := hf v
  rw [hv] at e
  exact Sum.inr_ne_inl (finSumFinEquiv.injective (inj hx e))

theorem travel (sub : ∀ x y, F x y → route G X Y k x y)
    {i : Fin k} {x y : Fin n} (first : F (mark n i) (loc k x))
    (p : ReflTransGen (inner F) x y) :
    ReflTransGen (TrackNet.link G (basin F i)) x y := by
  induction p with
  | refl => exact .refl
  | @tail a b prev e ih =>
    have h : a = b ∨ G a b := (route_step G X Y (.inl a) (.inl b)).mp (sub _ _ e)
    rcases h with rfl | edge
    · exact ih
    exact ih.tail ⟨⟨x,first,prev⟩,⟨x,first,prev.tail e⟩,edge⟩

theorem pack_of_matching (inj : UniquePred F) (total : ∀ x, ∃ y, F x y)
    (sub : ∀ x y, F x y → route G X Y k x y) :
    TrackNet.pack G X Y (basin F) := by
  refine ⟨separate F inj,fun i ↦ ?_⟩
  obtain ⟨y,hy,x,hx,path⟩ := meets F inj total sub i
  exact ⟨x,(route_step G X Y (.inr i) (.inl x)).mp (sub _ _ hx),y,hy,
    ⟨x,hx,.refl⟩,⟨x,hx,path⟩,travel F sub hx path⟩

def D (G : Table n) (X Y : Set (Fin n)) (m : ℕ) : Fin (m+1) → Set (Fin n) :=
  basin (sweep (route G X Y (m+1)) (n+(m+1)))

theorem pack (G : Table n) (X Y : Set (Fin n)) (m : ℕ) (ok : flag G X Y m) :
    TrackNet.pack G X Y (D G X Y m) := by
  obtain ⟨f,inj,edges,iff⟩ := matching (route G X Y (m+1)) ok
  exact pack_of_matching _
    (fun {_ _ _} a b ↦ inj (((iff _ _).mp a).trans ((iff _ _).mp b).symm))
    (fun x ↦ ⟨f x,(iff _ _).mpr rfl⟩)
    (fun x y e ↦ ((iff x y).mp e) ▸ edges x)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Menger
