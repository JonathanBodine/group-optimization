import GeneralDeltaIP.Paper3.KpGainLocal

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical

variable {M C I J : Type} {k n m : ℕ} {T : C → Set M} {L : Fin n → Set (M ⊕ C)}
  {h : C → M → Word k} {p : M ⊕ C → Word k} {Γ : Space (Fin k)}
  {D : I → Set (M ⊕ C)} {r : I → M ⊕ C} {good : C → (M → Word k) → Prop}


variable [Fintype M] [Fintype C] {φ : Coord k}

def slots (u : ℕ) := 10*u + 2

theorem force (rich : Rich T L Γ h p D) (root : Rooted (net T h p 0) D r)
    (valid : Valid good h) (kill : ∀ g ∈ Γ, φ g = 0) (pos : 0 < m)
    (tests : Tests T good p φ D r (8*count k m) (slots (count k m))) :
    Grow T good L Γ m := by
  let u := count k m
  obtain ⟨e,W,U,apart,off,targets,obs⟩ := tests
  choose f vf bad using obs
  obtain ⟨g,agree,away⟩ := glue (S := fun i ↦ Sum.inr ⁻¹' W i)
    (fun _ _ ne ↦ (apart ne).preimage Sum.inr) f h
  have good' : Valid good g := by
    intro i
    by_cases has : ∃ j, Sum.inr i ∈ W j
    · obtain ⟨j,hj⟩ := has
      rw [show g i = f j i from agree j hj]
      exact vf _ _
    rw [away i (fun j hj ↦ has ⟨j,hj⟩)]
    exact valid _
  obtain ⟨R,Q⟩ := local_rich (g := g) rich root e (fun i j hj ↦
    (away i (fun t ht ↦ Set.disjoint_left.mp (off t j) ht hj)).symm)
  rcases contract Q (scalar_sub φ) u (by rw [Fintype.card_fin]; exact le_rfl) with pack|hit
  · exact grow good' R kill pos pack
  obtain ⟨H,small,B,_,q,closed,bal,roots⟩ := hit
  have clos : Closed (stars T) Hᶜ B :=
    parallelClosure _ _ (fixed_parallel _ _).symm _ _ closed
  have left : 0 < {i | Disjoint (W i) H}.ncard := by
    have le := untouch W apart H
    rw [Fintype.card_fin] at le
    unfold u at small
    omega
  obtain ⟨i,ih⟩ := Set.nonempty_of_ncard_ne_zero left.ne'
  have safe : W i ⊆ Hᶜ := fun _ hx ↦ Set.disjoint_left.mp ih hx
  obtain ⟨j,l,ne,jh,lh⟩ := two_free _ R.apart H (by
    rw [Fintype.card_fin]
    unfold slots
    unfold u at small
    omega)
  have js : D (e j) ⊆ Hᶜ := fun _ hx ↦ Set.disjoint_left.mp jh hx
  have ls : D (e l) ⊆ Hᶜ := fun _ hx ↦ Set.disjoint_left.mp lh hx
  have inc : U i ⊆ B ∩ W i := by
    intro x hx
    obtain ⟨t,rfl,sub⟩ := targets _ _ hx
    have diff (s) : t ≠ e s := by
      intro eq
      have mem := root.root t
      exact Set.disjoint_left.mp (off i s) (sub mem) (eq ▸ mem)
    exact ⟨through (root.sub star_sub) clos (diff _) (diff _) (e.injective.ne ne)
      (sub.trans safe) js ls (roots j (js (root.root _))) (roots l (ls (root.root _))),
      sub (root.root _)⟩
  exfalso
  apply bad i
  apply local_can (h := g) (fun _ hx ↦ agree i hx)
  refine ⟨B ∩ W i,inc,Set.inter_subset_right,?_,q,?_⟩
  · intro x hx y hy a S path sub
    exact Set.subset_inter (clos _ hx.1 _ hy.1 _ _ path (sub.trans safe)) sub
  exact fun _ hx _ hy ↦ bal _ hx.1 _ hy.1

def needed (k m : ℕ) := 8*count k m + (8*count k m + slots (count k m))

theorem alt [Fintype I] {R : C → M → ZMod 2 → Prop} {z : Bits C}
    (rich : Rich T L Γ h p D) (root : Rooted (net T h p 0) D r)
    (valid : Valid good h) (kill : ∀ g ∈ Γ, φ g = 0) (pos : 0 < m)
    (allow : Allowed T R (fun i x ↦ φ (h i x) + z i)) (real : Realizes T good φ R)
    (many : slots (needed k m) ≤ Fintype.card I) :
    Grow T good L Γ m ∨ Hit (arms T R) r (8*needed k m) := by
  have sub := fun x y a (e : (net T h p 0).adj x y a) ↦
    shift_sub (q := offset φ p z) (fixed_sub allow) (baseline T h p φ z e)
  rcases contract root (G := (arms T R).shift (offset φ p z))
      (fun _ _ _ e ↦ sub _ _ _ e) (needed k m) many with pack|hit
  · exact .inl (force rich root valid kill pos (reserve root allow (baseline T h p φ z) real pack))
  obtain ⟨H,small,B,bd,q,closed,bal,roots⟩ := hit
  exact .inr ⟨H,small,B,bd,_,parallelClosure _ _ ((arms T R).parallel_shift _).symm _ _
    closed,bal.unshift,roots⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
