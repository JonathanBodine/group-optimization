import GeneralDeltaIP.Paper3.KpGainCombine

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical

variable {M C I J : Type} {k n m : ℕ} {T : C → Set M} {L : Fin n → Set (M ⊕ C)}
  {h : C → M → Word k} {p : M ⊕ C → Word k} {Γ : Space (Fin k)}
  {D : I → Set (M ⊕ C)} {r : I → M ⊕ C} {good : C → (M → Word k) → Prop}


variable {W U S : Set (M ⊕ C)} {σ : Bits (M ⊕ C)} {w : C → Bits M}
  {π : M ⊕ C → M ⊕ C} {F : Set I} {a b c : I} {R : C → M → ZMod 2 → Prop}

/-- A spare contracted root supplies a zero two-edge route that avoids
all arms changed to realize the odd path. -/
theorem probe (root : Rooted (net T h p 0) D r)
    (snap : Snap D r F π) (conn : ∀ v, Signed.Connected (net T h p 0).clean (π ⁻¹' {v}))
    (allow : Allowed T R w) (base : (net T h p 0).Sub ((fixed T w).shift σ))
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (away : r c ∉ S)
    (path : Signed.Path (((arms T R).shift σ).image π) (r a) (r b) 1 S) :
    ∃ f, Allowed T R f ∧
      ¬ Can T (π ⁻¹' (insert (r c) S)) {r a,r b,r c} ((fixed T f).shift σ) := by
  obtain ⟨f,good,odd,keep⟩ := assign allow path
  let G := (fixed T f).shift σ
  have lift : ∀ v, Signed.Connected G.clean (π ⁻¹' {v}) := by
    intro v x hx y hy
    obtain ⟨d,L,sub,trip⟩ := conn v _ hx _ hy
    refine ⟨d,L,sub,trip.transfer ?_⟩
    intro s hs t ht l e
    refine ⟨?_,e.2⟩
    rcases keep _ _ _ (base e.1) with e'|⟨ne,_⟩
    · exact e'
    exact (ne ((show π s = v from sub hs).trans (show π t = v from sub ht).symm)).elim
  have fixed_root (i) (hi : i ∈ F) : π (r i) = r i := snap.1 _ hi _ (root.root _)
  refine ⟨f,good,?_⟩
  rintro ⟨B,inside,_,closed,q,bal⟩
  have close := parallelClosure _ _ ((fixed_parallel T f).trans ((fixed T f).parallel_shift σ))
    _ _ closed
  have ab : r a ∈ B := inside (by simp)
  have bb : r b ∈ B := inside (by simp)
  have cb : r c ∈ B := inside (by simp)
  have zero (i) (hi : i ∈ F) (hit : r i ∈ S) (ib : r i ∈ B) : 0 = q (r i) + q (r c) := by
    have ne : r i ≠ r c := fun eq ↦ away (eq ▸ hit)
    obtain ⟨x,hx,y,hy,e⟩ := root.link i c (fun eq ↦ ne (congrArg r eq))
    have link : (G.image π).adj (r i) (r c) 0 := by
      refine ⟨ne,x,y,snap.1 _ hi _ hx,snap.1 _ hc _ hy,?_⟩
      rcases keep _ _ _ (base e) with e'|⟨_,_,mem⟩
      · exact e'
      exact (away (snap.1 _ hc _ hy ▸ mem)).elim
    have line : Signed.Path (G.image π) (r i) (r c) (0+0) {r i,r c} :=
      .step link ne (.nil _)
    have sub : {r i,r c} ⊆ insert (r c) S := by
      rintro _ (rfl|rfl)
      · exact Set.mem_insert_of_mem _ hit
      exact Set.mem_insert _ _
    simpa only [add_zero] using image_value lift close bal line (Set.preimage_mono sub)
      (fixed_root _ hi) (fixed_root _ hc) ib cb
  have val := image_value lift close bal odd (Set.preimage_mono (Set.subset_insert _ _))
    (fixed_root _ ha) (fixed_root _ hb) ab bb
  exact (by decide : ∀ i j l : ZMod 2, 0 = i+l → 0 = j+l → 1 = i+j → False) _ _ _
    (zero a ha path.left ab) (zero b hb path.right bb) val

def Realizes (T : C → Set M) (good : C → (M → Word k) → Prop)
    (φ : Coord k) (R : C → M → ZMod 2 → Prop) : Prop :=
  ∀ w, Allowed T R w → ∃ (u v t : C → M → Word k) (z : Bits C),
    Valid good u ∧ Valid good v ∧ Valid good t ∧
      ∀ i, ∀ x ∈ T i, w i x = φ (u i x + v i x + t i x) + z i

theorem obstruct {φ : Coord k} (real : Realizes T good φ R)
    (p : M ⊕ C → Word k)
    (obs : ∃ f, Allowed T R f ∧ ¬ Can T W U ((fixed T f).shift σ)) :
    ∃ u, Valid good u ∧ ¬ Can T W U (scalar T u p φ) := by
  obtain ⟨f,allow,no⟩ := obs
  obtain ⟨u,v,t,z,hu,hv,ht,eq⟩ := real f allow
  by_contra! all
  exact no (combine eq (all _ hu) (all _ hv) (all _ ht))

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
