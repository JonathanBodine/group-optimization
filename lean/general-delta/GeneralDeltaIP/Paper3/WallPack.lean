import GeneralDeltaIP.Paper3.WallArrays
import GeneralDeltaIP.Paper3.WallApex

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations WallGraph Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall Tracks
open scoped Classical

/-! ## An arbitrary packing in a common clean wall, with the sharp apex bound -/

variable {E V : Type} {a b : E → V} {X : Set E} {D : Set V} {g r l t : ℕ}

theorem nestedRanges {W : Drawing a b X r} {C : Drawing a b X (2*l+9)}
    {R : Drawing a b X g} {i j : ℕ} (frame : Aligned W C t t) (align : Aligned W R i j)
    (sub : Set.range R.nodes ⊆ patch W (t+2) (t+2) l) :
    Set.range R.nodes ⊆ Set.range C.nodes ∧ Set.range R.steps ⊆ Set.range C.steps := by
  constructor
  · intro v hv
    obtain ⟨z,rfl⟩ := align.sub hv
    have hit := (patchRead a b X r W _ _ _ z).mp (sub hv)
    apply (coordinates a b X r _ t t W C frame).2.2 <;> omega
  obtain ⟨p,q,pl,_,steps,_⟩ := frame.copy
  obtain ⟨u,v,uv,nodes,edges,_⟩ := align.copy
  rw [steps,edges]
  have sites (x : Site g) : u x ∈ Set.range p := by
    have mem : W.nodes (.inl (u x)) ∈ Set.range R.nodes := by
      rw [nodes]
      exact ⟨.inl x,rfl⟩
    have hit := (patchRead a b X r W _ _ _ (.inl (u x))).mp (sub mem)
    change t+2 < col (u x) ∧ col (u x) ≤ t+2+2*l ∧
      t+2 < row (u x) ∧ row (u x) ≤ t+2+l at hit
    apply (WallRegion.fill _ _ _ _ _ _ pl).1 <;> omega
  rintro _ ⟨⟨e,k⟩,rfl⟩
  obtain ⟨f,ef⟩ := (WallRegion.fill _ _ _ _ _ _ pl).2 (v e)
    (by rw [uv.left]; apply sites) (by rw [uv.right]; apply sites)
  have copy (z : Link r) (eq : q f = z) (m : Fin (W.d z+1)) :
      W.steps ⟨z,m⟩ ∈ Set.range (W.steps ∘ WallRegion.step W.d q) := by
    subst z
    exact ⟨⟨f,m⟩,rfl⟩
  exact copy _ ef k

theorem sharedColorBound {m n : ℕ} [Fintype V] (R : Fin n → Drawing a b X g)
    (high : 3 ≤ g) (odd : g%2 = 1) (miss : ¬ CliqueModel a b (m+1))
    (base : ∀ i, Grounded (R i) D)
    (dis : Pairwise (fun i j ↦ Disjoint (yard (R i) D) (yard (R j) D)))
    {F : Set V} (e : Fin (m+1) ↪ Fin n) (sub : F ⊆ D)
    (same : ∀ i, contactsOf (R (e i)) D = F) : F.ncard < Nat.choose (m+1) 2 := by
  apply sharedApex (fun i ↦ room (R (e i)) D) miss
  · exact fun i j ne ↦ (dis (e.injective.ne ne)).mono Set.subset_union_right Set.subset_union_right
  · intro i
    exact (shortCoreTied _ _ _ _ (R (e i)) high odd).1.mono (base _).comp.contains
  · exact fun i ↦ (base _).comp.tied
  · exact fun i ↦ (base _).zone.clear.mono Set.subset_union_right sub
  intro i v hv
  rw [← same i] at hv
  exact hv.2

theorem flatPacking : FlatPacking := by
  intro p s h hp _ hs even
  have high : 3 ≤ h+1 := by omega
  have odd : (h+1)%2 = 1 := by obtain ⟨m,hm⟩ := even; omega
  let n := 2^exteriorSize p * (p+s)
  obtain ⟨l,pack⟩ := manyArrays n p (h+1) (spacing p) high odd
  obtain ⟨r₀,clear⟩ := directQuiet p (2*l+9)
  refine ⟨r₀,?_⟩
  intro r big E V _ _ a b miss W
  obtain ⟨D,t,small,pos,roomy,safe⟩ := clear r big a b _ miss W
  obtain ⟨C,frame⟩ := shortTranslate a b _ r W (2*l+9) t t
    (by omega) (by omega) pos pos (by omega) (by omega) (by omega)
  have clean := safe.1.mono_left (coordinates a b _ _ _ _ _ W C frame).2.1
  have inner : Secure W (patch W (t+2) (t+2) l) D (spacing p) := by
    have inc : patch W (t+2) (t+2) l ⊆ patch W t t (2*l+9) := by
      rintro _ ⟨z,hz,rfl⟩
      have near := (patchRead a b _ _ W (t+2) (t+2) l z).mp ⟨z,hz,rfl⟩
      rw [patchRead]
      omega
    exact ⟨safe.1.mono_left inc,fun x hx ↦ safe.2 x (inc hx)⟩
  obtain ⟨w,x,y,layout,gap⟩ := pack r (t+2) (by omega) (by omega)
  choose i R good aligned covered located using fun k ↦
    directFindTest a b _ r (h+1) W D p _ _ _ w x (y k) miss inner (by omega) (layout k)
  have base (k) := shortGround a b _ _ (R k) D high odd (good k).1
  have bound (k) : Confined W (R k) D := by
    obtain ⟨_,_,al⟩ := aligned k
    exact confine a b _ _ _ W (R k) D (base k) al.sub al.stays (good k).2.1
  have ahead (j k) (lt : j < k) : Disjoint (yard (R j) D) (yard (R k) D) := by
    obtain ⟨_,_,aj⟩ := aligned j
    obtain ⟨_,_,ak⟩ := aligned k
    apply separate a b _ _ _ _ W _ _ D (base j) (base k) aj.sub ak.sub (bound j) (bound k)
    apply Set.disjoint_left.mpr
    intro v first second
    obtain ⟨z,rfl⟩ := aj.sub first
    exact (not_lt_of_ge (located j z first).2)
      ((gap j k lt (i j) (i k)).trans (located k z second).1)
  have dis : Pairwise (fun j k ↦ Disjoint (yard (R j) D) (yard (R k) D)) := by
    intro j k ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact ahead j k lt
    exact (ahead k j lt).symm
  obtain ⟨F,e,sub,same⟩ := colorClass (D := D) (fun i ↦ contactsOf (R i) D)
    (fun _ _ h ↦ h.1) (p+s) (by
      rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small.le)).trans
        (Nat.le_succ _))
  have size : F.ncard < Nat.choose p 2 := by
    have general : ∀ m, p = m+1 → F.ncard < Nat.choose (m+1) 2 := by
      intro m hm
      let f : Fin (m+1) ↪ Fin (p+s) := Fin.castLEEmb (by omega)
      rw [hm] at miss
      exact sharedColorBound R high odd miss base dis (f.trans e) sub (fun i ↦ same (f i))
    simpa only [show p-1+1 = p by omega] using general (p-1) (by omega)
  let f : Fin s ↪ Fin (n+1) := (Fin.castLEEmb (show s ≤ p+s by omega)).trans e
  have eq (i : Fin s) : yard (R (f i)) F = yard (R (f i)) D :=
    restoreYard _ high odd (good _).1 (same _)
  refine ⟨F,_,C,R ∘ f,size,⟨t,t,frame⟩,clean.mono_right sub,?_,?_⟩
  · intro i j ne
    simp only [Function.comp_apply,eq]
    exact dis (f.injective.ne ne)
  intro j
  dsimp only [Function.comp_apply]
  obtain ⟨u,v,al⟩ := aligned (f j)
  obtain ⟨incl,steps⟩ := nestedRanges frame al (covered _)
  have free := (good (f j)).1.mono_right sub
  have ground' := shortGround a b _ _ (R (f j)) F high odd free
  have cf : Confined W (R (f j)) F := by rw [Confined,eq]; exact bound _
  have flat : ¬ Cross (R (f j)) (yard (R (f j)) F) := by rw [eq]; exact (good _).2.2
  exact ⟨⟨u,v,al⟩,incl,steps,⟨free,confinedDivides W _ ground' al.sub cf,flat⟩,
    free,confinedDivides C _ ground' incl ((Set.inter_subset_inter_right _ frame.sub).trans cf),flat⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
