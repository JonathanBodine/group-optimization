import GeneralDeltaIP.AstraDisk.ParityArrays

/-! # Packing after wall restoration, adapted from Paper3.WallPack -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

namespace Packing

open Binary Relations WallGraph Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall Tracks Paper.S3
open scoped Classical

lemma restored {E V : Type} {a b : E → V} {r h x y : ℕ}
    {W : Drawing a b Set.univ r} {R : Drawing a b Set.univ h} {D : Set V}
    (base : Grounded R D) (al : Aligned W R x y) (cf : Confined W R D) :
    Restored W R D := by
  intro e live m
  rcases live with ⟨l,r⟩|t
  · obtain ⟨i,j⟩ := base.zone.exit e m
    exact ⟨i.resolve_right l,j.resolve_right r⟩
  have ends : a e ∈ Set.range W.nodes ∧ b e ∈ Set.range W.nodes := by
    obtain ⟨k,rfl⟩ := t
    rcases W.reads k with ⟨l,r⟩|⟨l,r⟩ <;> exact ⟨⟨_,l.symm⟩,⟨_,r.symm⟩⟩
  have inc : hit a b (core R) e :=
    m.imp (fun h ↦ ⟨cf ⟨h.1,ends.1⟩,h.2⟩) (fun h ↦ ⟨cf ⟨h.1,ends.2⟩,h.2⟩)
  exact ⟨base.sub (al.stays e t inc).1,base.sub (al.stays e t inc).2⟩

lemma big (p s h : ℕ) (hp : 2 ≤ p) (hs : 2 ≤ h) (even : Even h) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V)
      (W : Drawing a b Set.univ r), Outcome p s h W := by
  have high : 3 ≤ h+1 := by omega
  have odd : (h+1)%2 = 1 := by obtain ⟨m,hm⟩ := even; omega
  let n := 2^exteriorSize p * (p+s)
  obtain ⟨l,pack⟩ := manyArrays n p (h+1) (spacing p) high odd
  obtain ⟨r₀,clear⟩ := directQuiet p (2*l+9)
  refine ⟨r₀,?_⟩
  intro r big E V _ _ a b W
  by_cases miss : CliqueModel a b p
  · exact .inl miss
  right
  obtain ⟨D,t,small,pos,roomy,safe⟩ := clear r big a b _ miss W
  have inner : Secure W (patch W (t+2) (t+2) l) D (spacing p) := by
    have inc : patch W (t+2) (t+2) l ⊆ patch W t t (2*l+9) := by
      rintro _ ⟨z,hz,rfl⟩
      have near := (patchRead a b _ _ W (t+2) (t+2) l z).mp ⟨z,hz,rfl⟩
      rw [patchRead]
      omega
    exact ⟨safe.1.mono_left inc,fun x hx ↦ safe.2 x (inc hx)⟩
  obtain ⟨w,x,y,ex,ey,layout,gap⟩ := pack r (t+2) (by omega) (by omega)
  choose i R good aligned _covered located using fun k ↦
    directFindTest a b _ r (h+1) W D p _ _ _ w x (y k) ex (ey k) miss inner (by omega) (layout k)
  have base (k) := shortGround a b _ _ (R k) D high odd (good k).1
  have bound (k) : Confined W (R k) D := by
    obtain ⟨_,_,_,_,al⟩ := aligned k
    exact confine a b _ _ _ W (R k) D (base k) al.sub al.stays (good k).2.1
  have ahead (j k) (lt : j < k) : Disjoint (yard (R j) D) (yard (R k) D) := by
    obtain ⟨_,_,_,_,aj⟩ := aligned j
    obtain ⟨_,_,_,_,ak⟩ := aligned k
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
  refine ⟨F,R ∘ f,size,?_,?_⟩
  · intro i j ne
    exact (dis (f.injective.ne ne)).mono (base _).sub (base _).sub
  intro j
  dsimp only [Function.comp_apply]
  obtain ⟨u,v,eu,ev,al⟩ := aligned (f j)
  have free := (good (f j)).1.mono_right sub
  have ground' := shortGround a b _ _ (R (f j)) F high odd free
  have cf : Confined W (R (f j)) F := by rw [Confined,eq]; exact bound _
  have flat : ¬ Cross (R (f j)) (yard (R (f j)) F) := by rw [eq]; exact (good _).2.2
  exact ⟨⟨u,v,eu,ev,al⟩,⟨free,confinedDivides W _ ground' al.sub cf,flat⟩,restored ground' al cf⟩

end Packing

theorem flatSubwalls : FlatSubwalls := by
  intro p t h hh he
  by_cases hp : 2 ≤ p
  · obtain ⟨r₀,k⟩ := Packing.big p t h hp hh he
    let r := r₀+h+p^2+2
    exact ⟨r+r,⟨r,rfl⟩,by unfold r; omega,by unfold r; omega,
      k _ (by unfold r; omega)⟩
  refine ⟨h+h,⟨h,rfl⟩,?_,by omega,?_⟩
  · have : p = 0 ∨ p = 1 := by omega
    rcases this with rfl|rfl <;> norm_num <;> omega
  intro E V _ _ a b W
  obtain ⟨x,_⟩ := (Paper.S3.shortCoreTied _ _ _ _ W (by omega) (by omega)).1
  left
  have eq (i j : Fin p) : i = j := by omega
  exact ⟨fun _ ↦ {x},fun _ ↦ ⟨x,rfl⟩,fun i j ne ↦ (ne (eq i j)).elim,
    fun _ _ _ _ m _ n ↦ congrArg _ ((Set.mem_singleton_iff.mp m).trans
      (Set.mem_singleton_iff.mp n).symm),fun i j ne ↦ (ne (eq i j)).elim⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
