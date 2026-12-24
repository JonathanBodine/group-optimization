import TrimodularIP.Caps.Centers
import TrimodularIP.Caps.Failure

/-! # Equal forward and backward indices in Claim 7.G, Step 3 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}
variable {m d : ℕ} {A : Fin m → Fin 3 → κ} {p : Fin m → ι} {a b : Fin 3}


theorem hitSpokesImpossible (h : LocalData D F γ I) (hx : Excludes D F γ)
    {l : ι} {t : κ} (hl : l ∈ I) (hh : Hit h {i,j,k})
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (wr : Spoke D F I {i,j,k} l i r) (ws : Spoke D F I {i,j,k} l j s)
    (wt : Spoke D F I {i,j,k} l k t) : False := by
  have hs := ((hit_def _ _).mp hh).1
  have hi := hs (show i ∈ ({i,j,k} : Finset ι) by simp)
  have hj := hs (show j ∈ ({i,j,k} : Finset ι) by simp)
  have hk := hs (show k ∈ ({i,j,k} : Finset ι) by simp)
  have hil : i ≠ l := by rintro rfl; exact ws.privateLeaf _ (by simp) hij ws.center
  have hjl : j ≠ l := by rintro rfl; exact wr.privateLeaf _ (by simp) hij.symm wr.center
  have hkl : k ≠ l := by rintro rfl; exact wr.privateLeaf _ (by simp) hik.symm wr.center
  have hR : Intersecting D F I {r,s,t} := by
    have hu (a) (ha : a ∈ ({r,s,t} : Finset κ)) : Free D I (centered F a) ∧
        Through D F I a l := by
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact ⟨wr.free,wr.center⟩
      · exact ⟨ws.free,ws.center⟩
      exact ⟨wt.free,wt.center⟩
    exact ⟨fun _ h ↦ (hu _ h).1,fun _ h _ g _ ↦ ⟨l,hl,(hu _ h).2,(hu _ g).2⟩⟩
  let p := ![i,j,k,l]
  have hp : Injective p := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [p,hij,hik,hjk,hil,hjl,hkl,hij.symm,hik.symm,hjk.symm,hil.symm,hjl.symm,hkl.symm]
  obtain ⟨c,u,hu⟩ := simultaneous h hx hR (p := p) (by intro a;fin_cases a <;> simp [p,hi,hj,hk,hl]) hp
  have hm : univ.image p ⊆ ({p 3,p 0,p 1,p 2} : Finset ι) := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    fin_cases a <;> simp
  have hn := (privateSpokes h hx hu hm (by decide) (by decide) (by decide)
    (marked_not_hit h · hh) (r := r) (s := s) (t := t) (by simp) (by simp) (by simp) wr ws wt).2
  obtain ⟨q,_,hq⟩ := hit_single h hh
  exact hn q (universalLift (hq _ (by simp [p])) (hu.2.1.1.lifts 0))
    (universalLift (hq _ (by simp [p])) (hu.2.1.1.lifts 1))
    (universalLift (hq _ (by simp [p])) (hu.2.1.1.lifts 2))

namespace Centers

theorem mainRow (c : Centers h p A a a) (i j : Fin m) :
    Through D F I (A i a) (p j) := by
  rcases lt_trichotomy i j with hij|rfl|hij
  · exact (c.forward _ _ hij _).mpr rfl
  · exact (c.cover _).2 _
  exact (c.backward _ _ hij _).mpr rfl

theorem spare (c : Centers h p A a a) {l : ι} (hl : l ∈ I) (i : Fin m)
    (hm : ¬ Through D F I (A i a) l) (S : Finset ι) (hs : S ⊆ univ.image p) :
    ∃ r, Spoke D F I S l (p i) r := by
  obtain ⟨t,ht⟩ := (c.cover i).1.cover l hl
  have ht' : t ≠ a := by rintro rfl;exact hm ht
  refine ⟨A i t,(c.cover i).1.free t,ht,(c.cover i).2 t,?_⟩
  intro y hy hyi hh
  obtain ⟨j,_,rfl⟩ := mem_image.mp (hs hy)
  rcases lt_or_gt_of_ne (mt (congrArg p) hyi) with hj|hj
  · exact ht' ((c.backward _ _ hj _).mp hh)
  exact ht' ((c.forward _ _ hj _).mp hh)

theorem exceptional (c : Centers h p A a a) (hx : Excludes D F γ)
    {l : ι} (hl : l ∈ I) {i : Fin m} (hm : ¬ Through D F I (A i a) l) :
    (univ.filter fun j ↦ i ≠ j ∧ ¬ Through D F I (A j a) l).card ≤ 1 := by
  by_contra! hn
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp hn
  obtain ⟨hij,hmj⟩ := (mem_filter.mp hj).2
  obtain ⟨hik,hmk⟩ := (mem_filter.mp hk).2
  have hs : ({p i,p j,p k} : Finset ι) ⊆ univ.image p :=
    insert_subset (mem_image_of_mem _ (mem_univ _)) (insert_subset
      (mem_image_of_mem _ (mem_univ _)) (singleton_subset_iff.mpr (mem_image_of_mem _ (mem_univ _))))
  obtain ⟨_,wr⟩ := c.spare hl _ hm _ hs
  obtain ⟨_,ws⟩ := c.spare hl _ hmj _ hs
  obtain ⟨_,wt⟩ := c.spare hl _ hmk _ hs
  exact hitSpokesImpossible h hx hl (c.hit.mono hs) (c.inj.ne hij) (c.inj.ne hik) (c.inj.ne hjk) wr ws wt

theorem equalImpossible (c : Centers h p A a a) (hx : Excludes D F γ)
    (hn : NoTwoCover D F I) (hm : 10 ≤ m) : False := by
  have ex (i : Fin m) : ∃ l ∈ I, ¬ Through D F I (A i a) l := by
    by_contra! he
    exact hn _ _ ((c.cover i).1.free a) ((c.cover i).1.free a) (fun l hl ↦ .inl (he _ hl))
  choose X hX hm' using ex
  let E (i j : Fin m) := i ≠ j ∧ ¬ Through D F I (A j a) (X i)
  obtain ⟨T,_,ht,he⟩ := sparse (D := 1) (m := 3) (S := univ) E
    (fun i _ ↦ by convert c.exceptional hx (hX i) (hm' i) using 1;congr! 3) (by simp;omega)
  obtain ⟨f,hf,hi⟩ := enumerate (m := 4) ht
  refine fourDeletions h hx (p := X ∘ f) (R := fun i ↦ A (f i) a) (fun i ↦ hX _)
    (fun i ↦ (c.cover _).1.free a) ?_
  intro j l
  exact ⟨fun h he ↦ hm' (f l) (he ▸ h),fun h ↦ Classical.byContradiction fun hn ↦
    he _ (hi l) _ (hi j) (hf.ne (Ne.symm h)) ⟨hf.ne (Ne.symm h),hn⟩⟩

end Centers

end GroupOptimization.TrimodularIP.Caps
