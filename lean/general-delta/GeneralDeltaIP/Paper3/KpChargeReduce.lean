import GeneralDeltaIP.Paper3.KpChargePivot

/-!
# Eliminating the complement of a private section while retaining activity
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E : Type} {X : Space E} {A D P S : Set E} {h : Bits E}

/-- A basis on the outside of D and a linear lift of arbitrary values
on that basis. The residual of any word in X is supported on D. -/
structure Pivot (X : Space E) (A D : Set E) where
  basis : Set E
  out : basis ⊆ A \ D
  lift : Bits E →ₗ[ZMod 2] Bits E
  lives : ∀ w, lift w ∈ X
  reads : ∀ w, Set.EqOn (lift w) w basis
  kills : ∀ w, Set.EqOn w 0 basis → lift w = 0
  exact : ∀ w ∈ X, support (w - lift w) ⊆ D

def Pivot.pins (p : Pivot X A D) := (A \ D) \ p.basis

def Pivot.residue (p : Pivot X A D) : Bits E →ₗ[ZMod 2] Bits E :=
  (Pair.Presentation.mask D).comp (LinearMap.id - p.lift)

theorem Pivot.residue_eq (p : Pivot X A D) (w : Bits E) :
    p.residue w = D.indicator (w - p.lift w) := rfl

theorem Pivot.kept (p : Pivot X A D) (sub : support h ⊆ D) :
    p.lift h = 0 ∧ p.residue h = h := by
  have zero := p.kills h fun _ he ↦ not_ne_iff.mp (mt (@sub _) (p.out he).2)
  refine ⟨zero,?_⟩
  rw [p.residue_eq,zero,sub_zero]
  exact Set.indicator_eq_self.mpr sub

theorem Pivot.discarded (p : Pivot X A D) (sub : support h ⊆ p.pins) :
    p.lift h = 0 ∧ p.residue h = 0 := by
  have zero := p.kills h fun _ he ↦ not_ne_iff.mp fun nz ↦ (sub nz).2 he
  refine ⟨zero,?_⟩
  rw [p.residue_eq,zero,sub_zero]
  ext i
  by_cases hi : i ∈ D
  · rw [Set.indicator_of_mem hi]
    exact not_ne_iff.mp fun nz ↦ (sub nz).1.2 hi
  exact Set.indicator_of_notMem hi _

theorem Pivot.preserves (p : Pivot X A D) (hx : h ∈ X) :
    p.residue h = h - p.lift h ∧ p.residue h ∈ center X Dᶜ := by
  have eq : p.residue h = h - p.lift h := by
    rw [p.residue_eq]
    exact Set.indicator_eq_self.mpr (p.exact h hx)
  exact ⟨eq,eq.symm ▸ Section.mem.mpr ⟨X.sub_mem hx (p.lives _),p.exact h hx⟩⟩

theorem Pivot.supported (p : Pivot X A D) (w : Bits E) : support (p.residue w) ⊆ D :=
  Set.support_indicator_subset ..

theorem Pivot.error (p : Pivot X A D) (sub : support h ⊆ A) (all : ∀ x ∈ X, support x ⊆ A) :
    support (h - p.lift h - p.residue h) ⊆ p.pins := by
  intro i hi
  have outside : i ∉ D := by
    intro inD
    apply hi
    rw [p.residue_eq,Pi.sub_apply,Set.indicator_of_mem inD,sub_self]
  have diff : h i ≠ p.lift h i := by
    intro e
    apply hi
    rw [p.residue_eq,Pi.sub_apply,Set.indicator_of_notMem outside,Pi.sub_apply,e,sub_self,sub_zero]
  refine ⟨⟨?_,outside⟩,fun b ↦ diff (p.reads h b).symm⟩
  by_contra out
  exact diff ((not_ne_iff.mp (mt (@sub i) out)).trans
    (not_ne_iff.mp (mt (@all _ (p.lives h) i) out)).symm)

variable [Fintype E]

theorem extend_read (ok : CanRead X P) {x : Bits E} (hx : x ∈ X) (off : Set.EqOn x 0 P)
    {i : E} (hit : i ∈ support x) : CanRead X (insert i P) := by
  intro y hy sub
  have zero : y i = 0 := by
    have outside : i ∉ P := fun h ↦ hit (off h)
    have eq : Set.EqOn x (Pi.single i (x i) : Bits E) (insert i P) := by
      rintro j (rfl|hj)
      · simp
      have ne : j ≠ i := fun e ↦ outside (e ▸ hj)
      simp [ne,off hj]
    have val := Pasting.dot_eq sub eq
    rw [dotProduct_single,dotProduct_comm,mem_dual.mp hy _ hx] at val
    exact (mul_eq_zero.mp val.symm).resolve_right hit
  apply ok y hy
  intro j hj
  exact (sub hj).resolve_left fun e ↦ hj ((show j = i from e).symm ▸ zero)

theorem pivot_exists (all : ∀ x ∈ X, support x ⊆ A) (ok : CanRead X P) (part : P ⊆ A \ D) :
    ∃ p : Pivot X A D, P ⊆ p.basis := by
  let F := {S : Set E | P ⊆ S ∧ S ⊆ A \ D ∧ CanRead X S}
  obtain ⟨B,⟨inc,out,read⟩,maxB⟩ :=
    Set.exists_max_image F Set.ncard F.toFinite ⟨P,Set.Subset.rfl,part,ok⟩
  let q := (restrictCoords (ZMod 2) B).comp X.subtype
  have onto : LinearMap.range q = ⊤ := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
    exact can_project read
  obtain ⟨l,right⟩ := LinearMap.exists_rightInverse_of_surjective q onto
  let L := X.subtype.comp (l.comp (restrictCoords (ZMod 2) B))
  have lives (w) : L w ∈ X := (l (restrictCoords (ZMod 2) B w)).property
  have reads (w) : Set.EqOn (L w) w B := by
    intro i hi
    exact congrFun (LinearMap.congr_fun right (restrictCoords (ZMod 2) B w)) ⟨i,hi⟩
  refine ⟨⟨B,out,L,lives,reads,?_,?_⟩,inc⟩
  · intro w off
    have eq : restrictCoords (ZMod 2) B w = 0 := funext fun i ↦ off i.property
    change X.subtype (l (restrictCoords (ZMod 2) B w)) = 0
    rw [eq,map_zero,map_zero]
  intro w hw i hit
  have mem := X.sub_mem hw (lives w)
  have clear : Set.EqOn (w - L w) 0 B := fun _ hi ↦ sub_eq_zero.mpr (reads w hi).symm
  by_contra outside
  have good : insert i B ∈ F :=
    ⟨inc.trans (Set.subset_insert ..),Set.insert_subset ⟨all _ mem hit,outside⟩ out,
      extend_read read mem clear hit⟩
  exact (Set.ncard_lt_ncard (Set.ssubset_insert (show i ∉ B from fun hi ↦ hit (clear hi)))).not_ge
    (maxB _ good)

theorem pivot (c : Component X A) (sub : support h ⊆ A) (part : D ⊆ A) (ne : D.Nonempty) :
    ∃ p : Pivot (center X Aᶜ) A D,
      h ∉ center X Aᶜ → p.residue h ∉ center (center X Aᶜ) Dᶜ := by
  have all (x) (hx : x ∈ center X Aᶜ) : support x ⊆ A := (Section.mem.mp hx).2
  by_cases active : h ∉ center X Aᶜ
  · obtain ⟨y,hy,nz,can⟩ := allowed c sub active part ne
    obtain ⟨p,cover⟩ := pivot_exists all can
      (Set.sdiff_subset_sdiff_left (Section.mem.mp hy).2)
    refine ⟨p,fun _ mem ↦ nz ?_⟩
    have orth (x) (hx : x ∈ center X Aᶜ) : x ⬝ᵥ y = 0 :=
      mem_dual.mp (Section.mem.mp hy).1 _ (Section.mem.mp hx).1
    have off : Set.EqOn y 0 p.pins := by
      intro i hi
      exact not_ne_iff.mp fun hit ↦ hi.2 (cover ⟨hit,hi.1.2⟩)
    have eq := Pasting.dot_eq (p.error sub all) off
    rw [sub_dotProduct,sub_dotProduct,orth _ (p.lives h),orth _ (Section.mem.mp mem).1,
      sub_zero,sub_zero,dotProduct_zero] at eq
    exact eq
  have nil : CanRead (center X Aᶜ) ∅ := fun x _ s ↦
    funext fun _ ↦ not_ne_iff.mp fun nz ↦ s nz
  obtain ⟨p,_⟩ := pivot_exists all nil (Set.empty_subset (A \ D))
  exact ⟨p,fun a ↦ (active a).elim⟩

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
