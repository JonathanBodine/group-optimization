import GroupOptimization.DeltaModularIP.Shared.BoxGrid.BoxProjection
import GroupOptimization.DeltaModularIP.Shared.Device.Steps
import GroupOptimization.DeltaModularIP.Shared.Subdivision.PathSum
import GroupOptimization.DeltaModularIP.Shared.Wall.Steps

/-! # The trimmed wall as a subcubic selection of the square grid -/

namespace GroupOptimization.DeltaModularIP.Shared.Wall

open Grid Interior Subdivision Function Relations Replication
open scoped Classical

variable {r : ℕ}

/-- Incident horizontal edges have opposite parities. The vertical edges
already alternate, so they can all use the third color. -/
private def color : Edge (2*r) → Fin 3 :=
  Sum.elim (fun e ↦ ⟨e.1.val % 2,by omega⟩) (fun _ ↦ 2)

private theorem distinguish {v : Vertex (2*r)} {e f : Edge (2*r)}
    (he : edge r e) (hf : edge r f) (a : hits v e) (b : hits v f)
    (eq : color e = color f) : e = f := by
  obtain ⟨u,w⟩ := v
  have ce := he.2.2
  have cf := hf.2.2
  have same := congrArg Fin.val eq
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;> rcases f with ⟨k,l⟩|⟨k,l⟩ <;>
    simp [color,hits,left,right,Fin.ext_iff] at a b ce cf same ⊢ <;> omega

theorem degree :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ r : ℕ, ThinGraph (left ∘ (Subtype.val : Link r → Edge (2*r))) (right ∘ Subtype.val) := by
  intro r
  refine ⟨fun e ↦ ends_ne e.val,?_⟩
  intro v
  let S := {e : Link r | hits v e.val}
  let f : S → Fin 3 := fun e ↦ color e.val.val
  have inj : Injective f := by
    intro e g eq
    exact Subtype.ext (Subtype.ext (distinguish e.val.property g.val.property
      e.property g.property eq))
  change S.ncard ≤ 3
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective f inj).trans_eq (Nat.card_fin 3)

theorem selection :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ r, Flexible (elementary r) (2*r) := by
  intro r
  refine ⟨Subtype.val,Subtype.val_injective,degree r,?_⟩
  have read_eq (u : Bits (Vertex (2*r))) :
      read (ZMod 2) (Subtype.val : Link r → Edge (2*r)) (difference (2*r) u) =
        Subdivision.diff (ZMod 2) (lo r) (hi r) (u ∘ Subtype.val) := by
    funext e
    change difference (2*r) u e.val = u (right e.val) - u (left e.val)
    rw [value]
    exact (by decide : ∀ a b : ZMod 2, a + b = b - a) _ _
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    let u := extend (Subtype.val : Site r → Vertex (2*r)) p 0
    have eq : u ∘ Subtype.val = p := funext (Subtype.val_injective.extend_apply p 0)
    exact ⟨_,⟨u,rfl⟩,by rw [read_eq,eq]⟩
  rintro ⟨_,⟨u,rfl⟩,rfl⟩
  exact ⟨_,(read_eq u).symm⟩

end GroupOptimization.DeltaModularIP.Shared.Wall

/-! # Projecting exactly to the binary potential space of a subdivided wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Subdivision Grid Replication Interior

variable {E I V : Type} {U : Space E} {n m r p k D : ℕ} {e : Edge (2*r)}

theorem fromPatterns [Fintype E] (h : BoxGrid.Patterns U (2*r)) : WallOn U r :=
  realize U (lo r) (hi r) (h _ (selection r))

theorem wallMinor :
    ∀ k p r : ℕ, 2 ≤ r → ∃ n, ∀ {E : Type} [Fintype E] (U : Space E),
      Triangular.tau U ≤ k → ¬ HasMinor (dual U) (Clique.gradient p) →
        HasMinor U (Grid.gradient n) → WallOn U r ∨ WallOn (dual U) r := by
  intro k p r _
  obtain ⟨n,draw⟩ := BoxGrid.eitherPatterns k p (2*r)
  exact ⟨n,fun U len no grid ↦ (draw U len no grid).imp fromPatterns fromPatterns⟩

end GroupOptimization.DeltaModularIP.Shared.Wall

end

/-! # Combining two wall arguments with a common edit budget -/

namespace GroupOptimization.DeltaModularIP.Shared.Wall

open Binary Cap Saturation Relations Device Finset
open GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M : Type} [Fintype E] {U : Space E} {V : Space M} {h H w : ℕ}

private theorem raise_step (step : Step U V h) (le : h ≤ H) : Step U V H := by
  obtain ⟨C,inst,t,s,Y,W,Z,f,fr,pol,edit,real,eq⟩ := step
  exact ⟨C,inst,t,s,Y,W,Z,f,fr,pol,edit.trans le,real,eq⟩

private theorem raise_join (join : WidthJoin U h (w+1)) (le : h ≤ H) : WidthJoin U H w := by
  obtain ⟨W,J,S,pol,edit,pair,left,right⟩ := join
  exact ⟨W,J,S,pol,edit.trans le,pair,(Nat.lt_succ_self w).trans left,
    (Nat.lt_succ_self w).trans right⟩

theorem combine :
    open Matrix Module Function in
    open scoped Classical in
    open Triangular in
    ∀ P : Pattern, Start (@P) → Finish (@P) → Crossing := by
  intro P start finish D p g settings need
  -- Choose the second budget before requesting its width from the first stage.
  choose b done using fun h : ℕ ↦ finish (2*D + 4*h)
  let total (h : ℕ) := h + b h
  choose r complete using fun h : ℕ ↦ done h (need (total h) + 1) (Nat.succ_pos _)
  obtain ⟨H,n,beginning⟩ := start D p g settings r
  refine ⟨(range (H+1)).sup total,n,?_⟩
  intro E _ L test patch
  obtain ⟨h,le,M,inst,V,W,step,edit,pattern⟩ := beginning L test patch
  obtain ⟨count,cap⟩ := cappedFlags D L (rho_le_iff.mp test.1)
  have base : nonregularity (modTwo L) ≤ 2*D := count.trans (cap.trans (Nat.sub_le _ _))
  have after := (Device.first (2*D) h g settings.2.2.1 _ V base test.2.1 step).1
  have pol : Polarity V V := .inl rfl
  have flags : nonregularity W ≤ 2*D + 4*h :=
    (pol.flags edit after).trans (by omega)
  obtain ⟨I,inst',Z,compression,join⟩ := complete h W flags pattern
  have left : h ≤ total h := Nat.le_add_right _ _
  have right : b h ≤ total h := Nat.le_add_left _ _
  exact ⟨total h,Finset.le_sup (f := total) (mem_range.mpr (Nat.lt_succ_of_le le)),
    M,I,inst,inst',V,Z,raise_step step left,
    singleStep V V W Z _ pol (edit.trans left) compression,raise_join join right⟩

end GroupOptimization.DeltaModularIP.Shared.Wall

/-! # A bounded distance when no regular grid projection exists -/

namespace GroupOptimization.DeltaModularIP.Shared.Wall

open Binary Cap Saturation Triangular Module

/-- The cap bounds the triangular length, so a large enough grid minor
would survive in a regular projection. Excluding that grid bounds the
width, and control then bounds the entire ground set. -/
theorem patchBound :
    open Finset Matrix Function in
    open scoped Classical in
    open Relations Device GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ D p g, Settings D p g → ∀ n, ∃ a : ℕ, ∀ {E : Type} [Fintype E]
      (L : Submodule ℚ (E → ℚ)), Test D p g L → ¬ Patch (modTwo L) n → d₂ L ≤ a := by
  rintro D p g ⟨large,_,mono,pos⟩ n
  obtain ⟨m,retain⟩ := Prune.regularGrid (Nat.log 2 D) n
  obtain ⟨w,width⟩ := Grid.excludedBound D (by omega) (max m 3) (le_max_right _ _)
  refine ⟨3 * g w,?_⟩
  rintro E _ L ⟨cap,control,_,_⟩ missing
  have short : tau (modTwo L) ≤ Nat.log 2 D :=
    (tau_modTwo_le_log_rho L).trans (Nat.log_mono_right cap)
  have bound : branchWidth (modTwo L) ≤ w := by
    apply width L cap
    intro grid
    exact missing (retain _ short (grid.trans (Grid.gradient_minor (le_max_left _ _))))
  have labels := card_le_three_mul_of_controlled _ g mono pos control
  refine (regularDistance_le_finrank (modTwo L)).trans
    (le_trans ?_ (labels.trans (Nat.mul_le_mul_left _ (mono bound))))
  rw [Nat.card_eq_fintype_card,← finrank_pi (R := ZMod 2)]
  exact (modTwo L).finrank_le

end GroupOptimization.DeltaModularIP.Shared.Wall

/-! # A distance bound from a large join under the requested thresholds -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Device GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M I : Type} {U : Space E} {V : Space M}
    {k h b i q n m : ℕ} {g : ℕ → ℕ}

theorem exclusion :
    Crossing → Clique.Excluded := by
  intro crossing D p g large five mono pos
  have cfg : Settings D p g := ⟨large,five,mono,pos⟩
  choose cost width back using fun h ↦ twoCompressions (2*D) h g mono
  obtain ⟨H,n,find⟩ := crossing D p g cfg width
  obtain ⟨a,small⟩ := patchBound D p g cfg n
  refine ⟨max a ((range (H+1)).sup cost),?_⟩
  intro E _ L cap cuts left right
  have test : Test D p g L := ⟨cap,cuts,left,right⟩
  by_cases grid : Patch (modTwo L) n
  · obtain ⟨h,le,M,I,_,_,V,Z,one,two,join⟩ := find L test grid
    obtain ⟨flags,k⟩ := cappedFlags D L (rho_le_iff.mp cap)
    have good : nonregularity (modTwo L) ≤ 2*D :=
      flags.trans (k.trans (Nat.sub_le _ _))
    refine le_max_of_le_right ((back h _ V Z good cuts one two join).trans ?_)
    exact Finset.le_sup (f := cost) (mem_range.mpr (Nat.lt_succ_of_le le))
  exact le_max_of_le_left (small L test grid)

end GroupOptimization.DeltaModularIP.Shared.Wall

end

/-! # Starting the compression argument in either wall polarity

A patch supplies a grid minor of the whole space. The exact wall
extracted from it may lie in the dual, which preserves the hypotheses
and can be absorbed into the initial choice of polarity.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wall

open Binary Cap Saturation Device

theorem dualTest :
    open Finset Matrix Module Function in
    open scoped Classical in
    open Relations Subdivision Grid Replication Interior in
    ∀ {E : Type} [Fintype E] (D p : ℕ) (g : ℕ → ℕ) (L : Submodule ℚ (E → ℚ)),
      Test D p g L → Test D p g (dual L) := by
  rintro E _ D p g L ⟨cap,cuts,left,right⟩
  rw [Test,rho_dual,modTwo_dual,dual_dual]
  exact ⟨cap,cuts.dual,right,left⟩

theorem dualStep :
    open Finset Matrix Module Function in
    open scoped Classical in
    open Relations Subdivision Grid Replication Interior in
    ∀ {E M : Type} [Fintype E] (U : Space E) (W : Space M) (h : ℕ),
      Step (dual U) W h → Step U W h := by
  rintro E M _ U V h ⟨C,inst,t,s,Y,W,Z,f,fr,pol,edit,real,eq⟩
  refine ⟨C,inst,t,s,Y,W,Z,f,fr,?_,edit,real,eq⟩
  rw [Polarity,dual_dual] at pol
  exact pol.symm

end GroupOptimization.DeltaModularIP.Shared.Wall

/-! # Uniform thresholds and arbitrarily late successful trials -/

