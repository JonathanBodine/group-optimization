import GroupOptimization.DeltaModularIP.Shared.Fringe.Rim
import GroupOptimization.DeltaModularIP.Shared.PartialDevice.Append
import GroupOptimization.DeltaModularIP.Shared.Patchwork.Section
import GroupOptimization.DeltaModularIP.Shared.Relations.GroupNested

/-! # Masking a display word at a common boundary potential -/

namespace GroupOptimization.DeltaModularIP.Shared.Fringe

open Binary Relations PotentialTable Subdivision Patchwork
open scoped Classical

theorem mask :
    open Finset Matrix Module Function Cap Saturation in
    open Replication PartialDevice TableRegion in
    ∀ {E F V H : Type} [Fintype F] [Fintype V] [Fintype H]
      (a z : E → V) (T : Relations.Rel F V) (q : F → H) (o : V)
      (M : Set H) (L B : Set E) (N : Set V) (c : V),
      Faithful T → Supports T q → Rim a z T q o M L B N c →
      ∀ x : Bits (F ⊕ E), ∀ u : Bits V, u o = 0 → u c = 0 →
      Sum.elim (phys F E x) u ∈ dual T → diff (ZMod 2) a z u = marks F E x →
      (∀ e ∈ B, x (.inr e) = 0) → (roomLabels q M L).indicator x ∈ display a z T := by
  intro E F V H _ _ _ a z T q o M L B N c faith parts rim x u atO atC sol delta pins
  obtain ⟨edges,external⟩ := rim.outer u fun e he ↦ (congrFun delta e).trans (pins e he)
  let w := (q ⁻¹' M).indicator (phys F E x)
  let v := N.indicator u
  have van (t : V) (ht : t ∈ N → u t = u c) : v t = 0 := by
    by_cases h : t ∈ N
    · exact (Set.indicator_of_mem h u).trans ((ht h).trans atC)
    exact Set.indicator_of_notMem h u
  have grounded : v o = 0 := van o (fun _ ↦ atO.trans atC.symm)
  -- Paste the original solution on selected parts and zero on exterior parts.
  have valid : Sum.elim w v ∈ dual T := by
    apply paste T q faith parts
    intro h
    by_cases keep : h ∈ M
    · refine ⟨_,sol,?_,?_⟩
      · rintro e rfl
        exact (Set.indicator_of_mem (show e ∈ q ⁻¹' M from keep) (phys F E x)).symm
      intro t hit
      change u t = v t
      by_cases eq : t = o
      · rw [eq,atO,grounded]
      exact (Set.indicator_of_mem (rim.inner h keep t eq hit) u).symm
    refine ⟨0,(dual T).zero_mem,?_,?_⟩
    · rintro e rfl
      exact (Set.indicator_of_notMem (show e ∉ q ⁻¹' M from keep) (phys F E x)).symm
    intro t hit
    by_cases eq : t = o
    · subst t
      exact grounded.symm
    exact (van t (fun ht ↦ external h keep t ht eq hit)).symm
  refine ⟨_,valid,?_⟩
  funext i
  cases i with
  | inl e =>
    change w e = _
    by_cases h : q e ∈ M
    · rw [Set.indicator_of_mem (show Sum.inl e ∈ roomLabels q M L from .inl ⟨e,h,rfl⟩)]
      exact Set.indicator_of_mem (show e ∈ q ⁻¹' M from h) (phys F E x)
    have out : Sum.inl e ∉ roomLabels q M L := by simp [roomLabels,h]
    rw [Set.indicator_of_notMem out]
    exact Set.indicator_of_notMem (show e ∉ q ⁻¹' M from h) (phys F E x)
  | inr e =>
    change v (z e) - v (a e) = _
    by_cases h : e ∈ L
    · obtain ⟨left,right⟩ := rim.edge e h
      rw [Set.indicator_of_mem (show Sum.inr e ∈ roomLabels q M L from .inr ⟨e,h,rfl⟩),
        show v (z e) = u (z e) from Set.indicator_of_mem right u,
        show v (a e) = u (a e) from Set.indicator_of_mem left u]
      exact congrFun delta e
    have out : Sum.inr e ∉ roomLabels q M L := by simp [roomLabels,h]
    rw [Set.indicator_of_notMem out,van _ (edges e h).1,van _ (edges e h).2,sub_zero]

end GroupOptimization.DeltaModularIP.Shared.Fringe

/-! # Protecting a shore by adjoining one supported word -/

namespace GroupOptimization.DeltaModularIP.Shared.Fringe

open Binary Module Relations
open scoped Classical

theorem edit :
    open Finset Matrix Function Cap Saturation in
    open Replication PartialDevice PotentialTable TableRegion Subdivision Patchwork in
    ∀ {E : Type} [Fintype E] (U : Space E) (S B : Set E), B ⊆ S →
      (∀ x ∈ U, ∀ y ∈ U, (∀ j ∈ B, x j = 0) → (∀ j ∈ B, y j = 0) →
        S.indicator x ∈ U ∨ S.indicator y ∈ U ∨ S.indicator (x + y) ∈ U) →
      ∃ Z, U ≤ Z ∧ distance U Z ≤ 1 ∧ project Z S = project U S ∧ Protected Z S B := by
  intro E _ U S B sub test
  by_cases done : Protected U S B
  · exact ⟨U,le_rfl,by simp,rfl,done⟩
  unfold Protected at done
  push Not at done
  obtain ⟨x,hx,zero,bad⟩ := done
  let Z := bump U (S.indicator x)
  have inc : U ≤ Z := le_sup_left
  have added : S.indicator x ∈ Z := bump_mem _ _
  have split (v w : Bits E) : S.indicator (v + w) = S.indicator v + S.indicator w :=
    Set.indicator_add S v w
  have masked (y) (hy : y ∈ U) (hz : ∀ j ∈ B, y j = 0) : S.indicator y ∈ Z := by
    rcases (test x hx y hy zero hz).resolve_left bad with mem | mem
    · exact inc mem
    rw [split] at mem
    simpa only [add_sub_cancel_left] using Z.sub_mem (inc mem) added
  refine ⟨Z,inc,?_,?_,?_⟩
  · have nz : S.indicator x ≠ 0 := fun eq ↦ bad (eq.symm ▸ U.zero_mem)
    have rank := Submodule.finrank_sup_add_finrank_inf_eq U
      (Submodule.span (ZMod 2) {S.indicator x})
    rw [finrank_span_singleton nz] at rank
    rw [distance_of_le inc]
    unfold Z bump
    omega
  · refine le_antisymm ?_ (project_mono inc S)
    rintro _ ⟨y,hy,rfl⟩
    rcases mem_bump.mp hy with mem | ⟨w,hw,rfl⟩
    · exact ⟨y,mem,rfl⟩
    refine mem_project.mpr ⟨x + w,U.add_mem hx hw,?_⟩
    funext i
    simp [i.property]
  intro y hy hz
  rcases mem_bump.mp hy with mem | ⟨w,hw,rfl⟩
  · exact masked y mem hz
  have zeroW : ∀ j ∈ B, w j = 0 := by
    intro j hj
    simpa [sub hj,zero j hj] using hz j hj
  have twice : S.indicator (S.indicator x) = S.indicator x := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [split,twice]
  exact Z.add_mem added (masked w hw zeroW)

end GroupOptimization.DeltaModularIP.Shared.Fringe

/-! # Agreement in both polarities off a protected fringe -/

namespace GroupOptimization.DeltaModularIP.Shared.Fringe

open Binary Relations Replication PartialDevice
open scoped Classical

theorem protects :
    open Finset Matrix Module Function Cap Saturation in
    open PotentialTable TableRegion Subdivision Patchwork in
    ∀ {E : Type} [Fintype E] (U : Space E) (S B : Set E), B ⊆ S → Protected U S B →
      ∀ A : Set S, Disjoint A (Subtype.val ⁻¹' B) →
        Keeps (project U S) U Subtype.val A := by
  intro E _ U S B sub safe A dis
  constructor
  · exact copies_comp U Subtype.val Subtype.val
  rw [← copies_comp]
  change project (dual (project U S)) A = project (project (dual U) S) A
  apply le_antisymm
  · rw [dual_project]
    exact project_mono (sectionSpace_le_project _ _) _
  rw [← dual_sectionSpace (project U S) A]
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  apply mem_dual.mpr
  intro w hw
  obtain ⟨_,⟨x,hx,rfl⟩,off,rfl⟩ := mem_sectionSpace.mp hw
  have lifted := safe x hx fun j hj ↦
    congrFun off ⟨⟨j,sub hj⟩,fun hit ↦ Set.disjoint_left.mp dis hit hj⟩
  have zero : restrictCoords (ZMod 2) Sᶜ (S.indicator x) = 0 :=
    funext fun i ↦ Set.indicator_of_notMem (show i.val ∉ S from i.property) x
  have same : restrictCoords (ZMod 2) S (S.indicator x) = restrictCoords (ZMod 2) S x :=
    funext fun i ↦ Set.indicator_of_mem i.property x
  have eq := mem_dual.mp hz _ lifted
  rw [dotProduct_comm,dotProduct_restrictCoords S _ _ zero,same,
    dotProduct_restrictCoords A _ _ off,dotProduct_comm] at eq
  exact eq

end GroupOptimization.DeltaModularIP.Shared.Fringe

/-! # Retaining the original coordinates across the fringe edit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fringe

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice PotentialTable TableRegion Subdivision Patchwork

variable {E I F V H : Type} {U Z : Space E} {A S B : Set E}
    {a z : E → V} {T : Relations.Rel F V} {q : F → H} {o : V}

theorem relabel :
    ∀ {E I F : Type} [Fintype E] [Fintype I] [Fintype F] (U : Space I) (Z : Space E) (e : E ≃ I)
      (R : Space F) (i : F → E) (A : Set F) (b : ℕ),
      distance (copies U e) Z ≤ b → Keeps R Z i A → Compass.Nearby U R (e ∘ i) A b := by
  intro E I F _ _ _ U Z e R i A b dist agree
  refine ⟨U,copies Z e.symm,Or.inl rfl,?_,?_,?_⟩
  · have bound : distance (copies (copies U e) e.symm) (copies Z e.symm) ≤ b :=
      (distance_map_le (copies U e) Z (read (ZMod 2) e.symm)).trans dist
    rwa [copies_leftInverse (π := (e : E → I)) (σ := (e.symm : I → E)) U e.apply_symm_apply] at bound
  · rw [copies_comp,show e.symm ∘ (e ∘ i) ∘ Subtype.val =
      i ∘ (Subtype.val : A → F) from funext fun a ↦ e.symm_apply_apply (i a)]
    exact agree.1
  rw [dual_copies_equiv,copies_comp,show e.symm ∘ (e ∘ i) ∘ Subtype.val =
    i ∘ (Subtype.val : A → F) from funext fun a ↦ e.symm_apply_apply (i a)]
  exact agree.2

end GroupOptimization.DeltaModularIP.Shared.Fringe

end

/-! # The full display needs at most one extra dimension -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Fringe

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice PotentialTable TableRegion Subdivision Patchwork

variable {E I F V H : Type} {U Z : Space E} {A S B : Set E}
    {a z : E → V} {T : Relations.Rel F V} {q : F → H} {o : V}

theorem oneEdit :
    ∀ {E F V H : Type} [Fintype E] [Fintype F] [Fintype V] [Fintype H]
      (a z : E → V) (T : Relations.Rel F V) (q : F → H) (o : V)
      (M : Set H) (L B : Set E) (N : Set V) (c : V),
      Faithful T → EvenMarks T → Supports T q → Rim a z T q o M L B N c →
      ∃ Z, display a z T ≤ Z ∧ distance (display a z T) Z ≤ 1 ∧
        project Z (roomLabels q M L) = project (display a z T) (roomLabels q M L) ∧
        Protected Z (roomLabels q M L) (Sum.inr '' B) := by
  intro E F V H _ _ _ _ a z T q o M L B N c faith even parts rim
  refine edit _ _ _ (Set.Subset.trans (Set.image_mono rim.subset) Set.subset_union_right) ?_
  intro x hx y hy ox oy
  obtain ⟨u,gu,sol,dif⟩ := ground T a z o even x hx
  obtain ⟨v,gv,sol',dif'⟩ := ground T a z o even y hy
  have zero (i) (hi : i ∈ B) := ox _ (Set.mem_image_of_mem Sum.inr hi)
  have zero' (i) (hi : i ∈ B) := oy _ (Set.mem_image_of_mem Sum.inr hi)
  have applyMask := mask a z T q o M L B N c faith parts rim
  by_cases h : u c = 0
  · exact Or.inl (applyMask x u gu h sol dif zero)
  by_cases k : v c = 0
  · exact Or.inr (Or.inl (applyMask y v gv k sol' dif' zero'))
  refine Or.inr (Or.inr (applyMask (x+y) (u+v) ?_ ?_ ?_ ?_ ?_))
  · simp only [Pi.add_apply,gu,gv,add_zero]
  · exact (by decide : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x+y = 0) _ _ h k
  · have eq : Sum.elim (phys F E (x+y)) (u+v) =
        Sum.elim (phys F E x) u + Sum.elim (phys F E y) v := by
      ext (i | i) <;> simp
    rw [eq]
    exact (dual T).add_mem sol sol'
  · rw [map_add,dif,dif',map_add]
  intro i hi
  simp only [Pi.add_apply,zero i hi,zero' i hi,add_zero]

end GroupOptimization.DeltaModularIP.Shared.Fringe

end
