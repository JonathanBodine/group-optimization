import GeneralDeltaIP.LaminarPrivate.Basic
import GeneralDeltaIP.LaminarJoint.Results

/-! # Where a private row can vary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

variable {U : Set J} {K : Set I}

theorem samePattern (fg : flips f g R {A,B}) (good : compatible g R (⋃₀ ({A,B} : Set (Set I))))
    (hi : i ∈ R) (inactive : ¬active f i B) {b : I} (hb : b ∈ B) (hx : x ∈ A) (hy : y ∈ A)
    (diff : g i x ≠ g i b) (eq : g i y = g i x) :
    ¬distinguish f (group f R A B) x y := by
  rintro ⟨j,⟨hj,_,live⟩,ne⟩
  have memA : A ∈ ({A,B} : Set (Set I)) := by simp
  have memB : B ∈ ({A,B} : Set (Set I)) := by simp
  obtain ⟨u,hu,v,hv,uv⟩ := ((fg.active_iff hj memB).mp live).pair
  have fixed : constant (g i) B := of_not_not (mt (fg.active_iff hi memB).mpr inactive)
  apply good i hi j hj
  apply four_of_variation diff
  · exact ⟨x,Set.mem_sUnion_of_mem hx memA,y,Set.mem_sUnion_of_mem hy memA,rfl,eq,
      mt (fg.agree hj memA hx hy).mpr ne⟩
  exact ⟨u,Set.mem_sUnion_of_mem hu memB,v,Set.mem_sUnion_of_mem hv memB,
    fixed u hu b hb,fixed v hv b hb,uv⟩

theorem opposite (fg : flips f g R {A,B}) (hi : i ∈ R) {b : I}
    (v : varies f R U P K i A x) :
    ∃ z ∈ A, tag f R P K A x = tag f R P K A z ∧ g i z ≠ g i b := by
  obtain ⟨hx,y,hy,code,ne⟩ := v
  by_cases d : g i x = g i b
  · exact ⟨y,hy,code.1,fun eq ↦ ne ((fg.agree hi (by simp) hx hy).mpr (d.trans eq.symm))⟩
  exact ⟨x,hx,rfl,d⟩

theorem tag_of_pair [Fintype I] [Fintype J] (spl : parts P) (fit : localFit f R P)
    (hi : i ∈ R) (ha : A ∈ P) (v : varies f R U P K i A x)
    (hw : B ∈ tag f R P K A x) (diff : B ≠ A)
    (v' : varies f R U P K i A y) :
    B ∈ tag f R P K A y := by
  obtain ⟨hb,link,_⟩ := (Set.mem_insert_iff.mp hw).resolve_left diff
  by_cases live : active f i B
  · exact v'.own hi hb live link
  have pair : ({A,B} : Set (Set I)) ⊆ P := by
    rintro X (rfl | eq)
    · exact ha
    change X = B at eq
    exact eq.symm ▸ hb
  obtain ⟨g,fg,good⟩ := jointFlips f R A B (spl ha hb diff.symm) link
    (fit.restrict Set.Subset.rfl pair)
  obtain ⟨u,mem,_⟩ := show linked f R A B from link
  obtain ⟨b,hb',_,_,_⟩ := (mem 0).2.2.pair
  obtain ⟨s,hs,es,ds⟩ := opposite (b := b) fg hi v
  obtain ⟨t,ht,et,dt⟩ := opposite (b := b) fg hi v'
  rw [es] at hw
  rw [et]
  have same := samePattern fg good hi live hb' hs ht ds
    ((by decide : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → b = a) _ _ _ ds dt)
  refine .inr ⟨hb,link,?_⟩
  rintro ⟨z,hz,agree⟩
  apply ((Set.mem_insert_iff.mp hw).resolve_left diff).2.2
  refine ⟨z,hz,?_⟩
  rintro ⟨j,hj,ne⟩
  by_cases eq : f j s = f j t
  · exact agree ⟨j,hj,eq ▸ ne⟩
  exact same ⟨j,hj,eq⟩

end GroupOptimization.GeneralDeltaIP.Laminar
