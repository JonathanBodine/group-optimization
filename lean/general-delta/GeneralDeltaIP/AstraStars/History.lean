import GeneralDeltaIP.AstraStars.Classify
import GeneralDeltaIP.FabricBasic.Results

/-! # A virtual element of a terminal piece is never a loop -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify

open GroupConstrainedIP Polyhedra StarRefinement Assembly Signed Matrix Finset
open PortChart (Bin Triple)
open scoped Classical

variable {n b k p e : ℕ} {S : SignedTree n b k}

def live (S : SignedTree n b k) := ∀ u i, S.name u i = none →
  ¬ Kernel (S.display u) (Pi.single i (1 : Bin))

def good (P : BinaryPiece S) := ∀ i,
  S.name (P.addr i).1 (P.addr i).2 = none →
    (Resign.modTwo P.mat).col i ≠ 0

theorem descend {P Q : BinaryPiece S} {j : Fin k} {u : Fin b}
    {X : Finset (Fin P.cols)} {m : ℕ} {f : Fin m → Vec Bin P.rows}
    (h : P.Side Q X j u f) (ok : good P) : good Q := by
  obtain ⟨d,⟨_,range,_,ker⟩,old,_⟩ := h
  intro i
  obtain ⟨i,rfl⟩ := d.surjective i
  intro free zero
  have eq := (ker (Pi.single i 1)).mp (by
    rw [Matrix.mulVec_single_one]
    exact zero)
  cases i using Fin.addCases with
  | left i =>
    rw [old] at free
    apply ok _ free
    have diff (j : Fin m) : Fin.natAdd X.card j ≠ Fin.castAdd m i :=
      (Fin.castAdd_ne_natAdd _ _).symm
    simpa [Pi.single_apply,Fin.castAdd_inj,diff,Resign.modTwo] using eq
  | right i =>
    have mem := Set.mem_range_self (f := f) i
    rw [range] at mem
    apply mem.2
    simpa [Pi.single_apply,Fin.castAdd_ne_natAdd,Fin.natAdd_inj] using eq

def covers (M : Multiset (BinaryPiece S)) :=
  (∀ P ∈ M, good P) ∧ ∀ u, ∃ P ∈ M, u ∈ P.nodes

theorem stages {s : ℕ} {M N : Multiset (BinaryPiece S)}
    (h : BinaryPiece.Stage s M N) (ok : covers M) : covers N := by
  obtain ⟨steps,hc⟩ := h
  clear hc
  induction steps with
  | refl => exact ok
  | tail _ step ih =>
    obtain ⟨Z,P,L,R,j,X,m,f,rfl,rfl,_,_,_,_,hl,hr,left,right⟩ := step
    have hp := ih.1 P (Multiset.mem_cons_self ..)
    constructor
    · intro Q mem
      simp only [Multiset.mem_cons] at mem
      rcases mem with rfl|rfl|mem
      · exact descend left hp
      · exact descend right hp
      exact ih.1 _ (Multiset.mem_cons_of_mem mem)
    intro u
    obtain ⟨Q,hQ,hu⟩ := ih.2 u
    rcases Multiset.mem_cons.mp hQ with rfl|hQ
    · by_cases e : u ∈ S.tree.branch j
      · exact ⟨R,by simp,hr.symm ▸ Finset.mem_inter.mpr ⟨hu,e⟩⟩
      exact ⟨L,by simp,hl.symm ▸ Finset.mem_sdiff.mpr ⟨hu,e⟩⟩
    exact ⟨Q,by simp [hQ],hu⟩

theorem initial {A : Mat ℤ p n} (h : ThreeStages A S) : live S := by
  obtain ⟨addr,named,F,G,H,a,c,d,finish⟩ := h
  have complete := stages d (stages c (stages a (by
    constructor
    · intro P mem
      obtain rfl := Multiset.mem_singleton.mp mem
      intro i eq
      have bad := (named i).symm.trans eq
      contradiction
    exact fun u ↦ ⟨_,Multiset.mem_singleton_self _,mem_univ u⟩)))
  intro u i empty loop
  obtain ⟨P,mem,hu⟩ := complete.2 u
  obtain ⟨w,e,one,loc,model⟩ := finish P mem
  rw [one,mem_singleton] at hu
  subst w
  apply complete.1 P mem (e i) (by rw [loc]; exact empty)
  rw [model,Kernel,Matrix.mulVec_single_one] at loop
  exact loop

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify
