import TrimodularIP.RepresentativeCode.PiecesCode
import TrimodularIP.RepresentativeCode.Input
import TrimodularIP.Representatives.Representative

/-! # Exposing the exact deletion set used by the coloring reduction -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites Function

section

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q : ι → ℤ}
  {c : ι → Fin p} {a b : Fin p} {L : ι → ι} {i j k : ι}
  {F : ι → ι → ℤ} {G : Fin p → ι → ℤ} {d : Fin p} {S : Set ι}
  {h : ι → ℤ} {b₀ : (ι → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}
  {W : Submodule ℝ (ι → ℝ)} {D : Set ι} {i : ι}

theorem reduce_at (s : ColoringSetup V I p r)
    (hr : ∀ i ∈ S, r i = 0) (hd : Descends V I p (Representatives.gain I r) h)
    (hc : Prices (inside (project V I) S) p h b₀ δ β) :
    ∃ D k, D = trivialPositions (inside (project V I) S) p h ∧ D ⊆ S ∧ Disjoint D (I : Set ι) ∧
      ColoringProblem (project V D) I p r k S b₀ δ β := by
  let W := project V I
  let U := inside W S
  let D := trivialPositions U p h
  have hv := unit_project s.unit I
  have hu := unit_inside hv S
  have hs : D ⊆ S := by
    intro i hi
    obtain ⟨x,hx,hix⟩ := hi.1
    exact (mem_inside.mp hx).2 hix
  have hi : Disjoint D (I : Set ι) := by
    refine Set.disjoint_left.mpr fun i hi hi' ↦ ?_
    obtain ⟨x,hx,hix⟩ := hi.1
    exact hix (project_zero (mem_inside.mp hx).1 hi')
  have ht : Balanced W p h D := fun v hm hsub ↦ trivial_balanced hu p h v
    (mem_inside.mpr ⟨hm,by simpa using hsub.trans hs⟩) hsub
  obtain ⟨k,_,hk⟩ := characterDescent hv s.pos ht
  have hg (i) (hi' : i ∈ D) : Representatives.gain I r i = 0 := by
    have hn : i ∉ I := fun h ↦ Set.disjoint_left.mp hi hi' h
    simp [Representatives.gain,indicatorRow,hn,hr i (hs hi')]
  have hk' : Descends (project V D) I p (Representatives.gain I r) k := by
    intro q hq
    obtain ⟨v,hv',rfl⟩ := latticeLift s.unit hq
    have hw : realVec (hide (I : Set ι) v) ∈ W := by rw [← hide_realVec]; exact hide_mem _ hv'
    rw [dot_hide hg,hide_hide,Set.union_comm,← hide_hide]
    exact (hk _ hw).trans (hd _ hv')
  have hw : inside (project (project V D) I) S = inside U Dᶜ := by
    rw [project_comm]
    exact project_trivial hv (show D = trivialPositions (inside W S) p h from rfl)
  refine ⟨D,k,rfl,hs,hi,⟨⟨unit_project s.unit _,s.modulus,s.exterior,?_,?_,?_⟩,?_,hk',?_,?_⟩⟩
  · intro q hq
    obtain ⟨v,hv',rfl⟩ := project_lift s.unit hq
    rw [dot_hide hg]
    exact s.bound _ hv'
  · obtain ⟨x,hx,hn,he⟩ := s.positive
    exact ⟨x,mem_project.mpr ⟨_,hx,hide_eq_self (by rw [he]; exact Set.disjoint_left.mp hi.symm)⟩,
      hn,he⟩
  · intro q hq
    exact hk'.vanish (mem_inside.mp hq).1 (by simpa using (mem_inside.mp hq).2)
  · intro q hq
    have hs' : support q ⊆ S := by simpa using (mem_inside.mp hq).2
    rw [← dot_hide hr,hide_eq_zero.mpr hs',dotProduct_zero]
  · rw [hw]
    exact working_after_drop hu rfl fun v hm ↦ hk v (mem_inside.mp hm).1
  · rw [hw]
    refine ⟨fun x hx ↦ hc.nonneg _ (mem_inside.mp hx).1,?_,hc.pos,hc.gap⟩
    intro q hq hn he
    have hq' := circuit_inside hq
    apply hc.pays q hq' hn
    have e := hk q (mem_inside.mp hq'.elementary.mem).1
    rw [hide_eq_self (by simpa using (mem_inside.mp hq.elementary.mem).2 : support q ⊆ Dᶜ)] at e
    exact fun h' ↦ he (e.dvd_iff.mpr h')

end

variable {A : Mat ℚ n m} {I S : Finset (Fin n)} {r h : Fin n → ℤ}

theorem removeMask (s : ColoringSetup (image A) I p r)
    (hd : Descends (image A) I p (Representatives.gain I r) h) :
    trivialPositions (inside (project (image A) I) S) p h =
      trivialPositions (image (restricted (erased A I) S)) p
        (exteriorForm I (liftMatrix A I s.unit) (Representatives.gain I r)) := by
  rw [image_restricted,image_erased]
  ext i
  refine and_congr_right fun _ ↦ ?_
  have he (q : Fin n → ℤ) (hq : realVec q ∈ inside (project (image A) I) S) :
      (p : ℤ) ∣ h ⬝ᵥ q ↔
        (p : ℤ) ∣ exteriorForm I (liftMatrix A I s.unit) (Representatives.gain I r) ⬝ᵥ q := by
    have hu := (mem_inside.mp hq).1
    have hl := normal A I s.unit hu
    rw [← liftReal,Toolkit.real_product] at hl
    have e := hd _ hl.1
    have eq : hide I (liftMatrix A I s.unit *ᵥ q) = q := by
      ext j
      apply Int.cast_injective (α := ℝ)
      exact congrFun ((hide_realVec _ _).symm.trans hl.2.1) j
    have hf : hide I q = q := hide_eq_self (fun j hj hj' ↦ hj (by simpa using project_zero hu hj'))
    rw [eq,dotProduct_mulVec] at e
    rw [exteriorForm,hide_dot,hf]
    exact e.dvd_iff
  exact forall_congr' fun q ↦ forall_congr' fun hq ↦ imp_congr_right fun _ ↦ he q hq

def removed (A : Mat ℚ n m) (I S : Finset (Fin n)) (p : ℕ) (h : Fin n → ℤ) :=
  (trivialPositions (inside (project (image A) I) S) p h).toFinset

theorem boundLift (s : ColoringSetup (image A) I p r)
    {q : Fin n → ℤ} (hq : Circuits.Circuit (image (restricted (erased A I) S)) q) :
    |exteriorForm I (liftMatrix A I s.unit) (Representatives.gain I r) ⬝ᵥ q| ≤ 3 := by
  rw [image_restricted,image_erased] at hq
  have hu := circuit_inside hq
  have hf : hide I q = q := hide_eq_self (fun j hj hj' ↦ hj
    (by simpa using project_zero hu.elementary.mem hj'))
  rw [exteriorForm,hide_dot,hf,← dotProduct_mulVec]
  exact s.bound _ (liftCircuit A I s.unit hu).1

variable {Ω : Type} {E : Env Ω} {m n p : Ω → ℕ}
    {A : ∀ u, Mat ℚ (n u) (m u)} {I S : ∀ u, Finset (Fin (n u))}
    {r h : ∀ u, Fin (n u) → ℤ}

theorem gainCode (hi : SP E (fun u ↦ .mask (I u))) (hr : SP E (fun u ↦ .integerVector (r u))) :
    SP E (fun u ↦ .integerVector (Representatives.gain (I u) (r u))) := by
  refine hi.len.vector fun D l hj ↦ ?_
  exact ((((hi.pull l).mem hj).iteQ (Run.oneQ D) (Run.zeroQ D)).addQ
    ((hr.pull l).entry hj)).congr fun u ↦ by simp [Representatives.gain,indicatorRow]

theorem removedCode (ha : SP E (fun u ↦ .mat (A u))) (hm : SP E (fun u ↦ .idx (m u)))
    (hp : SP E (fun u ↦ .idx (p u))) (hi : SP E (fun u ↦ .mask (I u)))
    (hs : SP E (fun u ↦ .mask (S u))) (hr : SP E (fun u ↦ .integerVector (r u)))
    (s : ∀ u, ColoringSetup (image (A u)) (I u) (p u) (r u))
    (hd : ∀ u, Descends (image (A u)) (I u) (p u) (Representatives.gain (I u) (r u)) (h u)) :
    SP E (fun u ↦ .mask (removed (A u) (I u) (S u) (p u) (h u))) := by
  have hw := restrictCode (eraseCode ha hi hm) hs hm
  have hx := exteriorCode hi (liftCode ha hi hm (fun u ↦ (s u).unit)) (gainCode hi hr)
  refine (Pieces.removalCode hw hm hp hx ?_ (fun u ↦ (s u).modulus)
    (fun u _ ↦ boundLift (s u))).congr fun u ↦ ?_
  · intro u
    rw [image_restricted,image_erased]
    exact unit_inside (unit_project (s u).unit _) _
  rw [removed,removeMask (S := S u) (s u) (hd u)]

end GroupOptimization.TrimodularIP.RepresentativeCode
