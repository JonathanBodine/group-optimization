import TrimodularIP.Toolkit.SplitMachine
import TrimodularIP.RepresentativeCode.Job

/-! # Initial coloring for the exchange algorithm, Lemma 4.3(a) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (m i) (n i)} {a b : ∀ i, Vec ℤ (m i)}
  {l u c z : ∀ i, Vec ℤ (n i)}

open Representatives Sites Circuits RepresentativeCode
variable {p k : Ω → ℕ} {S U : ∀ i, Finset (Fin (n i))}

section

variable {m n p : ℕ} {A : Mat ℚ n m} {I : Finset (Fin n)} {r : Fin n → ℤ}
  (s : ColoringSetup (RepresentativeCode.image A) I p r)

def internalRows := RepresentativeCode.equations (interior_unit A I s.unit)

theorem internalNull :
    null (internalRows s) = inside (RepresentativeCode.image A) I :=
  (equationsNull _).trans (image_restricted A I)

theorem internalInput : SplitInput (internalRows s) I p := by
  refine ⟨equationsTU _,s.pos,?_⟩
  rw [internalNull]
  intro q hq
  obtain ⟨t,ht⟩ := s.neutral _ hq
  rw [s.internal hq] at ht
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast s.pos.ne'
  refine ⟨t, mul_left_cancel₀ hp ?_⟩
  rw [smul_dotProduct,smul_eq_mul,marks_dot,mul_inv_cancel_left₀ hp]
  simp [← Int.cast_sum,ht]

def blocks := (internalInput s).pieces

theorem blockChoice (i : Fin n) : ∃ j, i ∈ I → i ∈ blocks s j := by
  by_cases h : i ∈ I
  · obtain ⟨j,hj⟩ := (internalInput s).partitions.2.2.1 i h
    exact ⟨j,fun _ ↦ hj⟩
  exact ⟨⟨0,s.pos⟩,fun hi ↦ (h hi).elim⟩

def initial (i : Fin n) := Machine.pick (blockChoice s i)

theorem initialPart (j : Fin p) : Representatives.part I (initial s) j = blocks s j := by
  obtain ⟨hs,hd,_,_⟩ := (internalInput s).partitions
  ext i
  rw [Representatives.part,mem_filter]
  constructor
  · rintro ⟨hi,rfl⟩
    exact Machine.pick_spec (blockChoice s i) hi
  intro hij
  have hi := hs j hij
  refine ⟨hi,?_⟩
  by_contra h
  exact disjoint_left.mp (hd _ _ h) (Machine.pick_spec (blockChoice s i) hi) hij

theorem initialValid : Valid (RepresentativeCode.image A) I (initial s) := by
  intro q hq hn j
  rw [initialPart]
  have h := (internalInput s).partitions.2.2.2 j (realVec q)
    (by rw [internalNull]; exact hq.elementary.mem)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast s.pos.ne'
  have he : (∑ i ∈ I, realVec q i) = (p : ℝ) := by
    simp [← Int.cast_sum,s.size hq hn]
  rw [he,div_self hp] at h
  simp only [realVec_apply] at h
  exact_mod_cast h

end

theorem initialCodeFor {B : ∀ i, Mat ℚ (n i) (m i)} {r : ∀ i, Fin (n i) → ℤ}
    (s : ∀ i, ColoringSetup (RepresentativeCode.image (B i)) (S i) (p i) (r i))
    (ha : SP E (fun i ↦ .mat (B i))) (hm : SP E (fun i ↦ .idx (m i)))
    (hi : SP E (fun i ↦ .mask (S i))) (hp : SP E (fun i ↦ .idx (p i))) :
    SP E (fun i ↦ .indices fun j ↦ (initial (s i) j).val) := by
  have hr := restrictCode ha hi hm
  have he := equationsCode hr hm (fun i ↦ interior_unit (B i) (S i) (s i).unit)
  have hc := splitProgram (fun i ↦ internalInput (s i)) he hi hp
  refine hi.len.vec fun D t hj ↦ (hp.pull t).selectIndex
    (R := fun (i : Steps n) a ↦ i.2 ∈ S i.1 → i.2 ∈ blocks (s i.1) a)
    (fun i ↦ blockChoice (s i.1) i.2) ?_
  intro F f ha
  have hx := ((hc.pull (f.trans t)).get (i := fun i ↦ i.2) ha)
  exact (((hi.pull t).mem hj).pull f).imp (hx.mem (i := fun i ↦ i.1.2) (hj.pull f))

theorem initialCode {J : Ω → Job} (ha : SP E (fun u ↦ .mat (J u).A))
    (hm : SP E (fun u ↦ .idx (J u).m)) (hi : SP E (fun u ↦ .mask (J u).I))
    (hp : SP E (fun u ↦ .idx (J u).p)) :
    ∃ c : ∀ u, (J u).Color, SP E (fun u ↦ .indices fun j ↦ (c u j).val) ∧
      ∀ u, Valid (J u).V (J u).I (c u) := by
  let s := fun u ↦ (J u).P.toColoringSetup
  exact ⟨fun u ↦ initial (s u),initialCodeFor s ha hm hi hp,fun u ↦ initialValid (s u)⟩

end GroupOptimization.TrimodularIP.Toolkit
