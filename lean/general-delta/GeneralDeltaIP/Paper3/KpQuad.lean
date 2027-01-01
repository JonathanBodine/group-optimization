import GeneralDeltaIP.Paper3.KpGainRank

/-! # Exposing four-point columns from a fully labelled clique -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

variable {n : ℕ} {P : Set E} {e : Edge n → E}

omit [Fintype E] in
theorem specified_of
    (forward : ∀ x ∈ center U P, ∃ p, ∀ i, x (e i) = difference n p i)
    (back : ∀ p, ∃ x ∈ center U P, ∀ i, x (e i) = difference n p i) :
    Specified U e P := by
  have lift (w) (hw : w ∈ gradient n) : ∃ x ∈ center U P, ∀ i, x (e i) = w i := by
    obtain ⟨p,rfl⟩ := hw
    exact back p
  refine ⟨?_,Set.disjoint_left.mpr ?_,?_⟩
  · intro i j h
    apply (EdgeTests.simple n).distinct i trivial j trivial
    intro w hw
    obtain ⟨x,_,eq⟩ := lift w hw
    rw [← eq,← eq,h]
  · rintro _ ⟨i,rfl⟩ hi
    obtain ⟨w,hw,ne⟩ := (EdgeTests.simple n).1 i trivial
    obtain ⟨x,hx,eq⟩ := lift w hw
    exact ne ((eq _).symm.trans (((mem_center_iff ..).mp hx).2 _ hi))
  ext w
  rw [Replication.mem_copies]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨p,hp⟩ := forward x hx
    exact ⟨p,funext fun i ↦ (hp i).symm⟩
  intro hw
  obtain ⟨x,hx,eq⟩ := lift w hw
  exact ⟨x,hx,funext eq⟩

namespace Gain

/-- Disjoint blocks of four vertices, indexed by a coordinate basis of the gains. -/
def quad (S : Set (Fin k)) (big : 4*k ≤ n) : S × Fin 4 ↪ Fin n where
  toFun v := ⟨4 * v.1.val.val + v.2.val,by omega⟩
  inj' := by
    intro v w eq
    have e : 4*v.1.val.val+v.2.val = 4*w.1.val.val+w.2.val := congrArg Fin.val eq
    exact Prod.ext (Subtype.ext (Fin.ext (by omega))) (Fin.ext (by omega))

def first (S : Set (Fin k)) (big : 4*k ≤ n) (i : S) : Edge n :=
  ⟨(quad S big (i,0),quad S big (i,1)),by
    change 4*i.val.val + 0 < 4*i.val.val + 1
    omega⟩

def last (S : Set (Fin k)) (big : 4*k ≤ n) (i : S) : Edge n :=
  ⟨(quad S big (i,2),quad S big (i,3)),by
    change 4*i.val.val + 2 < 4*i.val.val + 3
    omega⟩

theorem quad_test (S : Set (Fin k)) (big : 4*k ≤ n) (i j : S) (t : Fin 4) :
    let p : Bits (Fin n) := Pi.single (quad S big (i,t)) 1
    difference n p (first S big j) + difference n p (last S big j) =
      if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    fin_cases t <;> simp [difference,first,last]
  simp [difference,first,last,h]

theorem directions {Γ : Space (Fin k)} {S : Set (Fin k)} (ch : PairRepair.chart Γ S) :
    ∃ γ : S → Γ, ∀ v : Bits S, ∃ u : Bits (Fin k), ∀ i, (γ i).val ⬝ᵥ u = v i := by
  have obtainWord (i : S) : ∃ w : Γ, ∀ j : S, w.val j.val = if j = i then 1 else 0 := by
    obtain ⟨w,hw,eq⟩ := ch.2 (Pi.single i.val 1)
    refine ⟨⟨w,hw⟩,fun j ↦ (eq _ j.property).trans ?_⟩
    simp [Pi.single_apply,Subtype.val_inj]
  choose γ eq using obtainWord
  refine ⟨γ,fun v ↦ ⟨∑ i : S, v i • Pi.single i.val 1,fun i ↦ ?_⟩⟩
  simp [dotProduct_sum,dotProduct_smul,eq]

end Gain

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
