import TrimodularIP.Sites.Subsum

/-! # Projection and all positive-budget cancellations under site transport -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {μ : Fin n → ℝ}

namespace SitesMap
variable (s : SitesMap D F D' F' v I I')
include s

theorem undo (x : Fin n → ℝ) : s.point (-(s.L.symm v) + s.L.symm x) = x := by
  simp [Change.point,← add_assoc]

def inverse (s : SitesMap D F D' F' v I I') :
    SitesMap D' F' D F (-(s.L.symm v)) I' I where
  L := s.L.symm
  forward a := by
    obtain ⟨b,hb⟩ := s.backward a
    exact ⟨b,fun x ↦ by rw [← hb,← Change.point,s.undo]⟩
  backward b := by
    obtain ⟨a,ha⟩ := s.forward b
    exact ⟨a,fun x ↦ by rw [ha,← Change.point,s.undo]⟩
  e := s.e.symm
  site x j := by
    have he := s.site (-(s.L.symm v) + s.L.symm x) (s.e.symm j)
    rw [s.undo,s.e.apply_symm_apply] at he
    exact he.symm

theorem projection {w' : ι' → ℝ} (he : ∀ i : I, w' (s.e i).val = u i.val) :
    Feasible D F I u ↔ Feasible D' F' I' w' := by
  constructor
  · rintro ⟨x,hx,ho⟩
    obtain ⟨y,rfl⟩ := s.onto x
    refine ⟨y,(s.box _).mpr hx,fun j hj ↦ ?_⟩
    obtain ⟨i,hi⟩ := s.e.surjective ⟨j,hj⟩
    have ha := (s.site y i).trans ((ho _ i.property).trans (he i).symm)
    rw [hi] at ha
    exact ha
  rintro ⟨y,hy,ho⟩
  refine ⟨s.point y,(s.box _).mp hy,fun i hi ↦ ?_⟩
  let j : I := ⟨i,hi⟩
  exact (s.site y j).symm.trans ((ho _ (s.e j).property).trans (he j))

theorem beta_preserved {b : Index ι' κ' → ℤ}
    (he : ∀ x, slack D' F' b x = slack D F q (s.point x))
    (hq : Cancellation D F I q) : beta b = beta q := by
  have hz : reading D F q (s.point 0) = reading D F q 0 := by
    refine same hq fun i hi ↦ ?_
    have hs := (s.site 0 ⟨i,hi⟩).symm
    rw [mulVec_zero] at hs
    rw [mulVec_zero]
    exact hs
  have ht := he 0
  rw [slack,slack,hz] at ht
  simpa [reading] using ht

theorem preserve (h : LocalData D F γ I) (h' : LocalData D' F' γ' I')
    (hq : Cancellation D F I q) (hp : 0 < beta q) :
    ∃ t, Cancellation D' F' I' t ∧ beta t = beta q ∧
      (∀ x, slack D' F' t x = slack D F q (s.point x)) ∧
      ∀ i : I, coeff h' t (s.e i) = coeff h q i := by
  obtain ⟨b,f,hb,he,hs⟩ := s.pull_support hq.2
  have hb' : 0 < beta b := (s.beta_preserved he hq).symm ▸ hp
  obtain ⟨t,ht,hle,htp⟩ := summand h' hb (s.pull_orth he hq) (-rhs) (by
    rw [dotProduct_neg];exact neg_neg_of_pos hb')
  rw [dotProduct_neg,neg_lt_zero] at htp
  obtain ⟨a,ha,has,hae⟩ := s.subsum h' ht f (fun j hj ↦ hs j (by
    have h1 : t j ≤ b j := hle j
    have h2 : 0 ≤ t j := ht.2 j
    omega))
  have ho := s.push_orth hae ht
  have hn : realVec a ≠ 0 := by
    intro ha
    have hx := hae 0
    simp [slack,beta,reading,ha] at hx
    exact htp.ne hx.symm
  have heq := hq.1.elementary.minimal _ ho hn (by
    intro j hj
    change realVec q j ≠ 0
    have : realVec a j ≠ 0 := hj
    simpa using has j (by simpa using this))
  have had : a = q := by
    ext j
    have hm : realVec a j ≠ 0 ↔ realVec q j ≠ 0 :=
      show j ∈ support (realVec a) ↔ j ∈ support (realVec q) by rw [heq]
    rcases ha j with ea|ea <;> rcases binary h hq j with eq|eq <;> simp [ea,eq] at hm ⊢
  subst a
  have htq := s.beta_preserved hae hq
  refine ⟨t,ht,htq,hae,fun i ↦ ?_⟩
  let x := realVec (lift h' (s.e i))
  have hg : reading D F q (s.point x) = reading D F q (realVec (lift h i)) := by
    refine same hq fun j hj ↦ ?_
    let k : I := ⟨j,hj⟩
    rw [← s.site x k,(unit_eval h' (s.e i)).2 _ (s.e k).property,(unit_eval h i).2 j hj]
    have hk : (s.e k).val = (s.e i).val ↔ j = i.val :=
      ⟨fun e ↦ congrArg Subtype.val (s.e.injective (Subtype.ext e)),fun e ↦
        congrArg Subtype.val (congrArg s.e (Subtype.ext e))⟩
    rw [hk]
  have ht' := hae x
  rw [slack,slack,htq,hg] at ht'
  exact sub_right_inj.mp ht'

end SitesMap

end Projection
end GroupOptimization.TrimodularIP.Sites
