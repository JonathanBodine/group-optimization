import GeneralDeltaChallenges.Paper5Ports
import GeneralDeltaIP.FlowEquality.Cut

/-! # The exact port allowance in Lemma 5.4

Adapt the character elimination from FlowEquality.WickCompare. The trivial
character never belongs to the set to be eliminated. Thus at group order m
the Pfaffian tests need at most m-1 quadruples in total. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Matrix Finset GainGraphs GroupOptimization.GeneralDeltaIP.Flow Flow.Equality Flow.Wick
open scoped Classical

open private entry_eq from GeneralDeltaIP.FlowEquality.WickCompare
open private eval law from GeneralDeltaIP.FlowEquality.Compare

variable {K G U V J : Type} [Field K] [AddCommGroup G] [Fintype J]

theorem compareShort [CharZero K] {χ : J → G → K} {B : J → U → U → K}
    {r : U → U → G → Prop} (data : Evaluation χ B r)
    (zero : ∀ g, g ≠ 0 → ∑ j, χ j g = 0) (e : J) (one : ∀ g, χ e g = 1)
    (H : AddSubgroup G) (a : G) (ha : a ∈ H) (L : List U) (W : V → U)
    (A : J → V → V → K) (side : V → Bool) (h : ℕ) (size : Fintype.card J ≤ h+1)
    (base : pf (B e) L ≠ 0)
    (law : ∀ j M, pf (B j) (M.map W ++ L) = pf (A j) M * pf (B j) L)
    (support : ∀ M, Test side M → M.length ≤ 4*h →
      ∀ g, Paired r (M.map W ++ L) g → g ∈ H ∧ g ≠ a) :
    ∃ (i : J) (P : List V), (∃ g ∈ H, χ i g ≠ 1) ∧ P.length ≤ 4*h ∧
      ∀ M, Test side M → M.length ≤ 4 → (∀ x ∈ M, Free A P x) →
        pf (A e) M = pf (A i) M := by
  let S := univ.filter fun i ↦ ∃ g ∈ H, χ i g ≠ 1
  let C := univ \ S
  have he : e ∉ S := by simp [S,one]
  have small : S.card ≤ h := by
    have lt := (card_le_univ (insert e S)).trans size
    rw [card_insert_of_notMem he] at lt
    omega
  have card : C.card ≠ 0 := card_ne_zero.mpr ⟨e,mem_sdiff.mpr ⟨mem_univ _,he⟩⟩
  let w := fun j ↦ if j = e then (C.card : K) * pf (B e) L else χ j (-a) * pf (B j) L
  have nz : w e ≠ 0 := by simpa [w] using And.intro card base
  have eq (M : List V) (test : Test side M) (len : M.length ≤ 4*S.card)
      (_ : ∀ x ∈ M, Free A [] x) : ∑ j ∈ insert e S, w j * pf (A j) M = 0 := by
    let D := M.map W ++ L
    have ok := support M test (len.trans (Nat.mul_le_mul_left _ small))
    have z := filterGain χ B r data zero D a (fun m ↦ (ok a m).2 rfl)
    rw [sum_insert he]
    rw [← sum_sdiff (subset_univ S)] at z
    refine Eq.trans ?_ z
    congr 1
    · have ht (i) (hi : i ∈ C) (g : G) (hg : g ∈ H) : χ i g = 1 := by
        by_contra diff
        exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,g,hg,diff⟩)
      have constant (i) (hi : i ∈ C) : χ i (-a) * pf (B i) D = pf (B e) D := by
        rw [ht i hi _ (H.neg_mem ha),one_mul]
        exact entry_eq data D i e fun g m ↦ (ht i hi g (ok g m).1).trans (one g).symm
      rw [sum_congr rfl constant,sum_const,nsmul_eq_mul]
      simp only [w,ite_true,D,law]
      ring
    · refine sum_congr rfl fun j hj ↦ ?_
      have ne : j ≠ e := fun t ↦ he (t ▸ hj)
      simp [w,ne,D,law]
      ring
  obtain ⟨i,hi,P,len,ok⟩ := eliminate (B := A) (side := side) e S w [] he nz eq
  exact ⟨i,P,(mem_filter.mp hi).2,by simp only [List.length_nil] at len; omega,ok⟩

theorem testsOfMissing {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    {w h : ℕ} (f : I → Dart V) (γ : I → G) (τ : Terminals V w)
    (size : Fintype.card G ≤ h+1) (missing : ∃ a, ¬ OpenWord f γ τ h a) :
    ∃ (i : AddChar G ℂ) (P : List (Probe w (Fn V I))),
      (∃ g, char V I i g ≠ 1) ∧ P.length ≤ 4*h ∧
      ∀ M, Test Prod.fst M → M.length ≤ 4 →
        (∀ x ∈ M, Free (fun j ↦ block (response f γ τ j)) P x) →
        pf (block (response f γ τ 1)) M = pf (block (response f γ τ i)) M := by
  obtain ⟨a,absent⟩ := missing
  have ha : a ∈ (⊤ : AddSubgroup G) := by trivial
  suffices z : ∃ (i : AddChar G ℂ) (P : List (Probe w (Fn V I))),
      (∃ g ∈ (⊤ : AddSubgroup G), char V I i g ≠ 1) ∧ P.length ≤ 4*h ∧
      ∀ M, Test Prod.fst M → M.length ≤ 4 →
        (∀ x ∈ M, Free (fun j ↦ block (response f γ τ j)) P x) →
        pf (block (response f γ τ 1)) M = pf (block (response f γ τ i)) M from by
    simpa using z
  let L := (univ : Finset V).toList
  have nd : L.Nodup := nodup_toList _
  refine compareShort (eval f γ τ) ?_ 1 (char_one V I) ⊤ a ha
    ((states L).map Sum.inr) Sum.inl (fun j ↦ block (response f γ τ j)) Prod.fst h
    (by rwa [AddChar.card_eq]) ?_ ?_ ?_
  · intro g ne
    simp [char,← map_sum,AddChar.sum_apply_eq_ite,ne]
  · rw [pf_map]
    exact generic_pf f _ (baseline γ _) L nd
  · exact fun j ↦ law τ _ (generic_skew f (twist γ j)) (generic_unit f _ (baseline γ j)) L (by simp [L])
  · intro M ok len g wit
    have word := matchPort f γ τ L M g nd ok len wit
    exact ⟨AddSubgroup.mem_top _,fun eq ↦ absent (eq ▸ word)⟩


end GroupOptimization.GeneralDeltaIP.Paper.S5
