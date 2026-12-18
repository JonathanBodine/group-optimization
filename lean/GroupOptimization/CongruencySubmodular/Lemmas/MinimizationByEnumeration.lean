import GroupOptimization.CongruencySubmodular.Lemmas.IsolationByMembership
import GroupOptimization.CongruencySubmodular.EnumerationCost

/-!
# Section 2. Minimization by enumeration
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive GroupSFM GroupSFM.Machine

/-- The projection of the enumeration onto masks, used for the two count bounds. -/
def EnumeratesMasks {n : ℕ} (h : ℕ) (L : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℚ)
    (candidates : List (Finset (Fin n))) : Prop :=
  ∃ pairs : List (Finset (Fin n) × Finset (Fin n)), pairs.Nodup ∧
    (∀ P Q, (P, Q) ∈ pairs ↔
      Disjoint P Q ∧ P.card ≤ h ∧ Q.card ≤ h ∧ (pin L P Q).Nonempty) ∧
    List.Forall₂ (fun pq S ↦ Least (pin L pq.1 pq.2) f S) pairs candidates

namespace Requests

variable {n h : ℕ} {L : Finset (Finset (Fin n))} {f : Finset (Fin n) → ℚ}

theorem listed (h : ℕ) (hl : RingFamily L) (hf : SubmodularOn L f) :
    let xs := requirements n h
    let ys := xs.flatMap (answerList L f)
    EnumeratesMasks h L f ys ∧ ys.length ≤ xs.length := by
  classical
  let good (a : Pins (Fin n)) := decide (pin L a.1 a.2).Nonempty
  have hall (xs : List (Pins (Fin n))) : List.Forall₂
      (fun pq S ↦ Least (pin L pq.1 pq.2) f S) (xs.filter good)
      (xs.flatMap (answerList L f)) := by
    induction xs with
    | nil => exact .nil
    | cons a xs ih =>
      rw [List.flatMap_cons,answerList,List.filter_cons]
      by_cases hn : (pin L a.1 a.2).Nonempty
      · have he := exists_least (pin_ring hl.closed a.1 a.2) (hf.restrict _ _) hn
        rw [dite_eq_left he,ite_eq_left (show good a = true from decide_eq_true hn)]
        have hs := he.choose_spec
        exact .cons ⟨⟨hs.1.1,fun _ hx ↦ hs.1.2 _ hx⟩,fun _ hx ↦ hs.2 _ hx.1 (hx.2 hs.1.1)⟩ ih
      · have he : ¬ ∃ S, LeastOptimizer (pin L a.1 a.2) f S :=
          fun ⟨S,hs⟩ ↦ hn ⟨S,hs.1.1⟩
        simpa only [dite_eq_right he,good,decide_eq_false hn,Bool.false_eq_true,ite_false,
          List.nil_append] using ih
  let xs := requirements n h
  have ha := hall xs
  refine ⟨⟨xs.filter good,((unique le_rfl).product (unique le_rfl)).filter _,?_,ha⟩,?_⟩
  · intro P Q
    simp only [xs,requirements,List.mem_filter,List.mem_product,bounded_iff,good,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hp,hq⟩,hne⟩
      obtain ⟨X,hx⟩ := hne
      obtain ⟨_,h1,h2⟩ := mem_pin.mp hx
      exact ⟨h2.mono_left h1,hp,hq,⟨X,hx⟩⟩
    · exact fun ⟨_,hp,hq,hn⟩ ↦ ⟨⟨hp,hq⟩,hn⟩
  · exact ha.length_eq.symm.le.trans (List.length_filter_le _ _)

end Requests

/-- Section 2.1. Position i contains the least minimizer S for requirement pair i
and the ordinary minimum f(S). Each eligible pair with nonempty restriction occurs
once, even when different pairs give the same candidate. -/
def Enumerates {n : ℕ} (h : ℕ) (L : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℚ)
    (candidates : List (Finset (Fin n) × ℚ)) : Prop :=
  ∃ pairs : List (Finset (Fin n) × Finset (Fin n)), pairs.Nodup ∧
    (∀ P Q, (P, Q) ∈ pairs ↔
      Disjoint P Q ∧ P.card ≤ h ∧ Q.card ≤ h ∧ (pin L P Q).Nonempty) ∧
    List.Forall₂ (fun (P, Q) (S, z) ↦ Least (pin L P Q) f S ∧ z = f S) pairs candidates

/-- Lemma 2.2 (Enumeration of least minimizers). With only the ground-set size
and depth as input, Enum(h) lists at most (n+1)^(2h) least minimizers with their
exact values using at most (n+1)^(2h+1) minimizations. Each call has at most
h inclusions and h+1 exclusions. For every way of breaking ties the whole run costs (n+2)^(O(h+1)),
with register widths polynomial in n, h and the largest reply width. -/
theorem enumerationOfLeastMinimizers :
    ∃ (p : Code) (c b : ℕ), ∀ (n h : ℕ) (L : Finset (Finset (Fin n))), RingFamily L →
      ∀ f : Finset (Fin n) → ℚ, SubmodularOn L f →
        WithRequests (oracleCall L f h) p (.pair (.idx n) (.idx h)) fun t y ↦
          t.calls ≤ (n + 1) ^ (2 * h + 1) ∧
          -- The same run pays for generating the requirements, the calls and the output.
          t.time ≤ (n + 2) ^ (c * (h + 1)) ∧ t.bits ≤ (n + h + 2 + t.seen) ^ b ∧
          ∃ candidates,
            Enumerates h L f candidates ∧ candidates.length ≤ (n + 1) ^ (2 * h) ∧
            y = .ofList (fun (S, z) ↦ .pair (.mask S) (.rat z)) candidates := by
  obtain ⟨c,hc⟩ := Requests.time
  refine ⟨Requests.program,c,1,?_⟩
  intro n h L hL f hf
  apply Requests.run h hL hf
  rintro t y ⟨ha,ht,hb,hy⟩
  obtain ⟨⟨xs,hx,hm,hs⟩,hl⟩ := Requests.listed h hL hf
  refine ⟨ha,ht.trans (hc n h),by rw [pow_one]; omega,Requests.exactList h L f,
    ⟨xs,hx,hm,?_⟩,?_,hy⟩
  · apply List.forall₂_map_right_iff.mpr
    exact hs.imp fun _ _ h ↦ ⟨h,rfl⟩
  · rw [Requests.exactList,List.length_map]
    exact hl.trans Requests.reqLength

end GroupOptimization.CongruencySubmodular
