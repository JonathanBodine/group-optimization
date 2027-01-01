import GeneralDeltaIP.Paper6.PotentialLayout
import GeneralDeltaIP.Paper6.PotentialExtend

/-! # Lifting table choices and projecting feasible network potentials -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Component

variable (J : Component) (D : J.Plans)

theorem realize {x : Fin J.n → ℤ} (hx : holds J.C x)
    (y : ∀ i, (D i).Corner → ℤ) (p : ∀ i a, y i (.inr a) = value x (J.p i a))
    (h : ∀ i, (D i).allowed (D i).shift ((D i).tension.gradient (y i))) :
    ∃ z : Fin (J.N D) → ℤ, J.project z = x ∧ J.height D z = y ∧ Panel.within (J.limit D) z := by
  let f := fun i ↦ Function.extend (J.addr D i) (fun u ↦ y i (.inl u)) (fun _ ↦ 0)
  let all := fun v : Fin J.s × Fin (J.slots D) ↦ f v.1 v.2
  let z : Fin (J.N D) → ℤ := Fin.append x (all ∘ finProdFinEquiv.symm)
  have inj (i) : Function.Injective (J.addr D i) :=
    fun _ _ e ↦ ordinal_inj _ (congrArg Fin.val e)
  have pub : J.project z = x := by ext i; exact Fin.append_left _ _ i
  have atPos (i u) : z (J.vertex D i u) = y i (.inl u) := by
    simp only [z,vertex,extra,Fin.append_right,Function.comp_apply,Equiv.symm_apply_apply]
    simp only [all,f]
    exact (inj i).extend_apply _ _ _
  refine ⟨z,pub,?_,(Panel.within_abs _).mpr ?_⟩
  · funext i a
    cases a with
    | inl u => exact atPos i u
    | inr a =>
      change value (J.project z) _ = _
      rw [pub,p]
  have cap (j) := (Panel.within_abs J.C.k (x := x)).mp
    (fun i ↦ (hx.1 i).trans (J.C.box i)) j
  intro v
  induction v using Fin.addCases with
  | left i =>
    change |J.project z i| ≤ _
    rw [pub,limit]
    exact (cap i).trans (by omega)
  | right v =>
    obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv (m := J.s) (n := J.slots D)).surjective v
    simp only [z,extra,Fin.append_right,Function.comp_apply,Equiv.symm_apply_apply]
    simp only [all,f]
    by_cases a : ∃ u, J.addr D j u = k
    · obtain ⟨u,rfl⟩ := a
      rw [(inj j).extend_apply]
      have bd := private_bound _ (y j) (h j) u
      have b : |y j (.inr 0)| ≤ J.C.k := by
        rw [p]
        cases J.p j 0 with
        | none => simp [value]
        | some w =>
          cases e : w.2 <;> simpa [value,atLit,act,e] using cap w.1
      have s : (D j).p ≤ ∑ i, (D i).p :=
        single_le_sum (f := fun i ↦ (D i).p) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
      rw [limit]
      rw [abs_le] at bd b ⊢
      omega
    rw [Function.extend_apply' _ _ _ a]
    simp

abbrev PlansFor := ∀ j, (J.T j).Blueprint
def networks (B : J.PlansFor) : J.Plans := fun i ↦ (B i).network
def Live := ∀ j, 0 < (J.T j).m

def standard (h : J.Live) (x : Fin J.n → ℤ) : J.Point :=
  (x,fun i ↦ (J.T i).best (h i) (J.key i x))

def answer (h : J.Live) (z : Fin (J.N D) → ℤ) := J.standard h (J.project z)

variable {J} (B : J.PlansFor)

theorem legal (z : Fin (J.N (J.networks B)) → ℤ) :
    holds (J.expanded (J.networks B)) z ↔
      Panel.within (J.limit (J.networks B)) z ∧ holds J.C (J.project z) ∧
        ∀ j, (B j).network.allowed (B j).network.shift (J.flux (J.networks B) z j) :=
  J.expanded_ok _ _ fun j ↦ (B j).correct.tension_loopless

theorem readKey {z : Fin (J.N (J.networks B)) → ℤ}
    (h : holds (J.expanded (J.networks B)) z) (i : Fin J.s) :
    Tables.Box (B i).l (B i).u (J.key i (J.project z)) ∧
      (B i).C (J.key i (J.project z)) - (B i).network.K ≤
        (B i).network.cost (J.flux (J.networks B) z i) := by
  exact (B i).correct.tension_cost.1 _ _
    ⟨((legal B z).mp h).2.2 i,J.height (J.networks B) z i,rfl,fun _ ↦ rfl⟩

theorem liftPoint (x : J.Point) (hx : J.feasible x) :
    ∃ z, holds (J.expanded (J.networks B)) z ∧ J.project z = x.1 ∧
      J.gain x + (∑ j, (B j).network.K) ≤ (J.panel (J.networks B)).profit ⬝ᵥ z := by
  have key (i) : Tables.Box (B i).l (B i).u (J.key i x.1) := by
    rw [← hx.2]
    exact (B i).given.costs.inBox (x.2 i)
  choose f hf price using fun i ↦ (B i).correct.tension_cost.2 _ (key i)
  choose y grad pin using fun i ↦ anchoring (B i).network (fun a ↦ value x.1 (J.p i a)) (f i) (hf i)
  have allow (i) : (B i).network.allowed (B i).network.shift ((B i).network.tension.gradient (y i)) :=
    (grad i).symm ▸ (hf i).1
  obtain ⟨z,p,e,b⟩ := J.realize (J.networks B) hx.1 y pin allow
  have g (i) : J.flux (J.networks B) z i = f i := by rw [flux,e]; exact grad i
  refine ⟨z,(legal B z).mpr ⟨b,p.symm ▸ hx.1,fun i ↦ (g i).symm ▸ (hf i).1⟩,p,?_⟩
  rw [expanded_pay,p,gain]
  have le : (∑ i, (J.networks B i).cost (J.flux (J.networks B) z i)) ≤
      (∑ i, (J.T i).c (x.2 i)) - ∑ i, (B i).network.K := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [g]
    change (B i).network.cost (f i) ≤ _
    rw [price,← hx.2]
    exact sub_le_sub ((B i).given.costs.lower (x.2 i)) le_rfl
  omega

theorem readPoint (live : J.Live) {z : Fin (J.N (J.networks B)) → ℤ}
    (h : holds (J.expanded (J.networks B)) z) :
    J.feasible (J.answer (J.networks B) live z) ∧
      (J.panel (J.networks B)).profit ⬝ᵥ z ≤
        J.gain (J.answer (J.networks B) live z) + ∑ j, (B j).network.K := by
  have opt (i) :
      (J.T i).q ((J.answer (J.networks B) live z).2 i) = J.key i (J.project z) ∧
      (J.T i).c ((J.answer (J.networks B) live z).2 i) - (B i).network.K ≤
        (B i).network.cost (J.flux (J.networks B) z i) := by
    obtain ⟨b,p⟩ := readKey B h i
    obtain ⟨j,e,v⟩ := (B i).given.costs.attains _ b
    obtain ⟨eq,le⟩ := (J.T i).best_spec (live i) _ j e
    exact ⟨eq,(sub_le_sub (le.trans_eq v) le_rfl).trans p⟩
  refine ⟨⟨((legal B z).mp h).2.1,fun i ↦ (opt i).1⟩,?_⟩
  have total := sum_le_sum (s := univ) fun i _ ↦ (opt i).2
  rw [sum_sub_distrib] at total
  rw [expanded_pay,gain]
  simp only [networks,answer,standard] at total ⊢
  omega

end Component

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
