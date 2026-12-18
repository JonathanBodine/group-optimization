import GroupOptimization.CongruencySubmodular.Lemmas.WalksAndPotentials
import GroupOptimization.Minimization.LayerProduct
import GroupOptimization.Minimization.HeightRay
import GroupOptimization.Minimization.Functional
import GroupOptimization.Minimization.Pinned

/-!
# Optimization over anchored potentials

Paper I, §5 and Appendix B. Solve the independent m−1 layer problem and
test for a negative layer by a single ordinary minimization of the charge.
When all charges are nonnegative the optimum of the product problem is
the exact optimum of the Lovász extension. Otherwise a negative layer
supplies a ray, provided first that a feasible potential exists.
-/

namespace GroupOptimization.GroupSFM.Height

inductive Status (n : ℕ) where
  | infeasible
  | optimal (z : Fin n → ℤ) (v : ℚ)
  | unbounded (z d : Fin n → ℤ)

section
variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
variable (A : List (Fin n × Fin n)) (o : Fin n) (f : Finset (Fin n) → ℚ)
variable (g : Fin n → G) (r : G)

/-- In both feasible cases supply an integral potential of range at most m−1.
For unboundedness also supply an integral improving ray. -/
def Correct : Status n → Prop
  | .infeasible => ∀ z, ¬ Feasible A o g r z
  | .optimal z v => Feasible A o g r z ∧ Span z (Fintype.card G - 1) ∧
      extension f z = v ∧ ∀ w, Feasible A o g r w → extension f z ≤ extension f w
  | .unbounded z d => Feasible A o g r z ∧ Span z (Fintype.card G - 1) ∧
      Ray A o g r f z d ∧ Unbounded A o g r f

/-- One ordinary minimization detects negative layers on the whole domain. -/
noncomputable def single :=
  explicit (List.finRange n) (domain A) (charge o f) (Schrijver.solve n) (∅, ∅)

theorem single_correct (hf : SubmodularOn (domain A).family f) :
    OptimalReply (domain A).family (charge o f) (single A o f) := by
  have hp := pinned_correct ((charge_submodular o hf).restrict ∅ ∅)
  have he : pin (domain A).family ∅ ∅ = (domain A).family := by ext; simp
  rw [he] at hp
  exact hp

variable [DecidableEq G]

noncomputable def many (k : ℕ) :=
  optimize (List.finRange (k*n)) (domain (copies k A)) (price k o f) (Schrijver.solve (k*n))
    (depth G) (copyLabels k o g) r

theorem many_correct (k : ℕ) (hf : SubmodularOn (domain A).family f) :
    OptimalReply (product k A o g r) (price k o f) (many A o f g r k) :=
  (explicit_all_labels (vs := List.finRange (k*n)) (fun _ ↦ by simp)
    (List.nodup_finRange _) (price_submodular k o hf) (Schrijver.correct _)
    (copyLabels k o g)).2.2.2.2 r

def decode (m : ℕ) (a : Reply (Fin ((m-1)*n)) ℚ) (b : Reply (Fin n) ℚ) : Status n :=
  let z := project (m-1) o (a.getD (∅, 0)).1
  let u := b.getD (∅, 0)
  if a.isSome then
    if u.2 < 0 then .unbounded z (m • layer o u.1) else .optimal z (a.getD (∅, 0)).2
  else .infeasible

end

open Finset CongruencySubmodular

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {A : List (Fin n × Fin n)} {o : Fin n} {f : Finset (Fin n) → ℚ}
variable {g : Fin n → G} {r : G}

theorem decodeWalk (hA : A.Nodup) (hf : SubmodularOn (domain A).family f) (h0 : f ∅ = 0)
    {a : Reply (Fin ((Fintype.card G - 1)*n)) ℚ} {b : Reply (Fin n) ℚ}
    (ha : OptimalReply (product (Fintype.card G - 1) A o g r) (price (Fintype.card G - 1) o f) a)
    (hb : OptimalReply (domain A).family (charge o f) b) :
    Correct A o f g r (decode o (Fintype.card G) a b) := by
  let k := Fintype.card G - 1
  have family : (Potentials.domain A hA).family = (domain A).family := by
    ext X
    rw [mem_domain]
    simp [Potentials.domain,Description.family]
  obtain ⟨forward,backward⟩ := walksAndPotentials G n A hA o f (family.symm ▸ hf) h0 g r
  rw [family] at forward backward
  have competitor (z) (hz : Feasible A o g r z) :
      ∃ Y ∈ product k A o g r, Nonnegative A o f → price k o f Y ≤ extension f z := by
    obtain ⟨⟨mem,lab⟩,cost⟩ := forward z ⟨hz.anchor,hz.respects,hz.label⟩
    let l := Potentials.levelSets o z
    have sums {D : Type} [AddCommMonoid D] (w : Finset (Fin n) → D) :
        (l.map w).sum = ∑ i, w (l.get i) := by
      rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
    obtain ⟨x,hx,hr,hc⟩ := padWalk (o := o) (g := g) (r := r) (A := A) l.get
      (fun i ↦ mem _ (l.get_mem i)) ((sums (fun X ↦ total g (layer o X))).symm.trans lab) h0
    refine ⟨stack x, mem_fiber.mpr ⟨?_, ?_⟩, fun hn ↦ ?_⟩
    · rw [mem_copies, slice_stack]
      exact hx
    · rw [← total_project, project, slice_stack]
      exact hr
    · rw [price, slice_stack]
      exact (hc hn).trans_eq ((sums (charge o f)).symm.trans cost)
  rcases a with _ | ⟨Y, v⟩
  · intro z hz
    obtain ⟨W, hw, _⟩ := competitor z hz
    rw [show product k A o g r = ∅ from ha] at hw
    exact Finset.notMem_empty _ hw
  rcases b with _ | ⟨X, u⟩
  · have h := empty_mem A
    rw [show (domain A).family = ∅ from hb] at h
    exact (Finset.notMem_empty _ h).elim
  have hy := ha.1.1
  let l := List.ofFn (slice Y)
  have sums {D : Type} [AddCommMonoid D] (w : Finset (Fin n) → D) :
      (l.map w).sum = ∑ i, w (slice Y i) := by
    rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn]
  have walk : Potentials.Walk (domain A).family o g r l := by
    constructor
    · intro X hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact mem_copies.mp (mem_fiber.mp hy).1 i
    · have gain := (total_project _ o g Y).trans (mem_fiber.mp hy).2
      rw [project,realize,map_sum] at gain
      exact (sums (fun X ↦ total g (layer o X))).trans gain
  obtain ⟨hfeas,hcost⟩ := backward l walk
  have eq : (l.map (Potentials.layer o)).sum = project k o Y := sums (layer o)
  rw [eq] at hfeas hcost
  have hz : Feasible A o g r (project k o Y) := ⟨hfeas.2.1,hfeas.1,hfeas.2.2⟩
  have hs := project_span k o Y
  simp only [decode, Option.isSome_some, Option.getD_some, ↓reduceIte]
  by_cases hn : u < 0
  · rw [ite_eq_left hn]
    have hray := hz.ray hf h0 hb.1.1 (hb.2.symm.trans_lt hn)
    exact ⟨hz, hs, hray, hray.unbounded⟩
  rw [ite_eq_right hn]
  have hnon : Nonnegative A o f :=
    fun Z hZ ↦ ((le_of_not_gt hn).trans_eq hb.2).trans (hb.1.2 _ hZ)
  have hle (z) (h : Feasible A o g r z) : v ≤ extension f z := by
    obtain ⟨U, hu, hc⟩ := competitor z h
    exact ha.2.trans_le ((ha.1.2 U hu).trans (hc hnon))
  have hu : extension f (project k o Y) ≤ v :=
    hcost.trans_eq ((sums (charge o f)).trans ha.2.symm)
  exact ⟨hz, hs, le_antisymm hu (hle _ hz), fun w hw ↦ hu.trans (hle _ hw)⟩

end GroupOptimization.GroupSFM.Height
