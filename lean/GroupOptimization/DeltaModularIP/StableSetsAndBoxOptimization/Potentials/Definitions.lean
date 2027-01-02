import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.StableSets.TwoVariableSystemsHelpers

/-!
# Section 16. Potentials and balances with tables on signed graphs
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

/-- Theorem 16.1. The program sees the positions, traces and costs of options.
No label query is supplied. -/
def Potentials.systemInput (P : Potentials n m t) : Value :=
  .pair P.bounds.systemInput (.pair (.fractions P.cost) (.vec t fun j ↦
    .pair (placementInput (P.y j)) (.vec (P.C j).size fun i ↦
      .pair (.integerVector ((P.C j).entry i).q) (.rat ((P.C j).entry i).c))))

namespace potentialsWithTables_aux_data

open Finset

/-- The terminal indexed by i receives the signed value at i-1. -/
def potentialsWithTablesStrong_aux_value (y : Placement n)
    (x : Fin n → ℤ) (i : Fin 3) : ℤ :=
  match y (i-1) with
  | none => 0
  | some (v,a) => (a : ℤ) * x v

section Tension

variable {V E : Type} [Fintype E] (d : ArcEndpoints V E) (terminal : Fin 3 → V)
    (l u c : E → ℤ)

def potentialsWithTablesStrong_aux_fixed (y : Placement n) (x : Fin n → ℤ)
    (w : E → ℤ) : Prop :=
  l ≤ w ∧ w ≤ u ∧ ∃ η : V → ℤ, (∀ a, w a = η (d.head a) - η (d.tail a)) ∧
    ∀ i, η (terminal i) = potentialsWithTablesStrong_aux_value y x i

/-- A network with its terminals identified with the signed potentials
realizes the table minimum exactly, including the infeasible traces. -/
def potentialsWithTablesStrong_aux_realizes (C : TraceTable ℕ) (a : ℤ) :=
  ∀ {n : ℕ} (y : Placement n) (x : Fin n → ℤ),
    let fits := potentialsWithTablesStrong_aux_fixed d terminal l u y x
    (∀ w, fits w → trace y x ∈ C.domain ∧
      C.cheapest (trace y x) ≤ (↑((c ⬝ᵥ w + a : ℤ) : ℚ) : WithTop ℚ)) ∧
    (trace y x ∈ C.domain → ∃ w, fits w ∧
      C.cheapest (trace y x) = (↑((c ⬝ᵥ w + a : ℤ) : ℚ) : WithTop ℚ))

end Tension

section Driver

open GroupSFM GroupConstrainedIP.Certificates TrimodularIP.Program
open private by_parts from GroupOptimization.Minimization.Control

theorem potentialsWithTablesStrong_aux_placement (y : Placement n) :
    (placementInput y).words ≤ 3 * (n + 5) + 3 + 1 := by
  let enc : Fin n × ℤˣ → Value := fun a ↦ .pair (.idx a.1.val) (.bit (decide (a.2 = -1)))
  have bound (i : Fin 3) : (Value.list enc (y i).toList).words ≤ n + 5 := by
    apply (Value.list_words (w := n + 3) (fun a _ ↦ ?_)).trans
    · cases y i <;> simp
    simp only [enc,Value.words]
    omega
  have sum := sum_le_sum (s := univ) (fun i _ ↦ bound i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at sum
  exact Nat.add_le_add (Nat.add_le_add sum le_rfl) le_rfl

open GroupConstrainedIP.OrdinaryOptimization
open private optimizationWithoutLabel_aux_sum optimizationWithoutLabel_aux_arr
    optimizationWithoutLabel_aux_both optimizationWithoutLabel_aux_grid
  from GroupOptimization.GroupConstrainedIP.Lemmas.SplittingAndOptimization

local infixr:66 " ⊞ₒ " => optimizationWithoutLabel_aux_sum

/-- A branch of the substitution. There is a separate variable for every
network vertex, including each terminal. A unary or binary equation assigns
the terminal its signed value. In particular, repeated placements do not
create loops or coefficients of absolute value two. -/
structure potentialsWithTablesStrong_aux_install (P : Potentials n m t) where
  L : Fin t → SignedCycles.Network
  offset : Fin t → ℤ
  valid : ∀ j, (L j).Valid ((P.C j).size + 1)
  realizes : ∀ j, potentialsWithTablesStrong_aux_realizes (L j).D (L j).terminal
    (L j).lower (L j).upper (L j).cost (P.C j) (offset j)
  lo : Fin t → Triple
  hi : Fin t → Triple
  box : ∀ j ξ, ξ ∈ (P.C j).domain ↔ ξ ∈ W ∧ lo j ≤ ξ ∧ ξ ≤ hi j
  width : ∀ j i, hi j i - lo j i ≤ ((P.C j).size : ℤ)
  minAt : ∀ j i, ∃ ξ ∈ (P.C j).domain, ξ i = lo j i
  maxAt : ∀ j i, ∃ ξ ∈ (P.C j).domain, ξ i = hi j i
  S : Finset (Fin t)
  z : P.Solution

namespace potentialsWithTablesStrong_aux_install

variable {P : Potentials n m t} (D : potentialsWithTablesStrong_aux_install P)

abbrev V := n + ∑ j, (D.L j).n

abbrev Columns := Fin n ⊕ ((j : Fin t) × Fin (D.L j).n)

def col : D.Columns ≃ Fin D.V := Equiv.refl _ ⊞ₒ finSigmaFinEquiv

def e : Fin n ↪ Fin D.V :=
  ⟨fun i ↦ D.col (.inl i),fun _ _ h ↦ Sum.inl.inj (D.col.injective h)⟩

def placed (b : Option (Fin n × ℤˣ)) : Fin D.V → ℤ :=
  match b with
  | none => 0
  | some (v,s) => signedUnit (D.e v) s

section Encoding

variable {Ω : Type} {E : Env Ω} {t' : Ω → ℕ} {s : ∀ u, Fin (t' u) → ℕ}

/-- Compute the starting index of a network in an array of networks
of possibly different sizes. -/
private theorem potentialsWithTablesStrong_aux_startAt (lengths : SP E fun u ↦ .indices (s u)) {j : ∀ u, Fin (t' u)}
    (idx : SP E fun u ↦ .idx (j u).val) :
    SP E fun u ↦ .idx (∑ i : Fin (j u).val, s u (Fin.castLE (j u).isLt.le i)) := by
  refine idx.sumIdx fun F l k ↦ ?_
  exact (lengths.pull l).get (i := fun i ↦ Fin.castLE (j i.1).isLt.le i.2) k

theorem potentialsWithTablesStrong_aux_flatIndex (lengths : SP E fun u ↦ .indices (s u))
    {j : ∀ u, Fin (t' u)} {k : ∀ u, Fin (s u (j u))}
    (idx : SP E fun u ↦ .idx (j u).val) (pos : SP E fun u ↦ .idx (k u).val) :
    SP E fun u ↦ .idx (finSigmaFinEquiv (n := s u) ⟨j u,k u⟩).val :=
  ((potentialsWithTablesStrong_aux_startAt lengths idx).add pos).congr fun u ↦ by rw [finSigmaFinEquiv_apply]

theorem potentialsWithTablesStrong_aux_unflatten (lengths : SP E fun u ↦ .indices (s u))
    {i : ∀ u, Fin (∑ j, s u j)} (idx : SP E fun u ↦ .idx (i u).val) :
    let key := fun u ↦ (finSigmaFinEquiv (n := s u)).symm (i u)
    SP E (fun u ↦ .idx (key u).1.val) ∧ SP E (fun u ↦ .idx (key u).2.val) := by
  intro key
  let R := fun u j ↦ ∃ k : Fin (s u j), finSigmaFinEquiv (n := s u) ⟨j,k⟩ = i u
  have hit (u) : ∃ j, R u j := ⟨(key u).1,(key u).2,finSigmaFinEquiv.apply_symm_apply _⟩
  have index : SP E (fun u ↦ .idx (key u).1.val) := by
    refine (lengths.len.selectIndex (R := R) hit ?_).congr ?_
    · intro F l a
      have size := (lengths.pull l).get (i := Sigma.snd) a
      refine size.any (R := fun u k ↦ finSigmaFinEquiv (n := s u.1) ⟨u.2,k⟩ = i u.1) ?_
      intro G r b
      exact (potentialsWithTablesStrong_aux_flatIndex (lengths.pull (r.trans l)) (j := fun v ↦ v.1.2)
        (k := Sigma.snd) (a.pull r) b).eqFin (idx.pull (r.trans l))
    intro u
    obtain ⟨k,h⟩ := pick_spec (hit u)
    exact congrArg (fun a ↦ Value.idx a.1.val) (finSigmaFinEquiv.eq_symm_apply.mpr h)
  refine ⟨index,(idx.sub (potentialsWithTablesStrong_aux_startAt lengths index)).congr ?_⟩
  intro u
  have h : (i u).val = (∑ b : Fin (key u).1.val, s u (Fin.castLE (key u).1.2.le b)) +
      (key u).2.val := by
    rw [← finSigmaFinEquiv_apply (key u)]
    simp only [key,Equiv.apply_symm_apply]
  rw [h,Nat.add_sub_cancel_left]

variable {n' m' : Ω → ℕ} {A : ∀ u, Potentials (n' u) (m' u) (t' u)}
  {U : ∀ u, potentialsWithTablesStrong_aux_install (A u)}

/-- The computable data of the substitution. Unmarked tables carry
position zero, which is legal since the domains are nonempty. -/
structure Data (E : Env Ω) (U : ∀ u, potentialsWithTablesStrong_aux_install (A u)) : Prop where
  input : SP E fun u ↦ (A u).systemInput
  nets : SP E fun u ↦ .vec (t' u) fun j ↦ ((U u).L j).output
  chosen : SP E fun u ↦ .mask (U u).S
  pos : SP E fun u ↦ choices (U u).z.2

theorem Data.potentialsWithTablesStrong_aux_vertices (h : Data E U) :
    SP E fun u ↦ .indices (fun j ↦ ((U u).L j).n) := by
  refine h.nets.len.vec fun F l j ↦ ?_
  exact ((h.nets.pull l).get (i := Sigma.snd) j).fst

theorem Data.potentialsWithTablesStrong_aux_dimension (h : Data E U) : SP E fun u ↦ .idx (U u).V :=
  h.input.snd.fst.fst.len.add h.potentialsWithTablesStrong_aux_vertices.sumIdxArray

theorem potentialsWithTablesStrong_aux_subtract {x y : ∀ u, Fin (n' u) → ℤ}
    (hx : SP E fun u ↦ .integerVector (x u)) (hy : SP E fun u ↦ .integerVector (y u)) :
    SP E fun u ↦ .integerVector (x u - y u) := by
  refine hx.len.vector fun F l i ↦ ?_
  exact (((hx.pull l).entry i).subQ ((hy.pull l).entry i)).congr fun _ ↦ by simp

theorem potentialsWithTablesStrong_aux_unit {v : ∀ u, Fin (n' u)} {s : Ω → ℤˣ}
    (dim : SP E fun u ↦ .idx (n' u)) (idx : SP E fun u ↦ .idx (v u).val)
    (sign : SP E fun u ↦ .bit (decide (s u = -1))) :
    SP E fun u ↦ .integerVector (signedUnit (v u) (s u)) := by
  refine dim.vector fun F l i ↦ ?_
  have val := (sign.pull l).iteQ (Run.oneQ F).negQ (Run.oneQ F)
  refine ((i.eqFin (idx.pull l)).iteQ val (Run.zeroQ F)).congr fun u ↦ ?_
  rcases Int.units_eq_one_or (s u.1) with h|h <;> simp [signedUnit,h]

theorem potentialsWithTablesStrong_aux_pin (h : Data E U)
    {b : ∀ u, Option (Fin (n' u) × ℤˣ)}
    (data : SP E fun u ↦ .ofList (fun (v,ε) ↦ .pair (.idx v.val) (.bit (decide (ε = -1))))
      (b u).toList) :
    SP E fun u ↦ .integerVector ((U u).placed (b u)) := by
  refine (data.len.eq (Run.zero E)).branchOn ?_ ?_
  · intro F l
    refine (zeroProgram (h.potentialsWithTablesStrong_aux_dimension.pull l)).congr fun i ↦ ?_
    have e : b i.1 = none := by
      have he := i.2
      cases eq : b i.1 <;> simp_all only [Option.toList_none,Option.toList_some,List.length_nil,
        List.length_cons,zero_add,reduceCtorEq]
    rw [e]; rfl
  intro F l
  let k := fun i : {u // ¬ (b u).toList.length = 0} ↦
    (⟨0,Nat.pos_of_ne_zero i.2⟩ : Fin (b i.1).toList.length)
  let val := fun i ↦ (b i.val).toList.get (k i)
  have pin := (data.pull l).get (i := k) (Run.zero F)
  refine (potentialsWithTablesStrong_aux_unit (E := F)
    (n' := fun i ↦ (U i.val).V) (v := fun i ↦ (U i.val).e (val i).1)
    (s := fun i ↦ (val i).2) (h.potentialsWithTablesStrong_aux_dimension.pull l) pin.fst pin.snd).congr fun i ↦ ?_
  have e : b i.val = some (val i) := by
    have mem : val i ∈ (b i.val).toList := List.get_mem _ _
    simpa using mem
  rw [e]; rfl

end Encoding
end potentialsWithTablesStrong_aux_install
end Driver
end potentialsWithTables_aux_data
end GroupOptimization.DeltaModularIP.StableBox
end
