import GeneralDeltaIP.FlowGap.Branch

/-! # Using the scalar solver with a fixed ambient group -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {e : Fin g ≃ G}
  {Ω : Type} {src : Ω → Value} {E : Env Ω} {s n : Ω → ℕ} {a : Ω → G}
  {T : ∀ i, Fin (s i) → Menu G} {A : ∀ i, Fin (s i) → Path (n i)}
  {x y : ∀ i, Pick (T i)} {d : ∀ i, Fin (n i) → ℤ}
  {q : ∀ i, Quote (n i) (s i)} {J : Ω → Instance G}

def blank {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G) : Labelling.{0} 0 :=
  ⟨g,G,inferInstance,e,0,0⟩

theorem blankCode (e : Fin g ≃ G) (E : Env Ω) :
    SP E (fun _ ↦ (blank e).input) := by
  have table : SP E (fun _ ↦ .fixedTable (blank e).e) :=
    Run.fixedVector fun _ ↦ Run.fixedVector fun _ ↦ Run.const E _
  have labs : SP E (fun _ ↦ .labels (blank e).e (blank e).γ) :=
    Run.fixedVector fun _ ↦ Run.const E _
  exact table.both (labs.both (Run.const E _))

theorem scalar (glue : FlowGlue) (seed : Binary src (fun _ ↦ Seed.seed true))
    (path : Binary src (fun i ↦ paths (A i))) (menu : Binary src (fun i ↦ menus (T i) e))
    (dem : Binary src (fun i ↦ .integerVector (d i))) (ok : ∀ i, Valid (A i) (T i) r) :
    ∃ (yes : Ω → Prop) (x : ∀ i, Pick (T i)) (q : ∀ i, Quote (n i) (s i)),
      Binary src (fun i ↦ .pair (output (T i) (yes i) (x i)) (q i).encode) ∧
      ∀ i, (yes i → Quoted (A i) (T i) (d i) (x i) (q i)) ∧
        (∀ y, total (A i) (T i) y = d i → yes i) := by
  have lab := Binary.map seed seed fun D _ ↦ blankCode e D
  obtain ⟨b,v,z,out,h⟩ := glue r g (L := fun _ ↦ blank e) (A := A) (T := T) (d := d)
    (bitData_iff.mpr seed) (bitData_iff.mpr lab) (bitData_iff.mpr path)
    (bitData_iff.mpr menu) (bitData_iff.mpr dem) (fun _ ↦ le_rfl) ok
  exact ⟨b,v,z,bitData_iff.mp out,h⟩

theorem tilted_valid {n s : ℕ} {T : Fin s → Menu G} {A : Fin s → Path n} (x : Pick T)
    (v : Valid A T r) : Valid A (tilted T x) r := by
  refine ⟨v.nonempty,fun j ↦ tiltExchange _ _ _ (v.exchange j) ?_,
    v.separate,v.missing,v.packed⟩
  exact add_nonneg (spread_nn _ _) (by decide)

def batch {n s : ℕ} {T : Fin s → Menu G} (A : Fin s → Path n)
    (x y : Pick T) (q : Quote n s) (a : G) : Instance G :=
  ⟨n,s,A,tilted T x,y,q,a⟩

theorem live {n s : ℕ} {T : Fin s → Menu G} {A : Fin s → Path n} {x y : Pick T}
    {d : Fin n → ℤ} {q u : Quote n s} (a : G) (hx : Quoted A T d x u)
    (hy : Quoted A (tilted T x) d y q) :
    let K := batch (T := T) A x y q a
    Quoted K.A K.T (total K.A K.T K.x) K.x K.q ∧
      Separated K.A K.T (total K.A K.T K.x) K.x := by
  change Quoted A (tilted T x) (total A (tilted T x) y) y q ∧
    Separated A (tilted T x) (total A (tilted T x) y) y
  rw [hy.feasible]
  exact ⟨hy,(tiltSeparates A T d x y u q hx hy).1⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables
