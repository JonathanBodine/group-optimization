import GroupOptimization.GroupConstrainedIP.Lemmas.CircuitImages
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassRun

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

/-- Lemma 11.1. The coordinate labels of H give a surjection ψ with kernel B ker Π,
so H represents the quotient ℤⁿ / B ker Π. The target tests both integrality of
B⁻¹z and its label. Here Π and ψ are evaluation with the labels of L and H. -/
def QuotientLabelling {n : ℕ} (L : Labelling.{0} n) (B : Mat ℤ n n) (H : Labelling.{0} n) :=
  H.m = B.det.natAbs * Set.ncard (Set.range (evaluate L.γ)) ∧
  Function.Surjective (evaluate H.γ) ∧
  (∀ z, evaluate H.γ z = 0 ↔ ∃ x, B *ᵥ x = z ∧ evaluate L.γ x = 0) ∧
  (∀ z, evaluate H.γ z = H.r ↔ ∃ x, B *ᵥ x = z ∧ evaluate L.γ x = L.r)

/-- Lemma 11.1. Reject an unattainable target or return the numbered quotient group,
including its addition table, the coordinate labels of ψ and the target. -/
def QuotientReply {n : ℕ} (L : Labelling.{0} n) (B : Mat ℤ n n) (out : Value) :=
  (out = noResult ∧ ¬ ∃ x, evaluate L.γ x = L.r) ∨
  ∃ H : Labelling.{0} n, out = withResult H.input ∧ QuotientLabelling L B H

/-- The construction in Lemma 11.1 even has absolute degrees when both the determinant
bound and the group order are counted in the size. -/
theorem integralityAndLabelWithIndex :
    ∃ (q : ICode) (a e : ℕ), ∀ (D n : ℕ) (L : Labelling.{0} n) (B : Mat ℤ n n),
      B.det ≠ 0 → B.det.natAbs ≤ D →
      let input := Value.pair (.pair L.input (.integerMatrix B)) (.idx D)
      Runs q a e (n+L.m+D) input (QuotientReply L B) := by
  obtain ⟨q,t,he,ht,e,hb⟩ := Classes.assembled
  obtain ⟨a,ha⟩ := ht.bound
  refine ⟨q,a,e,?_⟩
  intro D n L B h1 h2
  let I : Classes := ⟨D,n,L,B,h1,h2⟩
  refine ⟨t I,I.output,he I,(Seed.Integral.noCalls (he I)).1,?_,?_,I.correct⟩
  · rw [one_mul]; exact ha I
  · rw [one_mul]; exact hb I I.src.width le_rfl

/-- Construct the fixed index from the nonempty group table, then run the
quotient construction with its indexed input. -/
private theorem integralityAndLabel_aux_fixed (D : ℕ) :
    ∃ (q : ICode) (d e : ℕ), ∀ i : {I : Classes // I.D = D},
      Runs q d e (i.val.n + i.val.L.m) (.pair i.val.L.input (.integerMatrix i.val.B))
        (QuotientReply i.val.L i.val.B) := by
  let Ω := {I : Classes // I.D = D}
  let N (i : Ω) := i.val.n + i.val.L.m
  let src (i : Ω) := Value.pair i.val.L.input (.integerMatrix i.val.B)
  have size : Time N (fun i ↦ i.val.size) :=
    (Small.base.add (.const D)).mono fun i ↦ Nat.add_le_add_left i.property.le _
  obtain ⟨k, hk⟩ := Classes.words.bound
  have words : Time N (fun i ↦ (src i).words) := by
    refine ((size.add (.const 2)).pow k).mono fun i ↦ le_trans ?_ (hk i.val)
    exact (Nat.le_add_right (src i).words _).trans (Nat.le_succ _)
  let E := Certificates.make N src words
  have arg : Certificates.Act E src := Certificates.Act.arg _ rfl
  obtain ⟨_, table⟩ := arg.fst.fst
  obtain ⟨_, same⟩ := arg
  have pad := same.pair (table.pair same)
  have init := pad.comp (Seed.Integral.start (fun i ↦ (i.val.L.e.symm 0).pos) pad.out)
  have indexed : Seed.SP E (fun i ↦ i.val.src) :=
    ((Seed.Run.arg E).both (Seed.Run.const E D)).congr fun i ↦ by
      unfold Classes.src
      rw [i.property]
      rfl
  obtain ⟨_, build⟩ := Seed.Integral.discrete (fun _ ↦ rfl) indexed
  have prep := ((init.comp init.out.first).pair same).comp build
  obtain ⟨q, t, he, ht, e, hb⟩ := Classes.assembled
  obtain ⟨d, hd⟩ := ht.bound
  have solve : Seed.Integral.Runs N E.pre (fun i ↦ i.val.src) q (fun i ↦ i.val.output) :=
    ⟨fun i ↦ t i.val, fun i ↦ he i.val,
      ((size.add (.const 2)).pow d).mono fun i ↦ hd i.val,
      (((size.of_time.add prep.out.2).add (.const 2)).pow e).mono fun i ↦
        hb i.val i.val.src.width le_rfl⟩
  have run : Certificates.Act E (fun i ↦ i.val.output) := ⟨_, prep.comp solve⟩
  exact Certificates.Act.finish (N := N) (src := src) (h := words) run fun i ↦ i.val.correct

/-- Lemma 11.1 (Integrality and label in one group).
For every nonsingular B the first conjunct asserts that the target is unattainable
or the mathematical quotient of order |det B| · |im Π| exists with its map and target.
It makes no assertion about the cost of enumerating a table.

For each fixed determinant bound D, a program reads just B and the numbered group
with labels and target. For |det B| ≤ D it constructs the table in strongly polynomial
time for fixed G. A further uniform program reads D as an index and counts it in
the size. Both programs use degrees computable from the group order. Neither
guarantees an answer if |det B| > D. -/
theorem integralityAndLabel :
    (∀ (n : ℕ) (L : Labelling.{0} n) (B : Mat ℤ n n), B.det ≠ 0 →
      (¬ ∃ x, evaluate L.γ x = L.r) ∨ ∃ H, QuotientLabelling L B H) ∧
    (∀ D : ℕ, ∃ (q : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ (n : ℕ) (L : Labelling.{0} n) (B : Mat ℤ n n),
        (L.G ≃+ G) → B.det ≠ 0 → B.det.natAbs ≤ D →
        let input := Value.pair L.input (.integerMatrix B)
        Runs q (d L.m) (e L.m) (n + L.m) input (QuotientReply L B) C) ∧
    (∃ (q : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ (D n : ℕ) (L : Labelling.{0} n) (B : Mat ℤ n n),
        (L.G ≃+ G) → B.det ≠ 0 → B.det.natAbs ≤ D →
        let input := Value.pair (.pair L.input (.integerMatrix B)) (.idx D)
        Runs q (d L.m) (e L.m) (n + L.m + D) input (QuotientReply L B) C) := by
  refine ⟨fun n L B h ↦ ?_, ?_, ?_⟩
  · exact (Classes.correct ⟨_, n, L, B, h, le_rfl⟩).imp And.right
      (fun ⟨H, _, hH⟩ ↦ ⟨H, hH⟩)
  · intro D
    obtain ⟨q, a, e, hq⟩ := integralityAndLabel_aux_fixed D
    refine ⟨q, fun _ ↦ a, fun _ ↦ e, .const a, .const e, fun _ _ _ ↦ ⟨1, ?_⟩⟩
    exact fun n L B _ h₁ h₂ ↦ hq ⟨⟨D, n, L, B, h₁, h₂⟩, rfl⟩
  · obtain ⟨q,a,e,hq⟩ := integralityAndLabelWithIndex
    exact ⟨q, fun _ ↦ a, fun _ ↦ e, .const a, .const e, fun _ _ _ ↦ ⟨1, fun D n L B _ ↦ hq D n L B⟩⟩

/-- Lemma 11.2. A working vertex minimizes c over the relaxation. When there is a
labelled integer point, some labelled minimizer satisfies (11.1) at this vertex. -/
def WorkingVertex (I : StrictIP.Data) (Δ : ℕ) (c : Vec ℚ I.n) (v : Fractions I.n) :=
  Vertex I.A (intVec ℚ I.b) v.val ∧
  (∀ y, Circuits.realMat I.A *ᵥ y ≤ intVec ℝ I.b →
    ratVec ℝ c ⬝ᵥ ratVec ℝ v.val ≤ ratVec ℝ c ⬝ᵥ y) ∧
  ((∃ x, I.problem.Feasible x) → ∃ x, I.problem.Feasible x ∧
    (∀ y, I.problem.Feasible y → evaluate c x ≤ evaluate c y) ∧
    ∀ i, |(overQ I.A *ᵥ (intVec ℚ x - v.val)) i| ≤ (((I.n + I.L.m - 1) * Δ : ℕ) : ℚ))

/-- Lemma 11.2 (Proximity in the column space). Preprocessing returns the LP status, a ray if
needed and a working vertex x* when feasible. If the integer problem is feasible, some
labelled working optimum x satisfies ‖Ax − Ax*‖∞ ≤ (n + |G| − 1)Δ as in (11.1). -/
theorem proximityInColumnSpace :
    ∀ Δ : ℕ, 1 ≤ Δ → ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ I : StrictIP.Data, (I.L.G ≃+ G) → (overQ I.A).rank = I.n →
        RankMinors I.A Δ → Runs q d e I.size I.input fun out ↦
          let F := fun y ↦ Circuits.realMat I.A *ᵥ y ≤ intVec ℝ I.b
          ∃ a : LinearReply I.n, a.Correct F I.c.val I.L.γ ∧
            -- The first field always contains the LP status and its certificate.
            ((out = .pair a.encode (.bit false) ∧ a = .infeasible) ∨
             ∃ v : Fractions I.n, out = .pair a.encode (.fractions v) ∧
               WorkingVertex I Δ (a.workingCost I.c.val) v) := by
  intro Δ _
  obtain ⟨q,d,e,h⟩ := Certificates.Rows.run
  refine ⟨q,fun G _ _ ↦ ⟨d,e,?_⟩⟩
  intro I _ hr hΔ
  obtain ⟨t,z,he,hc,ht,hb,a,ha,post⟩ := h I
  refine ⟨t,z,he,hc,ht,hb,a,ha,?_⟩
  rcases post with h | ⟨v,out,vert,hv,hmin⟩
  · exact .inl h
  exact .inr ⟨v,out,vert hr,hmin,Certificates.close I hr hΔ hv hmin⟩

end GroupOptimization.GroupConstrainedIP
