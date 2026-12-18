import GroupOptimization.GroupConstrainedIP.SignedDecomposition
import GroupOptimization.Verifier.Trial
import GroupOptimization.Testing.Input

/-!
# Corollary B.2. Testing total unimodularity

A failed decomposition must have a polynomial charge as well. We first
construct a bounded trial on ternary matrices. It simulates the decomposition
for the time allowed on TU inputs, reads a candidate from the output tape,
and checks it independently. Correctness of the trial is only needed on
TU inputs. Soundness of the checks holds for every candidate.

The final section passes from the checked tableau to the signed tree of
Theorem 5.1, identifies the projection in Lemma 5.3, and accounts for all
calls in the literal-free integer program.

## Projection onto the original columns and the integer decision program
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine Polyhedra Matrix Circuits BinaryMatroids
open scoped Classical

section

variable {p n b k : ℕ} {A : Mat ℤ p n} {S : SignedTree (p+n) b k}

/-- On the original elements the joint solutions of the entire tree are exactly
the matched vectors. The identity block determines the first p coordinates. -/
private theorem testingTotalUnimodularity_aux_graph
    (h : ∀ z, realMat (tableau A) *ᵥ z = 0 ↔ S.Matched z)
    (z : Vec ℝ (p+n)) :
    S.Matched z ↔ ∀ i : Fin p,
      z (i.castAdd n) = -(realMat A *ᵥ fun j ↦ z (j.natAdd p)) i := by
  rw [← h, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [eq_neg_iff_add_eq_zero]
  simp [tableau, realMat, mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply, ite_mul]

/-- Use the final n coordinates as the basis in Lemma 5.3. The other block
is forced to be −A by evaluating the real projection on the unit vectors. -/
private theorem testingTotalUnimodularity_aux_project (V : S.Valid)
    (h : ∀ z, realMat (tableau A) *ᵥ z = 0 ↔ S.Matched z)
    (I : Set (Coordinates (p+n) k)) (e : Fin (p+n) ≃ I)
    (ee : ∀ i, (e i).val = Sum.inl i) :
    TotallyUnimodular A := by
  let J := Finset.univ.image fun j : Fin n ↦ e (j.natAdd p)
  let r : Fin n → J := fun j ↦ ⟨e (j.natAdd p),
    Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  have inj : Function.Injective r := by
    intro j l hj
    exact Fin.ext (Nat.add_left_cancel
      (congrArg Fin.val (e.injective (congrArg Subtype.val hj))))
  have sur : Function.Surjective r := by
    rintro ⟨a,ha⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨j,rfl⟩
  have left (i : Fin p) : e (i.castAdd n) ∈ Jᶜ := by
    apply Finset.mem_compl.mpr
    intro hi
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    have he : p + j.val = i.val := congrArg Fin.val (e.injective hj)
    omega
  let l : Fin p → ↥(Jᶜ) := fun i ↦ ⟨_,left i⟩
  have graph (y : I → ℝ) : jointImage S Finset.univ I y ↔
      ∀ i, y (l i).val = -(realMat A *ᵥ fun j ↦ y (r j).val) i := by
    change _ ↔ ∀ i : Fin p, (y ∘ e) (i.castAdd n) =
      -(realMat A *ᵥ fun j ↦ (y ∘ e) (j.natAdd p)) i
    rw [← testingTotalUnimodularity_aux_graph h]
    constructor
    · rintro ⟨x,hx,hy⟩
      refine ⟨fun j i ↦ x (.inr (j,i)), fun u ↦ ?_⟩
      obtain ⟨v,hv,ha,ht⟩ := hx u (Finset.mem_univ _)
      refine ⟨v,hv,fun a i hi ↦ (ha a i hi).trans ?_,fun j hj ↦ funext (ht j hj)⟩
      simpa only [ee, Function.comp_apply] using hy (e a)
    rintro ⟨q,hq⟩
    refine ⟨Sum.elim (y ∘ e) (fun t ↦ q t.1 t.2),fun u _ ↦ ?_,?_⟩
    · obtain ⟨v,hv,ha,ht⟩ := hq u
      exact ⟨v,hv,ha,fun j hj i ↦ congrFun (ht j hj) i⟩
    intro a
    obtain ⟨i,rfl⟩ := e.surjective a
    rw [ee]
    rfl
  have basis : ImageBasis S Finset.univ I J := by
    intro z
    let x : Vec ℝ n := z ∘ r
    let y := Fin.append (-(realMat A *ᵥ x)) x ∘ e.symm
    have yl (i) : y (l i).val = -(realMat A *ᵥ x) i := by simp [y,l]
    have yr (j) : y (r j).val = x j := by simp [y,r]
    refine ⟨y,⟨(graph y).mpr (fun i ↦ by simp only [yl,yr]),?_⟩,?_⟩
    · intro a
      obtain ⟨j,rfl⟩ := sur a
      exact yr j
    rintro w ⟨hw,hz⟩
    funext a
    obtain ⟨i,rfl⟩ := e.surjective a
    induction i using Fin.addCases with
    | left i =>
      change w (l i).val = y (l i).val
      rw [(graph w).mp hw i,yl]
      simp only [hz,x,Function.comp_def]
    | right j => exact (hz (r j)).trans (yr j).symm
  obtain ⟨_,_,_,_,joint⟩ := jointTUSystem
  have hi : I ⊆ scope S Finset.univ := fun a _ ↦ Traces.whole V a
  obtain ⟨_,_,_,_,_,_,P,⟨tu,_,real⟩,_⟩ :=
    (joint S V Finset.univ (Traces.fullSubtree S) I hi).2 J basis
  have block : (-P).submatrix l r = A := by
    ext i j
    obtain ⟨y,⟨hy,hz⟩,_⟩ := basis (Pi.single (r j) 1)
    have he := congrFun ((real y).mp hy) (l i)
    rw [show (fun a : J ↦ y a.val) = Pi.single (r j) 1 from funext hz,
      Matrix.mulVec_single_one] at he
    have hx : (fun a ↦ y (r a).val) = Pi.single j (1 : ℝ) := by
      funext a
      simp [hz,Pi.single_apply,inj.eq_iff]
    have hg := (graph y).mp hy i
    rw [hx,Matrix.mulVec_single_one,he] at hg
    change (P (l i) (r j) : ℝ) = -(A i j : ℝ) at hg
    change -P (l i) (r j) = A i j
    exact_mod_cast neg_eq_iff_eq_neg.mpr hg
  rw [← block]
  exact tu.submatrix l (Sum.inl ∘ r)

private theorem testingTotalUnimodularity_aux_sound (V : S.Valid)
    (h : ∀ z, realMat (tableau A) *ᵥ z = 0 ↔ S.Matched z) :
    TotallyUnimodular A :=
  testingTotalUnimodularity_aux_project V h (Set.range Sum.inl)
    (Equiv.ofInjective _ Sum.inl_injective) (fun _ ↦ rfl)

end

open private tableau_tu from GroupOptimization.Matroid.Sums
open Certificates

private theorem testingTotalUnimodularity_aux_zero {p n : ℕ} :
    TotallyUnimodular (0 : Mat ℤ p n) := by
  intro k f g _ _
  cases k with
  | zero => exact ⟨1, by simp⟩
  | succ k => exact ⟨0, by simp⟩

section

variable {Ω : Type} {E : Env Ω} {p n : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}

/-- After the bounded trial succeeds, form the tableau and call Theorem 5.1.
Read the root index and the length of the display array from its output. -/
private theorem testingTotalUnimodularity_aux_certify
    (hs : ∀ u, E.oracle u = silent) (hp : ∀ u, 0 < p u)
    (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hu : ∀ u, TotallyUnimodular (tableau (A u))) :
    ∃ q, Seed.Integral.Runs E.N E.pre (fun u ↦ .pair (Seed.seed true) (E.src u)) q
      (fun u ↦ .bit (decide (TotallyUnimodular (A u)))) := by
  obtain ⟨code,c,d,_,run⟩ := signedDecomposition
  have hc := ha.len.add hn
  have ht := Run.withIdentity (A := A) ha
  obtain ⟨_,aug⟩ := Seed.Integral.simulated ((hc.both ht).integer hs)
  choose b k tree t he _ htime hbits _ _ hv _ hreal using
    fun u ↦ run _ _ (tableau (A u)) (by have := hp u; omega) (hu u)
  have size := (ha.len.idx_time.add hc.idx_time).add (.const 2)
  have call : Seed.Integral.Runs E.N E.pre
      (fun u ↦ .pair (.idx (p u + n u)) (.integerMatrix (tableau (A u))))
      code (fun u ↦ (tree u).encode) :=
    ⟨t,he,(size.pow c).mono htime,((size.pow d).mono hbits).of_time⟩
  have ends := call.comp call.out.first
  have root := ends.comp ends.out.first
  have bags := call.comp call.out.second
  have count := bags.comp (bags.out.prim (b := fun u ↦ .idx (b u)) .len .len
    (fun _ ↦ rfl) (fun _ ↦ rfl))
  have data := root.pair count
  have yes (u) : decide ((tree u).tree.root.val < b u) =
      decide (TotallyUnimodular (A u)) := by
    simp [(tree u).tree.root.isLt,testingTotalUnimodularity_aux_sound (hv u) (hreal u)]
  exact ⟨_,aug.comp (data.comp (data.out.prim .lt .lt
    (fun u ↦ by simp only [WithLiterals.Prim.eval,yes u])
    (fun u ↦ by simp only [Prim.eval,yes u])))⟩

private theorem testingTotalUnimodularity_aux_nonzero
    (hs : ∀ u, E.oracle u = silent) (hp : ∀ u, 0 < p u)
    (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (guard : SP E (fun u ↦ .bit (decide (TotallyUnimodular (tableau (A u)))))) :
    ∃ q, Seed.Integral.Runs E.N E.pre (fun u ↦ .pair (Seed.seed true) (E.src u)) q
      (fun u ↦ .bit (decide (TotallyUnimodular (A u)))) := by
  obtain ⟨_,test⟩ := Seed.Integral.simulated (guard.integer hs)
  refine Seed.Integral.split (E := E) (C := fun u ↦ TotallyUnimodular (tableau (A u)))
    test ?_ ?_
  · have l := E.on_lift fun u ↦ TotallyUnimodular (tableau (A u))
    exact testingTotalUnimodularity_aux_certify (fun u ↦ hs u.1) (fun u ↦ hp u.1)
      (hn.pull l) (ha.pull l) (fun u ↦ u.2)
  let D := E.on fun u ↦ ¬ TotallyUnimodular (tableau (A u))
  refine Seed.Integral.simulated (E := D) (Run.integer ?_ (fun u ↦ hs u.1))
  exact (Run.no D).congr fun u ↦ by simp [mt tableau_tu u.2]

/-- A nonempty row array supplies the discrete unit. A nonzero entry then
supplies the rational unit by division, so no literals are necessary. -/
private theorem testingTotalUnimodularity_aux_rows
    (hs : ∀ u, E.oracle u = silent) (hp : ∀ u, 0 < p u)
    (src : E.src = fun u ↦ .pair (.idx (n u)) (.integerMatrix (A u)))
    (guard : SP (E.on fun u ↦ A u ≠ 0)
      (fun u ↦ .bit (decide (TotallyUnimodular (tableau (A u.1)))))) :
    Act E (fun u ↦ .bit (decide (TotallyUnimodular (A u)))) := by
  have input := Act.arg E src
  obtain ⟨_,mat⟩ := input.snd
  obtain ⟨_,same⟩ := input
  have pad := same.pair (mat.pair same)
  have start := pad.comp (Seed.Integral.start hp pad.out)
  have init := (start.comp start.out.first).pair same
  suffices ∃ q, Seed.Integral.Runs E.N E.pre (fun u ↦ .pair (Seed.seed false) (E.src u)) q
      (fun u ↦ .bit (decide (TotallyUnimodular (A u)))) by
    obtain ⟨_,h⟩ := this
    rw [src] at h
    exact ⟨_,init.comp h⟩
  have arg := Seed.Run.arg E
  rw [src] at arg
  obtain ⟨_,test⟩ := Seed.Integral.discrete hs
    (matrixIsZero (A := A) arg.fst arg.snd)
  refine Seed.Integral.split (E := E) (C := fun u ↦ A u = 0) test ?_ ?_
  · let D := E.on fun u ↦ A u = 0
    refine Seed.Integral.discrete (E := D) (fun u ↦ hs u.1) ?_
    exact (Seed.Run.yes D).congr fun u ↦ by simp [u.2,testingTotalUnimodularity_aux_zero]
  have l := Seed.liftOn E (fun u ↦ A u ≠ 0)
  obtain ⟨_,full⟩ := Seed.Integral.discrete (E := E.on fun u ↦ A u ≠ 0) (fun u ↦ hs u.1)
    (seedFromMatrix (A := fun u : {u // A u ≠ 0} ↦ A u.1)
      (arg.fst.pull l) (arg.snd.pull l) (fun u ↦ u.2))
  have h := Run.arg E
  rw [src] at h
  have j := E.on_lift (fun u ↦ A u ≠ 0)
  obtain ⟨_,result⟩ := testingTotalUnimodularity_aux_nonzero (E := E.on fun u ↦ A u ≠ 0)
    (A := fun u ↦ A u.1)
    (fun u ↦ hs u.1) (fun u ↦ hp u.1) (h.fst.pull j) (h.snd.pull j) guard
  exact ⟨_,full.comp result⟩

private theorem testingTotalUnimodularity_aux_decide
    (trial : ∀ {Ω : Type} {D : Env Ω} {r m : Ω → ℕ} {M : ∀ u, Mat ℤ (r u) (m u)},
      SP D (fun u ↦ .idx (m u)) → SP D (fun u ↦ .mat ((M u).map Int.cast)) →
        SP D (fun u ↦ .bit (decide (TotallyUnimodular (tableau (M u)))))) :
    Tests TotallyUnimodular := by
  let E := Testing.Integral.env
  let y := fun I : Testing.Integral ↦ Value.bit (decide (TotallyUnimodular I.A))
  have src : E.src = fun I ↦ .pair (.idx I.n) (.integerMatrix I.A) := rfl
  have act : Act E y := by
    refine (Act.arg E src).snd.len.byZero ?_ ?_
    · let D := E.on fun I ↦ I.p = 0
      have inD : D.src = fun I ↦ .pair (.idx I.1.n) (.integerMatrix I.1.A) := rfl
      have he (I : {I : Testing.Integral // I.p = 0}) : y I.1 = .bit true := by
        let : IsEmpty (Fin I.1.p) := ⟨fun i ↦ Nat.not_lt_zero i.val (i.isLt.trans_eq I.2)⟩
        simp [y]
      simp only [he]
      exact (Act.arg D inD).fst.bool true
    let D := E.on fun I ↦ I.p ≠ 0
    refine testingTotalUnimodularity_aux_rows (E := D) (A := fun I ↦ I.1.A)
      (fun _ ↦ rfl) (fun I ↦ Nat.pos_of_ne_zero I.2) rfl ?_
    have l := D.on_lift fun I ↦ I.1.A ≠ 0
    have arg : SP D (fun I ↦ .pair (.idx I.1.n) (.integerMatrix I.1.A)) := Run.arg D
    exact trial (D := D.on fun I ↦ I.1.A ≠ 0) (M := fun I ↦ I.1.1.A)
      (arg.fst.pull l) (arg.snd.pull l)
  obtain ⟨q,d,e,h⟩ := Act.finish (N := Testing.Integral.dim) (src := Testing.Integral.input)
    (h := Testing.Integral.words) (y := y)
    (accept := fun I out ↦ ∃ b, out = .bit b ∧ (b = true ↔ TotallyUnimodular I.A))
    act (fun _ ↦ ⟨_,rfl,decide_eq_true_iff⟩)
  exact ⟨q,d,e,fun {p n} A ↦ h ⟨p,n,A⟩⟩

end

/-- Corollary B.2 (Testing total unimodularity).
Decide total unimodularity of an explicit integral matrix in deterministic strongly polynomial
time. -/
theorem testingTotalUnimodularity : Tests TotallyUnimodular := by
  refine testingTotalUnimodularity_aux_decide ?_
  intro Ω D r m M hn ha
  refine (Run.recognizeTU (A := M) hn ha).iff fun u ↦ ?_
  refine ⟨tableau_tu,fun ht ↦ ?_⟩
  have h := ht.submatrix id (fun j : Fin (m u) ↦ j.natAdd (r u))
  have he : (tableau (M u)).submatrix id (fun j : Fin (m u) ↦ j.natAdd (r u)) = M u := by
    ext i j
    simp [tableau]
  exact he ▸ h

end GroupConstrainedIP

end GroupOptimization
