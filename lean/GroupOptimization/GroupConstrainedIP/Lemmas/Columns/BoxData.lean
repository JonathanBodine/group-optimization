import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Computing
import Challenges.GroupConstrainedIP.IntervalOptimization

noncomputable section
namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine

variable {p n : ℕ}

/-- Claim 15.B. Record a deleted-coordinate assignment, its row contribution and label. -/
structure Contribution (G : Type) (p j : ℕ) where
  witness : Vec ℤ j
  rows : Vec ℤ p
  label : G

/-- Claim 15.B. List the witness first, followed by the two components of its value. -/
def Contribution.output {j : ℕ} (L : Labelling.{0} j) (x : Contribution L.G p j) : Value :=
  .pair (.integerVector x.witness) (.pair (.integerVector x.rows) (.groupIndex L.e x.label))

/-- Claim 15.B. Each attainable pair of row contribution and label occurs exactly
once, with a cheapest witness in the box. -/
def ContributionList {j : ℕ} (L : Labelling.{0} j) (A : Mat ℤ p j) (c : Vec ℚ j)
    (l u : Vec ℤ j) (out : Value) :=
  ∃ xs : List (Contribution L.G p j),
    out = .ofList (Contribution.output L) xs ∧
    (xs.map fun x ↦ (x.rows, x.label)).Nodup ∧
    (∀ x ∈ xs, l ≤ x.witness ∧ x.witness ≤ u ∧
      x.rows = A *ᵥ x.witness ∧ x.label = evaluate L.γ x.witness) ∧
    ∀ y, l ≤ y → y ≤ u → ∃ x ∈ xs, x.rows = A *ᵥ y ∧ x.label = evaluate L.γ y ∧
      evaluate c x.witness ≤ evaluate c y

namespace Columns

abbrev Poly := MvPolynomial (Fin 2) ℤ

def bound (P : Poly) (p n : ℕ) := MvPolynomial.eval ![(p : ℤ), ↑n] P

structure Box (h : ℕ) (Φ : Poly) where
  p : ℕ
  n : ℕ
  j : ℕ
  width : ℕ
  L : Labelling.{0} j
  A : Mat ℤ p j
  c : Fractions j
  W : Window j
  cols : j ≤ n
  rank : (overQ A).rank ≤ h
  magnitude : ∀ i a, |A i a| ≤ bound Φ p n
  gap : ∀ i, W.hi i - W.lo i ≤ (width : ℤ)

namespace Box

variable {h : ℕ} {Φ : Poly} (I : Box h Φ)

def size := I.p + I.n + I.L.m + I.width

def src : Value :=
  .pair (.pair (.idx I.n) (.idx I.width)) (boxInput I.L I.c I.A (some ∘ I.W.lo) (some ∘ I.W.hi)
    (fun _ ↦ none) (fun _ ↦ none))

theorem mp : 0 < I.L.m := (I.L.e.symm 0).pos

theorem words : Time (@size h Φ) (fun I ↦ I.src.words) := by
  have hp : Time (@size h Φ) (fun I ↦ I.p) := Small.base.mono fun I ↦ by unfold size; omega
  have hn : Time (@size h Φ) (fun I ↦ I.n) := Small.base.mono fun I ↦ by unfold size; omega
  have hm : Time (@size h Φ) (fun I ↦ I.L.m) := Small.base.mono fun I ↦ by unfold size; omega
  have hw : Time (@size h Φ) (fun I ↦ I.width) := Small.base.mono fun I ↦ by unfold size; omega
  have hj : Time (@size h Φ) (fun I ↦ I.j) := hn.mono fun I ↦ I.cols
  have ve := fun (n : Box h Φ → ℕ) (ht : Time size n) ↦
    (ht.add ht).add (.const 1)
  have vec := ve _ hj
  have mat := ((hp.mul vec).add hp).add (.const 1)
  have ends := fun (n : Box h Φ → ℕ) (ht : Time size n) ↦
    ((ht.mul (.const 3)).add ht).add (.const 1)
  have pair := fun {x y : Box h Φ → ℕ} (a : Time size x) (b : Time size y) ↦
    (a.add b).add (.const 1)
  have cells := ((hm.mul hm).add hm).add (.const 1)
  have grid := ((hm.mul cells).add hm).add (.const 1)
  have labels := ((hj.mul hm).add hj).add (.const 1)
  have lab := pair grid (pair labels hm)
  have block := pair lab (pair mat (pair (ends _ hp) (pair (ends _ hp) (pair vec vec))))
  let indices := pair (hn.add (.const 1)) (hw.add (.const 1))
  refine (pair indices (pair block (pair (ends _ hj) (ends _ hj)))).mono fun I ↦ ?_
  have cell (g : I.L.G) : (Value.groupIndex I.L.e g).words ≤ I.L.m := (I.L.e.symm g).isLt
  have eq (m : ℕ) (f : Fin m → Option ℤ) : (Value.ends f).words = m * 3 + m + 1 := by
    simp [Value.ends,Value.words,Value.endpoint]
  have labelling : I.L.input.words ≤ I.L.m * (I.L.m * I.L.m + I.L.m + 1) + I.L.m + 1 +
      (I.j * I.L.m + I.j + 1 + I.L.m + 1) + 1 := by
    have array {n : ℕ} (f : Fin n → I.L.G) :
        (Value.labels I.L.e f).words ≤ n * I.L.m + n + 1 := by
      rw [Value.labels,Value.words]
      gcongr
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ cell (f i))
    rw [Labelling.input,Value.words,Value.words]
    refine Nat.add_le_add_right (Nat.add_le_add ?_
      (Nat.add_le_add_right (Nat.add_le_add (array _) (cell _)) _)) _
    rw [Value.fixedTable,Value.words]
    gcongr
    simpa only [Value.labels, Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ array (fun j ↦ I.L.e i + I.L.e j))
  have ma : (Value.integerMatrix I.A).words = I.p * (I.j + I.j + 1) + I.p + 1 :=
    Value.mat_words (overQ I.A)
  simp only [src,boxInput,rowInput,Value.fractions,Value.integerVector,Value.words,
    eq,ma,Value.rats_words]
  omega

def env : Env (Box h Φ) :=
  ⟨fun _ ↦ silent,size,src,fun I B ↦ I.src.width ≤ B,words,Small.budget fun _ _ h ↦ h⟩

theorem growth (P : Poly) : Time (@size h Φ) (fun I ↦ (bound P I.p I.n).natAbs) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [bound] using (Small.const (N := @size h Φ) (P := fun _ _ ↦ True) a.natAbs)
  | add p q hp hq =>
    refine (hp.add hq).mono fun I ↦ ?_
    simp only [bound,map_add]
    exact Int.natAbs_add_le ..
  | mul_X p i hp =>
    refine (hp.mul Small.base).mono fun I ↦ ?_
    simp only [bound,map_mul,MvPolynomial.eval_X,Int.natAbs_mul]
    apply Nat.mul_le_mul_left
    fin_cases i <;> simp [size] <;> omega

def radius (d : ℕ) := (I.size + 2)^d

def positions (d : ℕ) :=
  I.W.table (I.radius d) (Window.effect I.A I.L.γ) I.c.val

def entry (x : Vec ℤ I.j) : Contribution I.L.G I.p I.j :=
  ⟨x, I.A *ᵥ x, evaluate I.L.γ x⟩

def output (d : ℕ) := Value.list (Contribution.output I.L ∘ I.entry) (I.positions d)

theorem correct {d : ℕ} (hs : I.W.Short (I.radius d)) :
    ContributionList I.L I.A I.c.val I.W.lo I.W.hi (I.output d) := by
  obtain ⟨hn,hm,hc⟩ := Window.table_correct (Window.effect I.A I.L.γ) I.c.val hs
  refine ⟨(I.positions d).map I.entry, ?_,?_,?_,?_⟩
  · exact (Value.list_map (Contribution.output I.L) I.entry _).symm
  · rw [List.map_map]
    exact hn
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨fun i ↦ (hm y hy i).1,fun i ↦ (hm y hy i).2,rfl,rfl⟩
  · intro y hl hu
    obtain ⟨x,hx,hk,he⟩ := hc y (fun i ↦ ⟨hl i, hu i⟩)
    exact ⟨I.entry x,List.mem_map.mpr ⟨x,hx,rfl⟩, (Window.effect_eq ..).mp hk |>.1,
      (Window.effect_eq ..).mp hk |>.2,he⟩

end Box
end Columns
end GroupOptimization.GroupConstrainedIP
