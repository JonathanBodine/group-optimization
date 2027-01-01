import GeneralDeltaIP.AstraTree.Panel
import GeneralDeltaIP.AstraTree.Digits

/-! # Leaf queries, one per vector of readings and target label -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Box

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Paper.S1 Paper.S6.Slice Binary GroupConstrainedIP.Certificates TrimodularIP.Program

variable {J : Box} {S : J.Side}

variable {D k W g : ℕ}

abbrev alphabet (n D W : ℕ) := 1 + n*D*W

namespace Panel

variable (F : J.Panel S D)

abbrev trials (J : Box) (D k W : ℕ) := (alphabet J.N D W)^k * J.I.L.m
abbrev Index (J : Box) (D k W : ℕ) := Fin (trials J D k W)

def target (j : Index J D k W) :=
  J.I.L.e (finProdFinEquiv.symm j).2

def rhs (h : J.Leaf S D k) (j : Index J D k W) : Vec ℤ (J.dim S) :=
  lower F.A (pad S J.l) (pad S J.u) +
    prefixDigits (b := alphabet J.N D W) h.2 (finProdFinEquiv.symm j).1

def labels (j : Index J D k W) := {J.I.L with r := target j}

abbrev query (h : J.Leaf S D k) (j : Index J D k W) : Center.Data :=
  ⟨_,J.N,labels j,⟨F.matrix,Fin.append (eqns (J.face S)).sys.b (F.rhs h j),
    fun i ↦ some (pad S J.l i), fun i ↦ some (pad S J.u i)⟩,
    GroupConstrainedIP.Certificates.whole (-J.I.c)⟩

theorem ready (h : J.Leaf S D k) (j : Index J D k W) (hg : J.I.L.m ≤ g) :
    Ready D g (F.query h j) := ⟨F.independent,F.bounded h,hg⟩

theorem querySize (h : J.Leaf S D k) (j : Index J D k W) :
    (F.query h j).size ≤ (J.N + k + J.N) + J.I.L.m :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.sub_le ..) h.2) le_rfl) le_rfl

def fits (h : J.Leaf S D k) (j : Index J D k W) (x : J.X) :=
  J.fits S x ∧ F.A *ᵥ x = F.rhs h j ∧ J.tag x = target j

theorem fit (h : J.Leaf S D k) (j : Index J D k W) (x : J.X) :
    (F.query h j).problem.Feasible x ↔ F.fits h j x := by
  have t : Within (fun i ↦ some (pad S J.l i)) (fun i ↦ some (pad S J.u i)) x ↔
      pad S J.l ≤ x ∧ x ≤ pad S J.u := by simp [Within,Pi.le_def]
  change ((F.matrix *ᵥ x = Fin.append (eqns (J.face S)).sys.b (F.rhs h j) ∧
    Within (fun i ↦ some (pad S J.l i)) (fun i ↦ some (pad S J.u i)) x) ∧ J.tag x = target j) ↔ _
  rw [matrix,stacked,← in_face,t]
  constructor
  · rintro ⟨⟨⟨a,r⟩,l,u⟩,g⟩
    exact ⟨⟨a,fun i hi ↦ by simpa [hi] using And.intro (l i) (u i)⟩,r,g⟩
  rintro ⟨p,r,g⟩
  exact ⟨⟨⟨p.1,r⟩,within_pad p⟩,g⟩

theorem tag_eq {x y : J.X} {h : J.Leaf S D k} {j : Index J D k W}
    (p : F.fits h j x) (q : F.fits h j y) : J.key x y :=
  ⟨(detects_eq F.detects p.1.1 q.1.1).mpr (p.2.1.trans q.2.1.symm),p.2.2.trans q.2.2.symm⟩

theorem covered (h : J.Leaf S D k) (w : Width S J.l J.u W) (x) (hx : J.fits S x) :
    ∃ j : Index J D k W, F.fits h j x := by
  obtain ⟨z,hz⟩ := in_range hx w F.size
  obtain ⟨i,t⟩ := completeDigits h.2 (by omega) z
  let j : Index J D k W := finProdFinEquiv (i,J.I.L.e.symm (J.tag x))
  refine ⟨j,hx,?_,by simp [target,j]⟩
  ext v
  simp [rhs,hz,j,t]

theorem finite (h : J.Leaf S D k) (j : Index J D k W) {z}
    (hz : (F.query h j).problem.Correct z) :
    z = Answer.infeasible ∨ ∃ x, z = .optimal x := by
  cases z with
  | infeasible => exact Or.inl rfl
  | optimal x => exact Or.inr ⟨x,rfl⟩
  | unbounded x d =>
    have r := hz.2.1.1.2
    have t : d = 0 := funext fun i ↦ le_antisymm (r.2 i _ rfl) (r.1 i _ rfl)
    have p : evaluate (F.query h j).c.val d < 0 := hz.2.2
    simp [t,evaluate] at p

def out {n : ℕ} : Answer n → Vec ℤ n
  | .optimal x => x
  | _ => 0

def pool (ys : Index J D k W → Answer J.N) : J.Pool :=
  ⟨_,fun i ↦ ⟨out (ys i),target i⟩, fun i ↦ ys i ≠ .infeasible⟩

variable {F}
theorem right {h : J.Leaf S D k} {j : Index J D k W} {z}
    (hz : (F.query h j).problem.Correct z) (yes : z ≠ .infeasible) :
    F.fits h j (out z) := by
  obtain ⟨x,rfl⟩ := (F.finite h j hz).resolve_left yes
  exact (F.fit h j x).mp hz.1

theorem sound (h : J.Leaf S D k) (w : Width S J.l J.u W)
    {ys : Index J D k W → Answer J.N} (ok : ∀ i, (F.query h i).problem.Correct (ys i)) :
    (pool ys).Sound (J.fits S) := by
  refine ⟨fun i t ↦ (right (ok i) t).1,fun i t ↦ (right (ok i) t).2.2.symm, fun x hx ↦ ?_⟩
  obtain ⟨i,p⟩ := F.covered h w x hx
  have a := (F.fit h i x).mpr p
  have o := ok i
  have live : ys i ≠ .infeasible := by intro e; rw [e] at o; exact o _ a
  refine ⟨i,live,F.tag_eq p (right o live),?_⟩
  obtain ⟨y,e⟩ := (F.finite h i o).resolve_left live
  rw [e] at o
  change J.price x ≤ J.price (out (ys i))
  rw [e]
  have t : evaluate (F.query h i).c.val y ≤ evaluate (F.query h i).c.val x := o.2 _ a
  change evaluate (GroupConstrainedIP.Certificates.whole (-J.I.c)).val y ≤
    evaluate (GroupConstrainedIP.Certificates.whole (-J.I.c)).val x at t
  rw [RawBox.price,RawBox.price,neg_le_neg_iff,Int.cast_le] at t
  exact t

end Panel

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Box
