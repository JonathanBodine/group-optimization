import GeneralDeltaIP.Paper3.WallProgramCells

/-! # Polynomial size of the explicit path-list presentation -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


open Grid Interior Subdivision

namespace Input

variable {G : Host} {n r h : ℕ}

open GroupConstrainedIP.Certificates TrimodularIP.Program

theorem offset {I : Type} {d : I → ℕ} (e : Fin n ≃ Subdivision.Steps d) (j : Fin n) :
    d (e j).1 < n := by
  let f := fun k : Fin (d (e j).1+1) ↦ e.symm ⟨(e j).1,k⟩
  have inj : Injective f := by
    intro x y eq
    have he := e.symm.injective eq
    simpa using he
  have h := Fintype.card_le_of_injective f inj
  simpa using h

theorem bounds (P : Chart G r n) (j : Fin n) :
    let x := P.list.rows j
    x.pos ≤ x.last ∧ x.last < n ∧
    x.start.1 ≤ 2*r ∧ x.start.2 ≤ 2*r ∧ x.stop.1 ≤ 2*r ∧ x.stop.2 ≤ 2*r := by
  cases P with
  | wall M e =>
    simp only [Chart.list,records,Function.comp_apply,coords]
    exact ⟨Nat.le_of_lt_succ (e j).2.isLt,offset e j,by omega,by omega,by omega,by omega⟩
  | grid M e =>
    simp only [Chart.list,records,coords]
    exact ⟨Nat.le_of_lt_succ (e j).2.isLt,offset e j,by omega,by omega,by omega,by omega⟩

theorem rowSize (P : Chart G r n) (j : Fin n) :
    (P.list.rows j).data.words ≤ 10*(G.v+n+r)+20 := by
  obtain ⟨p,q,a,b,c,d⟩ := bounds P j
  simp only [Row.data,Value.words]
  omega

theorem indicesSize {m : ℕ} (f : Fin n → Fin m) :
    (indices f).words ≤ n*m+n+1 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (f := fun i ↦ (f i).val+1)
    (g := fun _ ↦ m) fun i _ ↦ (f i).isLt
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  simp only [indices,Value.words]
  omega

structure Instance (D B : ℕ) where
  G : Host
  n : ℕ
  r : ℕ
  h : ℕ
  P : Chart G r n
  H : Matrix (Fin h) (Fin G.N) ℤ
  fit : factor D B * G.t ≤ r
  cap : Cap.rho (Cap.rowSpace H) ≤ D
  near : Binary.distance (copies (Saturation.modTwo (Cap.rowSpace H)) P.list.f) P.space ≤ B

namespace Instance
variable {D B : ℕ}

def cost (i : Instance D B) := i.G.N + i.G.v + i.h + i.n + i.r
def data (i : Instance D B) := src i.P i.H
def post (i : Instance D B) := answer i.P i.H

theorem words : Time (cost (D := D) (B := B)) (fun i ↦ i.data.words) := by
  let s := cost (D := D) (B := B)
  have N : Time s (fun i ↦ i.G.N) := Small.base.mono fun i ↦ by unfold s cost; omega
  have v : Time s (fun i ↦ i.G.v) := Small.base.mono fun i ↦ by unfold s cost; omega
  have h : Time s (fun i ↦ i.h) := Small.base.mono fun i ↦ by unfold s cost; omega
  have r : Time s (fun i ↦ i.r) := Small.base.mono fun i ↦ by unfold s cost; omega
  have n : Time s (fun i ↦ i.n) := Small.base.mono fun i ↦ by unfold s cost; omega
  have t : Time s (fun i ↦ i.G.t) := r.mono fun i ↦
    (Nat.le_mul_of_pos_left _ (by unfold factor; omega : 0 < factor D B)).trans i.fit
  have pair := fun {p q} (h : Time s p) (k : Time s q) ↦ (h.add k).add (.const 1)
  have idx := fun {p q} (h : Time s p) (k : Time s q) ↦ ((h.mul k).add h).add (.const 1)
  have row := ((Small.const 10).mul ((v.add n).add r)).add (.const 20)
  have mat := idx h ((N.add N).add (.const 1))
  have host := pair (pair (v.add (.const 1)) (t.add (.const 1))) (pair (idx N v) (idx N v))
  have list := pair (.const 1) (pair (idx n N) (idx n row))
  refine (pair (.const (Value.pair (.idx 1) (.rat 1)).words) (pair host (pair list mat))).mono ?_
  intro i
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ rowSize i.P j
  have ha := indicesSize i.G.a
  have hb := indicesSize i.G.b
  have hf := indicesSize i.P.list.f
  simp only [data,src,Host.data,ListData.data,Value.integerMatrix,Value.words,
    Value.integerVector,Value.rats_words,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at hs ⊢
  omega

end Instance

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
