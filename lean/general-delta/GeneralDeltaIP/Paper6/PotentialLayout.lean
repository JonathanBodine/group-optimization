import GeneralDeltaIP.Paper6.PotentialNetwork

/-! # Compiling a scalar table and recovering its cheapest row at a prescribed key -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Planar ResiduePatterns FlowScalar

namespace Rows

variable (T : Rows)

def cheapest (q : Triple) (j : Fin T.m) :=
  ∀ k, T.q k = q → T.q j = q ∧ T.c j ≤ T.c k

theorem available (h : 0 < T.m) (q : Triple) : ∃ j, T.cheapest q j := by
  by_cases p : ∃ i, T.q i = q
  · obtain ⟨i,e⟩ := p
    obtain ⟨j,m,b⟩ := (univ.filter fun k ↦ T.q k = q).exists_min_image T.c
      ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    exact ⟨j,fun k h ↦ ⟨(mem_filter.mp m).2,b k (mem_filter.mpr ⟨mem_univ _,h⟩)⟩⟩
  exact ⟨⟨0,h⟩,fun k h ↦ (p ⟨k,h⟩).elim⟩

def best (h : 0 < T.m) (q : Triple) : Fin T.m := pick (T.available h q)

theorem best_spec (h : 0 < T.m) (q : Triple) : T.cheapest q (T.best h q) :=
  pick_spec (T.available h q)

structure Blueprint where
  l : Triple
  u : Triple
  C : Triple → ℤ
  R : ℕ
  L : Layout
  given : Given T.menu R l u C
  fits : L.Fits T.menu
  equal : L.C = C
  sub : ∀ q, L.inside q → Tables.Box l u q
  width : ∀ i, L.d i ≤ 2*R

theorem build (h : 0 < T.m) (s : T.Scalar) : Nonempty T.Blueprint := by
  obtain ⟨l,u,C,c,r⟩ := s h
  let R := ∑ i, (u i - l i).toNat
  have g : Given T.menu R l u C := by
    refine ⟨h,c,r,fun i ↦ ?_⟩
    have : (u i - l i).toNat ≤ R :=
      single_le_sum (f := fun i ↦ (u i-l i).toNat) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    omega
  obtain ⟨L,f,e,b,w⟩ := Planar.fits g
  exact ⟨⟨l,u,C,R,L,g,f,e,b,w⟩⟩

namespace Blueprint

variable {T} (B : T.Blueprint)

def network : Data := Planar.data B.L

theorem correct : B.network.Correct B.R B.l B.u B.C :=
  Planar.correct B.given B.fits B.equal B.sub B.width

theorem distance {u v : Triple} (hu : Tables.Box B.l B.u u) (hv : Tables.Box B.l B.u v)
    (i : Fin 3) : |u i - v i| ≤ T.m := by
  obtain ⟨j,rfl,_⟩ := B.given.costs.attains _ hu
  obtain ⟨k,rfl,_⟩ := B.given.costs.attains _ hv
  have h₁ := (B.fits.covers j).2 i
  have h₂ := (B.fits.covers k).2 i
  have h₃ : B.L.d i ≤ T.m := B.fits.small i
  simp only [Layout.upper] at h₁ h₂
  rw [abs_le]
  omega

end Blueprint

variable {Ω : Type} {E : Env Ω} {T : Ω → Rows}

theorem networkCode {B : ∀ i, (T i).Blueprint} (arg : SP E (fun i ↦ (T i).input)) :
    SP E (fun i ↦ (B i).network.encode) := by
  let e := fun i ↦ Equiv.refl (Fin ((T i).m+1))
  have read := Layout.readCode (e := e) (fun i ↦ (B i).fits) arg
  have body := Layout.networkCode (e := e) (fun i ↦ (B i).fits) arg
  have d : SP E (fun i ↦ .vec 3 fun j ↦ .idx ((B i).L.d j)) := Run.fixedVector read.d
  exact read.p.both (read.m.both (d.both body))

private theorem sameCode {x y : Ω → Triple}
    (left : SP E (fun i ↦ .integerVector (x i))) (right : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  refine (left.len.all (R := fun i j ↦ x i j = y i j) ?_).iff fun _ ↦ funext_iff.symm
  exact fun _ l j ↦ (((left.pull l).entry j).eqQ ((right.pull l).entry j)).iff
    fun _ ↦ by norm_cast

theorem bestCode {q : Ω → Triple} (h : ∀ i, 0 < (T i).m) (arg : SP E (fun i ↦ (T i).input))
    (key : SP E (fun i ↦ .integerVector (q i))) :
    SP E (fun i ↦ .idx ((T i).best (h i) (q i)).val) := by
  refine arg.len.selectIndex (R := fun i ↦ (T i).cheapest (q i))
    (fun i ↦ (T i).available (h i) (q i)) ?_
  intro _ l j
  have first := (arg.pull l).get (i := fun i ↦ i.2) j
  refine ((arg.len.pull l).all (R := fun i k ↦ (T i.1).q k = q i.1 →
    (T i.1).q i.2 = q i.1 ∧ (T i.1).c i.2 ≤ (T i.1).c k) ?_).iff fun _ ↦ Iff.rfl
  intro _ r k
  have second := (arg.pull (r.trans l)).get (i := fun i ↦ i.2) k
  exact ((sameCode second.fst (key.pull (r.trans l))).imp
    (((sameCode first.fst (key.pull l)).pull r).conj
    (((first.snd.snd.pull r).leQ second.snd.snd).iff fun _ ↦ Int.cast_le))).congr fun _ ↦ by congr 2

end Rows

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
