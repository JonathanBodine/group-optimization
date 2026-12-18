import GroupOptimization.Minimization.Seed.Reorder
import GroupOptimization.CongruencySubmodular.ResidueSelection

namespace GroupOptimization.CongruencySubmodular.Congruences.Case

open GroupSFM GroupSFM.Machine Seed

variable {k : ℕ} (M : Moduli k) (e : Fin (Fintype.card (Residue M)) ≃ Residue M)

theorem rational :
    ∃ (p : Code) (c b : ℕ), ∀ I : Case M, ∃ v,
      Exec (I.D.oracle I.f) p (I.reduced e) v (.selection (I.selected e)) ∧
      v.time ≤ (I.dim+2)^c ∧ v.bits ≤ (I.dim+v.seen+2)^b := by
  obtain ⟨p,t,h,fit,_⟩ := program e
  have hu : Time (size e) (fun u ↦ unitCost (t u).time) :=
    (((Small.const 8).mul fit.time).add (.const 80)).pow 2
  have bound : Time (size e) (fun u ↦
      (t u).time * factor (t u).time + (6*(t u).time+74) * unitCost (t u).time) :=
    (fit.time.mul ((Small.const 64).mul hu)).add
      ((((Small.const 6).mul fit.time).add (.const 74)).mul hu)
  obtain ⟨c,hc⟩ := bound.bound
  obtain ⟨b,hb⟩ := fit.bits.max (.const 3)
  let m := Fintype.card (Residue M)
  refine ⟨.comp reorder (.comp prepare p),13*c*m,13*b*m,fun I ↦ ?_⟩
  have hi : Trace (I.D.oracle I.f) false p (I.source e) (t I) (.selection (I.selected e)) := h I
  let N := (t I).time
  let B := max (t I).bits 3
  obtain ⟨r,hr,rt,rb,rs⟩ := hi.simulate (le_max_right (t I).bits 3) le_rfl (le_max_left _ _)
  have prep : Short (I.D.oracle I.f) N B (I.source e) prepare
      (.pair (seed false) (I.source e)) (6*N+52) :=
    prepare_short (x := I.D.input) (z := .pair (.labels e I.labels) (I.targets e))
      (v := fun i ↦ .vec m fun j ↦ .groupIndex e (e i + e j))
      Fintype.card_pos hi.sized.2.1 (hi.sized.2.2.1.trans (le_max_left _ 3))
  have pre : Short (I.D.oracle I.f) N B (I.reduced e) reorder (I.source e) 20 :=
    reorder_short hi.sized.2.1 (hi.sized.2.2.1.trans (le_max_left _ 3))
  obtain ⟨q,hq,qt,qb,qs⟩ := prep
  obtain ⟨s,hs,st,sb,ss⟩ := pre
  refine ⟨_,.comp hs (.comp hq hr), le_trans ?_ (le_trans (hc I) ?_), ?_⟩
  · have := positiveCost N
    rw [Nat.add_mul] at qt
    simp only [Cost.join,Nat.add_mul]
    unfold N at *
    omega
  · have ex := (I.problem e).exponent 0 c
    rw [Nat.add_zero,Nat.add_zero] at ex
    refine ex.trans ?_
    exact Nat.pow_le_pow_left (show 2+I.n+I.D.arcs.length ≤ I.n + I.D.arcs.length + 2 by omega) _
  · simp only [Cost.join,qs,rs,ss,Nat.zero_max]
    refine ((max_le sb (max_le qb rb)).trans (hb I _ ⟨trivial,le_rfl⟩)).trans
      (((I.problem e).exponent _ _).trans ?_)
    exact Nat.pow_le_pow_left
      (show 2+I.n+I.D.arcs.length+(t I).seen ≤ I.n+I.D.arcs.length+(t I).seen+2 by omega) _

theorem combined :
    ∃ (p : Code) (c b : ℕ), ∀ I : Case M, ∃ u v,
      IExec reduce (I.src e) u (I.reduced e) ∧
      Exec (I.D.oracle I.f) p (I.reduced e) v (.selection (I.selected e)) ∧
      (u.join v).time ≤ (I.dim+2)^c ∧
      (u.join v).bits ≤ (I.dim+max (I.src e).width (u.join v).seen+2)^b := by
  obtain ⟨u,hu,ut,ub,hb⟩ := reduction M e
  obtain ⟨p,c,b,h⟩ := rational M e
  choose v hv vt vb using h
  have ht : Time dim (fun I : Case M ↦ (v I).time) :=
    ⟨c,fun I B _ ↦ (vt I).trans (Nat.pow_le_pow_left (by omega) _)⟩
  obtain ⟨d,hd⟩ := Time.bound ((ut.add ht).add (.const 1))
  refine ⟨p,d,max ub b,fun I ↦ ⟨u I,v I,hu I,hv I,hd I,?_⟩⟩
  let B := max (I.src e).width ((u I).join (v I)).seen
  have hu' := hb I B (le_max_left _ _)
  have hv' : (v I).seen ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  change max (u I).bits (v I).bits ≤ (I.dim+B+2)^max ub b
  exact max_le (hu'.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    ((vb I).trans ((Nat.pow_le_pow_left (by omega : I.dim+(v I).seen+2 ≤ I.dim+B+2) _).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))

end GroupOptimization.CongruencySubmodular.Congruences.Case
