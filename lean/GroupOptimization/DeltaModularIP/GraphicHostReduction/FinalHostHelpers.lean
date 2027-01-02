import GroupOptimization.DeltaModularIP.GraphicHostReduction.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

variable {m v h : ℕ} {H : Host m}

def finalHost_aux_J (H : Host m) := H.units.choose

theorem finalHost_aux_unit (H : Host m) (i) :
    (overQ H.C).col (finalHost_aux_J H i) = Pi.single i 1 := by
  have e : H.C.col (finalHost_aux_J H i) = Pi.single i 1 := by
    change (H.C.submatrix id H.units.choose).col i = _
    rw [H.units.choose_spec,← mulVec_single_one,one_mulVec]
  ext j
  change (H.C.col (finalHost_aux_J H i) j : ℚ) = _
  rw [e]
  simp [Pi.single_apply]

end

theorem finalHost_aux_bound {q : Program} {x y : Value} {a : Cost}
    (h : q.Exec x a y) :
    x.words ≤ a.time ∧ x.width ≤ a.bits ∧ y.words ≤ a.time ∧ y.width ≤ a.bits :=
  ProgramBounds.execSize h

section

variable {Ω : Type} {E : Env Ω} {x y z : Ω → Value}

def finalHost_aux_runs (E : Env Ω) (x y : Ω → Value) :=
  ∃ (q : Program) (t : Ω → Cost), (∀ u, q.Exec (x u) (t u) (y u)) ∧
    (∀ u, (t u).calls = 0) ∧ Time E.N (fun u ↦ (t u).time) ∧
      Small E.N E.pre (fun u ↦ (t u).bits)

theorem finalHost_aux_out (h : finalHost_aux_runs E x y) :
    Seed.Integral.Fits E.N E.pre y := by
  obtain ⟨_,_,he,_,ht,hb⟩ := h
  exact ⟨ht.mono fun i ↦ (finalHost_aux_bound (he i)).2.2.1,
    hb.mono fun i ↦ (finalHost_aux_bound (he i)).2.2.2⟩

theorem finalHost_aux_seed (silentE : ∀ u, E.oracle u = silent) (h : SP E y) :
    finalHost_aux_runs E (fun u ↦ start (E.src u)) y := by
  obtain ⟨p,t,he,ht,hb⟩ := Seed.Integral.simulated (h.integer silentE)
  exact ⟨.code p,t,fun u ↦ .code (he u),fun u ↦ (Seed.Integral.noCalls (he u)).1,ht,hb⟩

theorem finalHost_aux_comp (h : finalHost_aux_runs E x y) (k : finalHost_aux_runs E y z) :
    finalHost_aux_runs E x z := by
  obtain ⟨p,a,ha,ac,atime,aw⟩ := h
  obtain ⟨q,b,hb,bc,bt,bw⟩ := k
  exact ⟨.comp p q,fun i ↦ (a i).join (b i),fun i ↦ .comp (ha i) (hb i),
    fun i ↦ by simp [Cost.join,ac,bc],(atime.add bt).add (.const 1),aw.max bw⟩

theorem finalHost_aux_both (h : finalHost_aux_runs E x y) (k : finalHost_aux_runs E x z) :
    finalHost_aux_runs E x (fun u ↦ .pair (y u) (z u)) := by
  obtain ⟨yt,yw⟩ := finalHost_aux_out h
  obtain ⟨zt,zw⟩ := finalHost_aux_out k
  obtain ⟨p,a,ha,ac,atime,aw⟩ := h
  obtain ⟨q,b,hb,bc,bt,bw⟩ := k
  have op := ((((Small.const 1).add yt).add zt).add ((yt.add zt).add (.const 1))).pow 2
  exact ⟨.pair p q,fun i ↦ Cost.pair (a i) (b i) (y i) (z i),
    fun i ↦ .pair (ha i) (hb i),fun i ↦ by simp [Cost.join,Cost.pair,ac,bc],
    ((atime.add bt).add (.const 1)).add op,(aw.max bw).max (yw.max zw)⟩

end
end GroupOptimization.DeltaModularIP
end
