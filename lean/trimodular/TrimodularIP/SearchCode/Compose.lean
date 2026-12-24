import TrimodularIP.SearchCode.Problem

/-! # Composition and finite branching of binary-time routines -/

noncomputable section
namespace GroupOptimization.TrimodularIP.Margin

open GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates Program

variable {Ω Ξ : Type} {x y z : Ω → Value} {ok target : Ω → Value → Prop}
    {C : Ω → Prop} [DecidablePred C] {n : Ω → ℕ}

theorem Procedure.pull (h : Procedure x ok) (π : Ξ → Ω) :
    Procedure (fun i ↦ x (π i)) (fun i ↦ ok (π i)) := by
  obtain ⟨q,d,e,hq⟩ := h
  exact ⟨q,d,e,fun i ↦ hq (π i)⟩

theorem Procedure.pre (h : Procedure y ok) (k : Binary x y) : Procedure x ok := by
  obtain ⟨z,hz,hv⟩ := Procedure.iff_binary.mp h
  exact Procedure.iff_binary.mpr ⟨z,k.seq hz,hv⟩

theorem Procedure.mono (h : Procedure x ok) (imp : ∀ i v, ok i v → target i v) :
    Procedure x target := by
  obtain ⟨z,hz,hv⟩ := Procedure.iff_binary.mp h
  exact Procedure.iff_binary.mpr ⟨z,hz,fun i ↦ imp i _ (hv i)⟩

theorem Procedure.branch (h : Binary x (fun i ↦ .bit (decide (C i))))
    (yes : Procedure (fun i : {u // C u} ↦ x i.1) (fun i ↦ ok i.1))
    (no : Procedure (fun i : {u // ¬ C u} ↦ x i.1) (fun i ↦ ok i.1)) :
    Procedure x ok :=
  Procedure.iff_binary.mpr (branchAct (E := binaryEnv x) (C := C) h
    (Procedure.iff_binary.mp yes) (Procedure.iff_binary.mp no))

theorem Binary.result (h : Binary x y) (v : ∀ i, ok i (y i)) : Procedure x ok :=
  Procedure.iff_binary.mpr ⟨_,h,v⟩

theorem Binary.integer (seed : Binary x (fun _ ↦ Seed.seed true)) (h : Binary x y)
    (body : ∀ D : Env Ω, (∀ i, D.oracle i = silent) → SP D y → ISP D z) :
    Binary x z := computeAct seed h body

theorem Binary.tab {v : ∀ i, Fin (n i) → Value}
    (count : Binary x (fun i ↦ .idx (n i)))
    (body : Binary (fun i : Steps n ↦ .pair (x i.1) (.idx i.2.val))
      (fun i ↦ v i.1 i.2)) :
    Binary x (fun i ↦ .vec (n i) (v i)) := by
  let E := binaryEnv x
  have hn : Time E.N n := indexBound count
  have hi : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ size (.idx i.2.val)) :=
    (hn.pull Sigma.fst).mono fun i ↦ i.2.isLt
  have hs : Time (fun i : Steps n ↦ E.N i.1)
      (fun i ↦ size (.pair (x i.1) (.idx i.2.val))) :=
    ((Small.base.add hi).add (.const 1)).mono fun i ↦ size_pair ..
  obtain ⟨p,a,hp,ht,hw⟩ := count
  obtain ⟨q,b,hq,ht',hw'⟩ := body.rescale (P := fun i ↦ E.pre i.1) hs
  have t := (Small.sum (f := fun u i ↦ (b ⟨u,i⟩).time) ht' hn).add ((hn.add (.const 1)).pow 2)
  have w := Small.sup (P := E.pre) (f := fun u i ↦ (b ⟨u,i⟩).bits) hw'
  exact ⟨.tab p q,fun u ↦ (a u).join (.many fun i ↦ b ⟨u,i⟩),
    fun u ↦ .tab (hp u) (fun i ↦ hq ⟨u,i⟩),(ht.add t).add (.const 1),hw.max w⟩

theorem Procedure.tab {p : ∀ i, Fin (n i) → Value → Prop}
    (count : Binary x (fun i ↦ .idx (n i)))
    (body : Procedure (fun i : Steps n ↦ .pair (x i.1) (.idx i.2.val))
      (fun i ↦ p i.1 i.2)) :
    ∃ v : ∀ i, Fin (n i) → Value, Binary x (fun i ↦ .vec (n i) (v i)) ∧
      ∀ i j, p i j (v i j) := by
  obtain ⟨z,hz,hv⟩ := Procedure.iff_binary.mp body
  exact ⟨fun i j ↦ z ⟨i,j⟩,Binary.tab count hz,fun i j ↦ hv ⟨i,j⟩⟩

end GroupOptimization.TrimodularIP.Margin
