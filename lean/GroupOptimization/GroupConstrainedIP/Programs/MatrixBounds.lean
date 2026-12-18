import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictStart

/-! # Input sizes, group orders and regular row representations -/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP GroupSFM Certificates

theorem centerInputWords :
    Time Center.Data.size (fun I ↦ I.input.words) := by
  let rows (I : Center.Data) : StrictIP.Data := ⟨I.p, I.n, I.L, I.sys.T, I.sys.b, I.c⟩
  have hr : Time Center.Data.size (fun I ↦ (rows I).input.words) :=
    Certificates.Rows.words.pull rows
  have hn : Time Center.Data.size Center.Data.n :=
    Small.base.mono fun I ↦ by unfold Center.Data.size; omega
  have ends := ((hn.mul (.const 3)).add hn).add (.const 1)
  refine ((hr.add (ends.add ends)).add (.const 2)).mono fun I ↦ ?_
  have eq (v : Fin I.n → Option ℤ) : (Value.ends v).words = I.n * 3 + I.n + 1 := by
    simp [Value.ends, Value.endpoint, Value.words]
  simp only [rows, Center.Data.input, StrictIP.Data.input, Value.words, eq]
  omega

theorem labellingOrder {n : ℕ} {L : Labelling.{0} n}
    {G : Type} [AddCommGroup G] [Fintype G] (e : L.G ≃+ G) : L.m = Fintype.card G :=
  (Fintype.card_fin L.m).symm.trans (Fintype.card_congr (L.e.trans e.toEquiv))

theorem regularRowsOfTU {ι κ : Type} [Fintype κ]
    {A : Matrix ι κ ℤ} (ht : TotallyUnimodular A) : Regular.RegularRows (overQ A) := by
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, A.submatrix id e, ht.submatrix _ _, fun S ↦ ?_⟩
  let f := LinearEquiv.funCongrLeft ℚ ℚ e
  have he : (overQ (A.submatrix id e)).row = f.toLinearMap ∘ (overQ A).row := rfl
  rw [he]
  exact (f.toLinearMap.linearIndepOn_iff_of_injOn f.injective.injOn).symm

end GroupOptimization.GroupConstrainedIP
