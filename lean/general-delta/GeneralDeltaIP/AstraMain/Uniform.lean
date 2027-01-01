import GeneralDeltaIP.AstraMain.Full

/-! # Theorem 1.1. Uniform use of Paper II, Lemma H.1

The reduction programs in that lemma do not depend on the group. To
choose a single polynomial bound, transport group operations onto each of
the finitely many possible numbered carriers and take a maximum. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Rows

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP.Certificates TrimodularIP.Program

private theorem uniform (g : ℕ)
    (P : (G : Type) → [AddCommGroup G] → [Fintype G] → ℕ → ℕ → Prop)
    (p : ∀ G [AddCommGroup G] [Fintype G], ∃ d e, P G d e) :
    ∃ b : ℕ, ∀ m ≤ g, ∀ H : AddCommGroup (Fin m), ∃ d e,
      d ≤ b ∧ e ≤ b ∧ @P (Fin m) H _ d e := by
  have one (m : ℕ) : ∃ b : ℕ, ∀ H : AddCommGroup (Fin m), ∃ d e,
      d ≤ b ∧ e ≤ b ∧ @P (Fin m) H _ d e := by
    let : Finite (AddCommGroup (Fin m)) := Finite.of_injective
      (fun H : AddCommGroup (Fin m) ↦ H.toAdd.add)
      (fun _ _ h ↦ AddCommGroup.ext h)
    choose d e h using fun H : AddCommGroup (Fin m) ↦ @p (Fin m) H _
    obtain ⟨b,hb⟩ := Finite.exists_le (fun H ↦ d H + e H)
    exact ⟨b, fun H ↦ ⟨_,_, by have := hb H; omega, by have := hb H; omega, h H⟩⟩
  choose b h using one
  refine ⟨(Finset.range (g+1)).sup b, fun m hm H ↦ ?_⟩
  have t := Finset.le_sup (f := b) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  obtain ⟨d,e,hd,he,hg⟩ := h m H
  exact ⟨d,e,hd.trans t,he.trans t,hg⟩

private theorem enlarge {q : ICode} {d e b s : ℕ} {input : Value} {f : Value → Prop}
    (hd : d ≤ b) (he : e ≤ b) (h : Runs q d e s input f) :
    Runs q b b s input f := by
  obtain ⟨t,z,ex,no,ht,hw,ok⟩ := h
  exact ⟨t,z,ex,no,ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)),
    hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)),ok⟩

theorem reduceAt (g : ℕ) : ∃ (pre post : ICode) (b : ℕ),
      ∀ (p n s : ℕ) (A : Mat ℤ p n) (P : Mat ℤ n s) (Q : Mat ℤ s n)
        (L : Labelling.{0} n) (c : Fractions n) (l u : Vec (Option ℤ) p),
        L.m ≤ g → (overQ A).rank = s → Q * P = 1 → A * P * Q = A →
        let input := factorInput L c A l u P Q
        Runs pre b b (p+n+s+L.m) input (LinealityReduction L c A l u P Q post b b) := by
  obtain ⟨pre,post,h⟩ := removingLineality.2
  obtain ⟨b,hb⟩ := uniform g (fun G _ _ d e ↦
      ∀ (p n s : ℕ) (A : Mat ℤ p n) (P : Mat ℤ n s) (Q : Mat ℤ s n)
        (L : Labelling.{0} n) (c : Fractions n) (l u : Vec (Option ℤ) p),
        (L.G ≃+ G) → (overQ A).rank = s → Q * P = 1 → A * P * Q = A →
        let input := factorInput L c A l u P Q
        Runs pre d e (p+n+s+L.m) input (LinealityReduction L c A l u P Q post d e)) h
  refine ⟨pre,post,b,?_⟩
  intro p n s A P Q L c l u hg hr hp ha
  obtain ⟨d,e,hd,he,r⟩ := hb _ hg L.e.addCommGroup
  have iso := @AddEquiv.symm _ _ L.e.add L.add.toAdd L.e.addEquiv
  obtain ⟨t,z,ex,no,ht,hw,res⟩ := enlarge hd he (r _ _ _ A P Q L c l u iso hr hp ha)
  obtain ⟨H,w,ray,saved,hq,hf,hc,eq,lift⟩ := res
  refine ⟨t,z,ex,no,ht,hw,H,w,ray,saved,hq,hf,hc,eq,?_⟩
  exact fun a h ↦ enlarge hd he (lift a h)

end GroupOptimization.GeneralDeltaIP.Astra.Rows
