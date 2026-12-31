import GeneralDeltaIP.FlowLong.Hits

/-! # A fixed excess guess and all proper quotient groups -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Long

open Finset GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
    {Ω : Type} {E : Env Ω} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}

variable [Fintype G]

def divisor (G : Type) [Fintype G] := 8 * (Fintype.card G + 1)

theorem separation {z t : ℤ} (G : Type) [Fintype G] (pos : 0 < t) (ub : t ≤ 4*z) :
    (Fintype.card G + 1 : ℚ) * ((t : ℚ)/divisor G) < z := by
  have a : 0 < (t:ℚ) := by exact_mod_cast pos
  have b : (t:ℚ) ≤ 4*z := by exact_mod_cast ub
  unfold divisor
  push_cast
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℚ) (Fintype.card G),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℚ) (Fintype.card G))]

def target (J : Instance G) (t : ℤ) (z : J.Word) :=
  J.optimal z ∧ 2 * J.q.R ≤ J.excess z ∧ J.excess z ≤ t ∧ t ≤ 4 * J.excess z

theorem fixed (repair : CheapRepair) (atlas : AtlasPrice) (order : OrderPrice)
    (smaller : ∀ (H : AddSubgroup G), H ≠ ⊤ → ∀ {k : ℕ} (u : Fin k ≃ H), FixedPrice r u)
    {t : Ω → ℤ} (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e))
    (time : Binary src (fun i ↦ .rat (t i)))
    (ok : ∀ i, (K i).Ready r) (pos : ∀ i, 0 < t i) :
    Hits src K (fun i ↦ target (K i) (t i)) := by
  let U := divisor G
  have up : 0 < U := by unfold U divisor; positivity
  obtain ⟨c,k,hk,cheap⟩ := repair r (G := G)
  obtain ⟨P,C,hC,plans⟩ := atlas G e c k hk
  obtain ⟨M,dp⟩ := order r e P C U hC up
  obtain ⟨B,plans'⟩ := plans M
  obtain ⟨m,R,full,run⟩ := plans' r U up (J := K) (t := t) seed.finish data.finish
    time.finish ok pos
  let τ (i) := (t i : ℚ) / U
  let S := {H : AddSubgroup G // H ≠ ⊤}
  let small (H : S) (i) := ((K i).rare H.1 (τ i)).card ≤ (Fintype.card G)^2
  let p (H : S) (i) (z : (K i).Word) := target (K i) (t i) z ∧ small H i ∧
    ¬ Atlas.Robust (R i) H.1 k c (τ i)
  have solve (H : S) : Hits src K (p H) := by
    obtain ⟨yes,A,hA,cert⟩ := run H.1
    have inp := bitData_iff.mp hA
    let I := {i // yes i}
    obtain ⟨tag,y,code,good⟩ := dp B H.1 H.2 (smaller H.1 H.2)
      (J := fun i : I ↦ K i.1) (t := fun i ↦ t i.1)
      (E := fun i ↦ Fin (m i.1)) (R := fun i ↦ R i.1) (A := fun i ↦ A i.1)
      (seed.pull Subtype.val).finish (data.pull Subtype.val).finish
      (time.pull Subtype.val).finish (inp.snd.pull Subtype.val).finish
      (fun i ↦ ok i.1) (fun i ↦ pos i.1) (fun i ↦ full i.1)
      (fun i ↦ (cert i.1).2 i.2)
    have pass : Hits (fun i : I ↦ src i.1) (fun i ↦ K i.1) (fun i ↦ p H i.1) := by
      refine ⟨fun i ↦ ⟨tag i,y i⟩,bitData_iff.mp code,fun i ↦ ⟨(good i).1,?_⟩⟩
      rintro z ⟨⟨opt,large,lb,ub⟩,rare,_⟩
      exact (good i).2 z opt large lb ub rare
    refine (Long.guard (P := p H) seed data inp.fst pass).mono ?_
    exact fun i z h ↦ ⟨Classical.byContradiction fun no ↦ h.2.2 ((cert i).1 no),h⟩
  refine (many seed data p solve).mono ?_
  rintro i z ⟨opt,large,lb,ub⟩
  have positive : 0 < τ i := div_pos (by exact_mod_cast pos i) (by exact_mod_cast up)
  obtain ⟨H,strict,a,b⟩ := cheap (R i) z (τ i) (ok i) opt positive (separation G (pos i) ub)
  exact ⟨⟨H,strict⟩,⟨opt,large,lb,ub⟩,a,b⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Long
