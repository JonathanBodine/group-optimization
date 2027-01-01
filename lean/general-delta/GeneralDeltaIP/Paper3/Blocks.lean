import GeneralDeltaIP.Paper3.BlocksGroups

/-!
# Simultaneous blocks, with one output valid for every bound on witnesses
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test


variable {K I E W : Type} [Field K] [Fintype E] [Fintype I]
    {M : Matrix I E K} {p : I → E} {P : Set E}
    {s : W → Set E} {L D : Set W} {t : E → Option W}

def EndTest (M : Matrix I E K) (p : I → E) (P : Set E)
    (s : W → Set E) (L D : Set W) (t : E → Option W) : Prop :=
  ∃ S T m H a b, Allowed s L S T ∧ Witness M P S T m H ∧
      History M p P s L S T m H ∧ Coeff M (H ∪ S) a ∧ Coeff M (H ∪ T) b ∧
      Stopped P H S T s L a b ∧ D = touched s S T ∧ t = label ∘ origins P H s L D a b

theorem end_test (id : Identity M p) (inside : Set.range p ⊆ P)
    (lay : Layout P s) (L : Set W) :
    ∃ D t, EndTest M p P s L D t := by
  obtain ⟨S,T,m,H,a,b,al,w,h,ca,cb,stop⟩ := stop_test id inside lay L
  exact ⟨_,_,S,T,m,H,a,b,al,w,h,ca,cb,stop,rfl,rfl⟩

theorem EndTest.valid [Fintype W] (end' : EndTest M p P s L D t) (id : Identity M p)
    (inside : Set.range p ⊆ P) (lay : Layout P s) {k : ℕ} (bound : Limit M P s L k) :
    D.ncard ≤ 2*k ∧ (∀ i, i ∉ D → ∀ e ∈ s i, t e = Test.desired L i) ∧
      Off M (fun i ↦ t (p i)) t (checked P s D) (2*k) := by
  obtain ⟨S,T,m,H,a,b,al,w,_,ca,cb,stop,rfl,rfl⟩ := end'
  have small := bound S T m H al w
  have touchedFew := count P S T s lay
  rw [w.a,w.b] at touchedFew
  have phys : P ⊆ checked P s (touched s S T) := Set.subset_union_left
  have g := guard id (inside.trans phys) phys w ca cb (propagate lay stop w.inside cb)
  exact ⟨by omega,fun _ fresh _ h ↦ tag_mark lay stop fresh h,
    g.bound.mono (Nat.mul_le_mul_left _ small)⟩

theorem ready [Fintype W] {J : Type} [Fintype J] (id : Identity M p)
    (inside : Set.range p ⊆ P) {s : J → W → Set E} {L D : J → Set W}
    {t : J → E → Option W} {N : Matrix I E K} (lay : ∀ j, Layout P (s j))
    (test : ∀ j, EndTest M p P (s j) (L j) (D j) (t j))
    (run : Groups M p (fun j ↦ checked P (s j) (D j)) t N) (k : ℕ)
    (bound : ∀ j, Limit M P (s j) (L j) k) :
    Decomposition M p P s L k D t N := by
  have one (j : J) := (test j).valid id inside (lay j) (bound j)
  exact ⟨run.identity id,run.price (fun j ↦ (one j).2.2),fun j ↦ (one j).1,
    fun j i e he ↦ run.valid id j i e (Or.inl he),
    fun j c hc e he ↦ ⟨(one j).2.1 c hc e he,
      fun i ↦ run.valid id j i e (Or.inr (Set.mem_iUnion₂.mpr ⟨c,hc,he⟩))⟩⟩

end Test

theorem simultaneousBlocks : SimultaneousBlocks := by
  intro K I E W J _ _ _ _ _ M p P s L id inside lay
  choose D t test using fun j ↦ Test.end_test id inside (lay j) (L j)
  obtain ⟨N,run⟩ := Test.groups M p (fun j ↦ checked P (s j) (D j)) t
  exact ⟨D,t,N,Test.ready id inside lay test run⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
