import GeneralDeltaChallenges.FlowLong
import GeneralDeltaIP.FlowPartition.Results

/-! # Combining polynomial lists and constant families of partial optimizers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Long

open Finset GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
    {Ω : Type} {E : Env Ω} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}

def Hits (src : Ω → Value) (K : Ω → Instance G) (P : ∀ i, (K i).Word → Prop) :=
  ∃ b : ∀ i, Marks.Bid (K i).T, Binary src (fun i ↦ (b i).data) ∧
    ∀ i, ((b i).yes → (K i).feasible (b i).x) ∧
      ∀ z, P i z → (b i).yes ∧ cost (K i).T (b i).x ≤ cost (K i).T z

variable {P Q : ∀ i, (K i).Word → Prop}

theorem Hits.mono (a : Hits src K P) (h : ∀ i z, Q i z → P i z) :
    Hits src K Q := by
  obtain ⟨b,w,g⟩ := a
  exact ⟨b,w,fun i ↦ ⟨(g i).1,fun z hz ↦ (g i).2 z (h i z hz)⟩⟩

theorem none (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e)) :
    Hits src K (fun _ _ ↦ False) := by
  refine ⟨fun i ↦ ⟨False,(K i).x⟩,?_,by simp⟩
  exact Binary.map seed data.snd.fst fun D a ↦
    ((Run.no D).both a).congr fun _ ↦ by simp [Marks.Bid.data,output,Instance.keys]

theorem Hits.merge (a : Hits src K P) (b : Hits src K Q)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e)) :
    Hits src K (fun i z ↦ P i z ∨ Q i z) := by
  obtain ⟨x,hx,u⟩ := a
  obtain ⟨y,hy,v⟩ := b
  let Z (i : Ω) : Fin 2 → Marks.Bid (K i).T := ![x i,y i]
  have arr : Binary src (fun i ↦ .vec 2 fun j ↦ (Z i j).data) := by
    refine Binary.map seed (hx.pair hy) fun _ h ↦ Run.fixedVector fun j ↦ ?_
    fin_cases j
    · exact h.fst
    exact h.snd
  obtain ⟨w,code,best⟩ := Partition.best (B := Z) seed data arr
  refine ⟨w,code,fun i ↦ ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨j,hj⟩ := (best i).1 yes
    rw [hj] at yes ⊢
    fin_cases j
    · exact (u i).1 yes
    exact (v i).1 yes
  intro z hz
  rcases hz with p|q
  · obtain ⟨yes,le⟩ := (u i).2 z p
    obtain ⟨won,better⟩ := (best i).2 0 yes
    exact ⟨won,better.trans le⟩
  obtain ⟨yes,le⟩ := (v i).2 z q
  obtain ⟨won,better⟩ := (best i).2 1 yes
  exact ⟨won,better.trans le⟩

theorem many {κ : Type} [Finite κ] (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e))
    (p : κ → ∀ i, (K i).Word → Prop) (solve : ∀ a, Hits src K (p a)) :
    Hits src K (fun i z ↦ ∃ a, p a i z) := by
  let _ := Fintype.ofFinite κ
  suffices ∀ S : Finset κ, Hits src K (fun i z ↦ ∃ a ∈ S, p a i z) from
    (this univ).mono fun _ _ h ↦ by simpa using h
  intro S
  induction S using Finset.induction_on with
  | empty => exact (none seed data).mono fun _ _ h ↦ by simp at h
  | insert a S _ ih =>
    refine ((solve a).merge ih seed data).mono ?_
    rintro i z ⟨u,hu,ok⟩
    rcases mem_insert.mp hu with rfl|mem
    · exact .inl ok
    exact .inr ⟨u,mem,ok⟩

theorem guard {a : Ω → Prop} (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e))
    (test : Binary src (fun i ↦ .bit (decide (a i))))
    (solve : Hits (fun i : {i // a i} ↦ src i.1) (fun i ↦ K i.1) (fun i ↦ P i.1)) :
    Hits src K (fun i z ↦ a i ∧ P i z) := by
  obtain ⟨b,h,g⟩ := solve
  let out (i) : Marks.Bid (K i).T := if p : a i then b ⟨i,p⟩ else ⟨False,(K i).x⟩
  refine ⟨out,Binary.split (C := a) test ?_ ?_,?_⟩
  · exact h.congr fun i ↦ by simp [out,i.2]
  · refine Binary.map (seed.pull Subtype.val) (data.snd.fst.pull Subtype.val) fun D x ↦ ?_
    exact ((Run.no D).both x).congr fun i ↦ by simp [out,i.2,Marks.Bid.data,output,Instance.keys]
  intro i
  by_cases hi : a i
  · simpa [out,hi] using g ⟨i,hi⟩
  simp [out,hi]

theorem collect {m : Ω → ℕ} (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e))
    (count : Binary src (fun i ↦ .idx (m i)))
    (p : ∀ i, Fin (m i) → (K i).Word → Prop)
    (solve : Hits (fun i : Steps m ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ K i.1) (fun i ↦ p i.1 i.2)) :
    Hits src K (fun i z ↦ ∃ j, p i j z) := by
  obtain ⟨b,h,g⟩ := solve
  obtain ⟨w,code,best⟩ := Partition.best (B := fun i j ↦ b ⟨i,j⟩)
    seed data (Binary.tab count h)
  refine ⟨w,code,fun i ↦ ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨j,hj⟩ := (best i).1 yes
    rw [hj] at yes ⊢
    exact (g ⟨i,j⟩).1 yes
  rintro z ⟨j,hj⟩
  obtain ⟨yes,le⟩ := (g ⟨i,j⟩).2 z hj
  obtain ⟨won,better⟩ := (best i).2 j yes
  exact ⟨won,better.trans le⟩

theorem finish (a : Hits src K (fun i z ↦ (K i).optimal z)) :
    ∃ (yes : Ω → Prop) (y : ∀ i, (K i).Word),
      BitData src (fun i ↦ output (K i).T (yes i) (y i)) ∧
      ∀ i, answer (K i).A (K i).T (total (K i).A (K i).T (K i).x) (K i).a (yes i) (y i) := by
  obtain ⟨b,h,g⟩ := a
  refine ⟨fun i ↦ (b i).yes,fun i ↦ (b i).x,bitData_iff.mpr h,fun i ↦ ⟨(g i).1,?_⟩⟩
  intro z eq tag
  let S := univ.filter (K i).feasible
  have hz : z ∈ S := mem_filter.mpr ⟨mem_univ _,eq,tag⟩
  obtain ⟨y,hy,min⟩ := exists_min_image S (cost (K i).T) ⟨z,hz⟩
  obtain ⟨yes,le⟩ := (g i).2 y ⟨(mem_filter.mp hy).2,
    fun u hu ↦ min u (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩
  exact ⟨yes,le.trans (min _ hz)⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Long
