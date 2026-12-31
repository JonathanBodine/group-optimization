import GeneralDeltaIP.FlowEquality.Sheet
import GeneralDeltaIP.CriticalLift.Packing
import GeneralDeltaIP.SetPacking.Results

/-! # The unique persistent self-mate component -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Finset BrambleWall Packing Critical
open scoped Classical
open private first_edge from GeneralDeltaIP.CriticalLift.Reverse

variable {V I : Type} {f : I → Dart V}
    {R T : Finset V} {S : Finset (State V)}

theorem stable_live (strong : SimpleIsStronglyConnectedSet (directed f) S)
    (stable : ∀ x ∈ S, mate x ∈ S) : Live (directed f) S := by
  refine ⟨strong.1,fun x hx ↦ ?_⟩
  obtain ⟨p,hp,ht,inside⟩ := strong.2 x hx _ (stable x hx)
  obtain ⟨y,hy,edge⟩ := first_edge p (by rw [hp,ht]; exact (mate_distinct _).symm)
  exact ⟨y,inside y hy,hp ▸ edge⟩

theorem dirty [Fintype V] (bad : ¬ Clean f R) : ∃ S, Block f R S ∧ ¬ Sheet S := by
  unfold Clean at bad
  push Not at bad
  obtain ⟨T,inside,strong,live,stable,_⟩ := bad
  let C := univ.filter fun S ↦ sites S ⊆ R ∧ Live (directed f) S ∧
    SimpleIsStronglyConnectedSet (directed f) S ∧ ¬ Sheet S
  have mem : T ∈ C := by
    obtain ⟨x,hx⟩ := live.1
    exact mem_filter.mpr ⟨mem_univ _,inside,live,strong,fun h ↦ h _ hx (stable _ hx)⟩
  obtain ⟨S,hs,best⟩ := C.exists_max_image card ⟨T,mem⟩
  obtain ⟨sub,ls,ss,conflict⟩ := (mem_filter.mp hs).2
  refine ⟨S,⟨sub,ls,ss,?_⟩,conflict⟩
  intro U hu su lu meet
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp meet
  have joined := strong_union ss su ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
  have within := sites_sub.mpr (union_subset (sites_sub.mp sub) (sites_sub.mp hu))
  have all : Live (directed f) (S ∪ U) := by
    refine ⟨joined.1,fun v hv ↦ ?_⟩
    rcases mem_union.mp hv with h | h
    · obtain ⟨w,hw,e⟩ := ls.2 v h
      exact ⟨w,mem_union_left _ hw,e⟩
    obtain ⟨w,hw,e⟩ := lu.2 v h
    exact ⟨w,mem_union_right _ hw,e⟩
  have inC : S ∪ U ∈ C := mem_filter.mpr ⟨mem_univ _,within,all,joined,fun good ↦
    conflict fun x h k ↦ good x (mem_union_left _ h) (mem_union_left _ k)⟩
  exact subset_union_right.trans (eq_of_subset_of_card_le subset_union_left (best _ inC)).ge

theorem hub (b : Block f R S) (bad : ¬ Sheet S) (clean : Clean f (R \ sites S)) :
    Hub f R S := by
  have stable := b.stable bad
  refine ⟨b.sub,b.strong,stable,?_⟩
  intro T sub st rev
  have live := stable_live st rev
  have meet : ¬ Disjoint (sites S) (sites T) :=
    fun d ↦ clean T (subset_sdiff.mpr ⟨sub,d.symm⟩) st live rev
  rcases b.orient sub st live meet with h | h
  · exact h
  exact fun x hx ↦ h (mem_image.mpr ⟨_,rev x hx,mate_twice _⟩)

def LocalLimit (f : I → Dart V) (R : Finset V) (k : ℕ) :=
  Limit (fun A ↦ A ⊆ R ∧ Negative f A) k

theorem LocalLimit.mono {k : ℕ} (h : LocalLimit f R k) (sub : T ⊆ R) :
    LocalLimit f T k := fun n g hg ↦ h n g fun i ↦ ⟨(hg i).1.trans sub,(hg i).2⟩

theorem LocalLimit.beside {k : ℕ} (h : LocalLimit f R k) (sub : T ⊆ R)
    {A : Finset V} (inc : A ⊆ R) (neg : Negative f A) (sep : Disjoint A T) :
    ∃ j < k, LocalLimit f T j := by
  cases k with
  | zero =>
    have le := h 1 (fun _ ↦ A) (fun _ ↦ ⟨inc,neg⟩) (fun i j ne ↦ (ne (Subsingleton.elim i j)).elim)
    omega
  | succ k =>
    refine ⟨k,Nat.lt_succ_self _,?_⟩
    intro n g hg
    exact Limit.beside h ⟨inc,neg⟩ n g fun i ↦
      ⟨⟨(hg i).1.trans sub,(hg i).2⟩,sep.mono_right (hg i).1⟩

end GroupOptimization.GeneralDeltaIP.Flow.Equality
