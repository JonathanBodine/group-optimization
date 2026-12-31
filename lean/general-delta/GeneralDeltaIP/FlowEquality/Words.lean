import GeneralDeltaChallenges.FlowEqualityCore
import GeneralDeltaIP.FlowEquality.Walk
import GeneralDeltaIP.SheetWord.Results

/-! # A cycle packing confined to one sheet projects to a binary word -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open GainGraphs PackingTransversals WallAccess Finset
open scoped Classical
open private unique_start ends from GeneralDeltaIP.SheetWord.Word

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R T U : Finset V} {S : Finset (State V)} {a b : G}

theorem Realized.zero : Realized f γ R 0 := ⟨∅,by simp⟩

theorem Realized.mono (h : Realized f γ R a) (sub : R ⊆ U) : Realized f γ U a := by
  obtain ⟨E,bal,eq,ends⟩ := h
  exact ⟨E,bal,eq,fun i hi ↦ ⟨sub (ends i hi).1,sub (ends i hi).2⟩⟩

theorem Realized.add (h : Realized f γ R a) (k : Realized f γ T b)
    (dis : Disjoint R T) (r : R ⊆ U) (t : T ⊆ U) : Realized f γ U (a+b) := by
  obtain ⟨E,bal,rfl,e⟩ := h
  obtain ⟨F,bal',rfl,f'⟩ := k
  have sep : Disjoint E F := disjoint_left.mpr fun i hi hj ↦
    disjoint_left.mp dis (e i hi).1 (f' i hj).1
  refine ⟨E ∪ F, by rw [sum_union sep,bal,bal',add_zero], sum_union sep, ?_⟩
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact ⟨r (e i h).1,r (e i h).2⟩
  exact ⟨t (f' i h).1,t (f' i h).2⟩

omit [AddCommGroup G] in
theorem reading (f : I → Dart V) (γ : I → G) (e : I × Bool) :
    (f e.1).Goes ((gainLift f γ).tail e) ((gainLift f γ).head e) := by
  rcases e with ⟨i,_|_⟩
  · exact Or.inr ⟨rfl,rfl⟩
  exact Or.inl ⟨rfl,rfl⟩

omit [AddCommGroup G] in
private theorem telescope {x y : State V} {L : List (I × Bool)}
    (h : Follows (gainLift f γ) x L y) :
    ((L.map Prod.fst).map (Values f)).sum = atom x - atom y := by
  induction L generalizing x with
  | nil =>
    obtain rfl : x = y := h
    simp
  | cons e L ih =>
    obtain ⟨rfl,h⟩ := h
    simp only [List.map_cons,List.sum_cons,ih h,Values,(reading f γ e).value]
    abel

theorem cycle_word (C : SimpleCycle (gainLift f γ)) (sheet : Sheet C.verts) :
    Realized f γ (sites C.verts) C.gain := by
  let L := C.arcs.map Prod.fst
  have tail (e) (he : e ∈ C.arcs) := (cycle_visit C).mp (tail_mem_verts _ he)
  have head (e) (he : e ∈ C.arcs) := (cycle_visit C).mp (head_mem_verts _ he)
  have nd : L.Nodup := by
    apply List.Nodup.map_on _ (C.nodupVerts.of_map _)
    intro e he d hd same
    apply List.inj_on_of_nodup_map C.nodupVerts he hd
    exact unique_start sheet (tail e he) (head e he) (tail d hd) (head d hd)
      (reading f γ e) (same.symm ▸ reading f γ d)
  refine ⟨L.toFinset, ?_, ?_, ?_⟩
  · rw [List.sum_toFinset _ nd, telescope C.follows, C.closed, sub_self]
  · rw [List.sum_toFinset _ nd]
    simp only [L,List.map_map]
    rfl
  intro i hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  exact ends (tail e he) (head e he) (reading f γ e)

private theorem pack_word (P : CyclePacking (gainLift f γ)) (sheet : Sheet S)
    (sub : ∀ C ∈ P.cycles, C.verts ⊆ S) : Realized f γ (sites S) P.totalGain := by
  rcases P with ⟨L,pw⟩
  induction L generalizing S with
  | nil => exact Realized.zero
  | cons C L ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp pw
    have inside := sub C (by simp)
    have next : ∀ Z ∈ L, Z.verts ⊆ S \ C.verts := by
      intro Z hz x hx
      exact mem_sdiff.mpr ⟨sub Z (List.mem_cons_of_mem _ hz) hx,
        fun bad ↦ disjoint_left.mp (sep Z hz) bad hx⟩
    have dis : Disjoint (sites C.verts) (sites (S \ C.verts)) := by
      apply disjoint_left.mpr
      intro v h k
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨y,hy,eq⟩ := mem_image.mp k
      obtain ⟨hy,ny⟩ := mem_sdiff.mp hy
      exact ny ((sheet.inj hy (inside hx) eq).symm ▸ hx)
    rw [CyclePacking.totalGain,List.map_cons,List.sum_cons]
    exact (cycle_word C (fun x hx k ↦ sheet x (inside hx) (inside k))).add
      (ih (S := S \ C.verts) (fun x hx k ↦ sheet x (sdiff_subset hx) (sdiff_subset k)) tail next)
      dis (sites_mono inside) (sites_mono sdiff_subset)

theorem sheet_realized (sheet : Sheet S) (g : G) (hg : g ∈ spectrumOn (gainLift f γ) S) :
    Realized f γ (sites S) g := by
  obtain ⟨P,hP,rfl⟩ := hg
  exact pack_word P sheet hP

end GroupOptimization.GeneralDeltaIP.Flow.Equality
