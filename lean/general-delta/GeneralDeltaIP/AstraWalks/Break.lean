import GeneralDeltaIP.AstraWalks.Blocks
import GeneralDeltaIP.AstraWalks.Heads
import GeneralDeltaIP.AstraWalks.Losses

/-! # Forward departures already force the fence at the K.7 threshold

Use complete marked segments in the original direction and forbid reverse
departures. Every selected representative then yields a negative return
along its own segment. This contradicts the packing hypothesis directly.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

variable [Fintype V] {t c : ℕ}

omit [Fintype V] in
private theorem subRequest (K : Fin c → List (State V)) (sheet : Sheet (forward K))
    (i : Fin c) (sub : S ⊆ (K i).toFinset) (marks : sites S ⊆ A)
    (P : Linkage (directed f) n) (starts : P.starts ⊆ S) (ends : P.ends ⊆ S.image mate)
    (e : Fin t ↪ Fin n)
    (avoid : ∀ j, i ≠ j → ∀ a, Disjoint (used (P.paths (e a)).verts) (used (K j))) :
    ∃ U ⊆ (K i).toFinset, Joins (exterior (directed f) (forward K)) U (U.image mate) t ∧
      Heads f A U := by
  let L := Tracks.pick P e
  obtain ⟨Q,inc,ok,hd,join⟩ := trimmed L sheet (sub.trans (on_segment K i))
    ((Tracks.pick_ends P e).1.trans starts) ((Tracks.pick_ends P e).2.trans ends) marks
  refine ⟨_,?_,join,hd⟩
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact home_only (fun j ne ↦ avoid j ne a) (inc a (List.head_mem _)) rfl (ok a).1
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  obtain ⟨a,_,rfl⟩ := mem_image.mp hy
  exact home_only (fun j ne ↦ avoid j ne a) (inc a (List.getLast_mem _)) rfl (ok a).2

set_option maxHeartbeats 1200000 in
theorem force (par : Adequate r b k w) (M : Marked f L A Ω d)
    (pack : (lift (Set.range f)).Pack univ q) (hc : q < c)
    (size : required q r b k w c t ≤ d) : Rungs f A (directed f) r b 10 := by
  by_contra no
  let u := request q r b k w c
  let n := quota q r b k w c
  let η : ℝ := 1/(2*(c : ℝ))
  let z := rows r b k w
  let B := limit r b k w n η
  let N := 1+c+c^2*B
  have pos : 0 < c := by omega
  have big : 16*c*z ≤ n := le_max_right ..
  have nu : 2*u ≤ n := le_max_left ..
  have nz : 0 < z := (counts par n).1.trans_le (counts par n).2.1
  have hn : 0 < n := lt_of_lt_of_le (by positivity) big
  have room : N*n ≤ d := (Nat.mul_le_mul_left N (by omega : n ≤ 2*n+(B+1)*t)).trans size
  obtain ⟨Q,T,ref,sh,h⟩ := blocks M N hn room
  have small : 0 < η := by unfold η; positivity
  have le : η ≤ 1 := by
    have one : 1 ≤ (c : ℝ) := by exact_mod_cast pos
    exact (div_le_iff₀ (by positivity : 0 < 2*(c : ℝ))).mpr (by linarith)
  have bd : 8*(z : ℝ) ≤ η*n := by
    have e : 16*(c : ℝ)*z ≤ n := by exact_mod_cast big
    unfold η
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have family (i) : ∃ P : Linkage (directed f) n, P.starts ⊆ T i ∧ P.ends ⊆ (T i).image mate ∧
      (dense P Q η).card ≤ B := by
    have sheet := sh.shrink ((h i).1.trans (on_segment (fun j ↦ (Q.paths j).verts) i))
    have marks := (h i).2.1
    have len := (h i).2.2
    have same : ((T i).image mate).card = (T i).card := card_image_of_injective _ mate_inj
    have j := linking f L A Ω d M _ _ sheet sheet.opposite marks
      (by rw [same_sites]; exact marks) n len (by rwa [same])
    exact sparse par no (displayed f) ref sheet j small le bd
  choose P l a heavy using family
  obtain ⟨e,light⟩ := independent (fun i ↦ dense (P i) Q η) heavy (show 1+c+c^2*B ≤ N from le_rfl)
  let K := fun i ↦ (Q.paths (e i)).verts
  have phy : PhysicalPaths (directed f) K :=
    ⟨fun i ↦ ref.1.1 (e i),fun i j ne ↦ ref.1.2 (e.injective.ne ne)⟩
  have sheet : Sheet (forward K) := sh.shrink (forward_select (fun j ↦ (Q.paths j).verts) e)
  have offer (i : Fin c) : ∃ U ⊆ (K i).toFinset,
      Joins (exterior (directed f) (forward K)) U (U.image mate) u ∧ Heads f A U := by
    obtain ⟨g,avoid⟩ := spare (P (e i)) K i pos (fun j ne ↦ lt_of_not_ge fun hit ↦
      light i j ne (mem_filter.mpr ⟨mem_univ _,hit⟩)) nu
    exact subRequest K sheet i (h _).1 (h _).2.1 _ (l _) (a _) g avoid
  choose U sub join hd using offer
  have paths := representatives _ _ _ _ _ par f L A Ω d M pack no c pos _
    (exterior_display (displayed f) (forward K)) U
    (fun i ↦ ⟨sheet.shrink ((sub i).trans (on_segment K i)),join i,hd i⟩)
  have limit := plainReturn f univ q c K
  rw [all_graph] at limit
  exact hc.not_ge (limit phy pack U sub paths)

theorem markCycles : MarkCycles := by
  intro q r b k w par V I _ f L A Ω d M pack no c a hc _ size
  exact (no (force par M pack hc size)).elim

theorem markFence : MarkFence := by
  intro q r b ℓ hr hb _
  obtain ⟨k,w,par⟩ := adequate r b hr hb
  refine ⟨max (ℓ+1) (required q r b k w (q+1) 1),by omega,?_⟩
  intro V I _ f L A Ω d M size pack
  refine ⟨force par M pack (Nat.lt_succ_self _) ((le_max_right ..).trans size),?_⟩
  intro F dis h X small
  exact (losses f L A Ω d M F.cols le_rfl dis h X (by omega)).trans
    (Nat.mul_le_mul_right _ (by decide))

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
