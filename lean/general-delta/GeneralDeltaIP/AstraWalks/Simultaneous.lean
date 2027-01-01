import GeneralDeltaIP.AstraWalks.Requests

/-! # K.6. Simultaneous representatives at the stated recursive thresholds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

variable [Fintype V]

theorem half {r₀ b₀ : ℕ} (par : Adequate r₀ b₀ k w)
    (no : ¬ Rungs f A (directed f) r₀ b₀ 10) (d : Displays f D)
    (ref : References f A Q)
    (T : Fin m → Finset (State V))
    (req : ∀ i, Sheet (T i) ∧ Joins D (T i) ((T i).image mate) n)
    (big : m * limit r₀ b₀ k w n (1/2) < r)
    (room : 16*rows r₀ b₀ k w ≤ n) (t : ℕ) (le : 2*t ≤ n) :
    ∃ j, ∀ i, Joins (spanIn D {v | v.1 ∉ used (Q.paths j).verts})
        (T i) ((T i).image mate) t := by
  have e : 8*(rows r₀ b₀ k w : ℝ) ≤ (1/2:ℝ)*n := by
    have h : 16*(rows r₀ b₀ k w : ℝ) ≤ n := by exact_mod_cast room
    linarith
  choose P l a b using fun i ↦ sparse par no d ref (req i).1 (req i).2
    (by norm_num) (by norm_num) e
  let bad i := dense (P i) Q (1/2)
  have count : (univ.biUnion bad).card < (univ : Finset (Fin r)).card := calc
    _ ≤ ∑ i, (bad i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin m, limit r₀ b₀ k w n (1/2) := sum_le_sum fun i _ ↦ b i
    _ < _ := by simpa using big
  obtain ⟨j,_,good⟩ := exists_mem_notMem_of_card_lt_card count
  refine ⟨j,?_⟩
  intro i
  apply avoidSites (P i) (l i) (a i)
  let Z := univ.filter fun v ↦ ¬ Disjoint (used ((P i).paths v).verts) (used (Q.paths j).verts)
  have small : (Z.card : ℝ) < 1/2*(n : ℝ) :=
    lt_of_not_ge fun hit ↦ good (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hit⟩⟩)
  have h : 2*Z.card < n := by exact_mod_cast (show 2*(Z.card : ℝ) < n by linarith)
  change t + Z.card ≤ n
  omega

theorem representatives : Representatives := by
  intro q r b k w par V I _ f L A Ω d _ pack no j hj
  induction j with
  | zero => omega
  | succ j ih =>
    intro D disp T req
    obtain ⟨sh,joins,heads⟩ := req 0
    obtain ⟨U,sub,size,m,R,cnt,paths,dis⟩ := looseLinkage f D disp q pack _ _ sh joins
    have reg (i) := (paths i).mono sub
    cases j with
    | zero =>
      rw [request] at size
      let i : Fin m := ⟨0,by omega⟩
      refine ⟨fun _ ↦ R i,fun l ↦ ?_,?_⟩
      · rw [show l = 0 by omega]
        exact reg i
      exact fun _ _ ne ↦ (ne (by omega)).elim
    | succ j =>
      let a := request q r b k w (j+1)
      let u := max (2*a) (16*rows r b k w)
      have formula : request q r b k w (j+2) = max u (q+2*((j+1)*limit r b k w u (1/2)+1)) := by
        rw [request]
      have next (i : Fin (j+1)) : Sheet (T i.succ) ∧ Joins D (T i.succ) ((T i.succ).image mate) u :=
        ⟨(req _).1,(req _).2.1.thin (formula.symm ▸ le_max_left ..)⟩
      rw [formula] at size
      obtain ⟨Q,ref,eq⟩ := rounded reg dis heads
      obtain ⟨i,good⟩ := half par no disp ref _ next (by omega) (le_max_right ..) a (le_max_left ..)
      rw [eq i] at good
      apply Samples.cons (fun i ↦ (req i).1) (reg i)
      apply ih (by omega) _ (disp.delete _) (fun i ↦ T i.succ)
      exact fun l ↦ ⟨(req _).1,good l,(req _).2.2⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
