import GeneralDeltaIP.Paper6.PotentialTrial

/-! # Restricting arbitrary cross-component label terms and switching components -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Cluster

variable (P : Cluster) {g d t : ℕ} {H : Type} [AddCommGroup H]

def place (j : Fin P.q) : (Fin (P.part j).n → ℤ) →+ P.Variable where
  toFun z := Pi.single j z
  map_zero' := by simp
  map_add' := by
    intro x y
    funext i
    by_cases e : i = j
    · subst i
      simp
    simp [Pi.single_eq_of_ne e]

theorem restrictLabels {f : P.Point → H} (hf : P.Labels d f) (x : P.Point) (j : Fin P.q) :
    (P.part j).Labels d (fun y ↦ f (Function.update x j y)) := by
  obtain ⟨a,b,t,p,e⟩ := hf
  let z : P.Variable := Function.update (fun i ↦ (x i).1) j 0
  refine ⟨a.comp (P.place j),a z,b,fun i y ↦ t i (Function.update x j y),?_,?_⟩
  · intro i
    obtain ⟨S,k,dep⟩ := p i
    let R := univ.filter fun u : Fin (P.part j).s ↦ (⟨j,u⟩ : P.Index) ∈ S
    have card : R.card ≤ S.card := by
      apply card_le_card_of_injOn (fun u ↦ (⟨j,u⟩ : P.Index))
      · exact fun u h ↦ (mem_filter.mp h).2
      intro u _ v _ eq
      simpa using eq
    refine ⟨R,card.trans k,fun u v eq ↦ dep _ _ ?_⟩
    rintro ⟨l,w⟩ hw
    by_cases ne : l = j
    · subst l
      simpa [selection] using eq w (mem_filter.mpr ⟨mem_univ _,hw⟩)
    simp [selection,ne]
  intro y
  dsimp only
  rw [e,AddMonoidHom.comp_apply,← map_add]
  congr 2
  funext i
  by_cases eq : i = j
  · subst i
    simp [place,z]
  simp [place,eq,z,Pi.single_eq_of_ne]

theorem split (z : P.Variable) : (∑ i, P.place i (z i)) = z := by
  funext i
  refine (Finset.sum_apply (M := fun i ↦ Fin (P.part i).n → ℤ) i univ (fun j ↦ P.place j (z j))).trans ?_
  rw [sum_eq_single i]
  · simp [place]
  · intro j _ ne
    exact Pi.single_eq_of_ne ne.symm _
  simp

theorem switchParts (x y : P.Point) {f : P.Point → H} (lab : P.Labels d f)
    (hit : PolyHit.HitAt H (d+1) t) :
    ∃ S : Finset (Fin P.q), S.card ≤ t ∧ f (vary x y S) = f y := by
  have deg : PolyHit.Degree (d+1) (fun S ↦ f (vary x y S)) := by
    obtain ⟨a,m,b,p,e⟩ := lab
    simp only [e]
    apply PolyHit.Degree.add
    · let v := fun (i : Fin P.q) (S : Finset (Fin P.q)) ↦ a (P.place i (vary x y S i).1)
      have eq : (fun S ↦ a fun i ↦ (vary x y S i).1) = fun S ↦ ∑ i, v i S := by
        funext S
        unfold v
        rw [← map_sum,P.split]
      rw [eq]
      refine PolyHit.Degree.sum (f := v) fun i _ ↦ PolyHit.localDegree {i} _ (by simp) ?_
      intro S T q
      simp [v,vary,q i (mem_singleton_self _)]
    refine PolyHit.Degree.sum (f := fun i S ↦ b i (vary x y S)) ?_
    intro i _
    obtain ⟨R,k,h⟩ := p i
    refine PolyHit.localDegree (R.image Sigma.fst) _ (card_image_le.trans (by omega)) ?_
    intro S T agree
    exact h _ _ fun w hw ↦ by simp [selection,vary,agree _ (mem_image_of_mem _ hw)]
  obtain ⟨S,k,e⟩ := sparseLabel hit deg
  have z : vary x y univ = y := by funext; simp [vary]
  exact ⟨S,k,by simpa only [z] using e⟩

abbrev Stock := ∀ i, List (P.part i).Point

theorem replace [Fintype H] {f : P.Point → H} (lab : P.Labels d f) (size : Fintype.card H ≤ g)
    {X : P.Stock} (ok : ∀ i, (P.part i).Covers g d (X i)) (x : P.Point) (hx : P.feasible x) :
    ∃ y : P.Point, (∀ i, y i ∈ X i) ∧ f y = f x ∧ P.gain x ≤ P.gain y := by
  have all (S : Finset (Fin P.q)) : ∃ y : P.Point, P.feasible y ∧
      (∀ i ∈ S, y i ∈ X i) ∧ f y = f x ∧ P.gain x ≤ P.gain y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨x,hx,by simp,rfl,le_rfl⟩
    | @insert i S _ ih =>
      obtain ⟨y,hy,m,e,b⟩ := ih
      obtain ⟨z,k,w,a⟩ := (ok i).2 _ size (P.restrictLabels lab y i) (y i) (hy i)
      refine ⟨Function.update y i z,?_,?_,?_,b.trans ?_⟩
      · intro j
        by_cases ne : j = i
        · subst j
          simpa using (ok i).1 _ k
        simpa [ne] using hy j
      · intro j h
        by_cases ne : j = i
        · subst j
          simpa using k
        simpa [ne] using m j ((mem_insert.mp h).resolve_left ne)
      · simpa using w.trans (by simpa using e)
      refine sum_le_sum fun j _ ↦ ?_
      by_cases ne : j = i
      · subst j
        simpa using a
      simp [ne]
  obtain ⟨y,_,m,e,b⟩ := all univ
  exact ⟨y,fun i ↦ m i (mem_univ _),e,b⟩

end Cluster

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
