import GeneralDeltaIP.IndependentSet.Results
import GeneralDeltaIP.FlowEqualityGeometry.Batch

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

def Stays (f : I → Dart V) (γ : I → G) (R : Finset V) (H : AddSubgroup G) (l : ℕ) : Prop :=
  ∀ X : Finset V, X.card ≤ l → ∃ T, Hub f (R \ X) T ∧ H ≤ gains f γ (sites T)

theorem Stays.shrink {H : AddSubgroup G} (persist : Stays f γ R H l) {m : ℕ} (le : m ≤ l) :
    Stays f γ R H m := fun X sz ↦ persist X (sz.trans le)

namespace Batch

variable {M : Rack f γ R h l t} {H D : AddSubgroup G} (B : Batch M)

theorem obstruction (keep : Stays f γ R H l)
    (tests : ∀ j, M.Test (B.idx j) (B.X j) H D a b) : False := by
  obtain ⟨T,hub,big⟩ := keep B.Y B.size
  obtain ⟨k,hk⟩ := M.clean _ B.size
  have center := (M.hub _ B.size _ hub k hk).1
  have invariant {g} (p : Trip f γ (↑(R \ B.Y)) Set.univ (M.mid k) (M.mid k) g) : g ∈ D := by
    suffices value a true 0 + g - value a true 0 ∈ D by simpa [value]
    apply B.bridge (fun d u e v z ↦ value a d u + z - value a e v ∈ D)
      _ _ (B.center hk) (B.center hk) p
    · intro d u e v z g m n s₁ s₂
      convert D.add_mem s₁ s₂ using 1
      abel
    exact fun j _ _ _ _ _ _ _ ↦ Rack.score (tests j) (B.small j)
  apply (tests 0).proper
  apply big.trans
  rw [gains,AddSubgroup.closure_le]
  rintro _ ⟨C,sub,rfl⟩
  obtain ⟨x,hx,cycle⟩ := Trip.cycle C (sub.trans hub.sub)
  have mem : x ∈ T := by
    obtain ⟨z,hz,e⟩ := mem_image.mp (sub hx)
    rcases mate_cases e with h|h
    · exact h ▸ hz
    have eq := congrArg mate h
    rw [mate_twice] at eq
    exact eq ▸ hub.stable _ hz
  obtain ⟨u,first⟩ := Trip.hub hub γ center mem
  obtain ⟨v,last⟩ := Trip.hub hub γ mem center
  change C.gain ∈ D
  convert D.sub_mem (invariant ((first.trans cycle).trans last))
    (invariant (first.trans last)) using 1
  abel

theorem wrapped (keep : Stays f γ R H l) (wrap : M.Wrap) (d : Bool)
    (fail : ∀ j, ¬ M.Turns (B.idx j) (B.X j) d) : False := by
  obtain ⟨T,hub,_⟩ := keep B.Y B.size
  obtain ⟨k,hk⟩ := M.clean _ B.size
  have center := (M.hub _ B.size _ hub k hk).1
  obtain ⟨x,hx,mark⟩ : ∃ x ∈ T, B.Mark x d 0 := by
    cases d
    · exact ⟨_,hub.stable _ center,B.flip (B.center hk)⟩
    exact ⟨_,center,B.center hk⟩
  obtain ⟨g,path⟩ := Trip.hub hub γ hx (hub.stable _ hx)
  have ne : d = d → (!d) = d := by
    refine B.bridge (fun a _ b _ _ ↦ a = d → b = d)
      (fun _ _ _ _ _ _ _ _ h₁ h₂ ↦ h₂ ∘ h₁) ?_ mark (B.flip mark) path
    rintro j _ _ _ _ _ _ _ h₁ h₂ p rfl
    exact Rack.rigid wrap (B.small j) (fail j) h₁ h₂ p
  cases d <;> exact Bool.noConfusion (ne rfl)

end Batch

def enough (t L c : ℕ) : Prop :=
  ∀ F : Fin t → Finset (Fin t), (∀ i, (F i).card ≤ L) →
    ∃ e : Fin (c*2+1) ↪ Fin t, ∀ i j, i ≠ j → e j ∉ F (e i)

def colors (h : ℕ) := 2 + 2^h * (h*h)

theorem enough_exists (L c : ℕ) : ∃ t, enough t L c := by
  obtain ⟨t,_,proof⟩ := independentSet (c*2+1) L
  exact ⟨t,proof⟩

theorem triple {M : Rack f γ R h l t} {L c : ℕ} {C : Type} [Fintype C]
    (rich : enough t L c) (bound : Fintype.card C ≤ c) (small : 3*L ≤ l)
    (P : Fin t → Finset V → C → Prop)
    (each : ∀ i, ∃ X : Finset V, X.card ≤ L ∧ ∃ d, P i X d) :
    ∃ (B : Batch M) (d : C), ∀ j, P (B.idx j) (B.X j) d := by
  choose X size d prop using each
  obtain ⟨e,inD⟩ := rich (fun i ↦ M.dirty (X i)) fun i ↦ (M.hit _).trans (size i)
  have large : (univ : Finset C).card * 2 < (univ : Finset (Fin (c*2+1))).card := by
    rw [card_univ,card_univ,Fintype.card_fin]
    omega
  obtain ⟨z,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := d ∘ e) (fun _ _ ↦ mem_univ _) large
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq (show 3 ≤ _ from many)
  let a := ((S.equivFinOfCardEq card).symm.toEmbedding.trans (Function.Embedding.subtype _))
  let b := a.trans e
  let Y := fun j ↦ X (b j)
  let B : Batch M := {
    idx := b
    X := Y
    Y := univ.biUnion Y
    sub := fun j ↦ subset_biUnion_of_mem Y (mem_univ j)
    size := by
      refine (card_biUnion_le).trans ((sum_le_sum (g := fun _ ↦ L)
        (fun j _ ↦ size _)).trans ?_)
      simpa using small
    good := fun i j ne ↦ inD _ _ (a.injective.ne ne) }
  refine ⟨B,z,fun j ↦ ?_⟩
  have eq : d (b j) = z := (mem_filter.mp (sub ((S.equivFinOfCardEq card).symm j).property)).2
  exact eq ▸ prop (b j)

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
