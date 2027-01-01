import GeneralDeltaIP.Paper6.PotentialDrawing

/-! # A list for each component when the cheapest row is selected at every key -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program

namespace Component

def Defaults (J : Component) (h : J.Live) (g d : ℕ) (X : List J.Point) :=
  (∀ y ∈ X, J.feasible y) ∧
  ∀ {H : Type} [AddCommGroup H] [Fintype H] (f : J.Point → H),
    Fintype.card H ≤ g → J.Labels d f →
    ∀ x, J.feasible x → ∃ y ∈ X, f y = f (J.standard h x.1) ∧ J.gain x ≤ J.gain y

theorem defaults {J : Component} (B : J.PlansFor) (h : J.Live) {g d : ℕ}
    {X : Points (J.N (J.networks B))}
    (hit : Hits g (3*d+1) J.budget (J.expanded (J.networks B)) (J.panel (J.networks B)).profit X) :
    J.Defaults h g d (X.map (J.answer (J.networks B) h)) := by
  constructor
  · intro y hy
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp hy
    exact (readPoint B h (hit.1 z m)).1
  intro H a fin f size lab x hx
  obtain ⟨z,hz,p,le⟩ := liftPoint B x hx
  obtain ⟨u,m,e,opt⟩ := hit.2 _ size (J.localTags _ h lab)
    _ (J.short B) (J.compatibleTags _ h lab) z hz
  refine ⟨_,List.mem_map.mpr ⟨u,m,rfl⟩,?_,?_⟩
  · simpa only [Function.comp_apply,answer,p] using e
  exact le_of_add_le_add_right ((le.trans opt).trans (readPoint B h (hit.1 u m)).2)

variable {Ω : Type} {E : Env Ω} {J : Ω → Component} {D : ∀ i, (J i).Plans}
  {x : ∀ i, Fin (J i).n → ℤ} {j : ∀ i, Fin (J i).s}

theorem keyCode (arg : SP E (fun i ↦ (J i).data)) (z : SP E (fun i ↦ .integerVector (x i)))
    (k : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .integerVector ((J i).key (j i) (x i))) := by
  have v (a : Fin 3) := siteValue z ((arg.snd.snd.snd.get k).get (i := fun _ ↦ a) (Run.const E a.val))
  exact Run.fixedVector fun a ↦ ((v (a+1)).subQ (v a)).congr fun _ ↦ by simp [key]

theorem standardCode (h : ∀ i, (J i).Live) (arg : SP E (fun i ↦ (J i).data))
    (z : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ (J i).code ((J i).standard (h i) (x i))) := by
  refine z.both (Q := fun _ _ ↦ True) (arg.snd.snd.fst.len.vec fun F l k ↦ ?_)
  have key := keyCode (arg.pull l) (z.pull l) k
  exact Rows.bestCode (E := F) (T := fun i ↦ (J i.1).T i.2) (fun i ↦ h i.1 i.2)
    ((arg.snd.snd.fst.pull l).get (i := fun i ↦ i.2) k) key

theorem decodeCode {X : ∀ i, Points ((J i).N (D i))} (h : ∀ i, (J i).Live)
    (arg : SP E (fun i ↦ (J i).data)) (z : SP E (fun i ↦ .list .integerVector (X i))) :
    SP E (fun i ↦ .list (J i).code ((X i).map ((J i).answer (D i) (h i)))) := by
  refine Run.listMap (x := X) (e := fun i ↦ @Value.integerVector ((J i).N (D i)))
    (d := fun i ↦ (J i).code) (f := fun i ↦ (J i).answer (D i) (h i)) z ?_
  intro F l b
  refine standardCode (J := fun i ↦ J i.1) (E := F) (h := fun i ↦ h i.1)
    (x := fun i ↦ (J i.1).project ((X i.1).get i.2)) (arg.pull l) ?_
  refine (arg.snd.fst.len.pull l).vector fun _ r j ↦ ?_
  exact (b.pull r).get (i := fun i ↦ i.2.castAdd ((J i.1.1).extra (D i.1.1))) j

theorem defaultLists (r g d : ℕ) (valid : ∀ i, (J i).Valid r) (h : ∀ i, (J i).Live)
    (seed : Act E (fun _ ↦ Seed.seed true)) (arg : Act E (fun i ↦ (J i).data)) :
    ∃ X : ∀ i, List (J i).Point, Act E (fun i ↦ .list (J i).code (X i)) ∧
      ∀ i, (J i).Defaults (h i) g d (X i) := by
  let B := fun i j ↦ Classical.choice ((J i).T j |>.build (h i j) ((valid i).scalar j))
  let D := fun i ↦ (J i).networks (B i)
  have net := mapAct seed arg fun _ z ↦ drawingCode (B := B) z
  have mat := mapAct seed (arg.pair net) fun _ z ↦ panelCode z.fst z.snd
  have lim := mapAct seed (arg.pair net) fun _ z ↦ limitCode z.fst z.snd
  have raw := mapAct seed (lim.pair mat) fun _ z ↦ Panel.systemCode (A := fun i ↦ (J i).panel (D i)) z.fst z.snd
  have size := mapAct seed arg fun _ z ↦ budgetCode z
  obtain ⟨X,out,hit⟩ := lists (C := fun i ↦ (J i).expanded (D i)) (w := fun i ↦ ((J i).panel (D i)).profit)
    g (3*d+1) r (fun i ↦ (J i).pack (D i) (valid i)) seed raw mat.snd.snd size
  have done := mapAct seed (arg.pair out) fun _ z ↦ decodeCode (D := D) (X := X) h z.fst z.snd
  exact ⟨_,done,fun i ↦ defaults (B i) (h i) (hit i)⟩

end Component

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
