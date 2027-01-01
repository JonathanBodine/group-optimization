import TrimodularIP.BitCode.TabulateAct
import GeneralDeltaIP.Paper6.PotentialFixCode

/-! # Running every sparse exception pattern for one component -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program

namespace Component

variable (J : Component)

def Covers (g d : ℕ) (X : List J.Point) :=
  (∀ y ∈ X, J.feasible y) ∧
  ∀ {H : Type} [AddCommGroup H] [Fintype H] (f : J.Point → H),
    Fintype.card H ≤ g → J.Labels d f →
    ∀ x, J.feasible x → ∃ y ∈ X, f y = f x ∧ J.gain x ≤ J.gain y

def Trial (g d : ℕ) (h : J.Live) (v : J.Guess) (out : Value) :=
  ∃ X, out = .list J.code (X.map (J.restore v)) ∧ (J.restrict v).Defaults h g d X

theorem combine {t g d : ℕ} (h : J.Live)
    (hit : ∀ H : Type, ∀ [AddCommGroup H] [Fintype H], Fintype.card H ≤ g → PolyHit.HitAt H (d+1) t)
    {m : ℕ} (v : Fin m → J.Guess) (all : ∀ w ∈ Sparse.guesses J.widths t, ∃ i, v i = w)
    (X : ∀ i, List (J.restrict (v i)).Point) (ok : ∀ i, (J.restrict (v i)).Defaults h g d (X i)) :
    J.Covers g d (List.ofFn (fun i ↦ (X i).map (J.restore (v i)))).flatten := by
  constructor
  · intro y hy
    obtain ⟨Y,m,b⟩ := List.mem_flatten.mp hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    obtain ⟨u,a,rfl⟩ := List.mem_map.mp b
    exact (ok i).1 _ a
  intro H a fin f size lab x hx
  obtain ⟨S,k,e⟩ := switchRows x.1 (J.standard h x.1).2 x.2 lab (hit H size)
  obtain ⟨i,iv⟩ := all _ (Sparse.covers J.widths x.2 t S k)
  have same : J.restore (v i) x = x := by rw [iv]; exact J.sat _ _
  have yes : (J.restrict (v i)).feasible x := (J.restore_ok _ _).mp (by rw [same]; exact hx)
  obtain ⟨u,b,p,q⟩ := (ok i).2 (f ∘ J.restore (v i)) size (J.restore_label lab _) x yes
  refine ⟨_,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_map.mpr ⟨u,b,rfl⟩⟩,?_,?_⟩
  · refine p.trans ?_
    simp only [Function.comp_apply]
    rw [iv,J.vary_eq]
    exact e
  rw [restore_gain]
  rw [← J.restore_gain (v i) x,same] at q
  exact q

variable {Ω : Type} {E : Env Ω} {J : Ω → Component} {v : ∀ i, (J i).Guess}

theorem trial (r g d : ℕ) (valid : ∀ i, (J i).Valid r) (h : ∀ i, (J i).Live)
    (seed : Act E (fun _ ↦ Seed.seed true)) (arg : Act E (fun i ↦ (J i).data))
    (key : Act E (fun i ↦ Sparse.code (J i).widths (v i))) :
    Computes E (fun i ↦ (J i).Trial g d (h i) (v i)) := by
  have data := mapAct seed (arg.pair key) fun _ z ↦ restrictCode (J := J) (v := v) z.fst z.snd
  obtain ⟨X,out,ok⟩ := defaultLists (J := fun i ↦ (J i).restrict (v i)) r g d
    (fun i ↦ (J i).forces (valid i) (v i)) h seed data
  have rows := mapAct seed ((arg.pair key).pair out) fun _ z ↦
    translateCode (J := J) (v := v) (X := X) z.fst.fst z.fst.snd z.snd
  exact ⟨_,rows,fun i ↦ ⟨X i,rfl,ok i⟩⟩

theorem liveLists (r g d : ℕ) (valid : ∀ i, (J i).Valid r) (h : ∀ i, (J i).Live)
    (seed : Act E (fun _ ↦ Seed.seed true)) (arg : Act E (fun i ↦ (J i).data)) :
    Computes E (fun i out ↦ ∃ X, out = .list (J i).code X ∧ (J i).Covers g d X) := by
  obtain ⟨t,hit⟩ := PolyHit.polynomialHits g (d+1)
  let G := fun i ↦ Sparse.guesses (J i).widths t
  have guesses := mapAct seed arg fun _ z ↦ guessesCode (J := J) t z
  let P := fun i j ↦ (J i).Trial g d (h i) ((G i).get j)
  let m := fun i ↦ (G i).length
  have body : ∀ F : Env (Steps m),
      Act F (fun i ↦ .pair (Seed.seed true) (.pair (J i.1).data
        (.list (Sparse.code (J i.1).widths) (G i.1)))) →
      Act F (fun i ↦ .idx i.2.val) → Computes F (fun i ↦ P i.1 i.2) := by
    intro F a j
    have key := mapAct a.fst (a.snd.snd.pair j) fun _ v ↦ v.fst.get (i := fun i ↦ i.2) v.snd
    exact trial (J := fun i ↦ J i.1) (v := fun i ↦ (G i.1).get i.2) r g d
      (fun i ↦ valid i.1) (fun i ↦ h i.1) a.fst a.snd.fst key
  obtain ⟨y,out,ok⟩ := tabulateAct (n := m) (p := P) (seed.pair (arg.pair guesses)) guesses.len body
  choose X eq spec using ok
  let U := fun i j ↦ (X i j).map ((J i).restore ((G i).get j))
  have grouped : Act E (fun i ↦ .list (.list (J i).code) (List.ofFn (U i))) := by
    refine actCongr out fun i ↦ ?_
    refine Eq.trans ?_ (ofFnCode _ _)
    exact congrArg (Value.vec (m i)) (funext (eq i))
  have ans := mapAct seed grouped fun _ u ↦ u.flattenList
  exact ⟨_,ans,fun i ↦ ⟨_,rfl,(J i).combine (h i) hit (G i).get
    (fun _ m ↦ List.mem_iff_get.mp m) (X i) (spec i)⟩⟩

end Component

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
