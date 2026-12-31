import GeneralDeltaChallenges.ForestMatch
import GeneralDeltaIP.ForestAvoid.Results
import GeneralDeltaIP.ForestVote.Results

/-! # Matching opposite endpoint signs along a path or up to its terminals -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open scoped Classical

variable {V : Type} {T : Tree V} {H : Finset V} {u v : V}

private theorem delta_eq {a c : V → ℚ} {x y : ℚ}
    (eq : ∀ t ∈ T.path u v, a t * x = c t * y) :
    term a (T.P u) x - term c (T.P u) y = term a (T.P v) x - term c (T.P v) y := by
  funext t
  by_cases hit : t ∈ T.path u v
  · simp only [Pi.sub_apply,term,eq t hit,sub_self]
  have both : t ∈ T.P u ↔ t ∈ T.P v :=
    ⟨fun hu ↦ by_contra fun hv ↦ hit (Or.inl ⟨hu,hv⟩),
     fun hv ↦ by_contra fun hu ↦ hit (Or.inr ⟨hv,hu⟩)⟩
  simp only [Pi.sub_apply,term,mark,both]

private theorem at_terminal (T : Tree V) (a : V → ℚ) (x : ℚ) (h : u ∈ H) :
    term a (T.P u) x ∈ correction T H a := by
  have mem : term a (T.P u) 1 ∈ correction T H a :=
    Submodule.subset_span ⟨u,h,rfl⟩
  have eq : term a (T.P u) x = x • term a (T.P u) 1 := by
    funext t
    simp only [term,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq]
  exact Submodule.smul_mem _ _ mem

private theorem near_terminal {A : View → V → ℚ} {f : V → V} {R : View → Prop}
    {b : View → ℚ} (reg : T.Regions H f) (signs : ∀ i t, polarity (A i t))
    (all : ∀ i, R i) (hb : ∀ i, polarity (b i)) (clear : T.avoid H (disagree A b R) u v) :
    FitsOne T H A f R u b := by
  obtain ⟨z,hz,bt,off⟩ := clear
  obtain ⟨w,hw,sub,same⟩ := reg.shorter u v z hz bt
  obtain ⟨x,hx,agree⟩ := (voteWorks A f signs).2 b R (T.path u w) hb
    (Or.inl ⟨all 0,all 1⟩) same (off.mono_left sub) (Or.inl all)
  refine ⟨x,hx,fun i hi ↦ ?_⟩
  rw [delta_eq (agree i hi)]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (at_terminal T _ _ hw))
    (Submodule.mem_sup_right (at_terminal T _ _ hw))

private theorem opposite_column (T : Tree V) (a c : V → ℚ) (u v : V) (x y b : ℚ) :
    column T a u v x (-y) - column T c u v b (-b) =
      (term a (T.P u) x - term c (T.P u) b) -
      (term a (T.P v) y - term c (T.P v) b) := by
  funext t
  simp only [column,Pi.add_apply,Pi.sub_apply,term]
  ring

private theorem neg_sign {x : ℚ} (h : polarity x) : polarity (-x) := by
  rcases h with rfl|rfl <;> simp [polarity]

theorem alignOpposite : AlignOpposite := by
  intro V T H A f R u v b₁ b₂ reg signs opp hb clean
  rw [cleanColumn,ite_eq_left opp] at clean
  have whole (same : T.same f u v) (off : Disjoint (T.path u v) (disagree A b₁ R)) :
      Fits T H A f R u v b₁ b₂ := by
    obtain ⟨x,hx,agree⟩ := (voteWorks A f signs).2 b₁ R (T.path u v) hb
      (Or.inl ⟨opp.1 0,opp.1 1⟩) same off (Or.inl opp.1)
    refine ⟨x,-x,hx,neg_sign hx,fun i hi ↦ ?_⟩
    rw [opp.2 i,opposite_column,delta_eq (agree i hi),sub_self]
    exact Submodule.zero_mem _
  rcases avoid T H _ u v clean.1 clean.2 with ⟨none,off⟩ | left
  · exact whole (reg.whole u v none) off
  rcases avoid T H _ v u clean.2 clean.1 with ⟨none,off⟩ | right
  · have eq : T.path v u = T.path u v := Set.union_comm _ _
    have same := reg.whole v u none
    unfold Tree.same at same
    rw [eq] at off same
    exact whole same off
  obtain ⟨x,hx,good⟩ := near_terminal reg signs opp.1 hb left
  obtain ⟨y,hy,other⟩ := near_terminal reg signs opp.1 hb right
  refine ⟨x,-y,hx,neg_sign hy,fun i hi ↦ ?_⟩
  rw [opp.2 i,opposite_column]
  exact Submodule.sub_mem _ (good i hi) (other i hi)

end GroupOptimization.GeneralDeltaIP.ForestLift
