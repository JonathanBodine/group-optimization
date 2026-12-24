import TrimodularIP.Program

/-! # A counted loop with an existential output at each step

Generate the body once on the entire family of admissible intermediate
states. Use this same body on the resulting trajectory. Uniform word
and bit bounds on all states are explicit hypotheses, as in Run.fold.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {X : Ω → ℕ → Type}
  {enc : ∀ u k, X u k → Value} {init : ∀ u, X u 0}

abbrev States (n : Ω → ℕ) (X : Ω → ℕ → Type) := Σ i : Steps n, X i.1 i.2.val

def walk (n : Ω → ℕ) (X : Ω → ℕ → Type) (init : ∀ u, X u 0)
    (step : ∀ i : States n X, X i.1.1 (i.1.2.val + 1))
    (u : Ω) : ∀ k, k ≤ n u → X u k
  | 0,_ => init u
  | k+1,h => step ⟨⟨u,k,h⟩,walk n X init step u k (by omega)⟩

theorem iterate (count : SP E (fun u ↦ .idx (n u))) (start : SP E (fun u ↦ enc u 0 (init u)))
    (words : Time (fun i : States n X ↦ E.N i.1.1)
      (fun i ↦ (enc i.1.1 i.1.2.val i.2).words))
    (bits : Small (fun i : States n X ↦ E.N i.1.1) (fun i ↦ E.pre i.1.1)
      (fun i ↦ (enc i.1.1 i.1.2.val i.2).width))
    (body : ∀ D : Env (States n X), Lift D E (fun i ↦ i.1.1) →
      SP D (fun i ↦ .idx i.1.2.val) → SP D (fun i ↦ enc i.1.1 i.1.2.val i.2) →
      ∃ next : ∀ i : States n X, X i.1.1 (i.1.2.val + 1),
        SP D (fun i ↦ enc i.1.1 (i.1.2.val + 1) (next i))) :
    ∃ out : ∀ u, X u (n u), SP E (fun u ↦ enc u (n u) (out u)) := by
  let π := fun i : States n X ↦ i.1.1
  let source := fun i : States n X ↦ Value.pair (E.src (π i))
    (.pair (.idx i.1.2.val) (enc (π i) i.1.2.val i.2))
  have hi : Time (fun i ↦ E.N (π i)) (fun i ↦ (Value.idx i.1.2.val).words) :=
    (count.idx_time.pull π).mono fun i ↦ i.1.2.isLt
  let D : Env (States n X) := ⟨fun i ↦ E.oracle (π i),fun i ↦ E.N (π i),source,
    fun i ↦ E.pre (π i),((E.words.pull π).add ((hi.add words).add (.const 1))).add (.const 1),
    (E.width.pull π).max ((Small.const 0).max bits)⟩
  have h : SP D source := Run.arg D
  obtain ⟨next,hn⟩ := body D ⟨fun _ ↦ rfl,rfl,fun _ _ h ↦ h,h.fst⟩ h.snd.fst h.snd.snd
  let w := walk n X init next
  let s := fun u k ↦ if h : k ≤ n u then enc u k (w u k h) else Value.idx 0
  let f := fun i : Steps n ↦ (⟨i,w i.1 i.2.val i.2.isLt.le⟩ : States n X)
  have hf (i : Steps n) : s i.1 i.2.val = enc i.1 i.2.val (f i).2 :=
    dite_eq_left i.2.isLt.le
  refine ⟨fun u ↦ w u _ le_rfl,?_⟩
  suffices SP E (fun u ↦ s u (n u)) from this.congr fun u ↦ dite_eq_left le_rfl
  refine count.fold (s := s) (start.congr fun u ↦ ?_) ⟨?_,?_⟩ ?_
  · simp [s,w,walk]
  · exact (words.pull f).mono fun i ↦ by rw [hf]
  · exact ((bits.pull f).restrict (fun _ _ h ↦ h.1)).mono fun i ↦ by rw [hf]
  intro F l hj hs
  have hf' : Lift F D f :=
    ⟨l.oracle,l.dim,l.pre,l.src.both (hj.both (hs.congr hf))⟩
  refine (hn.pull hf').congr fun i ↦ ?_
  unfold s
  rw [dite_eq_left (show i.2.val + 1 ≤ n i.1 from i.2.isLt)]
  rfl

end GroupOptimization.TrimodularIP.RepresentativeCode
