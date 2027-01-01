import GeneralDeltaIP.AstraRegular.GridLayers

/-! # A grid from projectively normalized pair differences -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

namespace GridBasis



variable {n : ℕ}

def start : Edge n → Vertex n :=
  Sum.elim (fun a ↦ (a.1.castSucc,a.2)) (fun a ↦ (a.1,a.2.castSucc))

def finish : Edge n → Vertex n :=
  Sum.elim (fun a ↦ (a.1.succ,a.2)) (fun a ↦ (a.1,a.2.succ))

def level (a : Vertex n) := a.1.val + a.2.val

theorem rise (e : Edge n) : level (start e) < level (finish e) := by
  cases e <;> simp [start,finish,level]

theorem different (e : Edge n) : start e ≠ finish e :=
  fun h ↦ (rise e).ne (congrArg level h)

theorem value (p : Vertex n → 𝕜) (e : Edge n) :
    difference 𝕜 n p e = p (start e) - p (finish e) := by
  cases e <;> rfl

private theorem endpoints {e f : Edge n} (a : start e = start f) (b : finish e = finish f) :
    e = f := by
  have ne (x : Fin n) : x.castSucc ≠ x.succ :=
    (show x.castSucc < x.succ from Nat.lt_succ_self x.val).ne
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;> rcases f with ⟨k,l⟩|⟨k,l⟩ <;>
    simp [start,finish] at a b ⊢
  · exact a
  · exact (ne i (a.1.trans b.1.symm)).elim
  · exact (ne k (a.1.symm.trans b.1)).elim
  exact a

theorem distinguish {e f : Edge n}
    (same : ∀ p : Vertex n → 𝕜, difference 𝕜 n p e = 0 ↔ difference 𝕜 n p f = 0) :
    e = f := by
  have test (p) := same p
  simp only [value] at test
  have swap {u v : Edge n} (ne : start u ≠ start v)
      (eq : ∀ p : Vertex n → 𝕜, p (start u) - p (finish u) = 0 ↔
        p (start v) - p (finish v) = 0) : start u = finish v := by
    by_contra miss
    have h := eq (Pi.single (start u) 1)
    simp [(different u).symm,ne.symm,Ne.symm miss] at h
  have first : start e = start f := by
    by_contra miss
    have a := rise e
    have b := rise f
    rw [swap miss test] at a
    rw [swap (Ne.symm miss) (fun p ↦ (test p).symm)] at b
    exact (lt_asymm a b)
  apply endpoints first
  by_contra miss
  have h := test (Pi.single (finish e) 1)
  rw [first] at h
  simp [Ne.symm miss,← first,different e] at h

end GridBasis

end

section

open GridBasis Replication

theorem gridBasis : GridBasis 𝕜 := by
  intro E _ n U J rank size z nonzero pairSum
  have enough : Nonempty (Vertex n ↪ J) := by
    apply Embedding.nonempty_of_card_le
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at size
    simpa [Vertex,pow_two] using size
  obtain ⟨v⟩ := enough
  have full : project U J = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact rank
  let pot (x : Bits 𝕜 E) (i : Vertex n) := x (v i) / z (v i)
  have lift (p : Vertex n → 𝕜) : ∃ x ∈ U, pot x = p := by
    let q := fun i ↦ p i * z (v i)
    have mem : extend v q 0 ∈ project U J := full.ge Submodule.mem_top
    obtain ⟨x,hx,h⟩ := mem_project.mp mem
    refine ⟨x,hx,funext fun i ↦ ?_⟩
    have e : x (v i) = p i * z (v i) := (congrFun h (v i)).trans (v.injective.extend_apply q 0 i)
    exact (congrArg (· / z (v i)) e).trans (mul_div_cancel_right₀ (p i) (nonzero _ (v i).property))
  have edge (e : Edge n) : ∃ (a : E) (b : 𝕜ˣ), ∀ x ∈ U, x a = ↑b * difference 𝕜 n (pot x) e := by
    have ne : (v (start e)).val ≠ (v (finish e)).val :=
      fun eq ↦ different e (v.injective (Subtype.ext eq))
    obtain ⟨a,b,ha⟩ := pairSum _ (v (start e)).property _ (v (finish e)).property ne
    exact ⟨a,b,fun x hx ↦ by rw [value]; exact ha x hx⟩
  choose f c hf using edge
  have inj : Injective f := by
    intro e d eq
    apply distinguish (𝕜 := 𝕜)
    intro p
    obtain ⟨x,hx,rfl⟩ := lift p
    have q := (hf e x hx).symm.trans ((congrArg x eq).trans (hf d x hx))
    simpa [(c e).ne_zero,(c d).ne_zero] using (show ↑(c e) * difference 𝕜 n (pot x) e = 0 ↔
      ↑(c d) * difference 𝕜 n (pot x) d = 0 from by rw [q])
  have eq : copies U f = scale c (gradient 𝕜 n) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨pot x,rfl⟩,funext fun i ↦ (hf i x hx).symm⟩
    rintro ⟨_,⟨p,rfl⟩,rfl⟩
    obtain ⟨x,hx,rfl⟩ := lift p
    exact ⟨x,hx,funext fun i ↦ hf i x hx⟩
  refine ⟨c,?_⟩
  rw [← eq]
  exact (Minor.refl (U := U)).has.read_inj inj

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
