import Mathlib

def wishpool_target_prop : Prop :=
  let Univariate := Polynomial ℝ
  let Bivariate := MvPolynomial (Fin 2) ℝ
  let inX : Univariate → Bivariate :=
    Polynomial.eval₂ (MvPolynomial.C : ℝ →+* Bivariate) (MvPolynomial.X (0 : Fin 2))
  let inY : Univariate → Bivariate :=
    Polynomial.eval₂ (MvPolynomial.C : ℝ →+* Bivariate) (MvPolynomial.X (1 : Fin 2))
  let localSos : Univariate → Prop := fun p =>
    ∃ n : ℕ, ∃ q : Fin n → Univariate,
      p = Finset.sum Finset.univ (fun j => q j ^ 2)
  let globalSos : Bivariate → Prop := fun p =>
    ∃ n : ℕ, ∃ q : Fin n → Bivariate,
      p = Finset.sum Finset.univ (fun j => q j ^ 2)
  let ordinaryDecomposition : Bivariate → ℕ → Prop := fun p r =>
    ∃ a b : Fin r → Univariate,
      p = Finset.sum Finset.univ (fun j => inX (a j) * inY (b j))
  let separableDecomposition : Bivariate → ℕ → Prop := fun p r =>
    ∃ a b : Fin r → Univariate,
      (∀ j : Fin r, localSos (a j) ∧ localSos (b j)) ∧
      p = Finset.sum Finset.univ (fun j => inX (a j) * inY (b j))
  let sosDecomposition : Bivariate → ℕ → Prop := fun p r =>
    ∃ m n : ℕ, ∃ a : Fin m → Fin r → Univariate, ∃ b : Fin n → Fin r → Univariate,
      p = Finset.sum Finset.univ (fun u : Fin m =>
        Finset.sum Finset.univ (fun v : Fin n =>
          (Finset.sum Finset.univ (fun j : Fin r => inX (a u j) * inY (b v j))) ^ 2))
  let isSeparable : Bivariate → Prop := fun p =>
    ∃ r : ℕ, separableDecomposition p r
  let hasLeastSize : (ℕ → Prop) → ℕ → Prop := fun feasible r =>
    feasible r ∧ ∀ s : ℕ, feasible s → r ≤ s
  ¬ ∃ f g h : ℕ → ℕ, ∀ p : Bivariate,
    (isSeparable p → ∀ r s : ℕ,
      hasLeastSize (ordinaryDecomposition p) r →
      hasLeastSize (separableDecomposition p) s →
      s ≤ f r) ∧
    (isSeparable p → ∀ t s : ℕ,
      hasLeastSize (sosDecomposition p) t →
      hasLeastSize (separableDecomposition p) s →
      s ≤ g t) ∧
    (globalSos p → ∀ r t : ℕ,
      hasLeastSize (ordinaryDecomposition p) r →
      hasLeastSize (sosDecomposition p) t →
      t ≤ h r)
