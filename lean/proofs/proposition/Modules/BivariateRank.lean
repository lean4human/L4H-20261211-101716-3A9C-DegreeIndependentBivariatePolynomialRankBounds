import PositiveOffDiagonalRank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

open Finset

namespace BivariateRank

abbrev U := Polynomial ℝ
abbrev B := MvPolynomial (Fin 2) ℝ

noncomputable def embed (t : Fin 2) : U →+* B :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X t)

def node {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ)

noncomputable def basis {n : ℕ} (i : Fin n) : U :=
  Lagrange.basis univ node i

lemma evalBasis {n : ℕ} (i j : Fin n) :
    (basis i).eval (node j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply Lagrange.eval_basis_self _ (mem_univ i)
    intro a _ b _ heq
    apply Fin.ext
    change (a.val : ℝ) = (b.val : ℝ) at heq
    exact_mod_cast heq
  · rw [ite_eq_right h]
    exact Lagrange.eval_basis_of_ne h (mem_univ j)

noncomputable def evaluate (x y : ℝ) : B →+* ℝ :=
  MvPolynomial.eval (Fin.cases x (fun _ => y))

lemma evaluateEmbed (x y : ℝ) (t : Fin 2) (p : U) :
    evaluate x y (embed t p) = p.eval (Fin.cases x (fun _ => y) t) := by
  have hcoeff : (evaluate x y).comp (MvPolynomial.C : ℝ →+* B) = RingHom.id ℝ := by
    ext a
    exact MvPolynomial.eval_C _
  change evaluate x y (p.eval₂ MvPolynomial.C (MvPolynomial.X t)) = _
  rw [Polynomial.hom_eval₂, hcoeff]
  simp only [evaluate, MvPolynomial.eval_X, Polynomial.eval₂_id]

noncomputable def aFactor {n : ℕ} (i j : Fin n) : U :=
  (Polynomial.C (node i - node j) * basis i) ^ 2

noncomputable def bFactor {n : ℕ} (j : Fin n) : U := basis j ^ 2

noncomputable def witness (n : ℕ) : B :=
  ∑ i : Fin n, ∑ j : Fin n, embed 0 (aFactor i j) * embed 1 (bFactor j)

lemma evaluateWitness {n : ℕ} (i j : Fin n) :
    evaluate (node i) (node j) (witness n) = (node i - node j)^2 := by
  classical
  unfold witness
  simp only [map_sum, map_mul, evaluateEmbed]
  change (∑ a : Fin n, ∑ b : Fin n,
    (aFactor a b).eval (node i) * (bFactor b).eval (node j)) = _
  have hterm (a b : Fin n) :
      (aFactor a b).eval (node i) * (bFactor b).eval (node j) =
        if a = i then if b = j then (node i - node j)^2 else 0 else 0 := by
    by_cases ha : a = i <;> by_cases hb : b = j
    · subst a
      subst b
      simp [aFactor, bFactor, evalBasis]
    · subst a
      simp [aFactor, bFactor, evalBasis, hb]
    · simp [aFactor, bFactor, evalBasis, ha]
    · simp [aFactor, bFactor, evalBasis, ha]
  simp only [hterm]
  simp

noncomputable def moment (n k : ℕ) : U :=
  ∑ i : Fin n, Polynomial.C (node i ^ k) * basis i ^ 2

lemma momentExpanded (n k : ℕ) (t : Fin 2) :
    embed t (moment n k) =
      ∑ i : Fin n, MvPolynomial.C (node i ^ k) * embed t (basis i) ^ 2 := by
  simp [moment, embed, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

lemma rankThree (n : ℕ) :
    witness n = embed 0 (moment n 2) * embed 1 (moment n 0) +
      embed 0 (Polynomial.C (-2) * moment n 1) * embed 1 (moment n 1) +
      embed 0 (moment n 0) * embed 1 (moment n 2) := by
  simp only [map_mul]
  have hc : embed 0 (Polynomial.C (-2)) = MvPolynomial.C (-2) := by
    simp [embed]
  rw [hc]
  have mulMoment (u v : ℕ) :
      embed 0 (moment n u) * embed 1 (moment n v) =
        ∑ i : Fin n, ∑ j : Fin n,
          (MvPolynomial.C (node i ^ u) * embed 0 (basis i) ^ 2) *
          (MvPolynomial.C (node j ^ v) * embed 1 (basis j) ^ 2) := by
    rw [momentExpanded, momentExpanded, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  rw [mul_assoc (MvPolynomial.C (-2)), mulMoment 2 0, mulMoment 1 1, mulMoment 0 2]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hmap (t : Fin 2) (a : ℝ) : embed t (Polynomial.C a) = MvPolynomial.C a := by
    simp [embed]
  simp only [aFactor, bFactor, map_mul, map_pow, hmap, pow_zero, pow_one, map_one, one_mul]
  rw [map_sub, map_neg, map_ofNat]
  ring

end BivariateRank
namespace BivariateRank

def localSos (p : U) : Prop :=
  ∃ n : ℕ, ∃ q : Fin n → U, p = ∑ k, q k ^ 2

def ordinary (p : B) (r : ℕ) : Prop :=
  ∃ a b : Fin r → U, p = ∑ k, embed 0 (a k) * embed 1 (b k)

def separable (p : B) (r : ℕ) : Prop :=
  ∃ a b : Fin r → U, (∀ k, localSos (a k) ∧ localSos (b k)) ∧
    p = ∑ k, embed 0 (a k) * embed 1 (b k)

def leastSize (feasible : ℕ → Prop) (r : ℕ) : Prop :=
  feasible r ∧ ∀ s : ℕ, feasible s → r ≤ s

lemma localSosSquare (p : U) : localSos (p ^ 2) :=
  ⟨1, fun _ => p, (Fin.sum_univ_one (fun _ : Fin 1 => p ^ 2)).symm⟩

lemma evalLocalSos (p : U) (h : localSos p) (x : ℝ) : 0 ≤ p.eval x := by
  obtain ⟨n, q, rfl⟩ := h
  change 0 ≤ (Polynomial.evalRingHom x) (∑ k, q k ^ 2)
  simp only [map_sum, map_pow]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

lemma witnessOrdinary (n : ℕ) : ordinary (witness n) 3 := by
  refine ⟨![moment n 2, Polynomial.C (-2) * moment n 1, moment n 0],
    ![moment n 0, moment n 1, moment n 2], ?_⟩
  rw [Fin.sum_univ_three]
  exact rankThree n

lemma witnessSeparable (n : ℕ) : ∃ r : ℕ, separable (witness n) r := by
  classical
  let Pair := Fin n × Fin n
  let e := (Fintype.equivFin Pair).symm
  refine ⟨Fintype.card Pair, fun k => aFactor (e k).1 (e k).2,
    fun k => bFactor (e k).2, ?_, ?_⟩
  · intro k
    exact ⟨localSosSquare _, localSosSquare _⟩
  · exact ((Equiv.sum_comp e (fun ij : Pair =>
      embed 0 (aFactor ij.1 ij.2) * embed 1 (bFactor ij.2))).trans
        (Fintype.sum_prod_type _)).symm

lemma nodeInjective (n : ℕ) : Function.Injective (@node n) := by
  intro a b hab
  change (a.val : ℝ) = (b.val : ℝ) at hab
  exact Fin.ext (by exact_mod_cast hab)

lemma witnessSeparableLower (n r : ℕ) (h : separable (witness n) r) :
    n ≤ 2 ^ r := by
  obtain ⟨a, b, hsos, hsum⟩ := h
  let left (k : Fin r) (i : Fin n) := (a k).eval (node i)
  let right (k : Fin r) (i : Fin n) := (b k).eval (node i)
  have hval (i j : Fin n) : ∑ k, left k i * right k j = (node i - node j)^2 := by
    have hwp := congrArg (evaluate (node i) (node j)) hsum
    simp only [evaluateWitness, map_sum, map_mul, evaluateEmbed] at hwp
    exact hwp.symm
  apply positiveOffDiagonalRank left right
    (fun k i => evalLocalSos (a k) (hsos k).1 (node i))
    (fun k i => evalLocalSos (b k) (hsos k).2 (node i))
  · intro i
    rw [hval, sub_self, zero_pow (by decide)]
  · intro i j hij
    rw [hval]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr ((nodeInjective n).ne hij))

theorem noDegreeIndependentOrdinaryBound (f : ℕ → ℕ)
    (h : ∀ p : B, (∃ r : ℕ, separable p r) → ∀ r s : ℕ,
      leastSize (ordinary p) r → leastSize (separable p) s → s ≤ f r) : False := by
  classical
  let bound := (Finset.range 4).sup f
  let n := 2 ^ bound + 1
  have hOrd : ∃ k : ℕ, ordinary (witness n) k := ⟨3, witnessOrdinary n⟩
  have hSep : ∃ k : ℕ, separable (witness n) k := witnessSeparable n
  let r := Nat.find hOrd
  let s := Nat.find hSep
  have hr : leastSize (ordinary (witness n)) r :=
    ⟨Nat.find_spec hOrd, fun _ => Nat.find_min' hOrd⟩
  have hs : leastSize (separable (witness n)) s :=
    ⟨Nat.find_spec hSep, fun _ => Nat.find_min' hSep⟩
  have hr3 : r ≤ 3 := hr.2 _ (witnessOrdinary n)
  have hbound : f r ≤ bound := Finset.le_sup (Finset.mem_range.mpr (by omega))
  have hsr : s ≤ bound := (h _ hSep r s hr hs).trans hbound
  have hlow : n ≤ 2 ^ s := witnessSeparableLower n s hs.1
  have hpow : 2 ^ s ≤ 2 ^ bound := Nat.pow_le_pow_right (by decide) hsr
  exact (Nat.not_succ_le_self _) (hlow.trans hpow)

end BivariateRank
