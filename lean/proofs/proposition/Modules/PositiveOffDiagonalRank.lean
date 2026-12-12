import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Finset

theorem positiveOffDiagonalRank {n r : ℕ} (a b : Fin r → Fin n → ℝ)
    (ha : ∀ k i, 0 ≤ a k i) (hb : ∀ k i, 0 ≤ b k i)
    (hzero : ∀ i, ∑ k, a k i * b k i = 0)
    (hpos : ∀ i j, i ≠ j → 0 < ∑ k, a k i * b k j) :
    n ≤ 2 ^ r := by
  let rowSupport (i : Fin n) : Finset (Fin r) := univ.filter fun k => 0 < a k i
  have hinj : Function.Injective rowSupport := by
    intro i j hij
    by_contra hne
    have hsome : ∃ k : Fin r, 0 < a k i * b k j := by
      by_contra hall
      push Not at hall
      have hle : (∑ k, a k i * b k j) ≤ 0 := Finset.sum_nonpos fun k hk => hall k
      exact (not_lt_of_ge hle) (hpos i j hne)
    obtain ⟨k, hk⟩ := hsome
    have hik : 0 < a k i := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (hb k j))) hk
    have hjk : 0 < b k j := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (ha k i) hn)) hk
    have hkmi : k ∈ rowSupport i := by simp [rowSupport, hik]
    have hkmj : k ∈ rowSupport j := hij ▸ hkmi
    have hja : 0 < a k j := (Finset.mem_filter.mp hkmj).2
    have hdiag : a k j * b k j ≤ ∑ l, a l j * b l j :=
      Finset.single_le_sum (fun l _ => mul_nonneg (ha l j) (hb l j)) (Finset.mem_univ k)
    rw [hzero j] at hdiag
    exact (not_lt_of_ge hdiag) (mul_pos hja hjk)
  simpa only [Fintype.card_fin, Fintype.card_finset] using Fintype.card_le_of_injective _ hinj
