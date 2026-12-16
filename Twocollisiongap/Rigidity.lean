import Mathlib

namespace Gap
open Polynomial Finset
variable {p : ℕ} [Fact p.Prime]

/-- The corrected column moments, with the two exceptional inputs recorded explicitly. -/
def column (f : ZMod p → ZMod p) (i j u v : ZMod p) (m : ℕ) (x : ZMod p) :=
  f x ^ m - (if x = i then u ^ m - v ^ m else 0) -
    (if x = j then v ^ m - u ^ m else 0)

theorem rigidity {f : ZMod p → ZMod p} {i j u v : ZMod p} (hij : i ≠ j) (huv : u ≠ v)
    (h2 : (2 : ZMod p) ≠ 0) {r : ℕ} (hr : 2*r + 4 < p)
    (H : ∀ m : ℕ, 1 ≤ m → m ≤ r + 1 + 1 → ∃ P : Polynomial (ZMod p),
      P.natDegree ≤ r + m ∧ ∀ x, P.eval x = column f i j u v m x) :
    f i = u ∧ f j = v ∧ ∃ b c : ZMod p, ∀ x, column f i j u v 1 x = b*x+c := by
  obtain ⟨P, hp, he⟩ := H 1 le_rfl (by omega)
  have compareP (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ r+1+1)
      (hd : m * P.natDegree < p-2) :
      (P^m).natDegree ≤ r+m ∧ ∀ x, (P^m).eval x = column f i j u v m x := by
    obtain ⟨Q, hq, hqe⟩ := H m hm hm'
    let S := ((univ : Finset (ZMod p)).erase i).erase j
    have hs : S.card = p-2 := by
      unfold S
      rw [card_erase_of_mem (by simp [hij.symm]), card_erase_of_mem (mem_univ _),
        card_univ, ZMod.card]
      omega
    have eq : P^m - Q = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun x : S => x.val)
        Subtype.val_injective
      · intro x
        have hx := x.property
        simp only [S, mem_erase, mem_univ, and_true] at hx
        simp [eval_sub, eval_pow, he, hqe, column, hx.1, hx.2]
      · rw [Fintype.card_coe, hs]
        apply lt_of_le_of_lt (natDegree_sub_le _ _)
        rw [natDegree_pow]
        omega
    rw [sub_eq_zero.mp eq]
    exact ⟨hq, hqe⟩
  have sq := (compareP 2 (by omega) (by omega) (by omega)).2
  have hi := sq i
  have hj := sq j
  simp [eval_pow, he, column, hij, hij.symm] at hi hj
  have fi : f i = u := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show 2*(u-v)*(f i-u) = 0 by linear_combination -hi)).resolve_left
    exact mul_ne_zero h2 (sub_ne_zero.mpr huv)
  have fj : f j = v := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show 2*(v-u)*(f j-v) = 0 by linear_combination -hj)).resolve_left
    exact mul_ne_zero h2 (sub_ne_zero.mpr huv.symm)
  have small : P.natDegree ≤ 1 := by
    by_contra! big
    let d := P.natDegree - 1
    have pos : 0 < d := by unfold d; omega
    have ed : P.natDegree = d + 1 := by unfold d; omega
    let m := r / d + 1
    have ml : m ≤ r+1 := Nat.add_le_add_right (Nat.div_le_self _ _) 1
    have lo : r < m*d := by simpa [m, mul_comm] using Nat.lt_mul_div_succ r pos
    have up : m*d ≤ r+d := by
      unfold m
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have lim : m * P.natDegree < p-2 := by
      rw [ed, Nat.mul_add, mul_one]
      by_cases h : d = 1
      · omega
      · have hm : (m-1) * 2 ≤ r := by
          have hle : 2 ≤ d := by omega
          simpa [m] using (Nat.mul_le_mul_left (r/d) hle).trans (Nat.div_mul_le_self r d)
        by_cases h' : m ≤ 2
        · omega
        · have hh : 2*d ≤ r := by
            have hle : 2 ≤ r/d := by unfold m at h'; omega
            exact (Nat.mul_le_mul_right d hle).trans (Nat.div_mul_le_self r d)
          omega
    have hx := (compareP m (Nat.succ_pos _) (by omega) lim).1
    rw [natDegree_pow, ed, Nat.mul_add, mul_one] at hx
    omega
  refine ⟨fi, fj, P.coeff 1, P.coeff 0, fun x => ?_⟩
  rw [← he x]
  have e := P.as_sum_range_C_mul_X_pow
  rcases Nat.eq_zero_or_pos P.natDegree with h | h
  · rw [h] at e
    have hc := coeff_eq_zero_of_natDegree_lt (show P.natDegree < 1 by omega)
    simpa [hc] using congrArg (eval x) e
  · rw [show P.natDegree = 1 by omega] at e
    simpa [sum_range_succ, add_comm] using congrArg (eval x) e

end Gap