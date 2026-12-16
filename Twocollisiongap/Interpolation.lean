import Twocollisiongap.Rigidity

/-! From corrected projections to small degree polynomials. -/
namespace Gap
open Polynomial Finset
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem interpolateLow (g : K → K) (d : ℕ)
    (h : ∀ s : ℕ, d+s < p-1 → ∑ x, x^s * g x = 0) :
    ∃ P : Polynomial K, P.natDegree ≤ d ∧ ∀ x, P.eval x = g x := by
  refine ⟨∑ x, C (g x) * (1 - (X + C (-x))^(p-1)), ?_, ?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_sub, coeff_one, ite_eq_right (show n ≠ 0 by omega), coeff_X_add_C_pow]
    by_cases hn' : n ≤ p-1
    · have e := h (p-1-n) (by omega)
      calc
        _ = (∑ x, x^(p-1-n) * g x) * (-((-1 : K)^(p-1-n)) * ↑((p-1).choose n)) := by
          rw [sum_mul]; apply sum_congr rfl; intro x _; rw [neg_pow]; ring
        _ = 0 := by rw [e,zero_mul]
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hn')]
  · intro x
    rw [eval_finsetSum, sum_eq_single x]
    · have : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
      simp [zero_pow this.ne']
    · intro y _ hy
      have pow := FiniteField.pow_card_sub_one_eq_one (x-y) (sub_ne_zero.mpr hy.symm)
      rw [ZMod.card,sub_eq_add_neg] at pow
      simp [pow]
    · simp

theorem vanishCoeffs {D : Finset K} {n : ℕ} (hn : n < D.card) (c : ℕ → K)
    (h : ∀ a ∈ D, ∑ s ∈ range (n+1), c s * a^s = 0) : ∀ s ≤ n, c s = 0 := by
  let P := ∑ s ∈ range (n+1), C (c s) * (X : Polynomial K)^s
  have e : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun x : D => x.val) Subtype.val_injective
    · intro a; simpa [P, eval_finsetSum] using h a a.property
    · rw [Fintype.card_coe]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) hn
      intro s hs
      exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hs))
  intro s hs
  have eq := congrArg (fun Q : Polynomial K => Q.coeff s) e
  simpa [P, finsetSum_coeff, coeff_C_mul_X_pow, Nat.lt_succ_of_le hs] using eq

def rect (f : K → K) (i j u v : K) (F : K → K → K) :=
  (∑ x, F x (f x)) - F i u - F j v + F i v + F j u

theorem rectDegree {f : K → K} {i j u v : K} {D : Finset K} {t : ℕ}
    (ht : t < D.card) (hp : t < p-1)
    (H : ∀ a ∈ D, ∀ F : K → K, ∑ x, F (f x - a*x) = (∑ x, F x) + F (u-a*i) + F (v-a*j) - F (v-a*i) - F (u-a*j))
    (m : ℕ) (hm : 1 ≤ m) : ∃ P : Polynomial K, P.natDegree ≤ p-2-t+m ∧
      ∀ x, P.eval x = column f i j u v m x := by
  apply interpolateLow
  intro s hs
  let n := s+m
  have nt : n ≤ t := by unfold n; omega
  let c := fun k : ℕ => rect f i j u v (fun x y => x^k * y^(n-k)) * ((-1 : K)^k * ↑(n.choose k))
  have ev (a : K) (ha : a ∈ D) : ∑ k ∈ range (n+1), c k * a^k = 0 := by
    let F := fun (x y : K) (k : ℕ) => x^k * y^(n-k) * ((-1 : K)^k * ↑(n.choose k)) * a^k
    have ex (x y : K) : ∑ k ∈ range (n+1), F x y k = (y-a*x)^n := by
      rw [sub_eq_add_neg, add_comm y, add_pow]
      apply sum_congr rfl; intro k _; unfold F; rw [neg_pow (a*x), mul_pow]; ring
    have z := H a ha (fun y => y^n)
    rw [FiniteField.sum_pow_lt_card_sub_one K n (by rw [ZMod.card]; omega)] at z
    unfold c rect
    simp only [add_mul, sub_mul, sum_mul, sum_add_distrib, sum_sub_distrib]
    change (∑ k ∈ range (n+1), ∑ x, F x (f x) k) - (∑ k ∈ range (n+1), F i u k) -
      (∑ k ∈ range (n+1), F j v k) + (∑ k ∈ range (n+1), F i v k) + (∑ k ∈ range (n+1), F j u k) = 0
    rw [sum_comm]; simp only [ex]; linear_combination z
  have sn : s ≤ n := by unfold n; omega
  have e := vanishCoeffs (D := D) (lt_of_le_of_lt nt ht) c ev s sn
  have nc : (↑(n.choose s) : K) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have dvd : p ∣ n.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial sn]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    have := (Fact.out : p.Prime).dvd_factorial.mp dvd
    omega
  unfold c at e
  have er := (mul_eq_zero.mp e).resolve_right (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) nc)
  unfold rect at er
  rw [show n-s=m by unfold n; omega] at er
  simp [column, mul_sub, sum_sub_distrib, mul_ite]
  linear_combination er
end Gap