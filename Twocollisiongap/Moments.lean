import Mathlib

/-! Low power sums of projections and centered exceptional values. -/
namespace Gap
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def Defect (f : K → K) (a u v r s : K) := ∀ F : K → K,
  ∑ x, F (f x-a*x) = (∑ x, F x) + F u + F v - F r - F s

theorem expansions (hp : 11 ≤ p) (f : Equiv.Perm K) :
    ∃ k l m : K, ∀ a : K,
    (∑ x, (f x-a*x)) = 0 ∧ (∑ x, (f x-a*x)^2) = k*a ∧
    (∑ x, (f x-a*x)^3) = a*(l+m*a) := by
  have z (n : ℕ) (hn : n ≤ 4) := FiniteField.sum_pow_lt_card_sub_one K n (by rw [ZMod.card]; omega)
  have z1 : ∑ x : K, x = 0 := by simpa using z 1 (by decide)
  refine ⟨-2*(∑ x, x*f x), -3*(∑ x, x*(f x)^2), 3*(∑ x, x^2*f x), fun a => ⟨?_,?_,?_⟩⟩
  · rw [sum_sub_distrib, ← mul_sum, Equiv.sum_comp f (fun x => x), z1]; ring
  · have e (x : K) : (f x-a*x)^2 = (f x)^2-2*a*(x*f x)+a^2*x^2 := by ring
    simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,Equiv.sum_comp f (fun x => x^2),z 2 (by decide)]
    ring
  · have e (x : K) : (f x-a*x)^3 = (f x)^3-3*a*(x*(f x)^2)+3*a^2*(x^2*f x)-a^3*x^3 := by ring
    simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,Equiv.sum_comp f (fun x => x^3),z 3 (by decide)]
    ring

theorem fourth (hp : 11 ≤ p) (f : Equiv.Perm K) (X Y : K) :
    ∃ A B C : K, ∀ a : K, (∑ x, (f x-a*x-(Y-a*X))^4) = a*(A*a^2+B*a+C) := by
  let g := fun x => f x-Y
  let d := fun x : K => x-X
  have zero (e : Equiv.Perm K) : ∑ x, (e x)^4 = 0 := by
    rw [Equiv.sum_comp e (fun x => x^4),FiniteField.sum_pow_lt_card_sub_one K 4 (by rw [ZMod.card]; omega)]
  have zg : ∑ x, (g x)^4 = 0 := zero (f.trans (Equiv.subRight Y))
  have zd : ∑ x, (d x)^4 = 0 := zero (Equiv.subRight X)
  refine ⟨-4*(∑ x, d x^3*g x), 6*(∑ x, d x^2*g x^2), -4*(∑ x, d x*g x^3), fun a => ?_⟩
  have e (x : K) : (f x-a*x-(Y-a*X))^4 = g x^4-4*a*(d x*g x^3)+6*a^2*(d x^2*g x^2)-4*a^3*(d x^3*g x)+a^4*d x^4 := by
    unfold g d; ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,zg,zd]
  ring

theorem center (hp : 11 ≤ p) (two : (2 : K) ≠ 0) {f : K → K} {a u v r s : K}
    (uv : u ≠ v) (rs : r ≠ s) (ur : u ≠ r) (us : u ≠ s) (H : Defect f a u v r s)
    (h1 : ∑ x, (f x-a*x) = 0) :
    ∃ h w z : K, w ≠ 0 ∧ z ≠ 0 ∧ w^2 ≠ z^2 ∧ Defect f a (h+w) (h-w) (h+z) (h-z) ∧
    (∑ x, (f x-a*x)^2) = 2*(w^2-z^2) ∧ (∑ x, (f x-a*x)^3) = 6*h*(w^2-z^2) ∧
    (∑ x, (f x-a*x-h)^4) = 2*(w^4-z^4) := by
  have zero (n : ℕ) (hn : n ≤ 4) := FiniteField.sum_pow_lt_card_sub_one K n (by rw [ZMod.card]; omega)
  have e := H (fun x => x)
  have z1 : ∑ x : K, x = 0 := by simpa using zero 1 (by decide)
  rw [h1,z1] at e
  let h := (u+v)/2
  let w := u-h
  let z := r-h
  have eu : h+w = u := by unfold w; ring
  have mid : h*2 = u+v := div_mul_cancel₀ _ two
  have ev : h-w = v := by unfold w; linear_combination mid
  have er : h+z = r := by unfold z; ring
  have es : h-z = s := by unfold z; linear_combination mid - e
  have D : Defect f a (h+w) (h-w) (h+z) (h-z) := by rwa [eu,ev,er,es]
  refine ⟨h,w,z,?_,?_,?_,D,?_,?_,?_⟩
  · intro eq; apply uv; rw [←eu,←ev,eq]; ring
  · intro eq; apply rs; rw [←er,←es,eq]; ring
  · intro eq; rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with he|he
    · apply ur; rw [←eu,←er,he]
    · apply us; rw [←eu,←es,he]; ring
  · rw [D (fun x => x^2),zero 2 (by decide)]; ring
  · rw [D (fun x => x^3),zero 3 (by decide)]; ring
  · have zh : ∑ x : K, (x-h)^4 = 0 := ((Equiv.subRight h).sum_comp (fun x => x^4)).trans (zero 4 (by decide))
    rw [D (fun x => (x-h)^4),zh]; ring
end Gap