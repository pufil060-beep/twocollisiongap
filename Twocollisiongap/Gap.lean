import Twocollisiongap.Geometry
import Twocollisiongap.Moments
import Twocollisiongap.Interpolation

/-! The two-collision upper bound from the original fiber counts. -/
namespace Gap
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem quadratics (hp : 11 ≤ p) (two : (2 : K) ≠ 0) (three : (3 : K) ≠ 0)
    (f : Equiv.Perm K) (big : p+2 < 2*(slopes f).card) :
    ∃ X Y A B C E : K, B ≠ E ∧ ∀ a ∈ slopes f, ∃ w z : K, w ≠ 0 ∧ z ≠ 0 ∧
      w^2 = A*a^2+B*a+C ∧ z^2 = A*a^2+E*a+C ∧
      Defect f a (Y-a*X+w) (Y-a*X-w) (Y-a*X+z) (Y-a*X-z) := by
  obtain ⟨k,l,m,ex⟩ := expansions hp f
  have get (a : K) (ha : a ∈ slopes f) :
      ∃ h w z : K, w ≠ 0 ∧ z ≠ 0 ∧ w^2 ≠ z^2 ∧ Defect f a (h+w) (h-w) (h+z) (h-z) ∧
      (∑ x, (f x-a*x)^2) = 2*(w^2-z^2) ∧ (∑ x, (f x-a*x)^3) = 6*h*(w^2-z^2) ∧
      (∑ x, (f x-a*x-h)^4) = 2*(w^4-z^4) := by
    obtain ⟨u,v,r,s,uv,rs,ur,us,H⟩ := fibers (mem_filter.mp ha).2
    exact center hp two uv rs ur us (f := f) (a := a) H (ex a).1
  have nz (a : K) (ha : a ∈ slopes f) : k*a ≠ 0 := by
    obtain ⟨_,_,_,_,_,ne,_,e,_⟩ := get a ha
    rw [← (ex a).2.1,e]; exact mul_ne_zero two (sub_ne_zero.mpr ne)
  obtain ⟨a₀,ha₀⟩ := card_pos.mp (show 0 < (slopes f).card by omega)
  have nk := left_ne_zero_of_mul (nz a₀ ha₀)
  let Y := l/(3*k)
  let X := -m/(3*k)
  obtain ⟨A,B,C,R⟩ := fourth hp f X Y
  refine ⟨X,Y,A/(2*k),B/(2*k)+k/4,C/(2*k),B/(2*k)-k/4,?_,?_⟩
  · intro he
    have four : (4 : K) ≠ 0 := by convert mul_ne_zero two two using 1; norm_num
    apply mul_ne_zero two (div_ne_zero nk four)
    linear_combination he
  intro a ha
  obtain ⟨h,w,z,nw,nz',ne,D,e2,e3,e4⟩ := get a ha
  rw [(ex a).2.1] at e2
  rw [(ex a).2.2] at e3
  have na := right_ne_zero_of_mul (nz a ha)
  have eh : h = Y-a*X := by
    apply mul_left_cancel₀ (mul_ne_zero three (nz a ha))
    have el : 3*(k*a)*h = a*(l+m*a) := by linear_combination 3*h*e2 - e3
    rw [el]; unfold Y X; field_simp; ring
  subst h
  rw [R] at e4
  have es : A*a^2+B*a+C = k*(w^2+z^2) := by
    apply mul_left_cancel₀ na
    linear_combination e4 - (w^2+z^2)*e2
  have four : (4 : K) ≠ 0 := by convert mul_ne_zero two two using 1; norm_num
  have aux (q : K) : A/(2*k)*a^2+(B/(2*k)+q)*a+C/(2*k) = (w^2+z^2)/2+q*a := by
    calc
      _ = (A*a^2+B*a+C)/(2*k)+q*a := by ring
      _ = _ := by rw [es]; field_simp
  refine ⟨w,z,nw,nz',?_,?_,D⟩
  · rw [aux]; apply mul_left_cancel₀ four
    linear_combination -e2 - 2 * div_mul_cancel₀ (w^2+z^2) two - a * div_mul_cancel₀ k four
  · rw [sub_eq_add_neg (B/(2*k)),aux]; apply mul_left_cancel₀ four
    linear_combination e2 - 2 * div_mul_cancel₀ (w^2+z^2) two + a * div_mul_cancel₀ k four

theorem rectangle (hp : 11 ≤ p) (two : (2 : K) ≠ 0) (three : (3 : K) ≠ 0)
    (f : Equiv.Perm K) (big : p+2 < 2*(slopes f).card) :
    ∃ i j u v : K, i ≠ j ∧ u ≠ v ∧ ∀ a ∈ slopes f, Defect f a (u-a*i) (v-a*j) (v-a*i) (u-a*j) := by
  obtain ⟨X,Y,A,B,C,E,ne,H⟩ := quadratics hp two three f big
  obtain ⟨b,c,ea,eb,ec⟩ := conic big two (A := A) (B := B) (C := C) (by
    intro a ha; obtain ⟨w,_,nw,_,e,_⟩ := H a ha; exact ⟨w,nw,e⟩)
  obtain ⟨d,e,ed,ee,ef⟩ := conic big two (A := A) (B := E) (C := C) (by
    intro a ha; obtain ⟨_,z,_,nz,_,ez,_⟩ := H a ha; exact ⟨z,nz,ez⟩)
  have neg : E = -(2*b*c) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ea.symm.trans ed) with h|h <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ec.symm.trans ef) with g|g <;>
      rw [h,g,ee] <;> first | ring1 | (exfalso; apply ne; rw [eb,ee,h,g] <;> ring)
  refine ⟨X-b,X+b,Y+c,Y-c,?_,?_,?_⟩
  · intro he; apply ne; rw [eb,neg]; linear_combination -2*c*he
  · intro he; apply ne; rw [eb,neg]; linear_combination 2*b*he
  intro a ha
  obtain ⟨w,z,_,_,ew,ez,D⟩ := H a ha
  have sw : w^2 = (b*a+c)^2 := by rw [ew,ea,eb,ec]; ring
  have sz : z^2 = (b*a-c)^2 := by rw [ez,ea,neg,ec]; ring
  intro F
  rw [D F]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sw with hw|hw <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sz with hz|hz <;> rw [hw,hz] <;> ring_nf

def Swapped (f : K → K) := ∃ i j b c : K, i ≠ j ∧ b ≠ 0 ∧
  ∀ x, f (Equiv.swap i j x) = b*x+c

theorem gap (hp : 11 ≤ p) (f : Equiv.Perm K) (big : p+1 < 2*(slopes f).card) : Swapped f := by
  obtain ⟨q,hq⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have two : (2 : K) ≠ 0 := by
    simpa using (show (↑(2 : ℕ) : K) ≠ 0 by rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have three : (3 : K) ≠ 0 := by
    simpa using (show (↑(3 : ℕ) : K) ≠ 0 by rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨i,j,u,v,ij,uv,H⟩ := rectangle hp two three f (by omega)
  obtain ⟨hi,hj,b,c,he⟩ := rigidity (f := f) ij uv two (r := p-2-(q+1)) (by omega)
    (fun m hm _ => rectDegree (D := slopes f) (t := q+1) (by omega) (by omega) H m hm)
  have aff (x : K) : f (Equiv.swap i j x) = b*x+c := by
    rw [← he x,Equiv.swap_apply_def]
    by_cases xi : x = i
    · subst x; simp [column,ij,hi,hj]
    by_cases xj : x = j
    · subst x; simp [column,ij.symm,hi,hj]
    simp [column,xi,xj]
  refine ⟨i,j,b,c,ij,?_,aff⟩
  intro hb
  apply uv
  have ai := aff i
  have aj := aff j
  simp [hi,hj,hb] at ai aj
  exact aj.trans ai.symm

theorem upper (hp : 11 ≤ p) (f : Equiv.Perm K) (hn : ¬Swapped f) :
    2*(slopes f).card ≤ p+1 := le_of_not_gt fun h => hn (gap hp f h)
end Gap