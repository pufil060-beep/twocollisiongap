import Mathlib

/-! Counting doubletons and recognizing squares on a large set. -/
namespace Gap
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def collisions (g : K → K) := ∑ t, ((univ.filter fun x => g x = t).card).choose 2

def slopes (f : K → K) := univ.filter fun a => collisions (fun x => f x - a*x) = 2

theorem fibers {g : K → K} (h : collisions g = 2) :
    ∃ u v r s : K, u ≠ v ∧ r ≠ s ∧ u ≠ r ∧ u ≠ s ∧
      ∀ F : K → K, ∑ x, F (g x) = (∑ x, F x) + F u + F v - F r - F s := by
  let n := fun t => (univ.filter fun x => g x = t).card
  change ∑ t, (n t).choose 2 = 2 at h
  have small (t : K) : n t ≤ 2 := by
    have ht := single_le_sum (f := fun t => (n t).choose 2) (fun _ _ => Nat.zero_le _) (mem_univ t)
    by_contra! hn
    have hc := Nat.choose_le_choose 2 (show 3 ≤ n t by omega)
    norm_num [Nat.choose] at hc
    omega
  let S := univ.filter fun t => n t = 2
  let H := univ.filter fun t => n t = 0
  have cs : S.card = 2 := by
    rw [← h]
    unfold S
    rw [← Nat.cast_id (univ.filter fun t => n t = 2).card, ← sum_boole]
    apply sum_congr rfl
    intro t _
    have := small t
    interval_cases n t <;> decide
  have total : ∑ t, n t = Fintype.card K := by
    simpa [n] using sum_fiberwise univ g (fun _ => (1 : ℕ))
  have ch : H.card = 2 := by
    have eq (t : K) : n t + (if n t = 0 then 1 else 0) = 1 + (if n t = 2 then 1 else 0) := by
      have := small t
      interval_cases n t <;> decide
    have e := sum_congr (s₁ := univ) rfl (fun t _ => eq t)
    simp only [sum_add_distrib, total, sum_boole, Nat.cast_id, sum_const, card_univ, smul_eq_mul, mul_one] at e
    change Fintype.card K + H.card = Fintype.card K + S.card at e
    omega
  obtain ⟨u,v,huv,es⟩ := card_eq_two.mp cs
  obtain ⟨r,s,hrs,eh⟩ := card_eq_two.mp ch
  have nu : n u = 2 := (mem_filter.mp (show u ∈ S by simp [es])).2
  have nr : n r = 0 := (mem_filter.mp (show r ∈ H by simp [eh])).2
  have ns : n s = 0 := (mem_filter.mp (show s ∈ H by simp [eh])).2
  refine ⟨u,v,r,s,huv,hrs,by rintro rfl; omega,by rintro rfl; omega,?_⟩
  intro F
  have eq (t : K) : (∑ x ∈ univ.filter (fun x => g x = t), F (g x)) =
      F t + (if n t = 2 then F t else 0) - (if n t = 0 then F t else 0) := by
    rw [sum_congr rfl (fun x hx => congrArg F (mem_filter.mp hx).2), sum_const]
    change n t • F t = _
    have := small t
    interval_cases n t <;> simp [two_smul]
  rw [← sum_fiberwise univ g (fun x => F (g x)), sum_congr rfl (fun t _ => eq t),
    sum_sub_distrib, sum_add_distrib, ← sum_filter, ← sum_filter]
  change (∑ t, F t) + ∑ t ∈ S, F t - ∑ t ∈ H, F t = _
  simp [es, eh, huv, hrs] <;> ring

theorem conic {D : Finset K} (big : p+2 < 2*D.card) (two : (2 : K) ≠ 0)
    {A B C : K} (h : ∀ a ∈ D, ∃ w : K, w ≠ 0 ∧ w^2 = A*a^2+B*a+C) :
    ∃ b c : K, A = b^2 ∧ B = 2*b*c ∧ C = c^2 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨w,_,hw⟩ := h a ha
  let E := D.erase a
  choose z hz using fun x : E => h x.val (mem_erase.mp x.property).2
  let y := fun x : E × Bool => if x.2 then z x.1 else -z x.1
  let L := fun x : E × Bool => (y x - w) / (x.1.val - a)
  have hc : Fintype.card K < Fintype.card (E × Bool) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, ZMod.card]
    unfold E
    rw [card_erase_of_mem ha]; omega
  obtain ⟨x,t,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt L hc
  let b := L x
  let c := w - b*a
  have line (q : E × Bool) (hq : L q = b) : y q = b*q.1.val+c := by
    have hn := (mem_erase.mp q.1.property).1
    have el := (div_eq_iff (sub_ne_zero.mpr hn)).mp hq
    unfold c
    linear_combination el
  have ex := line x rfl
  have et := line t e.symm
  have diff : x.1.val ≠ t.1.val := by
    intro eq
    have ey : y x = y t := by rw [ex,et,eq]
    obtain ⟨i,k⟩ := x
    obtain ⟨j,l⟩ := t
    have ij : i = j := Subtype.ext eq
    subst j
    have nz := mul_ne_zero two (hz i).1
    cases k <;> cases l <;> simp [y] at ey ne <;> apply nz <;> first | linear_combination ey | linear_combination -ey
  have root (q : E × Bool) (eq : y q = b*q.1.val+c) :
      (A-b^2)*(q.1.val+a)+(B-2*b*c) = 0 := by
    have sq : (b*q.1.val+c)^2 = A*q.1.val^2+B*q.1.val+C := by
      rw [← eq]; unfold y; split <;> simpa using (hz q.1).2
    apply (mul_eq_zero.mp (show (q.1.val-a)*((A-b^2)*(q.1.val+a)+(B-2*b*c)) = 0 by
      unfold c at *; linear_combination hw - sq)).resolve_left
    exact sub_ne_zero.mpr (mem_erase.mp q.1.property).1
  have hx := root x ex
  have ht := root t et
  have ea := sub_eq_zero.mp ((mul_eq_zero.mp (show (A-b^2)*(x.1.val-t.1.val) = 0 by
    linear_combination hx - ht)).resolve_right (sub_ne_zero.mpr diff))
  have eb : B = 2*b*c := by rw [ea] at hx; linear_combination hx
  refine ⟨b,c,ea,eb,?_⟩
  rw [ea,eb] at hw
  unfold c at hw ⊢
  linear_combination -hw
end Gap