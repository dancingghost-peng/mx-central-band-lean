import Setup
namespace MX19
set_option autoImplicit false

/-- Both (4) and (5) require retaining a real phase. The inverse of r
modulo j and of j modulo r may be ANY lifts, even for r negative. -/
theorem reciprocity {r j u v : ℤ} (h1 : j ∣ r*u-1) (h2 : r ∣ j*v-1) :
    r*j ∣ r*u + j*v - 1 := by
  obtain ⟨x,hx⟩ := h1
  obtain ⟨y,hy⟩ := h2
  refine ⟨u*v-x*y,?_⟩
  linear_combination -(j*v-1)*hx - j*x*hy

theorem phase_shift {r j u v : ℤ} (l : ℤ) (hr : r ≠ 0) (hj : j ≠ 0)
    (h1 : j ∣ r*u-1) (h2 : r ∣ j*v-1) :
    ∃ n : ℤ, -(l:ℝ)*u/j = (l:ℝ)*v/r - (l:ℝ)/(r*j) + n := by
  obtain ⟨a,ha⟩ := reciprocity h1 h2
  refine ⟨-l*a, ?_⟩
  have hh : (r:ℝ)*u + (j:ℝ)*v - 1 = (r:ℝ)*j*a := by exact_mod_cast ha
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  push_cast
  field_simp
  linear_combination -(l:ℝ)*hh

/-- Frequency uniqueness in the coprime branch, before splitting D by sign. -/
theorem D_unique {u v h k h' k' : ℤ} (hc : IsCoprime u v)
    (hu : (h-h').natAbs < u.natAbs) (hv : (k-k').natAbs < v.natAbs)
    (eq : h*v-k*u = h'*v-k'*u) : h = h' ∧ k = k' := by
  have he : (h-h')*v = (k-k')*u := by linear_combination eq
  have a : u ∣ (h-h')*v := he.symm ▸ dvd_mul_left u (k-k')
  have b : v ∣ (k-k')*u := he ▸ dvd_mul_left v (h-h')
  exact ⟨sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hc.dvd_of_dvd_mul_right a) hu),
    sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hc.symm.dvd_of_dvd_mul_right b) hv)⟩

/-- The two representations share k, n, r. -/
theorem common_r {r j j' n k q q' : ℤ} (h : IsCoprime r k)
    (one : n = k*j+r*q) (two : n = k*j'+r*q') : r ∣ j-j' := by
  apply h.dvd_of_dvd_mul_left
  refine ⟨q'-q,?_⟩
  linear_combination two - one
end MX19
