import Delta79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def numerator (X N b q d : ℕ) :=
  ∑ p ∈ usable X q N b, distinctSum (q.gcd d) p (usable X d N b)
def inv (q : ℕ) := 1/(q.totient:ℝ)
def dens (q d : ℕ) := ((q*d).totient:ℝ) / ((q:ℝ)*d)
def scalar (H X N b q d : ℕ) (c : ℕ → ℝ) :=
  if ((q.gcd d:ℕ):ℝ) ≤ gate H then
    c q*c d*dens q d*numerator X N b q d * inv q * inv d else 0
def unitSum (H X N b : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ) :=
  ∑ q ∈ Q, ∑ d ∈ Q, scalar H X N b q d c
theorem dens_ok (q d : ℕ) : |dens q d| ≤ 1 := by
  unfold dens
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le (q*d)) (by positivity)
theorem top_price (h : Assum H) (hx : H ≤ X) (hu : X < 2*H)
    (hn : MX77.y0 H < N) (hb : N ≤ b) (hb' : b ≤ 2*N)
    (hd : d ∈ Icc 1 X) (hg : ((q.gcd d:ℕ):ℝ) ≤ gate H) :
    |numerator X N b q d| ≤ 20*(N:ℝ)^2/logScale H^(3400:ℝ) := by
  have he := h.env.room.pos
  have hs : usable X q N b ⊆ Icc 1 (2*N) := by
    intro p hp
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun p hp => omit_small h hx hu hn hb hb' hd hg
    (Nat.gcd_dvd_right q d) (usable_unit (Nat.gcd_dvd_left q d) hp))).trans
  rw [sum_const,nsmul_eq_mul]
  have ht := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity :
    0 ≤ 10*N/logScale H^(3400:ℝ))).trans
  push_cast
  exact le_of_eq (by ring)

theorem subtotal (h : Assum H) (hx : H ≤ X) (hu : X < 2*H)
    (hn : MX77.y0 H < N) (hb : N ≤ b) (hb' : b ≤ 2*N)
    (hs : Q ⊆ Icc 1 X) (hc : ∀ q ∈ Q, |c q| ≤ 1) :
    |unitSum H X N b Q c| ≤
      20*(N:ℝ)^2/logScale H^(3400:ℝ) * (2*ell X^2)^2 := by
  have hi := h.env.room.pos
  let T := 20*(N:ℝ)^2/logScale H^(3400:ℝ)
  have ht : 0 ≤ T := by unfold T;positivity
  have ht' := MX77.tot hs (by have := h.env.room.big;omega)
  have hv (q : ℕ) : 0 ≤ inv q := by unfold inv;positivity
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ q ∈ Q, ∑ d ∈ Q, T * inv q * inv d)
  · apply sum_le_sum
    intro q hq
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro d hd
    rw [scalar]
    split
    next hg =>
      rw [abs_mul,abs_mul,abs_of_nonneg (hv q),abs_of_nonneg (hv d)]
      apply mul_le_mul_of_nonneg_right _ (hv d)
      apply mul_le_mul_of_nonneg_right _ (hv q)
      rw [abs_mul,abs_mul,abs_mul]
      have hm := mul_le_one₀ (mul_le_one₀ (hc _ hq) (abs_nonneg _) (hc _ hd))
        (abs_nonneg _) (dens_ok q d)
      exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
        (top_price h hx hu hn hb hb' (hs hd) hg)
    rw [abs_zero]
    exact mul_nonneg (mul_nonneg ht (hv q)) (hv d)
  simp only [←mul_sum,←sum_mul]
  rw [mul_assoc,←sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun d _ => hv d) ht' 2) ht

end MX79

