import Bessel58
open Finset Filter
noncomputable section
namespace MX58
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX19.Family
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
open Real

variable {q R P A b M k s N Y B W : ℕ} {D : Finset ℕ} {Z : ℝ}
variable {S I : Finset ℕ} {T L F η V : ℝ} {v u : ℕ → ℂ}

open MeasureTheory FourierTransform
variable {χ : ℝ → ℂ} {sg : ℤ} {j : ℕ}

/-- A shell of the scalar trace, grouped by (new level, old index, spectrum). -/
structure Packet (N : ℕ) (L η : ℝ) (χ : ℝ → ℂ) (sg : ℤ) (j : ℕ) where
  G : Finset ℕ
  code : ℕ → ℕ × ℕ × ℕ
  inj : Set.InjOn code G
  valid : ∀ i ∈ G, code i ∈ N.divisors ×ˢ (N.divisors ×ˢ range 2)
  a : ℕ → Disc N L (ht58 j) η
  h : ℝ → ℕ → ℕ → ℂ
  modes : ∀ t, ∀ g ∈ G, ∀ i ∈ (a g).f.I, Mode χ sg t j (h t g i)
  flow : ℝ → Flow N L (ht58 j)
  y : ℝ → ℝ → ℕ → ℂ
  wave : ∀ t, ∀ x, ∀ i ∈ (flow x).I, Mode χ sg t j (y t x i)
  loc : ∀ t m n, 0 < m → 0 < n →
    IntegrableOn (fun x => (flow x).mat (y t x) m n) (Set.Icc (-ht58 j) (ht58 j))

def Packet.eval (a : Packet N L η χ sg j) (t : ℝ) (m n : ℕ) :=
  (∑ g ∈ a.G, (a.a g).mat (a.h t g) m n) +
    ∫ x in Set.Icc (-ht58 j) (ht58 j), (a.flow x).mat (a.y t x) m n

theorem ht_ge (j : ℕ) : 1 ≤ ht58 j := by
  unfold ht58
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

theorem shell_cost (hl : 1 ≤ L) (hr : 1 ≤ F) (hv : 0 ≤ V) (hz : 0 ≤ Z) (t : ℝ) (j : ℕ) :
    (2*L^2)*(decay58 V t j*(F*(rateD L (ht58 j)*Z))) +
      (decay58 V t j*(rateE L (ht58 j)*Z))*(2*ht58 j) ≤
    4608*L^12*F*V*(1+|t|)^208*Z*(1/2:ℝ)^j := by
  have hh := ht_ge j
  have hl' := zero_lt_one.trans_le hl
  have hr' := zero_lt_one.trans_le hr
  have ht := zero_lt_one.trans_le hh
  let d := decay58 V t j
  have hd : 0 ≤ d := by unfold d decay58;positivity
  unfold rateD rateE
  calc
    _ = 68*L^12*F*d*Z*(ht58 j)^2 + 4*L^10*1*d*Z*(ht58 j)^3 := by unfold d; ring
    _ ≤ 68*L^12*F*d*Z*(ht58 j)^3 + 4*L^12*F*d*Z*(ht58 j)^3 := by gcongr <;> norm_num
    _ = 4608*L^12*F*V*(1+|t|)^208*Z / ((2:ℝ)^j)^201 := by
      unfold d decay58 ht58
      field_simp
      ring
    _ ≤ _ := by
      rw [one_div,inv_pow,←div_eq_mul_inv]
      have hp : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_self_pow₀ hp (by decide))

theorem packet_bound (u0 : Size N B W P A D S Z F L η)
    (a : Packet N L η χ sg j) (hc : Controls χ sg V) (t : ℝ) (v u : ℕ → ℂ) :
    ‖contract D S A v u (a.eval t)‖ ≤
    4608*L^12*ram A*V*(1+|t|)^208*budget P N Z F D S v u*(1/2:ℝ)^j := by
  have hl := lower_L u0
  have he := lower_ram u0
  have hv := hc.1
  have ht := ht_ge j
  have hp := zero_lt_one.trans_le ht
  have hz : 0 ≤ budget P N Z F D S v u := by unfold budget; positivity
  have hd : 0 ≤ decay58 V t j := by unfold decay58;positivity
  have hg : (a.G.card:ℝ) ≤ 2*L^2 := by
    have h := card_le_card_of_injOn a.code a.valid a.inj
    rw [card_product,card_product,card_range] at h
    apply le_trans (b:=(N.divisors.card:ℝ)*(N.divisors.card*2))
    · exact_mod_cast h
    rw [show 2*L^2=L*(L*2) by ring]
    have := u0.dn
    gcongr
  let b := fun x => (a.flow x).mat (a.y t x)
  have e : contract D S A v u (a.eval t) =
      (∑ g ∈ a.G, contract D S A v u ((a.a g).mat (a.h t g))) +
      ∫ x in Set.Icc (-ht58 j) (ht58 j), contract D S A v u (b x) := by
    rw [←contract_integral (fun m n => ∫ x in Set.Icc (-ht58 j) (ht58 j), b x m n)
      b (μ:=volume.restrict (Set.Icc (-ht58 j) (ht58 j))) (fun _ _ _ _ => rfl)
      (fun d h l r => a.loc t _ _ (Nat.mul_pos u0.ha (u0.left.pos d h)) (u0.right.pos l r))]
    simp only [contract, Packet.eval,mul_add, sum_add_distrib,mul_sum,b]
    congr 1
    rw [sum_comm (s:=a.G)]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
  rw [e]
  apply (norm_add_le ..).trans
  apply le_trans _ (shell_cost u0.one he hv hz t j)
  apply add_le_add
  · apply (norm_sum_le ..).trans
    apply (sum_le_sum (fun g h => discrete u0 (a.a g) ht v u (a.h t g) hd
      (fun i hi => hc.2 _ _ _ (a.modes t g h i hi)))).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hg (by unfold rateD;positivity)
  · have hh (x : ℝ) (_ : x ∈ Set.Icc (-ht58 j) (ht58 j)) :=
      flow_pair u0 (a.flow x) ht v u (a.y t x) hd (fun i hi => hc.2 _ _ _ (a.wave t x i hi))
    apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hh).trans
    rw [Real.volume_real_Icc,show ht58 j - -ht58 j = 2*ht58 j by ring,max_eq_left (by positivity)]

end MX58
