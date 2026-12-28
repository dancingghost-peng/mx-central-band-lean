import Dense87
import Phi75
open Finset Filter Real
noncomputable section
namespace MX87
open MX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {H X J D b d Z : ℕ} {P : Finset ℕ}

/-- Montgomery and Vaughan, Theorem 2 (1.10), x = J - 1 and y = J. -/
def Brun87 : Prop :=
  ∀ J d a : ℕ, 1 < J → 0 < d → d < J → 0 < a → a.Coprime d →
    (((Ico J (2*J)).filter fun p => p.Prime ∧ p ≡ a [MOD d]).card : ℝ) ≤
      2*J / ((d.totient:ℝ)*log ((J:ℝ)/d))

theorem phi87 (a : MX53.Room H) (hz : 1 < Z) (hl : 1 ≤ log Z)
    (hm : log H ≤ Z) (hd : D ≤ H) :
    (∑ d ∈ Icc 1 D, (d.totient:ℝ)⁻¹) ≤ MX75.budgetPhi Z*(2*logScale H) := by
  have ha := harmonic_le_one_add_log H
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  have hp : 0 ≤ MX75.budgetPhi Z := by
    have : 0 ≤ log Z := by linarith
    unfold MX75.budgetPhi;positivity
  calc
    _ ≤ ∑ d ∈ Icc 1 D, MX75.budgetPhi Z * (d:ℝ)⁻¹ := by
      apply sum_le_sum
      intro d h
      obtain ⟨l,r⟩ := mem_Icc.mp h
      rw [← div_eq_mul_inv]
      exact MX75.flat_phi hz hl hm l (r.trans hd)
    _ ≤ _ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ hp
      refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (le_refl 1) hd)
        (fun _ _ _ => by positivity)).trans (ha.trans ?_)
      linarith [a.oneL,a.lo]

def shortDiv (H X b D p : ℕ) :=
  (Icc 1 D).filter fun d => d ∈ dense (cutoff H) (X-b*p)

theorem central_prime (bt : Brun87) (a : MX53.Room H) (hj : 1<J)
    (hd : 0<d) (hgap : logScale H/12 ≤ log ((J:ℝ)/d))
    (hs : ∀ p ∈ P, p ∈ Ico J (2*J) ∧ p.Prime ∧ b*p < X ∧ (b*p).Coprime X) :
    ((P.filter fun p => d ∈ shortDiv H X b D p).card:ℝ) ≤
      (24*(J:ℝ)/logScale H) * (d.totient:ℝ)⁻¹ := by
  let T := P.filter fun p => d ∈ shortDiv H X b D p
  have hp := a.pos
  have hu : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hT {p : ℕ} (h : p ∈ T) : b*p ≡ X [MOD d] := by
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact (Nat.modEq_iff_dvd' (hs p ha).2.2.1.le).mpr
      (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hb).2).1).1
  by_cases he : T.Nonempty
  · obtain ⟨p,h⟩ := he
    obtain ⟨_,pr,_,hx⟩ := hs p (mem_filter.mp h).1
    have cp : (b*p).Coprime d := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hg := Nat.gcd_dvd_right (b*p) d
      have hm : Nat.gcd (b*p) d ∣ X := by rw [(hT h).gcd_eq];exact Nat.gcd_dvd_left _ _
      exact Nat.eq_one_of_dvd_one (hx.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hm)
    obtain ⟨cb,cd⟩ := Nat.coprime_mul_iff_left.mp cp
    have hsub : T ⊆ (Ico J (2*J)).filter fun r => r.Prime ∧ r ≡ p [MOD d] := by
      intro r hr
      obtain ⟨u,v,_⟩ := hs r (mem_filter.mp hr).1
      exact mem_filter.mpr ⟨u,v,Nat.ModEq.cancel_left_of_coprime cb.symm
        ((hT hr).trans (hT h).symm)⟩
    have hlg : 0 < log ((J:ℝ)/d) := by linarith
    have hlt : d < J := by
      have h1 := (log_lt_log_iff (by norm_num : (0:ℝ)<1) (by positivity : (0:ℝ)<(J:ℝ)/d)).mp
        (by simpa using hlg)
      exact_mod_cast (one_lt_div (by positivity : (0:ℝ)<d)).mp h1
    refine le_trans (Nat.cast_le.mpr (card_le_card hsub)) ((bt J d p hj hd hlt pr.pos cd).trans ?_)
    rw [div_mul_eq_div_div_swap,←div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ hu.le
    rw [div_le_div_iff₀ hlg hp]
    nlinarith [mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α:=ℝ) J)]
  · change (T.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    positivity

theorem small_sum (bt : Brun87) (a : MX53.Room H) (hj : 1<J) (hd : D ≤ H)
    (hz : 1 < Z) (hl : 1 ≤ log Z) (hm : log H ≤ Z)
    (hgap : ∀ d ∈ Icc 1 D, logScale H/12 ≤ log ((J:ℝ)/d))
    (hs : ∀ p ∈ P, p ∈ Ico J (2*J) ∧ p.Prime ∧ b*p < X ∧ (b*p).Coprime X) :
    (∑ p ∈ P, ((shortDiv H X b D p).card:ℝ)) ≤
       48*(J:ℝ)*MX75.budgetPhi Z := by
  have hp := a.pos
  have he (p : ℕ) : ((shortDiv H X b D p).card:ℝ) =
      ∑ d ∈ Icc 1 D, if d ∈ shortDiv H X b D p then (1:ℝ) else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show shortDiv H X b D p ⊆ Icc 1 D from filter_subset _ _)]
    simp
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ Icc 1 D, (24*(J:ℝ)/logScale H) * (d.totient:ℝ)⁻¹ := by
      apply sum_le_sum
      intro d h
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact central_prime bt a hj (mem_Icc.mp h).1 (hgap d h) hs
    _ ≤ _ := by
      rw [←mul_sum]
      apply (mul_le_mul_of_nonneg_left (phi87 a hz hl hm hd)
        (by positivity : 0 ≤ 24*(J:ℝ)/logScale H)).trans
      apply le_of_eq
      field_simp
      <;> ring
theorem room_div (s : MX49.Small H 1) (hj : MX48.cut H < 2*(J:ℝ))
    (hd : (D:ℝ) ≤ (H:ℝ)^(4/100:ℝ)) :
    ∀ d ∈ Icc 1 D, logScale H/12 ≤ log ((J:ℝ)/d) := by
  intro d h
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  have dp : 0 < (d:ℝ) := by exact_mod_cast hl
  have hh := s.bigR
  have hp := zero_lt_one.trans hh
  have hc : 0 < MX48.cut H := by unfold MX48.cut;positivity
  have jp : 0 < (J:ℝ) := by linarith
  have ha := log_le_log dp ((Nat.cast_le.mpr hu).trans hd)
  have hb := log_le_log hc hj.le
  rw [MX48.cut,log_rpow hp,log_mul (by norm_num) jp.ne'] at hb
  rw [log_rpow hp] at ha
  rw [logScale,log_mul (by norm_num) hp.ne',log_div jp.ne' dp.ne']
  have ht := s.tiny
  unfold MX49.ε at ht
  linarith [log_pos hh]
end MX87
#print axioms MX87.small_sum
