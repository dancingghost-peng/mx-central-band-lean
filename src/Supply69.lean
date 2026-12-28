import Join69
import EndPNT45
open Finset Filter
noncomputable section
namespace MX69
open MX MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)

open MX19.Estimate.Spec (aux44 many44 pnt44_unconditional)
open MX66 (poly bandPrimes)
open Real
variable {H C X : ℕ}

theorem excluded (hp : 0 < C) (hx : 0 < X) :
    (((aux44 C).filter (fun p => ¬p.Coprime X)).card:ℝ)*log C ≤ log X := by
  let S := (aux44 C).filter (fun p => ¬p.Coprime X)
  have sub : S ⊆ X.primeFactors := by
    intro p h
    obtain ⟨hp,hc⟩ := mem_filter.mp h
    have h' := (mem_filter.mp hp).2.1
    exact Nat.mem_primeFactors.mpr ⟨h',not_not.mp (mt h'.coprime_iff_not_dvd.mpr hc),hx.ne'⟩
  have hd : ∏ p ∈ S, p ∣ X :=
    dvd_trans (prod_dvd_prod_of_subset S X.primeFactors id sub) (Nat.prod_primeFactors_dvd X)
  have he : (C:ℝ)^S.card ≤ X := by
    have hh : (C:ℝ)^S.card ≤ ∏ p ∈ S, (p:ℝ) := by
      rw [←prod_const]
      apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
      exact fun p h => Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    have ee : (↑(∏ p ∈ S, p):ℝ) ≤ X := Nat.cast_le.mpr (Nat.le_of_dvd hx hd)
    rw [Nat.cast_prod] at ee
    exact hh.trans ee
  rw [←Real.log_pow]
  exact log_le_log (by positivity) he

theorem keep (hp : 0 < C) (hx : 0 < X)
    (hc : (1/10:ℝ)*C ≤ (aux44 C).card * log C)
    (hX : 20*log X ≤ (C:ℝ)) :
    (C:ℝ) ≤ 20 * log C * (bandPrimes X C).card := by
  have hl : 0 ≤ log C := log_nonneg (by exact_mod_cast hp)
  have h := excluded hp hx
  have g : (aux44 C).filter (fun p => p.Coprime X) ⊆ bandPrimes X C := by
    intro p hs
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    obtain ⟨hs,hp',_⟩ := mem_filter.mp hs
    obtain ⟨hl,hu⟩ := mem_Ico.mp hs
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu.le⟩,hp',hx⟩
  have k : ((aux44 C).card:ℝ) ≤
      (bandPrimes X C).card + ((aux44 C).filter (fun p => ¬p.Coprime X)).card := by
    have eq := card_filter_add_card_filter_not (s:=aux44 C) (fun p => p.Coprime X)
    have := card_le_card g
    exact_mod_cast (show (aux44 C).card ≤ (bandPrimes X C).card +
      ((aux44 C).filter (fun p => ¬p.Coprime X)).card by omega)
  linarith [mul_le_mul_of_nonneg_right k hl]

theorem supply69 :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, H ≤ X → X < 2*H →
      let C := poly H 1200
      0 < (bandPrimes X C).card ∧ (C:ℝ) ≤ 20*log C*(bandPrimes X C).card := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun H : ℕ => poly H 1200) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by decide : 1200 ≠ 0)).comp hl)
  filter_upwards [ht.eventually (many44 pnt44_unconditional),hl.eventually (eventually_ge_atTop 50),
    eventually_ge_atTop (2:ℕ),MX66.poly_range 1200] with H p h hH hp
  intro X hx hu C
  change 50 ≤ log H at h
  have hX : 20*log X ≤ (C:ℝ) := by
    have hs : (X:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast (show X ≤ H^2 by nlinarith)
    have hb := log_le_log (by exact_mod_cast (show 0 < X by omega) : (0:ℝ) < X) hs
    rw [log_pow] at hb
    norm_num only [Nat.cast_ofNat] at hb
    have hc : log H^1200 < (C:ℝ)+1 := Nat.lt_floor_add_one _
    have hd := pow_le_pow_right₀ (show 1 ≤ log H by linarith) (by decide : 2 ≤ 1200)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ log H by linarith)]
  have hc : 0 < C := hp.1
  have e := keep hc (show 0<X by omega) p hX
  refine ⟨?_,e⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at e
  exact not_lt_of_ge e (by positivity)
end MX69
