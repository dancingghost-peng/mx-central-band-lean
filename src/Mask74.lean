import Sign74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

theorem amp_mul (M w h : ℕ) (hp : 0 < p) : amp M (w*p) (h*p) = amp M w h := by
  have hg (T : ℕ) : G (w*p) (h*p) T = G w h T := by
    apply sum_congr rfl
    intro i _
    push_cast
    rw [show -((h:ℝ)*p*i)/(w*p) = -((h:ℝ)*i)/w by
      rw [mul_right_comm,←neg_mul, mul_div_mul_right _ _ (by positivity : (p:ℝ) ≠ 0)]]
  rw [amp,amp,hg,hg,Nat.cast_mul,Nat.cast_mul,←neg_mul,
    mul_div_mul_right _ _ (by positivity : (p:ℝ) ≠ 0)]

theorem E_mul (w h y : ℕ) (hp : 0 < p) : E (w*p) (h*p) y = E w h y := by
  rw [E,E,Nat.cast_mul,Nat.cast_mul,←mul_assoc,
    mul_div_mul_right _ _ (by positivity : (p:ℝ) ≠ 0)]

def val (M w y h : ℕ) := amp M w h * E w h y

theorem restrict (M w y : ℕ) (hp : 0 < p) :
    side M w y = ∑ h ∈ freq (w*p), if p ∣ h then val M (w*p) y h else 0 := by
  rw [←sum_filter]
  apply sum_bij (fun i _ => i*p)
  · intro i hi
    obtain ⟨ha,hb⟩ := fs hi
    exact mem_filter.mpr ⟨sf (Nat.mul_pos ha hp) (Nat.mul_lt_mul_of_pos_right hb hp),
      dvd_mul_left _ _⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right hp he
  · intro i hi
    obtain ⟨j,hj,he⟩ := scale_freq hp (mem_filter.mp hi).1 (mem_filter.mp hi).2
    exact ⟨j,hj,he.symm⟩
  · intro i _
    rw [val,amp_mul M w i hp,E_mul w i y hp]

def primitive (d U : ℕ) := (freq (d*U)).filter (fun h => h.Coprime U)
variable {q : ℕ}
theorem remove (M d y : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : q ≠ p) :
    side M (d*p*q) y - side M (d*p) y - side M (d*q) y + side M d y =
    ∑ h ∈ primitive d (p*q), val M (d*(p*q)) y h := by
  have hcp := hp.coprime_iff_not_dvd.mpr (fun e => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp e).symm)
  have hr := restrict M (d*q) y hp.pos
  rw [mul_right_comm d q p,mul_assoc d p q] at hr
  have hl := restrict M (d*p) y hq.pos
  rw [mul_assoc d p q] at hl
  rw [hr,hl,restrict M d y (Nat.mul_pos hp.pos hq.pos),mul_assoc d p q,primitive,
    sum_filter,show side M (d*(p*q)) y = ∑ i ∈ freq (d*(p*q)), val M (d*(p*q)) y i from rfl,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have he : p*q ∣ i ↔ p ∣ i ∧ q ∣ i := by
    exact ⟨fun h => ⟨(dvd_mul_right p q).trans h,(dvd_mul_left q p).trans h⟩,
      fun h => hcp.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  have ha : i.Coprime (p*q) ↔ ¬p ∣ i ∧ ¬q ∣ i := by
    rw [Nat.coprime_comm,Nat.coprime_mul_iff_left,hp.coprime_iff_not_dvd,hq.coprime_iff_not_dvd]
  by_cases h1 : p ∣ i <;> by_cases h2 : q ∣ i <;> simp [he,ha,h1,h2] <;> ring

theorem compact (M d y : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : q ≠ p) :
    delta M d p q y = ∑ h ∈ primitive d (p*q),
      (amp M (d*(p*q)) h / (↑(d*(p*q)):ℂ)) * E (d*(p*q)) h y := by
  rw [delta,remove M d y hp hq ne,mul_assoc d p q,sum_div]
  exact sum_congr rfl (fun _ _ => (div_mul_eq_mul_div ..).symm)

end MX74
