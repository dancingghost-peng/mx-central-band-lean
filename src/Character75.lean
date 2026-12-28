import Bins75
open Finset Filter
noncomputable section
namespace MX75
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags)
open MX73 (allowed primes liftD changes old price)
open MX74 (floorSide gap chargeTag Sieve)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t : ℕ} {P : Finset ℕ} {B : ℝ}

open MX54 (Ch prim LS)
open MX55 (barrier size)
open MX72 (keep D)
open MX48 (Ax)
variable {a b : ℕ → ℂ} {v q Y j : ℕ} {e : Ax} {Q : Finset ℕ}

open DirichletCharacter

def high (H q : ℕ) := ((univ : Finset (Ch q)).erase 1).filter
  (fun χ => barrier H < χ.conductor)
def wave (a : ℕ → ℂ) (M : ℕ) (χ : Ch q) := ∑ n ∈ Icc 1 M, a n * χ n
def live (a : ℕ → ℂ) (v n : ℕ) := if n.Coprime v then a n else 0
def packet (a : ℕ → ℂ) (M v d : ℕ) :=
  (d:ℝ)/d.totient * ∑ χ ∈ prim d, ‖wave (live a v) M χ‖^2
def energy (a : ℕ → ℂ) (H M q : ℕ) :=
  (∑ χ ∈ high H q, ‖wave a M χ‖^2)/(q.totient:ℝ)
theorem packet_nn (a : ℕ → ℂ) (M v d : ℕ) : 0 ≤ packet a M v d := by
  unfold packet;positivity

theorem lifted (a : ℕ → ℂ) (M : ℕ) (he : q = d*v) (hd : d ∣ q) (χ : Ch d) :
    wave a M (changeLevel hd χ) = wave (live a v) M χ := by
  apply sum_congr rfl
  intro n _
  by_cases hx : n.Coprime q
  · rw [live,if_pos (hx.of_dvd_right (show v ∣ q by rw [he];exact dvd_mul_left ..))]
    have hu := (ZMod.isUnit_iff_coprime ..).mpr hx
    rw [←hu.unit_spec,changeLevel_eq_cast_of_dvd,hu.unit_spec,ZMod.cast_natCast hd]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime ..).mp hx),mul_zero,live]
  split
  · rename_i h
    rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime ..).mp
      (fun hc => hx (he.symm ▸ Nat.coprime_mul_iff_right.mpr ⟨hc,h⟩))),mul_zero]
  rw [zero_mul]

theorem single (a : ℕ → ℂ) (M H : ℕ) (hq : 0 < q) (he : q=d*v) :
    (∑ χ ∈ (high H q).filter (fun χ => χ.conductor = d), ‖wave a M χ‖^2)/q.totient ≤
      1/(v.totient:ℝ) * (packet a M v d / d) := by
  have hd : d ∣ q := by rw [he];exact dvd_mul_right ..
  have hu : (high H q).filter (fun χ => χ.conductor = d) ⊆
      (prim d).image (changeLevel hd) := by
    intro χ h
    have eq := (mem_filter.mp h).2
    subst d
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩,
      χ.changeLevel_primitiveCharacter⟩
  have : NeZero q := ⟨hq.ne'⟩
  apply (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hu
    (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)).trans
  rw [sum_image (changeLevel_injective hd).injOn]
  simp only [lifted a M he hd]
  have hp := Nat.pos_of_dvd_of_pos hd hq
  have hv : 0 < v := Nat.pos_of_dvd_of_pos (by rw [he];exact dvd_mul_left ..) hq
  have ha := Nat.totient_pos.mpr hp
  have hb := Nat.totient_pos.mpr hv
  have h : d.totient*v.totient ≤ q.totient := he.symm ▸ Nat.totient_super_multiplicative d v
  apply (div_le_div_of_nonneg_left (by positivity)
    (by positivity : (0:ℝ) < d.totient * (v.totient:ℝ)) (by exact_mod_cast h)).trans
  unfold packet
  exact le_of_eq (by field_simp)

theorem initial (ls : LS) (ha : ∀ n, ‖a n‖ ≤ MX53.B) (M v Y : ℕ) :
    (∑ d ∈ Icc 2 Y, packet a M v d) ≤ ((Y:ℝ)^2 + M)*(M*MX53.B^2) := by
  apply (ls Y M (live a v)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hv (n : ℕ) : ‖live a v n‖ ≤ MX53.B := by
    unfold live;split
    · exact ha n
    rw [norm_zero];exact zero_le_one.trans MX53.bp
  apply (sum_le_sum (s:=Icc 1 M) fun n _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hv n) 2).trans
  simp [Nat.card_Icc]

end MX75
