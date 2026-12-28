import Period74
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

variable {l : ℕ} {f : ℕ → ℂ}
def bill (N d l : ℕ) : ℝ := (N:ℝ)/d + 4*l*(1+log d)
theorem bill_nn (hd : 0 < d) (N l : ℕ) : 0 ≤ bill N d l := by
  have := log_nonneg (by exact_mod_cast hd : 1 ≤ (d:ℝ))
  unfold bill;positivity

theorem cost_cf (hf : Cyclic l f) (hd : 0 < d) (hl : l.Coprime d) (N : ℕ) :
    (∑ h ∈ range d, ‖cf f N d h‖) ≤ bill N d l := by
  rw [←add_sum_erase _ _ (mem_range.mpr hd)]
  apply add_le_add
  · rw [cf,norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (norm_sum_le ..).trans
    simpa [norm_mul,neg,Circle.norm_coe] using sum_le_sum (s:=range N)
      (fun i _ => hf.one (i+1))
  let φ := fun h => l*h%d
  have hi : Set.InjOn φ ↑(freq d) := by
    intro a ha b hb he
    have e := Nat.ModEq.cancel_left_of_coprime hl.symm (show l*a ≡ l*b [MOD d] from he)
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (fs ha).2,Nat.mod_eq_of_lt (fs hb).2] at e
  apply le_trans (b:=∑ h ∈ freq d, 2*l*(1/(nearInt d (φ h):ℝ)))
  · exact sum_le_sum fun h hh => charge hf hd hl hh N
  rw [←mul_sum,←sum_image (f:=fun h => 1/(nearInt d h:ℝ)) hi]
  have hs : (freq d).image φ ⊆ freq d := by
    intro j hj
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hj
    exact move_freq hd hl hh
  have he := (sum_le_sum_of_subset_of_nonneg (f:=fun h => 1/(nearInt d h:ℝ)) hs
    (fun _ _ _ => by positivity)).trans (near_harm d)
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(l:ℝ))).trans
  exact le_of_eq (by ring)

theorem orth (hd : 0 < d) (n a : ℕ) :
    (∑ h ∈ range d, neg d h n * E d h a) =
      if Nat.ModEq d n a then (d:ℂ) else 0 := by
  have hh := MX50.char_sum ((a:ℤ)-n) hd
  have hp : d ∣ ((a:ℤ)-n).natAbs ↔ Nat.ModEq d n a := by
    rw [Nat.modEq_iff_dvd,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  simp only [hp] at hh
  rw [←hh]
  apply sum_congr rfl
  intro h _
  rw [neg,E,←Circle.coe_mul,←AddChar.map_add_eq_mul,←add_div,Int.cast_sub,Int.cast_natCast,
      Int.cast_natCast,show -((h:ℝ)*n)+a*h=(a-n:ℝ)*h by ring]

def column (f : ℕ → ℂ) (N d a : ℕ) :=
  ∑ i ∈ Icc 1 N, if Nat.ModEq d i a then f i else 0

theorem icc_range {A : Type} [AddCommMonoid A] (g : ℕ → A) (N : ℕ) :
    (∑ i ∈ Icc 1 N, g i) = ∑ i ∈ range N, g (i+1) := by
  symm
  apply sum_bij (fun i _ => i+1)
  · simp only [mem_range,mem_Icc];intros;omega
  · intros;omega
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
  · intros;rfl

theorem invert (hd : 0 < d) (f : ℕ → ℂ) (N a : ℕ) :
    column f N d a = ∑ h ∈ range d, cf f N d h * E d h a := by
  rw [column,icc_range]
  simp only [cf,slice,sum_div,sum_mul]
  rw [sum_comm (s:=range d)]
  apply sum_congr rfl
  intro i _
  simp only [div_mul_eq_mul_div,mul_assoc,←sum_div,←mul_sum,orth hd]
  split
  · rw [mul_div_cancel_right₀ _ (by exact_mod_cast hd.ne' : (d:ℂ) ≠ 0)]
  simp

end MX74
