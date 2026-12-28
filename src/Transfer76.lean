import Smooth76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

variable {A : Finset ℕ} {C : ℕ → Finset ℕ} {f : ℕ → ℝ}
theorem restrict (hm : m ∈ Icc 1 N) (Y : ℕ) :
    pieces Y m = (smooth Y N).filter (fun d => d ∣ m) := by
  ext d
  constructor
  · intro hd
    exact mem_filter.mpr ⟨(within hm hd).1,Nat.dvd_of_mem_divisors (mem_filter.mp hd).1⟩
  intro h
  obtain ⟨hd,hv⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv,by have := (mem_Icc.mp hm).1;omega⟩,
    (mem_filter.mp hd).2⟩

theorem move (hf : ∀ m, 0 ≤ f m) (ha : A ⊆ Icc 1 N)
    (hc : ∀ m ∈ A, ∀ d ∈ pieces Y m, m/d ∈ C d) :
    (∑ m ∈ A, cnt Y m*f m) ≤
    ∑ d ∈ smooth Y N, ∑ e ∈ C d, f (d*e) := by
  have he (m : ℕ) (hm : m ∈ A) :
      cnt Y m*f m = ∑ d ∈ smooth Y N, if d ∣ m then f m else 0 := by
    rw [←sum_filter,←restrict (ha hm),sum_const,nsmul_eq_mul,cnt]
  rw [sum_congr rfl he,sum_comm]
  apply sum_le_sum
  intro d hd
  rw [←sum_filter]
  let S := A.filter (fun m => d ∣ m)
  have h1 (m : ℕ) (hm : m ∈ S) : d ∈ pieces Y m := by
    rw [restrict (ha (mem_filter.mp hm).1)]
    exact mem_filter.mpr ⟨hd,(mem_filter.mp hm).2⟩
  have h2 (m : ℕ) (hm : m ∈ S) : d*(m/d)=m := Nat.mul_div_cancel' (mem_filter.mp hm).2
  have hs : S.image (fun m => m/d) ⊆ C d := by
    intro e he'
    obtain ⟨m,hm,rfl⟩ := mem_image.mp he'
    exact hc m (mem_filter.mp hm).1 d (h1 m hm)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hf _))
  rw [sum_image (show Set.InjOn (fun m => m/d) ↑S from
    fun i hi j hj h => (h2 i hi).symm.trans ((congrArg (d*·) h).trans (h2 j hj)))]
  exact le_of_eq (sum_congr rfl fun m hm => congrArg f (h2 m hm).symm)

def harmonic (Y k N : ℕ) : ℝ := ∑ m ∈ smooth Y N, cnt Y m ^ k / m
def moment (Y k N : ℕ) : ℝ := ∑ m ∈ Icc 1 N, cnt Y m ^ k

theorem harmonic_step (Y k N : ℕ) : harmonic Y (k+1) N ≤ harmonic Y k N ^ 2 := by
  have h := move (A:=smooth Y N) (C:=fun _ => smooth Y N)
      (f:=fun m => cnt Y m ^ k / m) (fun _ => by unfold cnt;positivity)
      (filter_subset _ _) (Y:=Y) (by
        intro m hm d hd
        obtain ⟨_,hv,he⟩ := within (mem_filter.mp hm).1 hd
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hv).1,
          (mem_Icc.mp hv).2.trans (Nat.div_le_self ..)⟩,
          Nat.mem_smoothNumbers_of_dvd (mem_filter.mp hm).2 ⟨d,by rw [mul_comm,he]⟩⟩)
  simp only [←mul_div_assoc,←pow_succ'] at h
  apply h.trans
  rw [sq,harmonic,sum_mul]
  apply sum_le_sum
  intro d _
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  rw [div_mul_div_comm,Nat.cast_mul,←mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (cnt_nn ..) (submul Y d e) k) (by positivity)

theorem moment_step (Y k N : ℕ) :
    moment Y (k+1) N ≤ ∑ d ∈ smooth Y N, cnt Y d ^ k * moment Y k (N/d) := by
  have h := move (A:=Icc 1 N) (C:=fun d => Icc 1 (N/d))
    (f:=fun m => cnt Y m ^ k) (fun _ => pow_nonneg (cnt_nn ..) _)
    (Subset.refl _) (Y:=Y) (fun _ hm _ hd => (within hm hd).2.1)
  simp only [←pow_succ'] at h
  apply h.trans
  apply sum_le_sum
  intro d _
  rw [moment,mul_sum]
  apply sum_le_sum
  intro e _
  rw [←mul_pow]
  exact pow_le_pow_left₀ (cnt_nn ..) (submul Y d e) k

end MX76
