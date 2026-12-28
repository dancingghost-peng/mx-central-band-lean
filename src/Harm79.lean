import Core79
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

theorem reciprocal (hx : 0<X) :
    (∑ q ∈ Icc 1 X, 1/(q:ℝ)) ≤ ell X := by
  have ha := harmonic_le_one_add_log X
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  simpa only [one_div,ell] using ha

theorem weighted_tot (hx : 0<X) (hq : Q ⊆ Icc 1 X) (hg : 0<g) :
    (g:ℝ) * (∑ q ∈ Q.filter (fun q => g ∣ q), 1/(q.totient:ℝ)) ≤ 2*(ell X)^2 := by
  let S := Q.filter (fun q => g ∣ q)
  have hm (q : ℕ) (hs : q ∈ S) : g*(q/g)=q := Nat.mul_div_cancel' (mem_filter.mp hs).2
  have hi : Set.InjOn (fun q => q/g) ↑S := by
    intro q hq r hr he
    exact (hm q hq).symm.trans ((congrArg (g*·) he).trans (hm r hr))
  have hu : S.image (fun q => q/g) ⊆ Icc 1 X := by
    intro r hr
    obtain ⟨q,hs,rfl⟩ := mem_image.mp hr
    obtain ⟨hl,hh⟩ := mem_Icc.mp (hq (mem_filter.mp hs).1)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl (mem_filter.mp hs).2) hg,
      (Nat.div_le_self _ _).trans hh⟩
  have he := ell_one X
  have hv := (sum_le_sum_of_subset_of_nonneg hu (f:=fun i : ℕ => 1/(i:ℝ))
    (fun i _ _ => div_nonneg zero_le_one (Nat.cast_nonneg i))).trans (reciprocal hx)
  rw [sum_image hi] at hv
  rw [sq,←mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*ell X))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro q hs
  obtain ⟨hl,hh⟩ := mem_Icc.mp (hq (mem_filter.mp hs).1)
  have hp : 0 < (q:ℝ) := by exact_mod_cast hl
  have ht := (MX74.phi hl).trans (by unfold ell;linarith [log_le_log hp (Nat.cast_le.mpr hh)] :
    2*(1+log q) ≤ 2*ell X)
  have hqg : 0 < (↑(q/g):ℝ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hl (mem_filter.mp hs).2) hg
  rw [mul_one_div,mul_one_div,le_div_iff₀ hqg,div_mul_eq_mul_div,←Nat.cast_mul,hm q hs]
  exact ht

theorem tail_center (hx : 0<X) (hq : Q ⊆ Icc 1 X)
    (hs : S ⊆ Icc 1 X) (ha : ∀ g ∈ S, G ≤ g) :
    G * (∑ g ∈ S, (∑ q ∈ Q.filter (fun q => g ∣ q), 1/(q.totient:ℝ))^2)
      ≤ 4*(ell X)^5 := by
  have he := ell_one X
  have hv := (sum_le_sum_of_subset_of_nonneg hs (f:=fun i : ℕ => 1/(i:ℝ))
    (fun i _ _ => div_nonneg zero_le_one (Nat.cast_nonneg i))).trans (reciprocal hx)
  apply le_trans (b:= (2*(ell X)^2)^2 * ∑ g ∈ S, 1/(g:ℝ))
  · rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro g hg
    have hp := (mem_Icc.mp (hs hg)).1
    have ht : 0 < (g:ℝ) := by exact_mod_cast hp
    apply (mul_le_mul_of_nonneg_right (ha g hg) (sq_nonneg _)).trans
    rw [mul_one_div,le_div_iff₀ ht,mul_right_comm,←sq,←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (weighted_tot hx hq hp) _
  exact (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq (by ring)

end MX79

