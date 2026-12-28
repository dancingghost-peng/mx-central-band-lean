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

theorem joint (X : ℕ) :
    (∑ n ∈ Ico 1 X, tau n * tau (X-n)^3) ≤ 2 * (X * MX75.mass X^63) := by
  let S := Ico 1 X
  have ht : S.image (fun n => X-n) ⊆ Icc 1 X := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    have h := mem_Ico.mp hn
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h2 := MX77.sixth X _ ht
  rw [sum_image (show Set.InjOn (fun n => X-n) ↑S from by
    intro n hn m hm he
    have h1 := mem_Ico.mp hn
    have h2 := mem_Ico.mp hm
    change X-n = X-m at he
    omega)] at h2
  apply le_trans (b:=∑ n ∈ S, (tau n^6 + tau (X-n)^6))
  · apply sum_le_sum
    intro n hn
    have ha : tau n ≤ tau n^3 := by
      simpa using pow_le_pow_right₀ (MX73.tau_one (mem_Ico.mp hn).1) (by decide : 1 ≤ 3)
    apply (mul_le_mul_of_nonneg_right ha (pow_nonneg (tn (X-n)) 3)).trans
    nlinarith [sq_nonneg (tau n ^ 3 - tau (X-n)^3),pow_nonneg (tn n) 6,
      pow_nonneg (tn (X-n)) 6]
  rw [sum_add_distrib,two_mul]
  exact add_le_add (MX77.sixth X S (fun n hn => mem_Icc.mpr
    ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.le⟩)) h2

theorem cost (e : Env H 0) (hx : H ≤ X) (hu : X < 2*H) :
    U H (2 * (X * MX75.mass X^63)) 1 64 := by
  have ha : 1 < X := by have := e.room.big;omega
  have h := ((e.c (exp_pos _).le e.ew).mul (e.logplus hu)).down (MX75.pos_stock X).le
    (MX75.upper_mass ha)
  exact ((e.c (by norm_num) MX76.twoG).mul ((e.xup hu).mul (h.npow 63))).relax
    (by norm_num) (by norm_num [slack76])

end MX79

