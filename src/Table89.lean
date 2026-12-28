import Records89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

open MX88 (normQ)
def contribution (_H X _t q j : ℕ) (A : Finset ℕ) :=
  ∑ n ∈ A, dz j n * residue X q n

theorem gap (a : Scale H) (t X q j : ℕ) :
    MX86.test H X t q (MX86.divRough (Zed H) j) -
    MX86.test H X t q (MX86.divRough (cut H) j) =
      contribution H X t q j (part H t) := by
  rw [actual,actual,contribution,part,sum_filter,raw,raw,←sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  have h : rough (cut H) n → rough (Zed H) n := fun u p hp => a.ly.trans_lt (u p hp)
  change (if rough (Zed H) n then dz j n else 0)*residue X q n -
    (if rough (cut H) n then dz j n else 0)*residue X q n = _
  by_cases hy : rough (cut H) n
  · simp [hy,h hy]
  by_cases hz : rough (Zed H) n <;> simp [hz,hy]

theorem represents (a : Scale H) (X t j q : ℕ) :
    contribution H X t q j (image89 H X t) =
      ∑ i ∈ indices H, ((j:ℝ)*logScale H^40) *
        MX79.inner X t q (band H i) (coeff H X t j i) := by
  have hL := a.room.pos
  rw [contribution,image89,sum_image injective,records,sum_sigma]
  apply sum_congr rfl
  intro i hi
  rw [sum_product,goodM,sum_filter,MX79.inner,mul_sum]
  apply sum_congr rfl
  intro m hm
  by_cases h : safe H X t i m
  · rw [if_pos h,coeff,if_pos h,mul_sum,mul_sum]
    apply sum_congr rfl
    intro p hp
    change dz j (m*p)*residue X q (m*p) = _
    rw [attached (inBand hp).2.2.1 (unit hi h (mem_Icc.mp hm).1 hp)]
    field_simp
  simp [h,coeff]

theorem whole (B : ℝ) (sw : MX79.SW) (abl : MX83.Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t j : ℕ} {Q : Finset ℕ}, Scale H →
    H ≤ X → X < 2*H → t ≤ H/2 → Q ⊆ moduli H X B → 1≤j → j≤3 →
    normQ Q (fun q => contribution H X t q j (image89 H X t)) ≤ 3*fee H := by
  filter_upwards [MX86.short86 B sw abl] with H h
  intro X t j Q a hx hu ht hs hj hj'
  have hl := a.room.pos
  have hbox (i : ℕ) (hi : i ∈ indices H) :
      MX79.money X t (band H i) Q (coeff H X t j i) ≤ (H:ℝ)/logScale H^147 := by
    obtain ⟨l,u,g⟩ := ends hi
    have hb : MX77.y0 H < left H i := Nat.cast_lt.mp (a.low.trans_lt (inBand l).2.2.2.1)
    have hc := coefs (X:=X) (t:=t) a hj hj' hi
    rw [complete a hi] at hc ⊢
    have hv := h hx hu hs ht hb (g _ u).1 (spacing a l u).2 (inBand u).2.2.2.2.1 hc
    rwa [show (147:ℝ) = ↑(147:ℕ) by norm_num,rpow_natCast] at hv
  simp only [represents a]
  refine (MX88.nc Q (indices H) (fun i q => ((j:ℝ)*logScale H^40) *
      MX79.inner X t q (band H i) (coeff H X t j i))).trans ?_
  calc
    _ ≤ ∑ _i ∈ indices H, ((j:ℝ)*logScale H^40)*((H:ℝ)/logScale H^147) := by
      apply sum_le_sum
      intro i hi
      unfold normQ
      simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ)≤j),abs_pow,abs_of_pos hl,←mul_sum]
      exact mul_le_mul_of_nonneg_left (hbox i hi) (by positivity)
    _ ≤ logScale H^82 * ((3*logScale H^40) * ((H:ℝ)/logScale H^128)) := by
      rw [sum_const,nsmul_eq_mul]
      have hh := a.room.oneL
      have hJ : (j:ℝ) ≤ 3 := by exact_mod_cast hj'
      have hb := countBins a
      have hpow := pow_le_pow_right₀ hh (by decide : 128 ≤ 147)
      gcongr
      all_goals first | assumption | norm_num
    _ = 3*fee H := by unfold fee;field_simp

theorem split_charge (a : Scale H) (t X q j : ℕ) :
    MX86.test H X t q (MX86.divRough (Zed H) j) -
    MX86.test H X t q (MX86.divRough (cut H) j) =
      contribution H X t q j (image89 H X t) + contribution H X t q j (rest H X t) := by
  rw [gap a,contribution,contribution,contribution,rest,add_comm,sum_sdiff subset]
end MX89
