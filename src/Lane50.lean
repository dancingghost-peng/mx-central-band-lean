import Zero50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}


structure Joint (H i X R j v : ℕ) (r : ℤ) : Prop where
  a : Axes H i X j
  b : Axes H i X v
  div : r ∣ (j:ℤ)-v
  far : (R:ℤ)<r ∨ r < -(R:ℤ)
  small : r.natAbs ≤ ⌊MX48.cut H⌋₊
namespace Joint
variable (a : Joint H i X R j v r)
include a
theorem unit : IsCoprime r ((j*v:ℕ):ℤ) := by
  have hr : 0 < r.natAbs := by have := a.far; omega
  have hc := (short_cp a.a.big a.a.rough hr a.small).mul_left
    (short_cp a.b.big a.b.rough hr a.small)
  exact hc.isCoprime.symm.of_isCoprime_of_dvd_left Int.dvd_natAbs_self
theorem inverse : ∃ b : ℤ, (v:ℤ) ∣ r*b-1 := by
  have hh := a.unit
  rw [Nat.cast_mul] at hh
  obtain ⟨b,c,h⟩ := hh.of_mul_right_right
  exact ⟨b,⟨-c,by linear_combination h⟩⟩
def lane {k : ℕ} (hk : k ∈ ks H i r) : Lane where
  b := k*j
  B := k*v
  v := v
  u := j
  r := r
  δ := k*a.div.choose
  ι := a.inverse.choose
  hb := Nat.mul_pos (span hk).1.1 (Nat.lt_trans Nat.zero_lt_one a.a.big)
  hv := Nat.lt_trans Nat.zero_lt_one a.b.big
  common := by ring
  shift := by push_cast; linear_combination -(k:ℤ)*a.div.choose_spec
  unit := by
    rw [Nat.mul_assoc,Nat.cast_mul]
    exact ((mem_filter.mp hk).2.isCoprime.symm.of_isCoprime_of_dvd_left Int.dvd_natAbs_self).mul_right a.unit
  inv := a.inverse.choose_spec

def other (d : ℕ) (x : ℤ × ℤ) (k : ℕ) :=
  (∑' l : ℤ, if l = 0 then 0 else dual23 (physical H i X d j v r x k) (k*j) v
    a.inverse.choose (sign X j v x) l)

theorem transform (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (hd : 4 ≤ (Qs d).n)
    {k : ℕ} (hk : k ∈ ks H i r) (x : ℤ × ℤ) :
    (amp48 H i d:ℂ) * cross23 (cover H i hw X κ hq d) (M H i).test X R
      (N H i).span (N H i).val r k j v x.1 x.2 =
      ∑' l : ℤ, dual23 (physical H i X d j v r x k) (k*j) v a.inverse.choose
        (sign X j v x) l := by
  let s := a.lane hk
  have he : s.c = k*(j*v) := Nat.mul_assoc _ _ _
  have hs := s.true_samples (normalized_sampling H i hw X κ hq hd j v r) rfl rfl rfl
    (show r ≠ 0 by have := a.far; omega) x.1 x.2
  rw [he] at hs
  rw [← cross_scale]
  exact s.cross_poisson _ _ (smooth hq) _ _ X a.far rfl rfl (dvd_mul_left v k)
    x.1 x.2 (physical H i X d j v r x k) hs.1 hs.2

theorem decompose (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (hd : 4 ≤ (Qs d).n)
    {k : ℕ} (hk : k ∈ ks H i r) (x : ℤ × ℤ) :
    ((K H i).val k:ℂ) * ((amp48 H i d:ℂ) * cross23 (cover H i hw X κ hq d) (M H i).test X R
      (N H i).span (N H i).val r k j v x.1 x.2) =
      item H i X d j v r x k + ((K H i).val k:ℂ) * a.other d x k := by
  have hs := (dual_cut (physical H i X d j v r x k) (g:=k*j) (v:=v) (a.lane hk).hb
    (a.lane hk).hv a.inverse.choose (sign X j v x) (by norm_num : (0:ℝ)<(1:ℕ))
    0 (frequencies 1) (freq_out 1)).1
  rw [a.transform hw κ hq hd hk x,hs.tsum_eq_add_tsum_ite 0,mul_add,dual_at_zero]
  rfl
end Joint
end MX50
