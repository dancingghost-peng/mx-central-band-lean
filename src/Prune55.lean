import Sparsity55
import Fiber55
import Moment55
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

abbrev lost (H i : ℕ) (hw : 0 < W) (X t : ℕ) :=
  ((lab H i).grid hw).removed X (Labels.lower H) t

theorem lost_subset : lost H i hw X t ⊆ rows55 H i hw :=
  fun _ h => (mem_filter.mp (mem_filter.mp h).1).1

theorem lost_support (hx : H ≤ X) (ht : t ≤ H/2) :
    (lost H i hw X t).image Four.prod ⊆ bad1 H X ∪ bad2 H := by
  intro n hn
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hr⟩ := axes (lost_subset hx')
  obtain ⟨ha,hb⟩ := mem_filter.mp hx'
  have hle := (mem_filter.mp ha).2.2
  have hu : x.prod ≤ H := by omega
  rw [mem_union]
  by_cases hc : (times (inn x)).Coprime X
  · right
    have hns : ¬Squarefree x.j := fun e => hb ⟨hc,e⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p,pp,hj⟩ := hns
    have hd : p*p ∣ x.prod := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hj _) _
    have he : p ∣ x.prod := (dvd_mul_right ..).trans hd
    have h1 : p ≤ H := (Nat.le_of_dvd hp he).trans hu
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.pos,h1⟩,
      hr p (Nat.mem_primeFactors.mpr ⟨pp,he,hp.ne'⟩)⟩,has_multiple hp hu hd⟩
  left
  obtain ⟨p,pp,hk,hX⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hd : p ∣ x.prod := dvd_mul_of_dvd_left hk _
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hX,by omega⟩,
    hr p (Nat.mem_primeFactors.mpr ⟨pp,hd,hp.ne'⟩)⟩,has_multiple hp hu hd⟩

theorem lost_card (a : Room H) (hd : Divs H) (hi : i ∈ indices H)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) :
    ((lost H i hw X t).card:ℝ) ≤ 2*(T H*(H/cut H))*MX53.B^3 := by
  let S := lost H i hw X t
  have hs : (S.image Four.prod).card ≤ (bad1 H X ∪ bad2 H).card :=
    card_le_card (lost_support hx ht)
  have hb := MX53.bp
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hs).trans (exceptional a hd hX)) (by positivity : 0 ≤ MX53.B^3))
  change (S.card:ℝ) ≤ _
  rw [←mul_one (S.card:ℝ),←nsmul_eq_mul,←sum_const,
    ←sum_fiberwise_of_maps_to (g:=Four.prod) (t:=S.image Four.prod)
      (fun x hx => mem_image_of_mem _ hx),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro n hn
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact fiber55 a hi (s:=S) lost_subset hn

theorem gain (a : Room H) : (T H)^2*(logScale H)^18 ≤ cut H := by
  have hh := a.big
  have hp : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ a.oneL
    (by decide : 18 ≤ 400)).trans a.drift) (sq_nonneg (T H))).trans
  rw [←pow_succ,T,←rpow_mul_natCast (by positivity : 0 ≤ (H:ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (1:ℝ)/10000*↑(2+1:ℕ) ≤ 13/100)

theorem pruning (a : Room H) (hd : Divs H) (hi : i ∈ indices H)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H) :
    boundaryCharge (lost H i hw X t) Q X ≤ 3*MX53.B^3*size H 18 := by
  have hh := a.big
  have hh' : 0 < H := by omega
  have hl := a.pos
  have hb := MX53.bp
  have hc : 0 < cut H := by unfold cut;positivity
  have ht' : 1 ≤ T H := tlarge a
  have htau (x : Four) : ((X-x.prod).divisors.card:ℝ) ≤ T H := by
    apply hd
    exact (show X-x.prod ≤ H^2 by nlinarith [Nat.sub_le X x.prod]).trans
      (Nat.pow_le_pow_right hh' (by decide))
  have hs : Grid.mainCost Q ≤ 4*T H :=
    (sum_phi a hq).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ a.oneL
      (by decide : 2 ≤ 400)).trans a.drift) (by norm_num))
  have hm : (H:ℝ)/cut H*(T H)^2 ≤ size H 18 := by
    rw [size,div_mul_eq_mul_div,div_le_div_iff₀ hc (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (gain a) (by positivity)
  unfold boundaryCharge
  apply le_trans (b:=∑ _x ∈ lost H i hw X t, (5/4:ℝ)*T H)
  · apply sum_le_sum
    intro x _
    change 1/4*((↑(X-x.prod).divisors.card:ℝ)+Grid.mainCost Q) ≤ _
    linarith [htau x]
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (lost_card (hw:=hw) a hd hi hx hX ht)
    (by positivity : 0 ≤ (5/4:ℝ)*T H)).trans
  calc
    _ = (5/2:ℝ)*MX53.B^3*(H/cut H*(T H)^2) := by ring
    _ ≤ _ := by gcongr;norm_num

end MX55
