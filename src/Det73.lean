import Moment73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

namespace Shift
variable {A : Finset ℕ} {M N p r : ℕ}


open MX54 (nearInt)
variable {U V' T₀ : ℕ}
def signed (w h : ℕ) : ℤ := if h ≤ w-h then h else (h:ℤ) - w

theorem size_signed {h : ℕ} (hh : h ∈ freq w) :
    |(signed w h:ℝ)| = (nearInt w h:ℝ) := by
  have hu := (mem_range.mp (mem_erase.mp hh).2).le
  unfold signed nearInt
  split
  next e => rw [min_eq_left e];simp
  next e =>
    rw [min_eq_right (by omega),Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hu)),Nat.cast_sub hu,neg_sub]

def det (d U V' h k : ℕ) : ℤ := signed (d*U) h * V' - signed (d*V') k * U

theorem split_det (hu : U ≤ T₀) (hv : V' ≤ T₀)
    {h k : ℕ} (hh : h ∈ freq (d*U)) (hk : k ∈ freq (d*V')) :
    √|(det d U V' h k:ℝ)| ≤ (T₀:ℝ) + nearInt (d*U) h + nearInt (d*V') k := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [det,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul,size_signed hh,size_signed hk,Nat.abs_cast,Nat.abs_cast]
  apply (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (Nat.cast_nonneg _))).trans
  nlinarith

def mass (M w : ℕ) := ∑ h ∈ freq w, rate M w h
def moment (M w : ℕ) := ∑ h ∈ freq w, nearInt w h * rate M w h

theorem short_mom (hd : 0 < d) (hm : d ≤ M) (hu : 0 < U) (hs : U ≤ T₀) :
    mass M (d*U) ≤ 4*(T₀:ℝ)*(1+log (d*T₀:ℝ)) ∧
    moment M (d*U) ≤ 4*(T₀:ℝ)^2*(1+log (d*T₀:ℝ)) := by
  have hM := hd.trans_le hm
  have h1 : 1 ≤ (↑(d*U):ℝ) := by exact_mod_cast Nat.mul_pos hd hu
  have h2 : (↑(d*U):ℝ)/M ≤ T₀ := by
    rw [div_le_iff₀ (by positivity),Nat.cast_mul,mul_comm (T₀:ℝ)];gcongr
  have h3 : log (↑(d*U):ℝ) ≤ log (d*T₀:ℝ) :=
    Real.log_le_log (by positivity) (by rw [Nat.cast_mul];gcongr)
  have h4 := Real.log_nonneg h1
  obtain ⟨a,b⟩ := moments hM (Nat.mul_pos hd hu)
  exact ⟨a.trans (by gcongr),b.trans (by gcongr)⟩

theorem product_sum (w v : ℕ) (f g : ℕ → ℝ) :
    (∑ i ∈ freq w, ∑ j ∈ freq v, f i * g j) =
    (∑ i ∈ freq w, f i)*(∑ j ∈ freq v, g j) := by simp only [←mul_sum,←sum_mul]

theorem weighted_det (hd : 0 < d) (hm : d ≤ M) (hu : 0 < U) (hv : 0 < V')
    (hs : U ≤ T₀) (ht : V' ≤ T₀) :
    (∑ i ∈ freq (d*U), ∑ j ∈ freq (d*V'),
      √|(det d U V' i j:ℝ)| * rate M (d*U) i * rate M (d*V') j)
      ≤ 48*(T₀:ℝ)^3*(1+log (d*T₀:ℝ))^2 := by
  let w := d*U
  let v := d*V'
  apply le_trans (b:=∑ i ∈ freq w, ∑ j ∈ freq v,
    ((T₀:ℝ)*(rate M w i * rate M v j) + (nearInt w i * rate M w i) * rate M v j +
    rate M w i * (nearInt v j * rate M v j)))
  · apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (split_det hs ht hi hj) (by unfold rate;positivity : 0 ≤ rate M w i))
      (by unfold rate;positivity : 0 ≤ rate M v j)).trans
    apply le_of_eq;ring
  simp only [sum_add_distrib]
  rw [show (∑ i ∈ freq w, ∑ j ∈ freq v, (T₀:ℝ)*(rate M w i * rate M v j)) =
    (T₀:ℝ)*(mass M w * mass M v) by
      unfold mass;rw [←product_sum w v (rate M w) (rate M v)];simp only [mul_sum],
    product_sum w v (fun i => nearInt w i * rate M w i) (rate M v),
    product_sum w v (rate M w) (fun j => nearInt v j * rate M v j)]
  change (T₀:ℝ)*(mass M w * mass M v) + moment M w * mass M v +
    mass M w * moment M v ≤ _
  obtain ⟨a,b⟩ := short_mom hd hm hu hs
  obtain ⟨c',e⟩ := short_mom hd hm hv ht
  have h0 : 1 ≤ (d*T₀:ℝ) := by exact_mod_cast Nat.mul_pos hd (hu.trans_le hs)
  have h1 := Real.log_nonneg h0
  have h2 (w : ℕ) : 0 ≤ mass M w := sum_nonneg fun _ _ => by unfold rate;positivity
  have h3 (w : ℕ) : 0 ≤ moment M w := sum_nonneg fun _ _ => by unfold rate;positivity
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul a c' (h2 _) (by positivity)) (by positivity : 0 ≤ (T₀:ℝ)))
    (mul_le_mul b c' (h2 _) (by positivity))) (mul_le_mul a e (h3 _) (by positivity))).trans
  exact le_of_eq (by ring)
end Shift
end MX73
