import Lengths59
import Damp59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {H : ℕ} {δ T J g Q U X Z Z₀ F Y G A B C L α : ℝ}

theorem combined {K N P S : ℝ} (ht : 1 ≤ T) (hb : 0 < B) (ha : 0 < A) (hx : 0 < X)
    (hp : 0 < P) (hz : 0 < Z) (hc : 0 < C) (hn : 0 < N) (hf : 0 < F) (hy : 0 < Y)
    (hg : 0 < g) (hG : 0 ≤ G) (hs : 0 ≤ S) (hj : 0 < J) (hk : 0 < K) (hq : 0 < Q)
    (hm : Y*F/C ≤ T) (hS : S ≤ 2*F) (hB : B ≤ T) (hZ : 1+Z/P ≤ T)
    (hY : Y ≤ T*Q) (hK : C/N ≤ Q) (hP : C*g ≤ T*K*J^2)
    (h₀ : 0 < Z₀) (hu : 1 ≤ U) (hz₀ : Z₀ ≤ U*J) (hz' : Z ≤ T*Z₀)
    (hA : A ≤ T*X) (hcY : C*B*Y ≤ T^3*X*Z₀)
    (h₁ : G ≤ 20*T^2*g*Z) (h₂ : G ≤ 72*T*g*(U+U^2*(Z/Z₀))) :
    let ξ := (Real.sqrt (A*Z*F)/C) / Real.sqrt B
    Y*Real.sqrt B*A^(7/64:ℝ)*(1+((ξ^2)⁻¹)^(7/64:ℝ))*
        Real.sqrt ((1+Z/P)*G*((1+F/N)*S)) ≤
    36*T^7*X^(7/64:ℝ)*Real.sqrt (Q*K)*J*(U+Real.sqrt U*J^(7/64:ℝ)) := by
  intro ξ
  have ht' := zero_lt_one.trans_le ht
  have hu' := zero_lt_one.trans_le hu
  have h1 := length_bound ht hb hp hz hc hn hf hy hg hG hs hj hk hq hm hS hB hZ hY hK hP
  have h2 := center_gain ht ha hb hx hz h₀ hc hf hy hm hA hz' hcY
  have h3 := root_gain ht hg hz h₀ hG hj hu'
    (small_det hz hu hj h₀ ht hg hz₀ hz' h₁ h₂)
  let R := 2*T^2*Real.sqrt (Q*K)*J/Real.sqrt g
  let B₁ := A^(7/64:ℝ)*(1+((ξ^2)⁻¹)^(7/64:ℝ))
  have hR : 0 ≤ R := by unfold R;positivity
  have hL : 0 ≤ B₁ := by unfold B₁;positivity
  calc
    _ = B₁*(Y*Real.sqrt B*Real.sqrt ((1+Z/P)*G*((1+F/N)*S))) := by unfold B₁;ring
    _ ≤ B₁*(Real.sqrt (Y*F/C)*R*Real.sqrt G) := mul_le_mul_of_nonneg_left h1 hL
    _ = B₁*Real.sqrt (Y*F/C)*(R*Real.sqrt G) := by ring
    _ ≤ 2*T^4*X^(7/64:ℝ)*(Z₀/Z)^(7/64:ℝ)*(R*Real.sqrt G) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (2*T^4*X^(7/64:ℝ)*R)*(Real.sqrt G*(Z₀/Z)^(7/64:ℝ)) := by ring
    _ ≤ (2*T^4*X^(7/64:ℝ)*R)*(9*T*Real.sqrt g*(U+Real.sqrt U*J^(7/64:ℝ))) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by unfold R; field_simp; norm_num

def constant59 := 4^208*lineMass MX49.mother 208*9216
theorem c_nn : 0 ≤ constant59 := by
  have := mother_nn
  unfold constant59
  positivity

structure Bounds {H : ℕ} {δ : ℝ} (d : Block H δ) (T J K Q g : ℝ) : Prop where
  ht : 1 ≤ T
  hj : 0 < J
  hk : 0 < K
  hq : 0 < Q
  hg : 1 ≤ g
  small : d.L^211 ≤ T
  hB : (d.r.B:ℝ) ≤ T
  hZ : 1+d.r.Z/d.r.P ≤ T
  hY : d.Y ≤ T*Q
  hK : d.r.scale/d.r.N ≤ Q
  hP : d.r.scale*g ≤ T*K*J^2
  hu : 1 ≤ (d.r.U:ℝ)
  hz : (d.r.z:ℝ) ≤ 4*d.r.Z
  hbase : J ≤ (d.r.j:ℝ)*g
  hleft : g ≤ T*J
  hright : (d.r.U:ℝ)^2 ≤ T*J
  hbox : d.r.Z ≤ T*(d.r.U*J/g)
  hA : (d.r.A:ℝ) ≤ T*H
  hcY : d.r.scale*d.r.B*d.Y ≤ T^3*H*(d.r.U*J/g)

def mainRate (H : ℕ) (δ T J K Q U : ℝ) :=
  constant59*(H:ℝ)^δ*T*(36*T^7*(H:ℝ)^(7/64:ℝ)*Real.sqrt (Q*K)*J*
    (U+Real.sqrt U*J^(7/64:ℝ)))

theorem price59 {d : Block H δ} {K : ℝ} (hh : 0 < H)
    (r : Bounds d T J K Q g) : d.charge ≤ mainRate H δ T J K Q d.r.U := by
  have hp := d.r.size.toLevel.pp
  have hb := d.r.size.toLevel.bp
  have hn := d.r.size.hn
  have ha := d.r.size.ha
  have hs := d.r.size.left
  have hJ := r.hj
  have hQ := r.hq
  have hK := r.hk
  have hg := zero_lt_one.trans_le r.hg
  have hu := zero_lt_one.trans_le r.hu
  have ht := zero_lt_one.trans_le r.ht
  have hw := zero_lt_one.trans_le d.low
  have hv := d.freq.trans ((le_self_pow₀ d.low (by decide : (211:ℕ) ≠ 0)).trans r.small)
  have bd := bills hs (rfl : (d.r.U:ℝ) = d.r.U) r.hu r.hj r.hg r.ht r.hz
    (Nat.pos_of_mul_pos_right d.r.pl.pos) r.hbase rfl r.hleft r.hright
  have he := combined r.ht (by exact_mod_cast hb : (0:ℝ) < d.r.B)
    (by exact_mod_cast ha : (0:ℝ) < d.r.A) (by exact_mod_cast hh : (0:ℝ) < H)
    (by exact_mod_cast hp : (0:ℝ) < d.r.P) hs.1 d.r.sp
    (by exact_mod_cast hn : (0:ℝ) < d.r.N) d.r.size.right.1 d.pos hg
    (by unfold detBill lineR; positivity : 0 ≤ detBill d.r.D d.r.b d.r.j d.r.U d.r.z)
    (Nat.cast_nonneg d.r.S.card) r.hj r.hk r.hq hv (band_card d.r.size.right)
    r.hB r.hZ r.hY r.hK r.hP (by positivity : 0 < (d.r.U:ℝ)*J/g)
    r.hu ((div_le_self (by positivity) r.hg)) r.hbox r.hA r.hcY bd.1 bd.2
  have h₀ := c_nn
  have hle := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ constant59*(H:ℝ)^δ*d.L^211)
  apply le_trans _ (hle.trans _)
  · apply le_of_eq
    unfold Block.charge Box.price center58 MX58.base Box.scale ram constant59
    dsimp only
    ring
  · unfold mainRate
    have := r.small
    gcongr

end MX59
