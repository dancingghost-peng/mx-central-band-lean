import Shape69
open Finset Filter
noncomputable section
namespace MX69
open MX MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)

open MX48 (Qs)
open Real
open MX66 (poly bandPrimes)
open MX53 (B)
variable {H X d c : ℕ} {i : Shape}
 
structure Room (H : ℕ) : Prop where
  ap : AP H
  divs : MX50.Divs H
  log : 1 ≤ Real.log H
  tiny : MX50.T H * limit H ≤ MX48.cut H
  gap : 10*Real.log H^5200*(H:ℝ)^(501/1000:ℝ) ≤ (H:ℝ)^(53/100:ℝ)

theorem rooms (ap : ∀ᶠ H in atTop, AP H) : ∀ᶠ H in atTop, Room H := by
  filter_upwards [ap, MX50.divs, (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1),
    MX66.grow (show (1/10000:ℝ) < 13/100 by norm_num) 1 4000,
    MX66.grow (show (501/1000:ℝ) < 53/100 by norm_num) 10 5200]
    with H a dv h g e
  refine ⟨a,dv,h,?_,e⟩
  rw [mul_comm]
  rw [one_mul] at g
  exact g

theorem range_cost (f : Frame H i d) (a : Room H) (hc : c ∈ bandPrimes X (poly H 1200)) :
    let Y := 5*c*(Qs d).n
    0 < Y ∧ Y ≤ H ∧ (Y:ℝ) ≤ i.n.n / limit H := by
  have hl := a.log
  have hh : 0 < Real.log H := by linarith
  have hp : 0 < limit H := by unfold limit; positivity
  have hq := (Qs d).pos
  have hk := i.k.pos
  have hj := i.jp
  have cp := (mem_filter.mp hc).2.1.pos
  have cq : (c:ℝ) ≤ 2*Real.log H^1200 := by
    have he : (c:ℝ) ≤ 2*(poly H 1200:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hc).1).2
    exact he.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
  have qh : ((Qs d).n:ℝ) ≤ (H:ℝ)^(501/1000:ℝ) := by
    rw [← logb_le_iff_le_rpow f.h (by positivity)]
    have := f.q.2
    unfold MX49.ε at *
    linarith
  have nh : (H:ℝ)^(53/100:ℝ) ≤ i.n.n := by
    rw [show i.n.n=i.k.n*i.j from rfl,Nat.cast_mul,← le_logb_iff_rpow_le f.h (by positivity),
      logb_mul (by positivity) (by positivity)]
    have hz := f.Jl
    have hb := f.Kl
    have hh' := (MX57.lengths f.box).2.1
    unfold MX49.ε at *
    linarith
  have h : (↑(5*c*(Qs d).n):ℝ) ≤ i.n.n / limit H := by
    rw [le_div_iff₀ hp]
    push_cast
    calc
      _ ≤ 5*(2*Real.log H^1200)*(H:ℝ)^(501/1000:ℝ)*limit H := by gcongr
      _ = 10*Real.log H^5200*(H:ℝ)^(501/1000:ℝ) := by
        rw [show 5200=1200+4000 by decide,pow_add]
        unfold limit
        ring
      _ ≤ _ := a.gap.trans nh
  refine ⟨by positivity,?_,h⟩
  have e := h.trans (div_le_self (by positivity) (show 1 ≤ limit H from one_le_pow₀ hl))
  exact (Nat.cast_le.mp e).trans ((Nat.le_mul_of_pos_left _ i.m.pos).trans f.vol)

def modSet (X d : ℕ) := (Qs d).span.filter (fun q => q.Coprime X)

theorem along_q (ls : LS) (f : Frame H i d) (a : Room H)
    (hx : H ≤ X) (hu : X < 2*H) (hc : c ∈ bandPrimes X (poly H 1200))
    (P : Finset UV) (r t : ℕ) (hs : P.card ≤ i.k.n)
    (ht : Light (P ×ˢ core H X i.j r t) (4*i.n.n)) :
    ∑ q ∈ modSet X d, mass (P ×ˢ core H X i.j r t) (c*q) ≤
      (2*Real.log H)^2 * (10*(5*i.n.n / limit H)*(4*i.n.n * B^4)) := by
  let Y := 5*c*(Qs d).n
  have hl := a.log
  have hh : 0 < Real.log H := by linarith
  have hp : 0 < limit H := by unfold limit; positivity
  have hc₀ := (mem_filter.mp hc).2.1.pos
  have h₀ := f.big
  obtain ⟨hY,hU,hZ⟩ := range_cost f a hc
  have hL (v : ℕ) (hv : v ∈ Icc 1 Y) :
      Local (P ×ˢ core H X i.j r t) v (4*i.n.n) (limit H) := by
    obtain ⟨v₁,v₂⟩ := mem_Icc.mp hv
    apply small_conductors f a.ap hp (Nat.mul_pos (by omega : 0 < X) v₁) _ a.divs a.tiny P hs
    calc
      X*v ≤ 2*H*H := Nat.mul_le_mul hu.le (v₂.trans hU)
      _ ≤ H^3 := by rw [pow_succ]; exact Nat.mul_le_mul_right H (by nlinarith)
      _ ≤ H^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hs' : ∀ m ∈ (modSet X d).image (fun q => c*q), 0 < m ∧ Y ≤ 10*m ∧ m ≤ Y := by
    intro m hm
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    have h := mem_Icc.mp (mem_filter.mp hq).1
    have qp := (Qs d).pos
    have eq : Y = c*(5*(Qs d).n) := by unfold Y;ring
    rw [eq,show 10*(c*q) = c*(10*q) by ring]
    exact ⟨Nat.mul_pos hc₀ (by omega), Nat.mul_le_mul_left _ (by omega),Nat.mul_le_mul_left _ h.2⟩
  have hr := average ls ht hp hL hs'
  rw [sum_image (show Set.InjOn (fun q : ℕ => c*q) ↑(modSet X d) from
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hc₀ he)] at hr
  apply hr.trans
  have hj : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast hY)
  have hk : 1+Real.log Y ≤ 2*Real.log H := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < Y) (Nat.cast_le.mpr hU)
    linarith
  have hy : (Y:ℝ)+ ↑(4*i.n.n)/limit H ≤ 5*i.n.n / limit H := by
    push_cast
    apply (add_le_add hZ le_rfl).trans
    exact le_of_eq (by ring)
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) hk 2) _ (by positivity) (by positivity)
  apply mul_le_mul (mul_le_mul_of_nonneg_left hy (by norm_num)) _ (by positivity) (by positivity)
  push_cast
  exact le_rfl
end MX69
