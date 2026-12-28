import Discrete58
import Normalizer58
open Finset Filter
noncomputable section
namespace MX58
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX19.Family
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
open Real

variable {q R P A b M k s N Y B W : ℕ} {D : Finset ℕ} {Z : ℝ}
variable {S I : Finset ℕ} {T L F η V : ℝ} {v u : ℕ → ℂ}

/-- A spectral fibre at a fixed real t. Character codes are injective within
a conductor and an old index. Orthogonality changes the cusp, not the measure. -/
structure Flow (N : ℕ) (L T : ℝ) where
  I : Finset ℕ
  coeff : ℕ → ℕ → ℂ
  row : ∀ i, ERow N (L*T) (coeff i)
  ident : ℕ → ℕ
  range : ∀ i ∈ I, ident i < (row i).c
  inj : Set.InjOn (fun i => ((row i).c, (row i).c*((row i).m1*(row i).m2), ident i)) ↑I
  rot : ℕ → ℕ → ℂ
  orth : Ortho I rot

def Flow.mat (a : Flow N L T) (h : ℕ → ℂ) :=
  tensor a.I h a.coeff (rotate a.I a.rot a.coeff)

theorem flow_count (p : Level N B W P A) (a : Flow N L T) :
    a.I.card ≤ N.divisors.card*(N.divisors.card*B) := by
  let E := N.divisors ×ˢ (N.divisors ×ˢ range B)
  have he : E.card = N.divisors.card*(N.divisors.card*B) := by simp [E]
  rw [←he]
  refine card_le_card_of_injOn _ ?_ a.inj
  intro i hi
  let r := a.row i
  have h : r.c*(r.c*(r.m1*r.m2)) ∣ N := by rw [←mul_assoc,←sq];exact r.div
  have hd := (dvd_mul_right ..).trans h
  have hc : r.c ∣ B := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (r.small p)
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd,p.hn.ne'⟩,
    mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_left ..).trans h,p.hn.ne'⟩,
      mem_range.mpr ((a.range i hi).trans_le (Nat.le_of_dvd p.bp hc))⟩⟩

def rateE (L T : ℝ) := 2*L^10*T^2

variable (u0 : Size N B W P A D S Z F L η)
include u0
theorem flow_col (a : Flow N L T) (ht : 1 ≤ T)
    {x Q : ℕ} (hx : 0 < x) (hq : Q ∣ N) (hs : x.Coprime Q)
    {E : Finset ℕ} {Y : ℝ} (hd : Band E Y) (w : ℕ → ℂ)
    (hw : ∀ d ∈ E, ((x*d).divisors.card:ℝ) ≤ L) :
    col2 a.I a.coeff E x w ≤ rateE L T * shape Q Y E w := by
  have hl := lower_L u0
  have hy := hd.1
  have hp : 0 < T := by linarith
  have hn := energy_nn E w
  have hN := u0.dn
  have hc : (a.I.card:ℝ) ≤ L*(L*L) := by
    apply le_trans (b:=(N.divisors.card:ℝ)*(N.divisors.card*(B:ℝ)))
    · exact_mod_cast flow_count u0.toLevel a
    have := u0.aux
    gcongr
  unfold col2
  apply (sum_le_sum (fun i _ => continuous_column (a.row i) u0.hn hq hs hx hd w hw)).trans
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (b:= L*(L*L)*(energy E w*((L*T*L*L)^2*(2*Y/Q*L))))
  · gcongr
  unfold rateE shape
  have h' : 0 ≤ 2*L^10*T^2*energy E w := by positivity
  rw [show 2*Y/Q=2*(Y/Q) by ring]
  linarith only [h']

theorem flow_pair (a : Flow N L T) (ht : 1 ≤ T)
    (v u : ℕ → ℂ) (h : ℕ → ℂ) (hv : 0 ≤ V) (hh : ∀ i ∈ a.I, ‖h i‖ ≤ V) :
    ‖contract D S A v u (a.mat h)‖ ≤ V * (rateE L T * budget P N Z F D S v u) := by
  have hl := lower_L u0
  have ha := flow_col u0 a ht u0.ha u0.toLevel.denominator u0.shift u0.left v u0.dd
  have hb := flow_col u0 a ht (by decide : 0 < 1) (dvd_refl N) (Nat.coprime_one_left N)
    u0.right u (by simpa only [one_mul] using u0.ds)
  rw [←rotate_column a.orth] at hb
  apply (tensor_bound _ _ h hv hh ha hb).trans
  rw [product_scale (by unfold rateE;positivity : 0 ≤ rateE L T)]
  exact le_rfl

end MX58
