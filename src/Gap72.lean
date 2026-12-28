import Shape72
import FrameB72
open Finset Filter
noncomputable section
namespace MX72
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}
open MX48 (Qs moduli_gt N M dims)
open MX53 (Room)
open Real
variable {i : ℕ} {B : ℝ}

def Far (H : ℕ) (B : ℝ) (n : ℕ) :=
  logScale H/2 + (|B|+405)*log (logScale H) ≤ log n

def wins (H : ℕ) (B : ℝ) (e : MX48.Ax) :=
  ∃ σ : Perm, ∃ x ∈ active55 H (H/2) (oriented e σ),
    MXB72.BBox (MX48.slope x x.u) (MX48.slope x x.j)
      (MX48.slope x x.k) (MX48.slope x x.v) ∧ Far H B (x.k*x.j)

theorem boundQ (a : Room H) (hd : d ∈ bands (moduli H X B)) :
    logScale H/2 - |B| * log (logScale H) - log 2 ≤ log (Qs d).n ∧
    log (Qs d).n ≤ logScale H/2 + |B| * log (logScale H) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  have ha := moduli_gt H X B q hq
  have hz : 1 ≤ (q:ℝ) := by exact_mod_cast ha.le
  have hh := abs_le.mp ((mem_filter.mp hq).2.1 : Thin H B q)
  have ht := le_abs_self (B*log (logScale H))
  rw [abs_mul,abs_of_nonneg (log_nonneg a.oneL)] at ht
  simp only [Qs,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  rw [←natFloor_logb_natCast]
  push_cast
  have hr := Nat.floor_le (logb_nonneg (by norm_num : (1:ℝ)<2) hz)
  have hl := Nat.lt_floor_add_one (logb 2 q)
  rw [logb] at hr hl ⊢
  have h₁ := (le_div_iff₀ h₂).mp hr
  have h₃ := (div_lt_iff₀ h₂).mp hl
  constructor <;> linarith

theorem two_log (a : Room H) : log 2 ≤ log (logScale H) :=
  log_le_log (by norm_num) (by linarith [a.large])

theorem gap_of_point (a : Room H) (hd : d ∈ bands (moduli H X B))
    (hm : x ∈ tile H (dims H i)) (ht : x.prod ≤ H/2)
    (hf : Far H B (x.k*x.j)) : MXB72.Gap H i d := by
  obtain ⟨⟨u,v⟩,k,j⟩ := tile_mem.mp hm
  have hu := mem_Ico.mp (mem_filter.mp u).1
  have hv := mem_Ico.mp (mem_filter.mp v).1
  have hk := mem_Ico.mp (mem_filter.mp k).1
  have hj := mem_Ico.mp (mem_filter.mp j).1
  have mx : (M H i).n ≤ x.u*x.v := Nat.mul_le_mul hu.1 hv.1
  have nx : x.k*x.j ≤ 4*(N H i).n :=
    (Nat.mul_le_mul hk.2.le hj.2.le).trans (by
      change 2*(low (dims H i)).k*(2*(low (dims H i)).j) ≤
        4*((low (dims H i)).k*(low (dims H i)).j)
      exact le_of_eq (by ring))
  have mx' : (M H i).n*(x.k*x.j) ≤ H :=
    (Nat.mul_le_mul_right _ mx).trans (by rw [mul_comm,←Four.prod];omega)
  have hp : 0 < x.k*x.j := Nat.mul_pos
    (lt_trans Nat.zero_lt_one (mem_filter.mp k).2.1)
    (lt_trans Nat.zero_lt_one (mem_filter.mp j).2.1)
  have hl := a.pos
  have q0 := (Qs d).pos
  have m0 := (M H i).pos
  have n0 := (N H i).pos
  have p0 : 0 < (↑(x.k*x.j):ℝ) := by exact_mod_cast hp
  have mh := (log_le_log (by positivity)
    (by exact_mod_cast mx' : (↑(M H i).n:ℝ)*↑(x.k*x.j) ≤ H)).trans a.lo
  have nh := log_le_log p0
    (by exact_mod_cast nx : (↑(x.k*x.j):ℝ) ≤ 4*(N H i).n)
  rw [log_mul (by positivity) p0.ne'] at mh
  rw [log_mul (by norm_num) (by positivity),show (4:ℝ)=2*2 by norm_num,
    log_mul (by norm_num) (by norm_num)] at nh
  obtain ⟨l,r⟩ := boundQ a hd
  have h₂ := two_log a
  have h₀ := log_nonneg a.oneL
  unfold Far at hf
  constructor
  · exact_mod_cast (log_le_log_iff (by positivity : (0:ℝ)<(M H i).n)
      (by positivity : (0:ℝ)<(Qs d).n)).mp (by linarith)
  · rw [MX50.rate,le_div_iff₀ (by positivity),
      ←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    push_cast
    linarith
end MX72
