import Witness55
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

theorem same_axis {p q : ℕ} {w : ℝ} (hp : axis55 H w p)
    (hq : q ∈ roughAxis H (2^Nat.log 2 p) (2*2^Nat.log 2 p)) :
    w*log H-4 < log q ∧ log q ≤ w*log H := by
  have pp := hp.1.pos
  have qp := (mem_filter.mp hq).2.1
  obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hq).1
  have hp' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  rw [pow_succ'] at hp'
  have ht := Nat.pow_log_le_self 2 pp.ne'
  have l := log_lt_log (by positivity : 0 < (p:ℝ))
    (show (p:ℝ) < 2*q by exact_mod_cast (show p < 2*q by omega))
  have r := log_lt_log (by positivity : 0 < (q:ℝ))
    (show (q:ℝ) < 2*p by exact_mod_cast (show q < 2*p by omega))
  rw [log_mul (by norm_num) (by positivity)] at l r
  exact ⟨by linarith [hp.2.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)],
    by linarith [hp.2.2.2]⟩

def isW (y : Four) := Wonly (MX48.slope y y.u) (MX48.slope y y.j)
  (MX48.slope y y.k) (MX48.slope y y.v)
def targets (H : ℕ) (x : Four) :=
  axis55 H (185/1000) x.u ∧ axis55 H (268/1000) x.j ∧
  axis55 H (272/1000) x.k ∧ axis55 H (275/1000) x.v

theorem entire {x y : Four} (hl : 1000000 ≤ log H) (hx : targets H x)
    (hy : y ∈ tile H (key x)) : isW y := by
  obtain ⟨a,b,c,d⟩ := hx
  obtain ⟨⟨u,v⟩,k,j⟩ := tile_mem.mp hy
  have hu := same_axis a u
  have hj := same_axis b j
  have hk := same_axis c k
  have hv := same_axis d v
  have U := (mem_filter.mp u).2.1
  have V := (mem_filter.mp v).2.1
  have K := (mem_filter.mp k).2.1
  have J := (mem_filter.mp j).2.1
  have h : log H - 16 < log y.prod ∧ log y.prod ≤ log H := by
    unfold Four.prod
    push_cast
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    constructor <;> linarith
  have hp : 0 < log y.prod := by linarith
  apply w_only <;> unfold close55 MX48.slope <;>
    rw [lt_div_iff₀ hp,div_lt_iff₀ hp] <;> constructor <;> linarith

theorem occurs : ∀ᶠ H : ℕ in atTop, ∃ x : Four, targets H x ∧ x ∈ full H x.prod ∧
    Labels.lower H < x.prod ∧ x.prod ≤ H/2 ∧ key x ∈ activeTags H ∧
    ∀ y ∈ tile H (key x), isW y := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs := Real.tendsto_log_atTop.comp ht
  filter_upwards [room53,ht.eventually (eventually_ge_atTop 1000000),
    hs.eventually (eventually_ge_atTop 1)] with H a hl hL
  change 1000000 ≤ log H at hl
  change 1 ≤ log (log H) at hL
  have hh : 0 < H := by have := a.big;omega
  obtain ⟨u,h₁⟩ := axis_prime hl hh (185/1000) le_rfl
  obtain ⟨j,h₂⟩ := axis_prime hl hh (268/1000) (by norm_num)
  obtain ⟨k,h₃⟩ := axis_prime hl hh (272/1000) (by norm_num)
  obtain ⟨v,h₄⟩ := axis_prime hl hh (275/1000) (by norm_num)
  let x : Four := ⟨u,j,k,v⟩
  have hx : targets H x := ⟨h₁,h₂,h₃,h₄⟩
  have hf : x ∈ full H x.prod :=
    mem_full.mpr ⟨rfl,h₁.2.1,h₂.2.1,h₃.2.1,h₄.2.1⟩
  have hr : ∀ i, (184/1000)*log H < log (vec x i) := by
    intro i
    fin_cases i <;> simp [MX48.vec,x] <;>
      linarith only [hl,h₁.2.2.1,h₂.2.2.1,h₃.2.2.1,h₄.2.2.1]
  have U := h₁.1.pos
  have J := h₂.1.pos
  have K := h₃.1.pos
  have V := h₄.1.pos
  have hp : 0 < (x.prod:ℝ) := by dsimp [x,Four.prod]; positivity
  have hm : log H-12 < log x.prod ∧ log x.prod ≤ log H-4*log 2 := by
    dsimp [x,Four.prod]
    push_cast
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    constructor <;> linarith only [h₁.2.2,h₂.2.2,h₃.2.2,h₄.2.2]
  have ha : Labels.lower H < x.prod := by
    have hb := a.pos
    have h₀ : 1 ≤ log (logScale H) := hL.trans (log_le_log (by linarith) a.lo)
    apply (Nat.floor_lt (by positivity : 0 ≤ (H:ℝ)/(logScale H)^20)).mpr
    apply (log_lt_log_iff (by positivity) hp).mp
    rw [log_div (by positivity) (by positivity),log_pow]
    push_cast
    linarith
  have hb : x.prod ≤ H/2 := by
    have hv : (x.prod:ℝ) ≤ H/2 := by
      apply (log_le_log_iff hp (by positivity)).mp
      rw [log_div (by positivity) (by norm_num)]
      linarith [log_pos (by norm_num : (1:ℝ)<2)]
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)] at hv
    exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr (by exact_mod_cast hv)
  refine ⟨x,hx,hf,ha,hb,?_,fun _ => entire hl hx⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨reaches hf (by omega),no_witness hl hr⟩,
    x.prod,ha,hb,x,hf,rfl⟩

end MX55
