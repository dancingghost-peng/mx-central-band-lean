import Limit
open Filter Finset
open scoped Topology
noncomputable section
namespace MX
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Centering at log(2H)/2 only changes the required fixed width by O(1). -/
def Thin (H : ℕ) (B : ℝ) (q : ℕ) : Prop :=
  |Real.log q - logScale H / 2| ≤ B * Real.log (logScale H)

def original (H X : ℕ) (Q : Finset ℕ) (w : ℕ → ℝ) (S : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∑ q ∈ Q, w q * ∑ i ∈ range (H/2-H/3),
    (weight H X i * window H (primeError X q) i) * φ (Real.log q / gLog H X i)) /
    (S*((H:ℝ)/6))

theorem plateau_margin (B : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, Real.log 4 < logScale H ∧
      B * Real.log (logScale H) + Real.log 4 / 2 ≤ δ*(logScale H - Real.log 4) := by
  have ht : Tendsto logScale atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have h1 : Tendsto (fun H => Real.log (logScale H)/logScale H) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h2 := (h1.const_mul B).add (ht.const_div_atTop (Real.log 4/2 + δ*Real.log 4))
  rw [mul_zero,zero_add] at h2
  filter_upwards [ht.eventually (eventually_gt_atTop (Real.log 4)),
    h2.eventually (gt_mem_nhds hd)] with H hH h
  refine ⟨hH,?_⟩
  change B*(Real.log (logScale H)/logScale H) + _ / logScale H < δ at h
  rw [← mul_div_assoc, ← add_div] at h
  have h0 := (Real.log_pos (by norm_num : (1:ℝ)<4)).trans hH
  linarith [(div_lt_iff₀ h0).mp h]

theorem g_range {H X i : ℕ} (hH : 6 ≤ H) (hx : H ≤ X) (hx' : X < 2*H)
    (hi : i < H/2-H/3) :
    logScale H - Real.log 4 ≤ gLog H X i ∧ gLog H X i ≤ logScale H := by
  have h : 0 < 2*(H:ℝ) := by positivity
  unfold logScale gLog
  constructor
  · rw [← Real.log_div h.ne' (by norm_num)]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    exact_mod_cast (by omega)
  · apply Real.log_le_log <;> exact_mod_cast (by omega)

theorem plateau_eq {H X : ℕ} {B δ S : ℝ} {Q : Finset ℕ}
    (hH : 6 ≤ H) (hx : H ≤ X) (hx' : X < 2*H)
    (w : ℕ → ℝ) (φ : ℝ → ℝ) (hd : 0 < δ)
    (flat : ∀ y, |y - 1/2| ≤ δ → φ y = 1/2)
    (thin : ∀ q ∈ Q, Thin H B q)
    (margin : Real.log 4 < logScale H ∧
      B * Real.log (logScale H) + Real.log 4 / 2 ≤ δ*(logScale H - Real.log 4)) :
    original H X Q w S φ = central H X Q w S := by
  have hp (q : ℕ) (hq : q ∈ Q) (i : ℕ) (hi : i ∈ range (H/2-H/3)) :
      φ (Real.log q / gLog H X i) = 1/2 := by
    apply flat
    obtain ⟨ha,hb⟩ := g_range hH hx hx' (mem_range.mp hi)
    have h0 : 0 < gLog H X i := by linarith [margin.1]
    obtain ⟨h1,h2⟩ := abs_le.mp (thin q hq)
    have he := margin.2.trans (mul_le_mul_of_nonneg_left ha hd.le)
    rw [abs_le, le_sub_iff_add_le, le_div_iff₀ h0, sub_le_iff_le_add, div_le_iff₀ h0]
    constructor <;> linarith
  unfold original central
  have hs : (∑ q ∈ Q, w q * ∑ i ∈ range (H/2-H/3),
      (weight H X i * window H (primeError X q) i) * φ (Real.log q / gLog H X i)) =
      (∑ q ∈ Q, w q * ∑ i ∈ range (H/2-H/3),
      weight H X i * window H (primeError X q) i) * (1/2:ℝ) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro q hq
    rw [mul_assoc, sum_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [hp q hq i hi]
  rw [hs, div_eq_mul_inv, div_eq_mul_inv]
  simp only [mul_inv_rev]
  ring
end MX
