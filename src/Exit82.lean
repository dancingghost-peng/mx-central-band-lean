import Ready82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

theorem common82 (B : ℝ) (sw : SW) (hk : 24≤k) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f S W z, S ∈ (PrimeBand N b).powerset ∧ Chart H X t M N b Q f ∧
        z ∈ inputs H B ∧
        let U := spanHz H N B k
        let K := labels82 X N b z.1 S U
        Slim N U W ∧ Invoice X N b z.1 S U (coeff82 W) ∧
        (∀ a ∈ K, Eligible X N U a) ∧
        target H N < 2 * (gross H N B U * (five X z K (weights X N b z.1 S U W)).re) := by
  filter_upwards [pre_square B sw (by omega : 4≤k),stages B,margin_large B,widen_small k B,
    eventual_safety B] with H he h hm hl hs
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,S,W,hS,w,hv,hw,hc⟩ := he hx hu hq ht hd
  obtain ⟨z,hz,hz'⟩ := over h hm w (span_low h w.pos k) hv (tame h w hk hl hs) hw S hc
  rw [ready h hm hz] at hz'
  exact ⟨M,N,b,f,S,W,z,hS,w,hz,hw,all_invoice w.pos w.endpts.2.1 (span_pos h w.pos k).le
    hw _ _ _,fun _ ha => eligible w.pos w.endpts.2.1 ha,hz'⟩

theorem scales_final (h : Stage H B) (hm : margin H B) {z : Block} (hz : z∈inputs H B) :
    1≤mainScale z.2.1 z.1 ∧ mainScale z.2.1 z.1 ≤ top H B ∧
    1≤mainScale z.2.2 z.1 ∧ mainScale z.2.2 z.1 ≤ top H B := by
  obtain ⟨hg,hg',hl,hr⟩ := input_spec h hm hz
  have h₁ : 1 ≤ (z.1:ℝ) := by exact_mod_cast hg
  exact ⟨(one_le_div (by positivity)).mpr (hg'.trans hl.2.1),
    (div_le_self hl.1.le h₁).trans hl.2.2.1,
    (one_le_div (by positivity)).mpr (hg'.trans hr.2.1),
    (div_le_self hr.1.le h₁).trans hr.2.2.1⟩

end MX82

