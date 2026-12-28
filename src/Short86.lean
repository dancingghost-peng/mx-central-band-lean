import Lift86
open Finset Filter
noncomputable section
namespace MX86
open MX MX79 Real
open MX76 (environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

theorem square86 (B : ℝ) (sw : SW) (hp : MX83.Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t M N b : ℕ} {Q : Finset ℕ} {f : ℕ → ℝ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      Slice H X t M N b Q f →
      signed H X t M N b Q f ≤ (H:ℝ)*N/logScale H^(310:ℝ) := by
  filter_upwards [Transport.MX83.direct83 B sw hp] with H h
  intro X t M N b Q f hx hu hs ht a
  by_contra! fail
  have hb : breach H X t Q := ⟨M,N,b,f,a,fail⟩
  have hz := h hx hu hs ht
  rw [signal,if_pos hb] at hz
  linarith

/-- No equality to any old maximum, and no four-factor geometry. -/
theorem short86 (B : ℝ) (sw : SW) (hp : MX83.Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t N b : ℕ} {Q : Finset ℕ} {f : ℕ → ℝ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      MX77.y0 H < N → N ≤ b → b ≤ 2*N → (b:ℝ) ≤ MX48.cut H →
      MX78.CoeffWindow H X t f (PrimeBand N b) →
      money X t (PrimeBand N b) Q f ≤ H/logScale H^(147:ℝ) := by
  filter_upwards [environs 0,lower_gate,square86 B sw hp] with H e hg ha
  intro X t N b Q f hx hu hs ht hN hl hb hc hf
  have hr := e.room
  by_cases hn : money X t (PrimeBand N b) Q f = 0
  · rw [hn]
    have := hr.pos
    positivity
  have hP : (PrimeBand N b).Nonempty := by
    by_contra! h
    apply hn
    simp [money,MX79.inner,h]
  have ht' : ∃ m ∈ Icc 1 t, f m ≠ 0 := by
    by_contra! h
    apply hn
    rw [money]
    apply sum_eq_zero
    intro q _
    rw [MX79.inner,sum_eq_zero (fun m hm => by rw [h m hm,zero_mul]),abs_zero]
  obtain ⟨M,hm⟩ := anchor t f ht'
  have hv := where_live hf hm
  have hz := make_window hr hx ht hs (by omega : 0<N) hb hP hv
  have hw : Slice H X t M N b Q f :=
    ⟨by omega,hN,⟨hl,hb,hc⟩,hf,hP,hm,hz,actual_scale hr ht hP hz.ps hv⟩
  have htop := on_top hr ht hP hf hm
  have hpr (p : ℕ) (h : p ∈ PrimeBand N b) : p.Prime := (mem_filter.mp h).2
  exact MX79.gain e hx hu hz hpr hf.1 (mem_Icc.mp hm.1).2 htop hg.1
    (hg.2.trans (Nat.cast_le.mpr hN.le)) (ha hx hu hs ht hw)

end MX86
#print axioms MX86.short86
#check MX86.short86
