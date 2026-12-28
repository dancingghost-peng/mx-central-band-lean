import Tail70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool}

theorem sandwich (f : Frame H i d) :
    ((Qs d).n:ℝ) ≤ (H:ℝ)^(53/100:ℝ) ∧ (H:ℝ)^(53/100:ℝ) ≤ i.n.n := by
  have hq := (Qs d).pos
  have hk := i.k.pos
  have hj := i.jp
  constructor
  · rw [← logb_le_iff_le_rpow f.h (by positivity)]
    exact f.q.2.trans (by unfold MX49.ε;norm_num)
  rw [show i.n.n=i.k.n*i.j from rfl,Nat.cast_mul,← le_logb_iff_rpow_le f.h (by positivity),
    logb_mul (by positivity) (by positivity)]
  have hz := f.Jl
  have hb := f.Kl
  have hh := (MX57.lengths f.box).2.1
  unfold MX49.ε at *
  linarith

theorem volume (f : Frame H i d) : (H:ℝ)^(53/100:ℝ) ≤ MX69.V i d := by
  obtain ⟨a,b⟩ := sandwich f
  have hc := a.trans b
  have hm : (1:ℝ) ≤ i.m.n := by exact_mod_cast i.m.pos
  have hp := (Qs d).pos
  have hn : (0:ℝ) ≤ i.n.n := by positivity
  apply b.trans
  rw [MX69.V,div_mul_eq_mul_div,le_div_iff₀ (by positivity),pow_two]
  exact (mul_le_mul_of_nonneg_left hc hn).trans (le_mul_of_one_le_left (by positivity) hm)

theorem total (f : Frame H (box e u) d) (a b : Four) (hx : H ≤ X)
    (hl : 0 < poly H 1200) (hL : 2*(poly H 1200:ℝ) ≤ speed H) (p : MX52A.Prep H MX52.order)
    (ht : Real.log H^600 ≤ (H:ℝ)^(53/100:ℝ)) {D : ℝ}
    (h : (Real.log H)^600 * ‖MX66G.raw (board f a b hx hL) (part H X e a b u)‖ ≤
        D*((box e u).n.n:ℝ)^2) :
    Real.log H^600 * ‖MX69.collect H X d (box e u) (MX69.legs H X e a b u) MX69.off‖ ≤
      (D+1)*MX69.V (box e u) d := by
  have h1 := tail f a b hx hl hL p
  dsimp only at h1
  have h2 := scale f a b hx hl hL h
  have h3 := (norm_le_norm_sub_add _ _).trans (add_le_add_left h1 _)
  rw [add_mul,one_mul,add_comm (D*_)]
  apply (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Real.log H^600)).trans
  rw [mul_add,mul_one]
  exact add_le_add (ht.trans (volume f)) h2

theorem off70 (base : Foundations43) (arith : Arithmetic47) (ref68 : References42) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Witness H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (a b : Four) (u : Bool),
      Nonempty (Frame H (box e u) d) ∧
      Real.log H^600 * ‖MX69.collect H X d (box e u) (MX69.legs H X e a b u) MX69.off‖ ≤
        D*MX69.V (box e u) d := by
  obtain ⟨D,hd,h⟩ := MX66P.logProduct68 base arith ref68 B
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [h, MX52A.prep (le_refl MX52.order),
    grow (by norm_num : (0:ℝ) < 53/100) 1 600] with H h p hg
  intro e Q d X w hM hq hd hx hu a b u
  rw [one_mul, Real.rpow_zero,mul_one] at hg
  obtain ⟨hl,hL,h⟩ := h
  obtain ⟨⟨f⟩,h⟩ := h w hM hq hd hx hu a b u
  exact ⟨⟨f⟩,total f a b hx hl hL p hg (h f)⟩
end MX70
