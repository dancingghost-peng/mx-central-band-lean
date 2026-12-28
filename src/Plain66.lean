import Squarefree66
open Finset Filter
noncomputable section
namespace MX66P
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX59 MX58 MX66 MX66G MX66J
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000

theorem all_squarefree (s : Scene) (i : s.I) (w : Finset ℕ) (hw : w ⊆ (s.selected i).mask) :
    Squarefree ((s.selected i).levelN w) := by
  have h := (s.selected i).level hw
  have ht := s.valid (mem_sigma.mp i.val.property).1
  refine (Nat.squarefree_mul h.sep).mpr ⟨?_,h.square⟩
  let b := i.val.val.1
  change Squarefree (Nat.lcm (b.c*b.d) (b.e*b.f))
  have hd : b.d=1 := ht.d1
  have hf : b.f=1 := ht.f1
  rw [hd,hf,mul_one,mul_one]
  exact MX58.prime_base (s.aux _ ht.hc).1 (s.aux _ ht.he).1

theorem no_character (s : Scene) (i : s.I) (w : Finset ℕ) (hw : w ⊆ (s.selected i).mask)
    (u : ℕ) (hu : u^2 ∣ (s.selected i).levelN w) : u=1 := by
  rw [sq] at hu
  exact Nat.isUnit_iff.mp (all_squarefree s i w hw u hu)

/-- Scalar input restricted to the squarefree levels actually used. -/
def Plain (s : Scene) (H : ℕ) := ∀ i : s.I, let v := s.selected i
    ∀ w ⊆ v.mask, Squarefree (v.levelN w) → ∀ (n : Bool) (j : Dy (v.cut H)),
      Raw (v.levelN w) v.B (factor w*v.P) (speed H^16) dust
        (cutoff (v.ξ (MX66.base j))) (v.sg n)

theorem normalized66 :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {i : Shape} {d X L : ℕ} {B : ℝ} {Q : Finset ℕ} (w : Packed H i)
        (sm : MX49.Small H B) (hm : ∀ q ∈ Q, Thin H B q)
        (hq : ∀ q ∈ Q, 1 < q) (hd : d ∈ bands Q) (a b : ℕ)
        (hx : H ≤ X) (_ : X < 2*H) (_ : 0 < L)
        (hl : 2*(L:ℝ) ≤ speed H),
      let f := w.frame sm hm hq hd
      let ax := actual f X a b
      let s := scene f ax hx (rad63 H i d L) (bandPrimes X L) (prime63 f hl X)
      Plain s H →
      s.second ≤ 38400*MX66J.cap^2*((s.K.n:ℝ)/(L*(s.M.n:ℝ)))*target s L (i.j) +
        (C₀*(H:ℝ)^(-(1/5000:ℝ))*reference (nomQ H)
        (nomK H (expoF f) (expoZ H i)) (i.j) + D/(H:ℝ)^31) := by
  obtain ⟨C,D,hc,hd,h⟩ := normalized65
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [h] with H h
  intro i d X L B Q w sm hm hq hn a b hx hu hp hl f ax s o
  apply h w sm hm hq hn a b hx hu hp hl
  intro k v t ht
  exact o k t ht (all_squarefree s k t ht)
end MX66P
