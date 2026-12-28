import Weight23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

open MX
variable {C : Finset Four} {Q : Finset ℕ}

structure Sampling23 (a : Profiles23) (h : Cover C Q) (N : Finset ℕ) (W : ℕ → ℝ) : Prop where
  inv : ∀ q ∈ h.qs, a.inv q = (q:ℝ)⁻¹
  Qeq : ∀ q ∈ h.qs, a.Q.f q = h.ψ₀ q
  Neq : ∀ n ∈ N, a.N.f n = W n
  Qoff : ∀ q : ℤ, q ∉ h.qs.image (fun q : ℕ => (q:ℤ)) → a.Q.f q = 0
  Noff : ∀ n : ℤ, n ∉ N.image (fun n : ℕ => (n:ℤ)) → a.N.f n = 0

namespace Lane
variable (s : Lane) (a : Profiles23)

theorem factors23 (hv : a.v = s.v) (hu : a.u = s.u) (hr : a.r = s.r) (hr' : s.r ≠ 0) :
    a.left (Real.log s.c) = s.b ∧ a.right (Real.log s.c) = s.B ∧
    a.step (Real.log s.c) = s.δ := by
  have hc : 0 < s.c := Nat.mul_pos s.hb s.hv
  have hn : 0 < s.u := Nat.pos_of_mul_pos_left (s.common ▸ (show 0 < s.b*s.v from hc) : 0 < s.B*s.u)
  have hl : a.left (Real.log s.c) = s.b := by
    rw [Profiles23.left,Real.exp_log (by positivity),hv,c,Nat.cast_mul,mul_div_cancel_right₀]
    exact_mod_cast s.hv.ne'
  have ht : a.right (Real.log s.c) = s.B := by
    rw [Profiles23.right,Real.exp_log (by positivity),hu,c,s.common,Nat.cast_mul,mul_div_cancel_right₀]
    positivity
  refine ⟨hl,ht,?_⟩
  rw [Profiles23.step,hl,ht,hr,div_eq_iff (by exact_mod_cast hr'),mul_comm (s.δ:ℝ)]
  exact_mod_cast s.shift.symm

variable {a} {h : Cover C Q} {N : Finset ℕ} {W : ℕ → ℝ}

theorem true_samples (sm : Sampling23 a h N W)
    (hv : a.v = s.v) (hu : a.u = s.u) (hr : a.r = s.r) (hr' : s.r ≠ 0)
    (i i' : ℤ) :
    (∀ q : ℤ, q ∉ s.interval N h.qs → (a.test i i' (Real.log s.c)).f q = 0) ∧
    (∀ q ∈ s.interval N h.qs, (a.test i i' (Real.log s.c)).f q =
      s.amplitude h a.p W i i' q * (𝐞 (s.θ a.X i i' q):ℂ)) := by
  obtain ⟨hl,ht,hs⟩ := s.factors23 a hv hu hr hr'
  have eq (q : ℤ) : (a.test i i' (Real.log s.c)).f q =
      a.N.f (s.n q) * (a.amp i q * star (a.amp i' (q+s.δ:ℤ))) *
        (𝐞 (a.phase i i' (Real.log s.c) q):ℂ) := by
    simp only [Profiles23.test,Profiles23.main,n,hl,hs,hr,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  constructor
  · intro q hq
    rw [eq]
    simp only [interval,mem_filter] at hq
    by_cases h₁ : q ∈ h.qs.image (fun q : ℕ => (q:ℤ))
    · by_cases h₂ : s.n q ∈ N.image (fun q : ℕ => (q:ℤ))
      · have h₃ := sm.Qoff (q+s.δ) (fun he => hq ⟨h₁,h₂,he⟩)
        simp only [Profiles23.amp,h₃,zero_mul,star_zero,mul_zero]
      · rw [sm.Noff _ h₂,zero_mul,zero_mul]
    · simp only [Profiles23.amp,sm.Qoff _ h₁,zero_mul,mul_zero]
  · intro q hq
    obtain ⟨h₁,e₁,hn,en,h₂,e₂⟩ := s.interval_ok hq
    have e (x : ℤ) (hx : x.toNat ∈ h.qs) (ex : (x.toNat:ℤ) = x) (t : ℤ) :
        a.amp t x = amp23 h a.p x.toNat t ∧ a.inv x = (x:ℝ)⁻¹ := by
      have eq' : (x.toNat:ℝ) = x := by rw [← Int.cast_natCast,ex]
      rw [Profiles23.amp,← eq',sm.inv _ hx,sm.Qeq _ hx,amp23]
      simp [div_eq_mul_inv]
    have ea := e _ h₁ e₁ i
    have eb := e _ h₂ e₂ i'
    have ew : a.N.f (s.n q) = W (s.n q).toNat := by
      simpa only [← Int.cast_natCast (R:=ℝ) (s.n q).toNat,en] using sm.Neq _ hn
    rw [eq,ew,ea.1,eb.1,amplitude]
    have e₂' : a.inv ((q:ℝ)+s.δ) = ((q:ℝ)+s.δ)⁻¹ := by simpa only [Int.cast_add] using eb.2
    rw [Profiles23.phase,hs,hl,ht,ea.2,e₂',θ]
    simp only [div_eq_mul_inv,mul_inv_rev]
    congr 3
    push_cast
    ring
end Lane
end MX19
