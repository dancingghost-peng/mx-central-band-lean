import Det50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}


theorem span_card (s : MX48.Scale) : s.span.card ≤ 5*s.n := by
  have := s.pos
  rw [MX48.Scale.span,Nat.card_Icc]
  omega
theorem pairs (A : Finset Two) (n : ℕ) :
    (A.filter (fun x => times x = n)).card ≤ n.divisors.card ∨ n = 0 := by
  by_cases hn : n = 0
  · exact Or.inr hn
  left
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    exact Nat.mem_divisors.mpr ⟨⟨x.2,(mem_filter.mp hx).2.symm⟩,hn⟩
  intro x hx y hy he
  have h : x.1 = y.1 := he
  have h₁ : x.1*x.2 = n := (mem_filter.mp hx).2
  have h₂ : y.1*y.2 = n := (mem_filter.mp hy).2
  refine Prod.ext h (mul_left_cancel₀ (a:=x.1) ?_ (h₁.trans ?_))
  · intro hz; rw [hz,zero_mul] at h₁; exact hn h₁.symm
  · rw [h,h₂]

theorem span_tau (f : Frame H i d) (hs : Divs H) {s : MX48.Scale}
    (h : s.n ≤ H^2) {n : ℕ} (hn : n ∈ s.span) (A : Finset Two) :
    ((A.filter (fun x => times x = n)).card:ℝ) ≤ T H := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hn
  have := s.pos
  apply (Nat.cast_le.mpr ((pairs A n).resolve_right (by omega))).trans
  exact hs n (hr.trans ((Nat.mul_le_mul (show 5 ≤ H^6 from
    (show 5 ≤ 4^6 by decide).trans (Nat.pow_le_pow_left f.big _)) h).trans (by ring_nf; exact le_rfl)))
theorem scales (f : Frame H i d) : (M H i).n ≤ H^2 ∧ (N H i).n ≤ H^2 := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hm := (M H i).pos
  have hk := (K H i).pos
  have h₁ : (M H i).n ≤ H := by
    exact_mod_cast (logb_le_logb hh (by positivity : (0:ℝ)<(M H i).n) hp).mp
      (by rw [logb_self_eq_one hh]; linarith [f.Mh,f.box.total,f.box.loJ,f.box.loK])
  have h₂ : (K H i).n ≤ H := by
    exact_mod_cast (logb_le_logb hh (by positivity : (0:ℝ)<(K H i).n) hp).mp
      (by rw [logb_self_eq_one hh]; linarith [f.Kh,f.box.hiK])
  rw [sq]
  exact ⟨h₁.trans (Nat.le_mul_of_pos_left _ (by have := f.big;omega)), Nat.mul_le_mul h₂ (Jle f)⟩

theorem mult_le (f : Frame H i d) (hs : Divs H) (hw : 0 < W) (X : ℕ) (κ : Key) :
    (mult (cell H i hw X κ):ℝ) ≤ T H := by
  apply Nat.le_floor_iff (by unfold T; positivity) |>.mp
  apply Finset.sup_le
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  exact Nat.le_floor (span_tau f hs (scales f).2 (inner_span hx).1.1 _)

theorem beta_le (f : Frame H i d) (hs : Divs H) (hw : 0 < W) (X : ℕ) (κ : Key) :
    beta2 (cell H i hw X κ) ≤ 5*(M H i).n*(T H)^2 := by
  let C := cell H i hw X κ
  have hc : (Mset C).card ≤ 5*(M H i).n :=
    (card_le_card (show Mset C ⊆ (M H i).span from fun _ h => (mspan h).1)).trans (span_card _)
  apply le_trans (b:=∑ _m ∈ Mset C, (T H)^2)
  · exact sum_le_sum fun m hm => pow_le_pow_left₀ (Nat.cast_nonneg _)
      (span_tau f hs (scales f).1 (mspan hm).1 (C.image out)) 2
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)

end MX50
