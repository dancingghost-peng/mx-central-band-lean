import Frame57
open Finset Filter
noncomputable section
namespace MX57
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000
open Real

open MX53 MX52A MX19.Estimate.Spec
variable {C S : Finset ℕ} {U j c h : ℕ}

def collisions (S C : Finset ℕ) (U j c h : ℕ) :=
  ((S ×ˢ (C ×ˢ Icc 1 U)).filter (fun p => c*h*p.1 = p.2.1*p.2.2*j))

theorem count_aux (sj : j.Prime) (ss : ∀ k ∈ S, Nat.Prime k)
    (pc : c.Prime) (cj : c < j) (hu : U < j) (hh : h ∈ Icc 1 U) :
    ((collisions S C U j c h).card:ℝ) ≤ 2*MX53.tau h := by
  have hp : 0 < h := (mem_Icc.mp hh).1
  have ht : h < j := lt_of_le_of_lt (mem_Icc.mp hh).2 hu
  have hv (p : ℕ × ℕ × ℕ) (hm : p ∈ collisions S C U j c h) :
      p.1 = j ∧ p.2.1*p.2.2 = c*h := by
    obtain ⟨m,e⟩ := mem_filter.mp hm
    have pk := ss _ (mem_product.mp m).1
    have hd : j ∣ c*h*p.1 := e.symm ▸ dvd_mul_left j (p.2.1*p.2.2)
    have hnd : ¬j ∣ c*h := by
      intro a
      rcases sj.dvd_mul.mp a with b|b
      · exact (not_le.mpr cj) (Nat.le_of_dvd pc.pos b)
      · exact (not_le.mpr ht) (Nat.le_of_dvd hp b)
    have eq : j = p.1 := (Nat.prime_dvd_prime_iff_eq sj pk).mp ((sj.dvd_mul.mp hd).resolve_left hnd)
    rw [←eq] at e
    exact ⟨eq.symm,Nat.eq_of_mul_eq_mul_right sj.pos e.symm⟩
  have hcard : (collisions S C U j c h).card ≤ (c*h).divisors.card := by
    apply card_le_card_of_injOn (fun p => p.2.1)
    · intro p hm
      exact Nat.mem_divisors.mpr ⟨(hv p hm).2 ▸ dvd_mul_right _ _,(Nat.mul_pos pc.pos hp).ne'⟩
    · intro p hm q hn eq
      have e1 := hv p hm
      have e2 := hv q hn
      have ep : 0 < p.2.1 := Nat.pos_of_ne_zero (by
        intro he
        have := e1.2
        rw [he,zero_mul] at this
        exact (Nat.mul_pos pc.pos hp).ne' this.symm)
      change p.2.1 = q.2.1 at eq
      exact Prod.ext (e1.1.trans e2.1.symm) (Prod.ext eq (Nat.eq_of_mul_eq_mul_left ep
        (e1.2.trans (by rw [eq];exact e2.2.symm))))
  have cp : MX53.tau c = 2 := by
    unfold MX53.tau
    rw [pc.divisors,card_insert_of_notMem (by simp [pc.ne_one.symm]),card_singleton]
    norm_num
  exact (show ((collisions S C U j c h).card:ℝ) ≤ MX53.tau (c*h) from Nat.cast_le.mpr hcard).trans
    ((submult pc.pos hp).trans (le_of_eq (by rw [cp])))

theorem freq_aux (m : MX48.Scale) (q : ℝ) (hq : 0 < q)
    (x : ℝ) (hx : |x| = h) (hh : 0 < h) :
    ‖𝓕 m.test.f (x/q)‖ / m.n ≤ (derivMass one.test 1*q/m.n) * (1/h) := by
  have hp : 0 < (m.n:ℝ) := by exact_mod_cast m.pos
  have g := MX19.homogeneous m.test 1 (x/q)
  rw [pow_one,Real.norm_eq_abs,abs_div,abs_of_pos hq,hx,exact_mass,pow_one,
    mul_inv_cancel_right₀ hp.ne'] at g
  have he := (le_div_iff₀ (show 0 < (h:ℝ)/q by positivity)).mpr
    (by rw [mul_comm];exact g : ‖𝓕 m.test.f (x/q)‖*((h:ℝ)/q) ≤ derivMass one.test 1)
  exact (div_le_div_of_nonneg_right he hp.le).trans (le_of_eq (by field_simp))

def auxSum (S C : Finset ℕ) (U : ℕ) (w : ℕ → ℕ → ℕ → ℝ) :=
  ∑ j ∈ S, ∑ c ∈ C, ∑ h ∈ Icc 1 U, w j c h * (collisions S C U j c h).card

theorem weighted_aux (ss : ∀ k ∈ S, Nat.Prime k) (pc : ∀ c ∈ C, Nat.Prime c)
    (cj : ∀ j ∈ S, ∀ c ∈ C, c < j) (hu : ∀ j ∈ S, U < j)
    (w : ℕ → ℕ → ℕ → ℝ) (A : ℝ) (ha : 0 ≤ A)
    (hw : ∀ j ∈ S, ∀ c ∈ C, ∀ h ∈ Icc 1 U, w j c h ≤ A * (1/h)) :
    auxSum S C U w ≤ S.card*(C.card*(2*A*(1+log U)^2)) := by
  have hh := harmonic_le_one_add_log U
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  have h1 := moment_step U (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => zero_le_one) (by intros;simp)
  simp only [mul_one,one_div] at h1
  have h2 := h1.trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) hh 2)
  apply le_trans (b:=∑ _ ∈ S, ∑ _ ∈ C, 2*A*(1+log U)^2)
  swap
  · simp only [sum_const,nsmul_eq_mul,le_refl]
  apply sum_le_sum
  intro j hj
  apply sum_le_sum
  intro c hc
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*A))
  rw [mul_sum]
  apply sum_le_sum
  intro h ht
  exact (mul_le_mul (hw j hj c hc h ht)
    (count_aux (C:=C) (ss _ hj) ss (pc _ hc) (cj _ hj _ hc) (hu _ hj) ht)
    (by positivity) (by positivity)).trans (le_of_eq (by ring))

theorem product_aux (m : MX48.Scale) (q Q x y : ℝ) (hq : 0 < q) (hl : q ≤ 5*Q)
    (hx : |x| = h) (hh : 0 < h) :
    (‖𝓕 m.test.f (x/q)‖ / m.n)*(‖𝓕 m.test.f y‖ / m.n) ≤
      (derivMass one.test 1 * (5*Q)/m.n * derivMass one.test 0)*(1/h) := by
  have hp : 0 < (m.n:ℝ) := by exact_mod_cast m.pos
  have hm := MX19.homogeneous m.test 0 y
  rw [pow_zero,one_mul,exact_mass,pow_zero,mul_one] at hm
  have h1 := (freq_aux m q hq x hx hh).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (derivMass_nonneg _ _)) hp.le)
      (by positivity))
  rw [mul_right_comm _ (derivMass one.test 0)]
  exact mul_le_mul h1 ((div_le_iff₀ hp).mpr hm) (by positivity)
    (le_trans (by positivity) h1)

theorem ratio_aux {C Q K J U : ℝ} (hc : 0 < C) (hq : 0 < Q)
    (hk : 0 < K) (hj : 0 < J) :
    let N := K*J
    let R := N/Q
    ((R/C)*K*Q*(C*U*J))/(C*N^3/(R*K)) = K*U/(C*Q) := by
  dsimp
  field_simp

theorem loss_obstruction :
    TBox (391/2000) (220/1000) (389/1000) (391/2000) ∧
    MX19.loss (220/1000) (109/1000) = 9/400 ∧
    7/64 + 3/2*(220/1000:ℝ) + (109/1000)/2 - 1/2 = -49/8000 := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> norm_num [MX55.routeT,MX19.loss,max_def]

end MX57
