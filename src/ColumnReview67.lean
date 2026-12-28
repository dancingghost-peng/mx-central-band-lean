import Packed67
open Finset Filter Real
noncomputable section
namespace MX67Review
open MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {q : ℕ} {hol : Bool} (a : Modes31 q hol)

/-- Restrict the frequency support by extending the input by zero.
The exponent is chosen directly at the physical value, independently of the level. -/
theorem sparse {C K η : ℝ} (d : a.D47 C η) (ck : C ≤ K)
    (j : ℕ) (s : Finset ℕ) (v : ℕ → ℂ) (N : ℝ) (hn : 1/2 ≤ N)
    (h : ∀ n ∈ s, N < n ∧ (n:ℝ) ≤ 2*N) :
    ∑ i ∈ a.capSet (4*2^j), drWeight hol (a.k i) (a.ν i) *
       ‖∑ n ∈ s, v n * (Real.sqrt n:ℂ) * a.dr i n‖^2 ≤
    K * ((4*(2:ℝ)^j)^2 + N^(1+η)/q) * ∑ n ∈ s, ‖v n‖^2 := by
  let b := fun n => if n ∈ s then v n else 0
  have sub : s ⊆ window31 N := fun n h' => (window31_mem hn).mpr (h n h')
  have eq (i : ℕ) : (∑ n ∈ window31 N, b n * (Real.sqrt n:ℂ) * a.dr i n) =
      ∑ n ∈ s, v n * (Real.sqrt n:ℂ) * a.dr i n := by
    rw [← Finset.sum_subset sub (f:=fun n => b n * (Real.sqrt n:ℂ) * a.dr i n)
      (by intro n _ hu;simp [b,hu])]
    exact sum_congr rfl (fun n hn' => by simp [b,hn'])
  have sq : (∑ n ∈ window31 N, ‖b n‖^2) = ∑ n ∈ s, ‖v n‖^2 := by
    rw [← Finset.sum_subset sub (f:=fun n => ‖b n‖^2) (by intro n _ hu;simp [b,hu])]
    exact sum_congr rfl (fun n hn' => by simp [b,hn'])
  have D := d (4*2^j) N (shellT j) hn b
  simp_rw [eq,sq] at D
  have hn' : 0 < N := by linarith
  apply D.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ck (by positivity)) (by positivity)

/-- Conversion uses the same mode for all n before squaring. -/
theorem modeSum {j i : ℕ} (hi : i ∈ a.capSet (4*2^j)) {S : Finset ℕ}
    (hs : ∀ n ∈ S, 0 < n) (v : ℕ → ℂ) :
    ‖∑ n ∈ S, v n*a.rho i n‖^2 ≤ 2 * (drWeight hol (a.k i) (a.ν i) *
      ‖∑ n ∈ S, v n*(Real.sqrt n:ℂ)*a.dr i n‖^2) := by
  have hl := (a.cap_mem.mp hi).1
  obtain ⟨hp,hw,_⟩ := scales (a.in_band hi)
  have ha := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hdr : 0 < drBase hol := by unfold drBase;split <;> positivity
  have hb := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdr).ne'
  have h := align (a.in_band hi) (∑ n ∈ S, v n*a.rho i n)
    (∑ n ∈ S, v n*(Real.sqrt n:ℂ)*a.dr i n) (by
      simp only [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have hc := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
        (show (0:ℝ) < n by exact_mod_cast hs _ hn)).ne'
      rw [Modes31.rho,if_pos hl,Modes31.dr]
      field_simp)
  rw [h,norm_mul,mul_pow,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hw.le]
  exact mul_le_mul_of_nonneg_right (factor_le _) (by positivity)

theorem rightColumn {C K η : ℝ} (h : a.D47 C η) (hc : C ≤ K) (j : ℕ)
    {I : Finset ℕ} (sub : I ⊆ a.capSet (4*ht58 j))
    (S : Finset ℕ) (F : ℝ) (band : Band S F) (hf : 1/2 ≤ F) (v : ℕ → ℂ) :
    col2 I a.rho S 1 v ≤ 2*K*((4*ht58 j)^2+F^(1+η)/q)*MX58.energy S v := by
  have he : 4*ht58 j = 4*2^(j+2) := by unfold ht58;rw [pow_add];ring
  rw [he] at sub ⊢
  have hs := sparse a h hc (j+2) S v F hf band.2
  simp only [col2,one_mul]
  apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg _)).trans
  apply (sum_le_sum (fun i hi => modeSum a hi (S:=S) band.pos v)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_of_eq (by unfold MX58.energy; ring)

/-- No uniform bound for a varying epsilon is used. The height and supports
come after the threshold, including every squarefree descendant of B W. -/
theorem from_ref (R : References42) :
    ∀ᶠ H : ℕ in atTop, ∀ (s : Seeds32), Ready42 s → ∀ q, Squarefree q →
      ∀ (hol : Bool) (j B : ℕ), 0 < B →
      ∀ I ⊆ (s.basis32 q hol).modes.capSet (4*ht58 j),
      ∀ (S : Finset ℕ) (F : ℝ), Band S F → 1/2 ≤ F → ∀ v : ℕ → ℂ,
      col2 I (s.basis32 q hol).modes.rho S 1 v ≤
        2*((B:ℝ)*MX66.speed H^16)*((4*ht58 j)^2+F^(1+MX66.dust)/q)*MX58.energy S v := by
  have hp : 0 < MX66.dust := by unfold MX66.dust;norm_num
  obtain ⟨C,c⟩ := R.drappeau _ hp
  have ht := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop C),MX66.slow] with H hC hs
  intro s r q sf hol j B hb I hi S F hS hf v
  obtain ⟨a,ha⟩ := c s r q sf hol
  have hu : 1 ≤ MX66.speed H := by linarith [hs.tiny]
  have hb' : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hc : C ≤ MX66.speed H := hC
  have hd := hc.trans ((le_self_pow₀ hu (by decide : 16 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) hb'))
  exact rightColumn _ (a.sieve sf ha) hd j hi S F hS hf v


/-- Which original row is reused matters. The phase must be independent of
the summation variable n. An injection suffices. -/
theorem reindex {I S : Finset ℕ} {other : ℕ → ℕ → ℂ}
    {idx : ℕ → ℕ} (inj : Set.InjOn idx I) {phase : ℕ → ℂ}
    (unit : ∀ i ∈ I, ‖phase i‖ = 1)
    (matchRow : ∀ i ∈ I, ∀ n ∈ S, other i n = phase i * a.rho (idx i) n)
    (v : ℕ → ℂ) :
    col2 I other S 1 v = col2 (I.image idx) a.rho S 1 v := by
  unfold col2
  rw [sum_image inj]
  refine sum_congr rfl fun i hi => ?_
  simp only [one_mul]
  have e : (∑ n ∈ S, v n * other i n) =
      phase i * ∑ n ∈ S, v n * a.rho (idx i) n := by
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [matchRow i hi n hn,mul_left_comm]
  rw [e,norm_mul,unit i hi,one_mul]

/-- The precise right-column inequality of Disc.ls under its structural
identification with rows of the ambient orthonormal basis. -/
theorem disc_ls (R : References42) :
    ∀ᶠ H : ℕ in atTop, ∀ (s : Seeds32), Ready42 s → ∀ N, Squarefree N →
      ∀ (hol : Bool) (j B : ℕ), 0 < B →
      ∀ (I : Finset ℕ) (idx : ℕ → ℕ) (phase : ℕ → ℂ) (other : ℕ → ℕ → ℂ),
      Set.InjOn idx I →
      (∀ i ∈ I, idx i ∈ (s.basis32 N hol).modes.capSet (4*ht58 j)) →
      (∀ i ∈ I, ‖phase i‖ = 1) →
      (∀ i ∈ I, ∀ n : ℕ, 0 < n → other i n = phase i * (s.basis32 N hol).modes.rho (idx i) n) →
      ∀ (S : Finset ℕ) (F : ℝ), Band S F → 1/2 ≤ F → ∀ v : ℕ → ℂ,
      col2 I other S 1 v ≤ 2*((B:ℝ)*MX66.speed H^16)*
        ((4*ht58 j)^2+F^(1+MX66.dust)/N)*MX58.energy S v := by
  filter_upwards [from_ref R] with H h
  intro s r N sf hol j B hb I idx phase other hi hc hu hm S F hs hf v
  rw [reindex (s.basis32 N hol).modes hi hu (S:=S) (other:=other)
    (fun i hI n hn => hm i hI n (hs.pos n hn)) v]
  exact h s r N sf hol j B hb _ (image_subset_iff.mpr hc) S F hs hf v

end MX67Review
