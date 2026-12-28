import Pay57
open Finset Filter
noncomputable section
namespace MX57
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000
open Real
open MX19.Estimate.Spec MX19.Bands23 MX19.Track23 MeasureTheory
open scoped ENNReal
variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
structure StripData (H : ℕ) (b : Strip23) (g mother q₀ : Test) (D₀ z : ℝ) where
  J : ℝ
  B₀ : ℝ
  F₀ : ℝ
  Z : ℝ
  K₀ : ℝ
  size : Sizes57 b.D H b.P b.r.natAbs J B₀ F₀ b.Y Z z δ
  hx : (b.X:ℝ) ≤ 2*H
  hj : 0 < J
  hJ : J^2 ≤ 2*b.P
  hr : (K₀*b.P)^2/b.X ≤ (H:ℝ)^(δ/3)*(B₀*F₀)
  cut : ℝ → ℂ
  geo : ∀ s ∈ b.levels, Geometry b.X b.P s b.r.natAbs H b.D b.S b.Y Z g
  loc : ∀ s ∈ b.levels, ∀ d ∈ b.D, ∀ u ∈ b.S,
    Localisation (s*b.P) (b.X*d) u b.φ cut
  shift : ∃ c : ℝ, ∀ u, b.φ.f u = mother.f (u+c)
  dual : b.V.dual = g
  sign : b.sgn=1 ∨ b.sgn= -1
  p : Test
  fit : Fit p H (δ/3) D₀ (((K₀*b.P)^2/b.X)/(Z*b.Y))
  tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c)
  raw : ∀ x, cut (Real.exp x) = p.f x
  small : b.r.natAbs ≤ H^16
theorem block57 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (mother g q₀ : Test) (D₀ : ℝ) (hD : 1 ≤ D₀) (f : Profile I) :
    ∀ᶠ H : ℕ in atTop, ∀ (b : Strip23) (z Q : ℝ),
    StripData H b g mother q₀ D₀ z → Samples H b f Q → 0 ≤ Q →
      ‖b.block‖ ≤ 12*Q*(H:ℝ)^(z-1/125) := by
  have he : 0 < δ := by unfold δ; norm_num
  obtain ⟨C,hC,hf⟩ := f.physical_bound 227
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [joint_eight48 L A R he mother g D₀ hD q₀,soft_eventually he,
    ht.eventually (eventually_ge_atTop C), ht.eventually (eventually_ge_atTop (∫ w : Plane, snow w)),
    eventually_ge_atTop 1] with H hj hτ h₁ h₂ hh
  intro b z Q a r hq
  have hh' : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  let U := (H:ℝ)^δ
  have hu : 0 ≤ U := by unfold U; positivity
  change C ≤ U at h₁
  change (∫ w : Plane, snow w) ≤ U at h₂
  have hs : RealBlock.count b ≤ U :=
    (level_count b).trans ((hτ.2.2.2 _ a.small).trans (half_le_self hu))
  have hp (y : ℝ) (hy : b.Active y) : physical b.D (b.F y) 227 ≤ U*U^227 := by
    exact (hf r.L r.pos _ _ (r.sample y hy)).trans
      (mul_le_mul h₁ (pow_le_pow_left₀ (zero_le_one.trans r.pos) r.lim _) (by have := r.pos; positivity) hu)
  apply le_trans _ (MX48.rate hh' hq)
  apply strip48 b (by positivity) hu (by positivity) hu h₂ hs r.T r.hm r.hf r.hl r.hc hp
  intro s hs' y _ w
  let F := b.F y
  have h := hj (unitCol F (physical b.D F (224+3)) 224 w) (-residueNum b.r b.a) a.cut
    a.hx a.hj a.hJ a.size.hn a.hr (a.geo s hs') (norm_col b.D F 224 w) (a.loc s hs')
    a.shift a.sign a.p a.fit a.tr a.raw w
  unfold atom23 Strip23.A
  rw [a.dual]
  apply h.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (printed57 hh' a.size) hu) (by positivity)
theorem actual_bin57 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (mother q₀ : Test) (D₀ : ℝ) (hD : 1 ≤ D₀) (f : Profile I) (a : Bands23) :
    ∀ᶠ H : ℕ in atTop, ∀ {C : Finset Four} {Q : Finset ℕ}
    {b : Strip23} (t : Track23 b) {G : Finset (ℤ × ℤ)} (_bin : t.Bin G)
    {S : Finset ℕ} (w : Windows (b:=b) S)
    {h : Cover C Q} {N : Finset ℕ} {W : ℕ → ℝ}
    (_sm : Sampling23 t.a h N W) (_hp : Smooth h t.a.p)
    {ρ : ℕ} (_hr : (ρ:ℤ)<b.r ∨ b.r < -(ρ:ℤ))
    (_hi : ∀ d ∈ b.D, b.sgn*(b.X*d:ℕ) = t.signIndex d)
    (n m : ℕ) (_hj : ∀ i ∉ sides S, 2*(2:ℝ)^n ≤ |(i:ℝ)|)
    (z q : ℝ) (_hq : 0 ≤ q)
    (_ds : ∀ j ∈ Finset.range (n+1), ∀ neg : Bool,
      StripData H (t.chart a w j neg) a.band.dual mother q₀ D₀ z)
    (_sp : ∀ j ∈ Finset.range (n+1), ∀ neg : Bool,
      Samples H (t.chart a w j neg) f q),
    ‖t.actualBin G h ρ N W‖ ≤ t.remainder n m +
      (‖total (b:=b) (fun d k => t.coeff d k 0)‖ +
      ((n:ℝ)+1)*(24*q*(H:ℝ)^(z-1/125))) := by
  filter_upwards [block57 L A R mother a.band.dual q₀ D₀ hD f] with H ht
  intro C Q b t G u S w h N W sm hp ρ hr hi n m hj z q hq ds sp
  rw [u.reindex]
  have hc := t.conversion a w sm hp hr hi n 224 m hj
  refine (norm_le_norm_sub_add _ _).trans (add_le_add hc ?_)
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _j ∈ Finset.range (n+1), 24*q*(H:ℝ)^(z-1/125))
  · apply sum_le_sum
    intro j hj'
    apply (norm_add_le _ _).trans
    rw [norm_star]
    have he (neg : Bool) : ‖expand (t.chart a w j neg) 224‖ ≤
        12*q*(H:ℝ)^(z-1/125) := by
      rw [show expand (t.chart a w j neg) 224 = (t.chart a w j neg).block from
        ((t.chart a w j neg).block_to_seven 224).symm]
      exact ht _ z q (ds _ hj' neg) (sp _ hj' neg) hq
    exact (add_le_add (he false) (he true)).trans (le_of_eq (by ring))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
theorem normalized_bin57 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (mother q₀ : Test) (D₀ : ℝ) (hD : 1 ≤ D₀) (f : Profile I) (a : Bands23) :
    ∀ᶠ H : ℕ in atTop, ∀ {Q : Finset ℕ} (i : ℕ) {W : ℕ} (hw : 0 < W)
    (k : Key) (hq' : ∀ q ∈ Q, 1 < q) (d : ℕ) (_hd : 4 ≤ (Qs d).n)
    {b : Strip23} (t : Track23 b) {G : Finset (ℤ × ℤ)} (_bin : t.Bin G)
    {S : Finset ℕ} (w : Windows (b:=b) S)
    (_shape : t.a = normalized H i b.X d t.a.u b.v b.r)
    (D : ℕ) (_hr : (radius H i d D:ℤ)<b.r ∨ b.r < -(radius H i d D:ℤ))
    (_hi : ∀ d ∈ b.D, b.sgn*(b.X*d:ℕ) = t.signIndex d)
    (n m : ℕ) (_hj : ∀ i ∉ sides S, 2*(2:ℝ)^n ≤ |(i:ℝ)|)
    (z q : ℝ) (_hq : 0 ≤ q)
    (_ds : ∀ j ∈ Finset.range (n+1), ∀ neg : Bool,
      StripData H (t.chart a w j neg) a.band.dual mother q₀ D₀ z)
    (_sp : ∀ j ∈ Finset.range (n+1), ∀ neg : Bool,
      Samples H (t.chart a w j neg) f q),
    ‖t.actualBin G (cover H i hw b.X k hq' d) (radius H i d D) (N H i).span (N H i).val‖ ≤
      ((M H i).n / ((Qs d).n:ℝ))^2 * (t.remainder n m +
      (‖total (b:=b) (fun d k => t.coeff d k 0)‖ +
      ((n:ℝ)+1)*(24*q*(H:ℝ)^(z-1/125)))) := by
  filter_upwards [actual_bin57 L A R mother q₀ D₀ hD f a] with H estimate
  intro Q i W hw k hq' d hd b t G u S w shape D hr hi n m hj z q hq ds sp
  have sm : Sampling23 t.a (cover H i hw b.X k hq' d) (N H i).span (fun n => amp48 H i d * (N H i).val n) := by
    rw [shape]
    exact normalized_sampling _ _ _ _ _ _ hd _ _ _
  have hp : Smooth (cover H i hw b.X k hq' d) t.a.p := by
    rw [shape]
    exact MX48.smooth _
  have bound := estimate t u w sm hp hr hi n m hj z q hq ds sp
  rw [scale_bin,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ amp48 H i d by unfold amp48; positivity)] at bound
  apply le_trans _ (mul_le_mul_of_nonneg_left bound
    (sq_nonneg ((M H i).n / ((Qs d).n:ℝ))))
  rw [← mul_assoc,restore,one_mul]

end MX57
