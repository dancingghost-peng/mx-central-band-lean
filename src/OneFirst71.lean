import OneSpectrum71
open Finset Filter
noncomputable section
namespace MX71.K1
open MX MX66G MX66J MX69
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open DirichletCharacter
open MX54 (Ch prim LS)
open MX48 (Qs)
open MX66 (poly bandPrimes)
open MX53 (B)
open Real
variable {H X d c q : ℕ} {i : Shape}
theorem physical {e : MX48.Ax} (f : Frame H (oneBox e) d) (a b : Four) :
    Light (oneLegs H X e a b) (4*(oneBox e).n.n) := by
  intro z h
  let i := oneBox e
  obtain ⟨hp,hj⟩ := mem_product.mp h
  obtain ⟨⟨lp,up⟩,rp,_⟩ := oneOK a b hp
  obtain ⟨⟨lq,uq⟩,_,rq,_⟩ := bounds hj
  have lower : i.n.n ≤ pn z := Nat.mul_le_mul lp lq
  have upper : pn z ≤ 4*i.n.n :=
    (Nat.mul_le_mul up.le uq.le).trans (by unfold Shape.n;dsimp [i];apply le_of_eq;ring)
  have hn := i.n.pos.trans_le lower
  have hn' : i.n.n ≤ H := (Nat.le_mul_of_pos_left _ i.m.pos).trans f.vol
  have hl : 4*H ≤ H^3 := by
    have := f.big
    rw [pow_succ]; exact Nat.mul_le_mul_right H (by nlinarith)
  have ht := MX53.few f.h hn (show pn z ≤ H^3 by omega) (MX53.rough_prod rp rq)
  refine ⟨mem_Icc.mpr ⟨hn,upper⟩,(Nat.cast_le.mpr (fiberN _ hn)).trans ?_⟩
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) ht 2

theorem zero69 (ls : LS) (sw : ∀ᶠ H in atTop, AP H) :
    ∀ᶠ H : ℕ in atTop, ∀ {X d : ℕ} {e : MX48.Ax},
    Frame H (oneBox e) d → H ≤ X → X < 2*H → ∀ a b : Four,
    Real.log H^2798 * ‖firstZero H X d (oneBox e) (oneLegs H X e a b)‖ ≤
      16000 * B^4 * V (oneBox e) d := by
  filter_upwards [rooms sw] with H h
  intro X d e f hx hu a b
  exact budget ls f h hx hu (onePart H X e a b) a.j b.j (oneSize ..) (physical f a b)

theorem residual69 (ls : LS) (sw : ∀ᶠ H in atTop, AP H) :
    ∀ᶠ H : ℕ in atTop, ∀ {X d : ℕ} {e : MX48.Ax},
    Frame H (oneBox e) d → H ≤ X → X < 2*H → ∀ a b : Four,
    let i := oneBox e
    let F := oneLegs H X e a b
    Real.log H^2798 * ‖(dispersion H X d i F:ℂ) - remainder H X d i F‖ ≤
      16000 * MX53.B^4 * V i d := by
  filter_upwards [zero69 ls sw] with H h
  intro X d e f hx hu a b i F
  rw [split_table f,add_sub_cancel_right]
  exact h f hx hu a b

theorem aux_cp {e : MX48.Ax} {a b : Four} (hH : 1 < (H:ℝ))
    (hl : 2*(poly H 1200:ℝ) ≤ MX66.speed H) (hc : c ∈ bandPrimes X (poly H 1200)) :
    ∀ t ∈ oneLegs H X e a b, (pn t).Coprime c := by
  intro t ht
  obtain ⟨hp,hj⟩ := mem_product.mp ht
  have h₁ := (oneOK a b hp).2.1
  obtain ⟨_,h₂,h₃,_⟩ := bounds hj
  have hk : 0 < pk t.1 := (oneBox e).k.pos.trans_le (oneOK a b hp).1.1
  have hn : 1 < pn t := h₂.trans_le (Nat.le_mul_of_pos_left _ hk)
  have hlim : (c:ℝ) ≤ MX48.cut H := (MX66.band_size hl c hc).trans
    (Real.rpow_le_rpow_of_exponent_le hH.le (by norm_num : (1/1000000000:ℝ) ≤ 13/100))
  exact MX49.short_cp hn (MX53.rough_prod h₁ h₃) (mem_filter.mp hc).2.1.pos (Nat.le_floor hlim)

theorem first_table {e : MX48.Ax} (f : Frame H (oneBox e) d)
    (hl : 2*(poly H 1200:ℝ) ≤ MX66.speed H) (a a' : Four)
    (T : Finset ℕ) (b : ℕ → ℝ) (hT : ∀ m ∈ T, (oneBox e).m.n ≤ m ∧ m ≤ 4*(oneBox e).m.n)
    {Q : Finset ℕ} (hq : ∀ q ∈ Q, 1 < q) (hx : ∀ q ∈ Q, X.Coprime q) :
    let S := MX48.band Q d
    let F := oneLegs H X e a a'
    ((bandPrimes X (poly H 1200)).card:ℝ) * (∑ q ∈ S, |row F X q T b|)^2 ≤
      S.card * (((∑ m ∈ T, b m^2)*(2*poly H 1200:ℝ)) *
        dispersion H X d (oneBox e) F) := by
  intro S F
  have hs : S ⊆ modSet X d := fun q h =>
    mem_filter.mpr ⟨(mem_erase.mp (MX48.qspan hq h).1).2,(hx _ (mem_filter.mp h).1).symm⟩
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun q => |row F X q T b|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at h
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
  rw [mul_left_comm,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold dispersion
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (fun q _ _ => mul_nonneg (by positivity) (pay_nn ..)))
  apply sum_le_sum
  intro q hq'
  have hh := (mem_filter.mp hq').1
  exact first_q F T b (zero_lt_one.trans (hq _ hh)) (hx _ hh)
    (MX48.qspan hq hq').2 hT (fun c h => aux_cp f.h hl h)

theorem bridge69 (ls : LS) (sw : ∀ᶠ H in atTop, AP H) :
    ∀ᶠ H : ℕ in atTop, ∀ {X d : ℕ} {e : MX48.Ax},
    Frame H (oneBox e) d → H ≤ X → X < 2*H → ∀ a a' : Four,
    ∀ (T : Finset ℕ) (b : ℕ → ℝ), (∀ m ∈ T, (oneBox e).m.n ≤ m ∧ m ≤ 4*(oneBox e).m.n) →
    ∀ {Q : Finset ℕ}, (∀ q ∈ Q, 1 < q) → (∀ q ∈ Q, X.Coprime q) →
    let i := oneBox e
    let C := poly H 1200
    let S := MX48.band Q d
    let F := oneLegs H X e a a'
    (∑ q ∈ S, |row F X q T b|)^2 ≤
      S.card * (∑ m ∈ T, b m^2) * (40*Real.log C) *
        (allowance H i d + (remainder H X d i F).re) := by
  filter_upwards [zero69 ls sw,supply69,MX66.poly_range 1200] with H h hs hl
  intro X d e f hx hu a a' T b hT Q hq hX i C S F
  let P := (bandPrimes X C).card
  let D := dispersion H X d i F
  have hd : 0 ≤ D := sum_nonneg fun _ _ => pay_nn .. 
  have hm : 0 < Real.log H := Real.log_pos f.h
  have hz : ‖firstZero H X d i F‖ ≤ allowance H i d :=
    (le_div_iff₀ (by positivity : 0 < Real.log H^2798)).mpr
      ((mul_comm _ _).le.trans (h f hx hu a a'))
  have ht : D ≤ allowance H i d + (remainder H X d i F).re := by
    have he := congrArg Complex.re (split_table f F X)
    rw [Complex.ofReal_re,Complex.add_re] at he
    exact he.le.trans (add_le_add (Complex.re_le_norm _ |>.trans hz) le_rfl)
  obtain ⟨hp,hc⟩ := hs X hx hu
  have hp' : 0 < (P:ℝ) := Nat.cast_pos.mpr hp
  have lc : 0 ≤ Real.log C := log_nonneg (by exact_mod_cast hl.1)
  apply le_of_mul_le_mul_left _ hp'
  apply (first_table f hl.2 a a' T b hT hq hX).trans
  calc
    _ ≤ (S.card:ℝ)*(((∑ m ∈ T, b m^2)*(2*(20*Real.log C*P))) * D) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hd
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = (P:ℝ)*((S.card:ℝ)*(∑ m ∈ T, b m^2)*(40*Real.log C)*D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) hp'.le

theorem decompose {e : MX48.Ax} {d : ℕ} (f : Frame H (oneBox e) d)
    (hl : 2*(MX66.poly H 1200:ℝ) ≤ MX66.speed H) (a b : Four) (X : ℕ) :
    let i := oneBox e
    let F := oneLegs H X e a b
    remainder H X d i F = collect H X d i F off + collect H X d i F correction := by
  intro i F
  unfold remainder collect
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro c hc
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have h0 := f.location.1
  have := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hp : 0 < c ∧ 0 < q := ⟨(mem_filter.mp hc).2.1.pos,by omega⟩
  have : NeZero c := ⟨hp.1.ne'⟩
  have : NeZero q := ⟨hp.2.ne'⟩
  rw [←mul_add,highSum,dif_pos hp]
  congr 1
  have hh := expand (q:=q) (testHigh i X q) (show ∀ t ∈ F, (pn t).Coprime c from aux_cp f.h hl hc)
  apply hh.trans
  rw [adjusted,separate,correction]
  ring

theorem first69 (ls : LS) (sw : SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X d : ℕ} {e : MX48.Ax},
    Frame H (oneBox e) d → H ≤ X → X < 2*H → ∀ a a' : Four,
    ∀ (T : Finset ℕ) (b : ℕ → ℝ), (∀ m ∈ T, (oneBox e).m.n ≤ m ∧ m ≤ 4*(oneBox e).m.n) →
    ∀ {Q : Finset ℕ}, (∀ q ∈ Q, 1 < q) → (∀ q ∈ Q, X.Coprime q) →
    let i := oneBox e
    let C := poly H 1200
    let S := MX48.band Q d
    let F := oneLegs H X e a a'
    (∑ q ∈ S, |row F X q T b|)^2 ≤
      S.card * (∑ m ∈ T, b m^2) * (40*Real.log C) *
        (allowance H i d + (collect H X d i F off + collect H X d i F correction).re) := by
  filter_upwards [bridge69 ls (localAP sw),MX66.poly_range 1200] with H h hl
  intro X d e f hx hu a a' T b hT Q hq hX i C S F
  have ht := h f hx hu a a' T b hT hq hX
  have he : remainder H X d i F = collect H X d i F off + collect H X d i F correction :=
    decompose f hl.2 a a' X
  rw [← he]
  exact ht


end MX71.K1
