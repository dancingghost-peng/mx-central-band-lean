import OneFirst71
open Finset Filter
noncomputable section
namespace MX71.K1
open MX MX66 MX66G MX66J MX70
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 21000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {h : ℤ} {t z : UVJ}
open MX52A
open MX53 (B)
def k_board (f : Frame H (oneBox e) d) (a b : Four) (hx : H ≤ X)
    (hL : 2*(L:ℝ) ≤ speed H) :=
  scene f (actual f X a.j b.j) hx (rad63 H (oneBox e) d L) (bandPrimes X L) (prime63 f hL X)

theorem k_link (f : Frame H (oneBox e) d) (a b : Four) (hx : H ≤ X)
    (hl : 0 < L) (hL : 2*(L:ℝ) ≤ speed H) :
    let s := k_board f a b hx hL
    trunc s (oneLegs H X e a b) = MX70.factor s * MX66G.raw s (onePart H X e a b) := by
  intro s
  apply reorder
  intro c hc t ht p hp j hj
  have hlc : L ≤ c := (mem_Icc.mp (mem_filter.mp (show c ∈ bandPrimes X L from hc)).1).1
  obtain ⟨⟨lp,up⟩,rp,xp⟩ := oneOK a b hp
  obtain ⟨⟨_,uj⟩,bj,rj,_⟩ := bounds (show j ∈ core H X (oneBox e).j a.j b.j from hj)
  have hi : 1 < pk p*j := bj.trans_le (Nat.le_mul_of_pos_left _ ((oneBox e).k.pos.trans_le lp))
  have ht' : pn t ≤ 4*(oneBox e).n.n := (mem_Icc.mp ((MX71.K1.physical f a b t ht).1)).2
  have hj' : pk p*j ≤ 4*(oneBox e).n.n :=
    (Nat.mul_le_mul up.le uj.le).trans (by unfold Shape.n;apply le_of_eq;ring)
  exact ⟨hl.trans_le hlc,fun hr hq h =>
    guard63 hr hlc hl rfl hq ht' hj' f.location.2.1 hi (MX53.rough_prod rp rj) xp h⟩

theorem k_scale (f : Frame H (oneBox e) d) (a b : Four) (hx : H ≤ X)
    (hl : 0 < L) (hL : 2*(L:ℝ) ≤ speed H) {D : ℝ}
    (h : (Real.log H)^600 * ‖MX66G.raw (k_board f a b hx hL) (onePart H X e a b)‖ ≤
        D*((oneBox e).n.n:ℝ)^2) :
    (Real.log H)^600 * ‖trunc (k_board f a b hx hL) (oneLegs H X e a b)‖ ≤
        D*MX69.V (oneBox e) d := by
  have he := k_link f a b hx hl hL
  dsimp only at he
  rw [he,norm_mul,MX70.factor,norm_div,Complex.norm_natCast,Complex.norm_natCast,mul_left_comm]
  unfold MX69.V
  rw [mul_left_comm D]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem k_remainder (f : Frame H (oneBox e) d) (a b : Four) (hx : H ≤ X)
    (hL : 2*(poly H 1200:ℝ) ≤ speed H) (p : Prep H MX52.order) (F : Finset UVJ) :
    let s := k_board f a b hx hL
    ‖MX69.collect H X d (oneBox e) F MX69.off - trunc s F‖ ≤
    s.C.card*((mods s).card*(F.card*(F.card*firstLoss H))) := by
  intro s
  apply fifo s.C
  intro c _
  apply fifo (mods s)
  intro q hq
  rw [show s.Q = Qs d from rfl,←mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (MX50.shape_le (Qs d) q)).trans
  unfold MX69.off
  apply fifo F
  intro t _
  apply fifo F
  intro z _
  split_ifs
  · rw [←trim]
    exact lowTail f p (show q ∈ MX69.modSet X d from hq) _
  simp only [sub_self,norm_zero]
  unfold firstLoss; positivity

theorem k_pcard (f : Frame H (oneBox e) d) (a b : Four) :
    (oneLegs H X e a b).card ≤ H := by
  rw [oneLegs,card_product]
  have ht : (oneBox e).n.n ≤ H := (Nat.le_mul_of_pos_left _ (oneBox e).m.pos).trans f.vol
  exact (Nat.mul_le_mul (oneSize ..) (coreSize ..)).trans ht

theorem k_tail (f : Frame H (oneBox e) d) (a b : Four) (hx : H ≤ X)
    (hl₀ : 0 < poly H 1200) (hL : 2*(poly H 1200:ℝ) ≤ speed H) (p : Prep H MX52.order) :
    let F := oneLegs H X e a b
    let s := k_board f a b hx hL
    ‖MX69.collect H X d (oneBox e) F MX69.off - trunc s F‖ ≤ 1 := by
  intro F s
  have hp := zero_lt_one.trans f.h
  have hl : 0 ≤ firstLoss H := by unfold firstLoss;positivity
  have hc : s.C.card ≤ H := cardC hl₀ f.h.le hL
  have hq : (mods s).card ≤ 5*H := by
    have ht : (mods s).card ≤ 5*s.Q.n :=
      (card_filter_le ..).trans (by rw [MX48.Scale.span,Nat.card_Icc]; have := s.hQ;omega)
    exact ht.trans (Nat.mul_le_mul_left 5 (qtop f))
  have hf : F.card ≤ H := k_pcard f a b
  apply (k_remainder f a b hx hL p F).trans
  apply le_trans (b:=(H:ℝ)*((5*(H:ℝ))*(H*(H*firstLoss H))))
  · change (s.C.card:ℝ)*((mods s).card*(F.card*(F.card*firstLoss H))) ≤ _
    have hq' : ((mods s).card:ℝ) ≤ 5*H := by exact_mod_cast hq
    gcongr
  rw [firstLoss,Real.rpow_neg hp.le,show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hh : (4:ℝ) ≤ H := by exact_mod_cast f.big
  have h : (5:ℝ) ≤ (H:ℝ)^36 := (show (5:ℝ) ≤ 4^36 by norm_num).trans (by gcongr)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (H:ℝ)^4)]

theorem k_diag70 (f : Frame H (oneBox e) d) (a b : Four)
    (divs : MX50.Divs H) (budget : Save H) (hu : X < 2*H) :
    Real.log H^600*‖MX69.collect H X d (oneBox e) (oneLegs H X e a b) diagonal‖ ≤
      MX69.V (oneBox e) d := by
  let i := oneBox e
  let F := oneLegs H X e a b
  have hc : F.card ≤ i.n.n := by
    unfold F oneLegs
    rw [card_product]
    exact Nat.mul_le_mul (oneSize ..) (coreSize ..)
  have hn : ∀ t ∈ F, 1 < pn t ∧ (pn t).Coprime X := by
    intro t ht
    obtain ⟨hp,hj⟩ := mem_product.mp ht
    obtain ⟨⟨lp,_⟩,_,xp⟩ := oneOK a b hp
    obtain ⟨_,bj,_,xj⟩ := bounds hj
    exact ⟨bj.trans_le (Nat.le_mul_of_pos_left _ (i.k.pos.trans_le lp)),xp.mul_left xj⟩
  have ht := one_aux f divs hu (MX71.K1.physical f a b) hc hn
  have hg : 0 ≤ MX50.T H := by unfold MX50.T; positivity
  apply le_trans _ (scalar f budget)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [MX69.collect]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (MX69.aux_count H X) (by positivity))
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ _ => ht

theorem k_total (f : Frame H (oneBox e) d) (a b : Four) (hx : H ≤ X)
    (hl : 0 < poly H 1200) (hL : 2*(poly H 1200:ℝ) ≤ speed H) (p : MX52A.Prep H MX52.order)
    (ht : Real.log H^600 ≤ (H:ℝ)^(53/100:ℝ)) {D : ℝ}
    (h : (Real.log H)^600 * ‖MX66G.raw (k_board f a b hx hL) (onePart H X e a b)‖ ≤
        D*((oneBox e).n.n:ℝ)^2) :
    Real.log H^600 * ‖MX69.collect H X d (oneBox e) (oneLegs H X e a b) MX69.off‖ ≤
      (D+1)*MX69.V (oneBox e) d := by
  have h1 := k_tail f a b hx hl hL p
  dsimp only at h1
  have h2 := k_scale f a b hx hl hL h
  have h3 := (norm_le_norm_sub_add _ _).trans (add_le_add_left h1 _)
  rw [add_mul,one_mul,add_comm (D*_)]
  apply (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Real.log H^600)).trans
  rw [mul_add,mul_one]
  exact add_le_add (ht.trans (volume f)) h2

theorem k_off70 (base : Foundations43) (arith : Arithmetic47) (ref68 : References42) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Single H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (a b : Four),
      Nonempty (Frame H (oneBox e) d) ∧
      Real.log H^600 * ‖MX69.collect H X d (oneBox e) (oneLegs H X e a b) MX69.off‖ ≤
        D*MX69.V (oneBox e) d := by
  obtain ⟨D,hd,h⟩ := MX71.logOne71 base arith ref68 B
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [h, MX52A.prep (le_refl MX52.order),
    grow (by norm_num : (0:ℝ) < 53/100) 1 600] with H h p hg
  intro e Q d X w hM hq hd hx hu a b
  rw [one_mul, Real.rpow_zero,mul_one] at hg
  obtain ⟨hl,hL,h⟩ := h
  obtain ⟨⟨f⟩,h⟩ := h w hM hq hd hx hu a b
  exact ⟨⟨f⟩,k_total f a b hx hl hL p hg (h f)⟩

end MX71.K1
