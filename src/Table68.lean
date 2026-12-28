import Paid68
import Full59

-- Adapted from Plane59
section
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open MX49
structure BoxP68 (H : ℕ) (δ : ℝ) where
  N : ℕ
  B : ℕ
  W : ℕ
  P : ℕ
  A : ℕ
  K : MX48.Scale
  Z : ℝ
  F : ℝ
  L : ℝ
  η : ℝ
  sg : ℤ
  D : Finset ℕ
  S : Finset ℕ
  C : Finset ℕ
  a : ℕ
  b : ℕ
  j : ℕ
  U : ℕ
  z : ℕ
  E : Finset Pair
  projected : ∀ (f : Pair → ℂ) (u : ℕ → ℂ) (w : Plane),
    (∀ x ∈ E, ‖f x‖ ≤ 1) → (∀ l ∈ S, ‖u l‖ ≤ 1) →
    ‖auxSum W B A sg D S (MX58.project a b j U E f) u (modulate (phi K P) (w 0))‖ ≤
    freeCost w*(H:ℝ)^δ*Real.sqrt B*ram A*(1+(((center58 A Z F K P B)^2)⁻¹)^(7/64:ℝ))*
      Real.sqrt ((1+Z/P)*detBill D b j U z*((1+F/N)*S.card))
  size : Size N B W P A D S Z F L η
  cost : L ≤ (H:ℝ)^(δ/100)
  low : ((center58 A Z F K P B)^2)⁻¹ ≤ (H:ℝ)^16
  high : 80*π*center58 A Z F K P B ≤ slack δ H
  sign : sg=1 ∨ sg= -1
  pl : Plane58 a b j U z E D
  out : ∀ c ∉ C, 0 < c → W ∣ c → (phi K P).f (log c) = 0

variable {H : ℕ} {δ : ℝ}
def BoxP68.val (r : BoxP68 H δ) (u : ℕ → ℂ) (G : Pair → ℕ → ℕ → ℂ) :=
  integralBox r.W r.B r.A r.a r.b r.j r.U r.sg r.E r.S r.C u (phi r.K r.P) G

def BoxP68.price (r : BoxP68 H δ) :=
  let ξ := center58 r.A r.Z r.F r.K r.P r.B
  (4^208*lineMass mother 208*9216)*(H:ℝ)^δ*Real.sqrt r.B*ram r.A*
    (1+((ξ^2)⁻¹)^(7/64:ℝ))*
    Real.sqrt ((1+r.Z/r.P)*detBill r.D r.b r.j r.U r.z*((1+r.F/r.N)*r.S.card))

theorem plane_boundP68 (_hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ (r : BoxP68 H δ) (u : ℕ → ℂ) (G : Chart) {J : ℝ},
      0 < J → (∀ x ∈ r.E, sobCost (G x) 211 ≤ J) → (∀ l ∈ r.S, ‖u l‖ ≤ 1) →
      ‖r.val u (evalAt G)‖ ≤ (J * ∫ w : Plane, snow w)*r.price := by
  filter_upwards with H
  intro r u G J hJ he hu
  rw [BoxP68.val,separate r.pl G u _ hJ r.out,← (param_mass J 208).2,←integral_mul_const]
  apply norm_integral_le_of_norm_le ((param_mass J 208).1.mul_const r.price)
  filter_upwards with w
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos
    (show 0 < MX19.allowance J 208 w by unfold MX19.allowance;positivity)]
  have h := r.projected (coef G J w)
    (rightTwist u (w 1)) w (fun x hx => coef_le G x hJ (he x hx) w)
    (fun l hl => by simpa only [rightTwist,norm_mul,norm_star,osc_norm,mul_one] using hu l hl)
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ MX19.allowance J 208 w by unfold MX19.allowance;positivity)).trans
  apply le_of_eq
  unfold freeCost BoxP68.price
  dsimp only
  ring

end MX59
end
end

-- Adapted from Integral59
section
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open MX49
variable {H : ℕ} {δ Y L : ℝ}

variable (r : BoxP68 H δ)
def BoxP68.scale (r : BoxP68 H δ) := (r.K.n:ℝ)*r.P
theorem BoxP68.sp (r : BoxP68 H δ) : 0 < r.scale := by
  have := r.K.pos
  have := r.size.toLevel.pp
  unfold BoxP68.scale; positivity

def BoxP68.transformed (r : BoxP68 H δ) (neg : Bool) (p : Pair → Ax) (Y : ℝ)
    (x : Pair) (l c : ℕ) :=
  𝓕 (orientTest neg ((p x).test (c/r.scale))).f (Y*l/c)
def BoxP68.reflect (r : BoxP68 H δ) (neg : Bool) (p : Pair → Ax) (Y t : ℝ)
    (x : Pair) (l c : ℕ) :=
  reflection neg (p x) (c/r.scale) t (Y*l/c)

theorem invertP68 (neg : Bool) (p : Pair → Ax) (u : ℕ → ℂ) (Y : ℝ) :
    r.val u (r.transformed neg p Y) =
    ∫ t in Set.Icc (0:ℝ) 5, r.val u (r.reflect neg p Y t) := by
  let g := fun x l c => entry r.W r.B r.A r.sg u (phi r.K r.P) (label r.a r.b r.j r.U x) l c
  have hi (x : Pair) (l c : ℕ) := ((integrable_ref neg (p x) (c/r.scale)
    ((Y:ℝ)*l/c)).const_mul (g x l c)).integrableOn (s:=Set.Icc (0:ℝ) 5)
  unfold BoxP68.val integralBox BoxP68.reflect
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun l _ =>
    integrable_finsetSum _ (fun c _ => hi x l c)))]
  apply sum_congr rfl
  intro x _
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun c _ => hi x l c))]
  apply sum_congr rfl
  intro l _
  rw [integral_finsetSum _ (fun c _ => hi x l c)]
  apply sum_congr rfl
  intro c _
  rw [BoxP68.transformed,reflect_eq,integral_const_mul]

theorem sample_eqP68 (neg : Bool) (p : Pair → Ax) (u : ℕ → ℂ) (Y t : ℝ) (hl : 0 < L) :
    r.val u (r.reflect neg p Y t) =
    r.val u (evalAt (fun x => Sheet59.chart (p x) t r.F r.scale Y L neg)) := by
  unfold BoxP68.val integralBox
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro l h
  apply sum_congr rfl
  intro c _
  by_cases hc : 0 < c ∧ r.W ∣ c
  · by_cases hp : (phi r.K r.P).f (log c) = 0
    · simp [entry,hc,hp]
    have hf := r.size.right.1
    have hh := r.size.right.2 l h
    rw [evalAt,Sheet59.evaluate (p x) t Y neg hl (by exact_mod_cast hc.1 : (0:ℝ) < c) r.sp
      (hf.trans hh.1 : (0:ℝ) < l) hf
      (phi_bounds _ _ hc.1 r.size.toLevel.pp hp) ⟨by linarith [hh.1],hh.2⟩]
    rfl
  simp [entry,hc]

end MX59
end
end

-- Adapted from Real59
section
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open MX49
variable {H : ℕ} {δ Y L : ℝ}

theorem real_boxP68 (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ (r : BoxP68 H δ) (neg : Bool)
      (p : Pair → Ax) (u : ℕ → ℂ) {L Y : ℝ},
      1 ≤ L → 0 < Y → Y*r.F/r.scale ≤ L →
      (∀ x ∈ r.E, (p x).Small L) → (∀ l ∈ r.S, ‖u l‖ ≤ 1) →
      ‖r.val u (r.transformed neg p Y)‖ ≤ C*L^211*r.price := by
  obtain ⟨C,hc,he⟩ := Sheet59.fixed.sob_bound 211
  have hc' := zero_lt_one.trans_le hc
  have hn : 0 ≤ ∫ w : Plane, snow w := integral_nonneg (fun _ => by unfold snow;positivity)
  refine ⟨5*C*(∫ w : Plane, snow w),by positivity,?_⟩
  filter_upwards [plane_boundP68 hd] with H ha
  intro r neg p u L Y hl hy hf hp hu
  have hl' := zero_lt_one.trans_le hl
  rw [invertP68]
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 5) :
      ‖r.val u (r.reflect neg p Y t)‖ ≤ (C*L^211*(∫ w : Plane, snow w))*r.price := by
    rw [sample_eqP68 r neg p u Y t hl']
    exact ha r u _ (by positivity) (fun x hx => he _ hl _
      (Sheet59.sample neg (hp x hx) ht r.size.right.1 r.sp hy hf)) hu
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top h).trans
  rw [Real.volume_real_Icc,sub_zero,max_eq_left (by norm_num)]
  exact le_of_eq (by ring)

end MX59
end
end

-- Adapted from Modes59
section
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open MX49
variable {H : ℕ} {δ Y L : ℝ}

variable (r : BoxP68 H δ)
def BoxP68.num (r : BoxP68 H δ) (x : Pair) (c : ℕ) :=
  r.sg * ((r.A * label r.a r.b r.j r.U x : ℕ):ℤ) * Nat.gcdA r.B c

/-- Nonzero frequency portion after the first Möbius expansion.
Each summand uses the literal Poisson frequency, including the translation. -/
def BoxP68.modes (r : BoxP68 H δ) (neg : Bool) (p : Pair → Ax) (Y σ : ℝ) (u : ℤ) :=
  ∑ x ∈ r.E, ∑ l ∈ r.S, ∑ c ∈ r.C,
    if 0 < c ∧ r.W ∣ c ∧ c.Coprime r.B then
      (phi r.K r.P).f (log c) * MX49.orient neg
        (freq ((p x).test (c/r.scale)) Y σ (c/r.P) r.P u
          (direction neg (r.num x c)) (direction neg l))
    else 0

theorem match_modesP68 (neg : Bool) (p : Pair → Ax) (hy : 0 < Y) (σ : ℝ) (u : ℤ) :
    r.modes neg p Y σ u = (Y:ℂ) * r.val (col r.P σ u) (r.transformed neg p Y) := by
  unfold BoxP68.modes BoxP68.val integralBox
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro c _
  unfold entry
  by_cases h : 0 < c ∧ r.W ∣ c
  · by_cases hb : c.Coprime r.B
    · have hd := r.size.base.trans h.2
      have he := Nat.div_mul_cancel hd
      have hp := r.size.toLevel.pp
      have hk : 0 < c/r.P := Nat.div_pos (Nat.le_of_dvd h.1 hd) hp
      rw [if_pos ⟨h.1,h.2,hb⟩,if_pos h,if_pos hb,opposite_freq _ _ hk hp hy,
        freq,he,col,star_star,BoxP68.transformed,kreis,BoxP68.num,Int.cast_natCast]
      ring
    simp [h.1,h.2,hb]
  · simp only [←and_assoc,h,false_and,ite_false,zero_mul,mul_zero]

end MX59
end
end

-- Adapted from Block59
section
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open MX49
variable {H : ℕ} {δ Y L : ℝ}

structure BlockP68 (H : ℕ) (δ : ℝ) where
  r : BoxP68 H δ
  neg : Bool
  p : Pair → Ax
  Y : ℝ
  σ : ℝ
  u : ℤ
  L : ℝ
  low : 1 ≤ L
  pos : 0 < Y
  freq : Y*r.F/r.scale ≤ L
  jet : ∀ x ∈ r.E, (p x).Small L

def BlockP68.value (d : BlockP68 H δ) := d.r.modes d.neg d.p d.Y d.σ d.u
def BlockP68.charge (d : BlockP68 H δ) := d.Y*d.L^211*d.r.price

theorem block_boundP68 (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ d : BlockP68 H δ, ‖d.value‖ ≤ C*d.charge := by
  obtain ⟨C,hc,h⟩ := real_boxP68 hd
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with H h
  intro d
  have he := h d.r d.neg d.p (col d.r.P d.σ d.u) d.low d.pos d.freq d.jet
    (fun l _ => (col_one ..).le)
  rw [BlockP68.value,match_modesP68 _ _ _ d.pos,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos d.pos]
  exact (mul_le_mul_of_nonneg_left he d.pos.le).trans (le_of_eq (by unfold BlockP68.charge;ring))

theorem all_binsP68 (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ (I : Finset ℕ)
       (d : ℕ → BlockP68 H δ) (w : ℕ → ℂ),
       ‖∑ i ∈ I, w i*(d i).value‖ ≤ C*∑ i ∈ I, ‖w i‖*(d i).charge := by
  obtain ⟨C,hc,h⟩ := block_boundP68 hd
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with H h
  intro I d w
  rw [mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

end MX59
end
end

-- Adapted from Cost59
section
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
variable {H : ℕ} {δ T J g Q U X Z Z₀ F Y G A B C L α : ℝ}

structure BoundsP68 {H : ℕ} {δ : ℝ} (d : BlockP68 H δ) (T J K Q g : ℝ) : Prop where
  ht : 1 ≤ T
  hj : 0 < J
  hk : 0 < K
  hq : 0 < Q
  hg : 1 ≤ g
  small : d.L^211 ≤ T
  hB : (d.r.B:ℝ) ≤ T
  hZ : 1+d.r.Z/d.r.P ≤ T
  hY : d.Y ≤ T*Q
  hK : d.r.scale/d.r.N ≤ Q
  hP : d.r.scale*g ≤ T*K*J^2
  hu : 1 ≤ (d.r.U:ℝ)
  hz : (d.r.z:ℝ) ≤ 4*d.r.Z
  hbase : J ≤ (d.r.j:ℝ)*g
  hleft : g ≤ T*J
  hright : (d.r.U:ℝ)^2 ≤ T*J
  hbox : d.r.Z ≤ T*(d.r.U*J/g)
  hA : (d.r.A:ℝ) ≤ T*H
  hcY : d.r.scale*d.r.B*d.Y ≤ T^3*H*(d.r.U*J/g)

theorem price59P68 {d : BlockP68 H δ} {K : ℝ} (hh : 0 < H)
    (r : BoundsP68 d T J K Q g) : d.charge ≤ mainRate H δ T J K Q d.r.U := by
  have hp := d.r.size.toLevel.pp
  have hb := d.r.size.toLevel.bp
  have hn := d.r.size.hn
  have ha := d.r.size.ha
  have hs := d.r.size.left
  have hJ := r.hj
  have hQ := r.hq
  have hK := r.hk
  have hg := zero_lt_one.trans_le r.hg
  have hu := zero_lt_one.trans_le r.hu
  have ht := zero_lt_one.trans_le r.ht
  have hw := zero_lt_one.trans_le d.low
  have hv := d.freq.trans ((le_self_pow₀ d.low (by decide : (211:ℕ) ≠ 0)).trans r.small)
  have bd := bills hs (rfl : (d.r.U:ℝ) = d.r.U) r.hu r.hj r.hg r.ht r.hz
    (Nat.pos_of_mul_pos_right d.r.pl.pos) r.hbase rfl r.hleft r.hright
  have he := combined r.ht (by exact_mod_cast hb : (0:ℝ) < d.r.B)
    (by exact_mod_cast ha : (0:ℝ) < d.r.A) (by exact_mod_cast hh : (0:ℝ) < H)
    (by exact_mod_cast hp : (0:ℝ) < d.r.P) hs.1 d.r.sp
    (by exact_mod_cast hn : (0:ℝ) < d.r.N) d.r.size.right.1 d.pos hg
    (by unfold detBill lineR; positivity : 0 ≤ detBill d.r.D d.r.b d.r.j d.r.U d.r.z)
    (Nat.cast_nonneg d.r.S.card) r.hj r.hk r.hq hv (band_card d.r.size.right)
    r.hB r.hZ r.hY r.hK r.hP (by positivity : 0 < (d.r.U:ℝ)*J/g)
    r.hu ((div_le_self (by positivity) r.hg)) r.hbox r.hA r.hcY bd.1 bd.2
  have h₀ := c_nn
  have hle := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ constant59*(H:ℝ)^δ*d.L^211)
  apply le_trans _ (hle.trans _)
  · apply le_of_eq
    unfold BlockP68.charge BoxP68.price center58 MX58.base BoxP68.scale ram constant59
    dsimp only
    ring
  · unfold mainRate
    have := r.small
    gcongr

end MX59
end
end

-- Adapted from Table59
section
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
variable {H : ℕ} {Q K f z : ℝ}

structure GridP68 (H : ℕ) (Q K f z : ℝ) where
  I : Finset ℕ
  d : ℕ → BlockP68 H eps
  w : ℕ → ℂ
  g : ℕ → ℝ
  hp : 0 < Q
  hk : 0 < K
  axis : Q*K=(H:ℝ)^(1+f-z)
  room : Range59 f z
  count : (I.card:ℝ) ≤ (H:ℝ)^eps*((H:ℝ)^z)^2
  coeff : ∀ i ∈ I, ‖w i‖ ≤ 1
  small : ∀ i ∈ I, ((d i).r.U:ℝ) ≤ (H:ℝ)^eps*(H:ℝ)^f
  lengths : ∀ i ∈ I, BoundsP68 (d i) ((H:ℝ)^eps) ((H:ℝ)^z) K Q (g i)

def GridP68.total (g : GridP68 H Q K f z) := ∑ i ∈ g.I, g.w i*(g.d i).value

theorem table59P68 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ {Q K f z : ℝ} (g : GridP68 H Q K f z),
      ‖g.total‖ ≤ C*(H:ℝ)^(-save)*reference Q K ((H:ℝ)^z) := by
  obtain ⟨C,hc,ha⟩ := block_boundP68 (by unfold eps;norm_num : 0 < eps)
  have hm := c_nn
  refine ⟨C*72*constant59,by positivity,?_⟩
  filter_upwards [ha,eventually_ge_atTop (1:ℕ)] with H h hH
  intro Q K f z g
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hp := zero_lt_one.trans_le hh
  have hk := g.hk
  have hq := g.hp
  let R := mainRate H eps ((H:ℝ)^eps) ((H:ℝ)^z) K Q ((H:ℝ)^eps*(H:ℝ)^f)
  have hr : 0 ≤ R := by unfold R mainRate; positivity
  have hb (i : ℕ) (hi : i ∈ g.I) : ‖g.w i*(g.d i).value‖ ≤ C*R := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (g.coeff _ hi)).trans
    apply (h _).trans
    apply mul_le_mul_of_nonneg_left _ hc
    apply (price59P68 hH (g.lengths i hi)).trans
    have := g.small i hi
    unfold R mainRate
    gcongr
  unfold GridP68.total
  apply (norm_sum_le ..).trans
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right g.count hr).trans (normalize hh g.room hk hq g.axis)) hc).trans
  exact le_of_eq (by ring)

end MX59
end
end

-- Adapted from Signed59
section
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
variable {H : ℕ} {Q K f z : ℝ}
def GridP68.signed (g : GridP68 H Q K f z) := ∑ i ∈ g.I, g.w i*MX49.orient (g.d i).neg (g.d i).value

theorem signed59P68 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ {Q K f z : ℝ} (g : GridP68 H Q K f z),
      ‖g.signed‖ ≤ C*(H:ℝ)^(-save)*reference Q K ((H:ℝ)^z) := by
  obtain ⟨C,hc,ha⟩ := block_boundP68 (by unfold eps;norm_num : 0 < eps)
  have hm := c_nn
  refine ⟨C*72*constant59,by positivity,?_⟩
  filter_upwards [ha,eventually_ge_atTop (1:ℕ)] with H h hH
  intro Q K f z g
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hp := zero_lt_one.trans_le hh
  have hk := g.hk
  have hq := g.hp
  let R := mainRate H eps ((H:ℝ)^eps) ((H:ℝ)^z) K Q ((H:ℝ)^eps*(H:ℝ)^f)
  have hr : 0 ≤ R := by unfold R mainRate; positivity
  have hb (i : ℕ) (hi : i ∈ g.I) : ‖g.w i*MX49.orient (g.d i).neg (g.d i).value‖ ≤ C*R := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (g.coeff _ hi)).trans
    have e (n : Bool) (v : ℂ) : ‖MX49.orient n v‖ = ‖v‖ := by cases n <;> simp [MX49.orient]
    rw [e]
    apply (h _).trans
    apply mul_le_mul_of_nonneg_left _ hc
    apply (price59P68 hH (g.lengths i hi)).trans
    have := g.small i hi
    unfold R mainRate
    gcongr
  unfold GridP68.signed
  apply (norm_sum_le ..).trans
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right g.count hr).trans (normalize hh g.room hk hq g.axis)) hc).trans
  exact le_of_eq (by ring)

end MX59
end
end

-- Adapted from Bridge59
section
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
variable {H : ℕ} {Q K f z : ℝ}
open MX49

def BlockP68.cells (d : BlockP68 H eps) :=
  d.r.E ×ˢ (d.r.S ×ˢ d.r.C.filter (fun c => 0 < c ∧ d.r.W ∣ c ∧ c.Coprime d.r.B))

def GridP68.cells (g : GridP68 H Q K f z) := g.I.sigma fun i => (g.d i).cells
def GridP68.atCell (g : GridP68 H Q K f z) (s : Index) : ℂ :=
  let d := g.d s.1
  let c := s.2.2.2
  g.w s.1 * (phi d.r.K d.r.P).f (log c) *
    freq ((d.p s.2.1).test (c/d.r.scale)) d.Y d.σ (c/d.r.P) d.r.P d.u
      (direction d.neg (d.r.num s.2.1 c)) (direction d.neg s.2.2.1)

theorem on_cellsP68 (g : GridP68 H Q K f z) :
    (∑ s ∈ g.cells, g.atCell s) = g.signed := by
  unfold GridP68.cells GridP68.signed
  rw [Finset.sum_sigma]
  apply sum_congr rfl
  intro i _
  unfold BlockP68.cells BlockP68.value BoxP68.modes
  rw [sum_product]
  simp only [sum_product,sum_filter]
  have hp (c : ℕ) : star ((phi (g.d i).r.K (g.d i).r.P).f (log c)) =
      (phi (g.d i).r.K (g.d i).r.P).f (log c) := by
    change star ((one.bump _ : ℝ):ℂ) = ((one.bump _:ℝ):ℂ)
    simp
  unfold GridP68.atCell
  cases h : (g.d i).neg <;>
    simp only [h,MX49.orient,Bool.false_eq_true,ite_false,ite_true,star_sum,apply_ite (star : ℂ → ℂ),
      star_zero,star_mul,star_star,hp,mul_sum,mul_ite,mul_zero,mul_assoc]
  all_goals
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro c _
    split <;> ring

end MX59
end
end

-- Adapted from Sieve59
section
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open MX49
variable {H : ℕ} {Q K f z : ℝ}

def GridP68.payload (g : GridP68 H Q K f z) (s : Index) :=
  let d := g.d s.1
  let c := s.2.2.2
  (d.r.K, d.r.P, c, d.p s.2.1, d.Y, d.σ, d.u, direction d.neg (d.r.num s.2.1 c),
    direction d.neg s.2.2.1)

theorem eval_payloadP68 (g : GridP68 H Q K f z) (s : Index) :
    g.atCell s = g.w s.1 * unpack (g.payload s) := by
  simp only [GridP68.atCell,GridP68.payload,unpack,BoxP68.scale,mul_assoc]

structure SieveP68 (g : GridP68 H Q K f z) where
  omitSet : Finset Index
  sub : omitSet ⊆ g.cells
  reps : Finset Index
  primes : Index → Finset ℕ
  hit : ∀ i ∈ reps, (primes i).Nonempty
  decode : Index → Σ _ : Index, Finset ℕ
  bij : Set.BijOn decode ↑omitSet ↑(reps.sigma fun i => (primes i).powerset)
  same : ∀ i ∈ omitSet, g.payload i = g.payload (decode i).1
  signs : ∀ i ∈ omitSet, g.w i.1 = (-1:ℂ)^(decode i).2.card*g.w (decode i).1.1

theorem remove_extraP68 (g : GridP68 H Q K f z) (e : SieveP68 g) :
    (∑ s ∈ g.cells \ e.omitSet, g.atCell s) = g.signed := by
  have he : ∑ s ∈ e.omitSet, g.atCell s = 0 := by
    apply Eq.trans (b:=∑ t ∈ e.reps.sigma (fun i => (e.primes i).powerset),
      (-1:ℂ)^t.2.card * g.atCell t.1)
    · apply sum_bij (fun s _ => e.decode s)
      · exact fun _ hs => e.bij.1 hs
      · intro i hi j hj h
        exact e.bij.2.1 hi hj h
      · intro y hy
        obtain ⟨x,hx,h⟩ := e.bij.2.2 hy
        exact ⟨x,hx,h⟩
      intro s hs
      rw [eval_payloadP68,eval_payloadP68,e.same s hs,e.signs s hs,mul_assoc]
    rw [Finset.sum_sigma]
    apply sum_eq_zero
    intro i hi
    change ∑ t ∈ (e.primes i).powerset, (-1:ℂ)^t.card*g.atCell i = 0
    rw [←sum_mul,cancel_prime _ (e.hit i hi), zero_mul]
  rw [←on_cellsP68,←sum_sdiff e.sub, he, add_zero]

end MX59
end
end

-- Adapted from End59
section
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open MX49
variable {H : ℕ} {Q K f z : ℝ}

structure LayoutP68 (g : GridP68 H Q K f z) (t : Rows H) where
  sieve : SieveP68 g
  index : Index → ℕ
  toSlot : Set.BijOn (fun s : Index =>
    (⟨index s, direction (g.d s.1).neg s.2.2.1⟩ : Slot)) ↑(g.cells \ sieve.omitSet) ↑t.slots
  localData : ∀ s ∈ g.cells \ sieve.omitSet,
    let d := g.d s.1
    let c := s.2.2.2
    let v := t.v (index s)
    v.k = c/d.r.P ∧ v.P = d.r.P ∧ v.B = d.r.B ∧ v.Y = d.Y ∧
    v.σ = d.σ ∧ v.u = d.u ∧ v.p = d.p s.2.1 ∧ v.y = c/d.r.scale ∧
    -v.A*v.D = direction d.neg (d.r.sg*((d.r.A*label d.r.a d.r.b d.r.j d.r.U s.2.1:ℕ):ℤ)) ∧
    t.w (index s) = g.w s.1*(phi d.r.K d.r.P).f (log c)

theorem layout_eqP68 (g : GridP68 H Q K f z) (t : Rows H) (e : LayoutP68 g t) :
    g.signed = ∑ i ∈ t.I, t.w i*∑ l ∈ (t.v i).J.erase 0, (t.v i).dual l := by
  rw [←remove_extraP68 g e.sieve]
  let f := fun s : Index => (⟨e.index s, direction (g.d s.1).neg s.2.2.1⟩ : Slot)
  apply Eq.trans (b:=∑ s ∈ t.slots, t.w s.1*(t.v s.1).dual s.2)
  · apply sum_bij (fun s _ => f s)
    · exact fun _ hs => e.toSlot.1 hs
    · intro i hi j hj h
      exact e.toSlot.2.1 hi hj h
    · intro y hy
      obtain ⟨x,hx,h⟩ := e.toSlot.2.2 hy
      exact ⟨x,hx,h⟩
    intro s hs
    obtain ⟨hk,hp,hb,hY,hσ,hu,ha,hy,hn,hw⟩ := e.localData s hs
    have hc := (mem_filter.mp (mem_product.mp (mem_product.mp (mem_sigma.mp (Finset.mem_sdiff.mp hs).1).2).2).2).2.2.1
    have hd := (g.d s.1).r.size.base.trans hc
    dsimp only [GridP68.atCell,f,Row.dual]
    rw [hk,hp,hb,hY,hσ,hu,ha,hy,hn,hw,Nat.div_mul_cancel hd,BoxP68.num]
    cases (g.d s.1).neg <;> simp [direction]
  · rw [Rows.slots,Finset.sum_sigma]
    simp only [mul_sum]

theorem end59P68 :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop, ∀ {Q K f z : ℝ}
      (g : GridP68 H Q K f z) (t : Rows H), LayoutP68 g t →
      ‖t.nonzero‖ ≤ C*(H:ℝ)^(-save)*reference Q K ((H:ℝ)^z) + D/(H:ℝ)^32 := by
  obtain ⟨C,hc,h⟩ := signed59P68
  obtain ⟨D,hd,h'⟩ := table_tail
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with H hh hH
  intro Q K f z g t l
  have he : t.nonzero = g.signed + ∑ i ∈ t.I, t.w i*(t.v i).error := by
    rw [Rows.nonzero,layout_eqP68 g t l,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [Row.error,←sum_erase_add _ _ (t.center i hi)]
    ring
  rw [he]
  exact (norm_add_le ..).trans (add_le_add (hh g)
    (h' (by exact_mod_cast hH : 1 ≤ (H:ℝ)) t.I t.v t.w t.card t.weight))

end MX59
end
end

-- Adapted from Full59
section
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
variable {H : ℕ} {Q K f z : ℝ}

theorem full59P68 :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop, ∀ {Q K f z : ℝ}
      (g : GridP68 H Q K f z) (t : Rows H), LayoutP68 g t → Columns t Q K f z →
      ‖t.full‖ ≤ C*(H:ℝ)^(-save)*reference Q K ((H:ℝ)^z) + D/(H:ℝ)^32 := by
  obtain ⟨C,D,hc,hd,h⟩ := end59P68
  obtain ⟨B,hb,h'⟩ := center59
  refine ⟨C+B,D,by positivity,hd,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with H hh hH
  intro Q K f z g t l e
  have he : t.full = t.nonzero + t.centerSum := by
    rw [Rows.full,Rows.nonzero,Rows.centerSum,←sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  rw [he]
  apply (norm_add_le ..).trans
  apply (add_le_add (hh g t l) (h' (by exact_mod_cast hH : 1 ≤ (H:ℝ)) t g.hp e)).trans
  exact le_of_eq (by ring)

end MX59
end
end
