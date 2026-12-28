import Strip57
import Scales57
open Finset Filter
noncomputable section
namespace MX57
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec MX19.Bands23 MX19.Track23 MX49.Tile
variable {H i d X j v R U n W D : ℕ} {r : ℤ} {e : ℤ × ℕ}

variable (a : Tile H i X R U j v r e) {m : ℕ} {b : ℝ}
include a in
theorem fit57 (p : Scales57 H i X d U j v n r b) (h : ready H) (hm : m ≤ n) :
    let Z := (2:ℝ)^e.2
    let Y := (2:ℝ)^m
    let c := C H i j v
    Fit (mask (MX49.center X Z Y c)) H (δ/3) 400 ((c^2/X)/(Z*Y)) := by
  intro Z Y c
  have hx := p.hx
  have hc : 0 < c := a.cpos
  have hz : 0 < Z := by unfold Z; positivity
  have hy : 0 < Y := by unfold Y; positivity
  apply fit_real (by unfold MX49.center; positivity)
  · rw [MX49.center,div_pow,sq_sqrt (by positivity)]
    field_simp
  · exact (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (one_le_pow₀ (by norm_num)))).trans p.mass
  · have hj := a.Jpos
    have hm' := (M H i).pos
    have hk := (K H i).pos
    have hq := (Qs d).pos
    have hp : 0 < j*v := by have := a.positive; omega
    exact actual_max (M:=(M H i).n) (K:=(K H i).n) (J:=J H i) (P:=(j*v:ℕ))
      (Q:=(Qs d).n) p.hh h (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) hy hz p.hX (MX57.scale_table p.hi) p.first
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)
        (Nat.cast_nonneg _)).trans p.second) a.capR (by exact_mod_cast a.Jbound)

def locate57 (p : Scales57 H i X d U j v n r b) (s : ℕ)
    {l u : ℕ} (hl : l ∈ dets U j v e) (hu : u ∈ shells (duals n) m) :
    Localisation (s*(j*v)) (X*l) u (phi (K H i) (j*v))
      (cutoff (MX49.center X (2^e.2) (2^m) (C H i j v))) := by
  obtain ⟨ht,ha,hb,_⟩ := a.bounds hl
  obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp hu
  have hx := p.hx
  have hy : 0 < u := (mem_Icc.mp hm).1
  have hp : 0 < j*v := by have := a.positive; omega
  have h₃ : (2:ℝ)^e.2 ≤ l := by exact_mod_cast ha
  have h₄ : (l:ℝ) ≤ 2*2^e.2 := by exact_mod_cast hb.le
  have hc := a.cpos
  apply localize (by positivity) hy _ _ hp _ (by unfold MX49.center; positivity)
  all_goals
    rw [MX49.center,show ((K H i).n:ℝ)*(j*v:ℕ) = C H i j v from rfl,div_mul_cancel₀ _ hc.ne',
      Nat.cast_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  · have hg := mul_le_mul_of_nonneg_left (mul_le_mul h₃ (show (2:ℝ)^m ≤ 2*u by linarith)
      (by positivity) (by positivity)) (Nat.cast_nonneg X : (0:ℝ) ≤ X)
    linarith [show (0:ℝ) ≤ X*l*u by positivity]
  · have hg := mul_le_mul_of_nonneg_left (mul_le_mul h₄ h₂.le (by positivity) (by positivity))
      (Nat.cast_nonneg X : (0:ℝ) ≤ X)
    linarith
include a in
theorem geo57 (p : Scales57 H i X d U j v n r b) (A : Bands23) (hm : m ≤ n)
    {s : ℕ} (hs : s ∈ r.natAbs.divisors.filter (fun l => ArithmeticFunction.moebius l ≠ 0)) :
    Geometry X (j*v) s r.natAbs H (dets U j v e) (shells (duals n) m) (2^m) (2^e.2)
      A.band.dual := by
  obtain ⟨ha,hb,hc⟩ := a.levels hs
  have hh : (2:ℝ)^m ≤ 2^n := pow_le_pow_right₀ (by norm_num) hm
  have hg : (j*v).Coprime X := a.left.cop.mul_left a.right.cop
  have ht := a.capR
  have hv : (0:ℝ) ≤ ram X := by unfold ram; positivity
  have hk := a.Jpos
  have hy : (0:ℝ) < 4*J H i*U := (by positivity : (0:ℝ) < 2^e.2).trans_le ht
  refine ⟨⟨⟨p.hx,by have := a.positive; omega,ha,by positivity,by positivity,?_,?_,?_⟩,
    p.shift,hg,(Nat.mul_le_mul_right _ hb).trans p.height⟩,hc,a.positive,a.toPair.units,a.toPair.rpos,
    fun l hl hd => p.root.trans (a.roughP hl hd).le,?_,?_,?_,?_,?_⟩
  · intro l hl
    obtain ⟨h₀,_,h₁,h₂⟩ := a.bounds hl
    exact ⟨h₀,by exact_mod_cast h₁.le,h₁.le.trans ((Nat.mul_le_mul_left 2 a.cap).trans p.keep),
      hg.mul_right h₂⟩
  · intro l hl
    obtain ⟨hu,_,hl'⟩ := mem_filter.mp hl
    exact ⟨(mem_Icc.mp hu).1,hl'.le,(mem_Icc.mp hu).2.trans p.other⟩
  · apply le_trans _ p.col
    have hd : ((dets U j v e).card:ℝ) ≤ (2*(U:ℝ))^2 := by exact_mod_cast card_plane
    gcongr
  · apply le_trans _ p.ramified
    have h : (s:ℝ) ≤ r.natAbs := by exact_mod_cast hb
    gcongr
  · apply le_trans _ p.lower
    gcongr
  · apply le_trans _ p.width
    gcongr
  · intro l hl
    rw [Test.dual_read,A.axis_support hm (sides_out n) l hl,star_zero]
  · intro l hl
    rw [Test.dual_read,norm_star]
    rw [← shifted_norm A.band ((2:ℝ)^m) 0]
    exact A.amplitude m 0 l (mem_Icc.mp (mem_filter.mp hl).1).1
def price57 (p : Scales57 H i X d U j v n r b) (hm : m ≤ n) :
    Sizes57 (dets U j v e) H (j*v) r.natAbs (J H i) ((C H i j v)^2/X) 1
      (2^m) (2^e.2) b δ := by
  have hh : (1:ℝ) < H := by exact_mod_cast p.hh
  have hp := zero_lt_one.trans hh
  have he : 0 < δ := by unfold δ; norm_num
  have h₀ : 0 < (dets U j v e).card := card_pos.mpr a.nonempty
  let B := logb H ((2:ℝ)^e.2)
  have hy : (H:ℝ)^B = 2^e.2 := rpow_logb hp hh.ne' (by positivity)
  have hz : (H:ℝ)^(p.z-δ/2) ≤ (j:ℝ) := p.base.trans (by exact_mod_cast a.left.span.2.1)
  refine ⟨p.t,p.z,p.w,logb H (dets U j v e).card,B,logb H ((2:ℝ)^m),
    p.box,he.le,logb_nonneg hh (one_le_pow₀ (by norm_num)),?_,?_,?_,?_,?_,?_,p.rad,?_,
    (rpow_logb hp hh.ne' (by positivity)).symm,hy.symm,by positivity,by simpa using p.main⟩
  · exact (logb_le_iff_le_rpow hh (by positivity)).mpr (a.capR.trans p.det)
  · exact (logb_le_iff_le_rpow hh (by positivity)).mpr
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm).trans p.dual)
  · rw [logb_le_iff_le_rpow hh (by positivity)]
    have hs := p.raw
    have hd : ((dets U j v e).card:ℝ) ≤ (2*(U:ℝ))^2 := by exact_mod_cast card_plane
    apply hd.trans
    have hq := pow_le_pow_left₀ (show (0:ℝ) ≤ 2*U by positivity)
      (show 2*(U:ℝ) ≤ (H:ℝ)^(p.z+b-1/2+δ/2) by linarith) 2
    rw [← rpow_mul_natCast hp.le] at hq
    apply hq.trans
    apply rpow_le_rpow_of_exponent_le hh.le
    push_cast
    linarith
  · rw [logb_le_iff_le_rpow hh (by positivity)]
    exact MX49.Tile.density hh (by positivity) p.raw hz (by rw [hy]; exact a.sparse_real)
  · exact (rpow_le_rpow_of_exponent_le hh.le (by linarith)).trans p.base
  · have h₁ := pow_le_pow_left₀ (by positivity) p.base 2
    rw [← rpow_mul_natCast hp.le] at h₁
    apply le_trans _ (h₁.trans (by exact_mod_cast a.Jbound))
    apply rpow_le_rpow_of_exponent_le hh.le
    push_cast
    linarith
  · rw [rpow_logb hp hh.ne' (by positivity)]
def data57 (p : Scales57 H i X d U j v n r b) (h : ready H) (A : Bands23)
    (hm : m ≤ n) (neg : Bool) :
    StripData H ((a.track d).chart A (a.windows d n) m neg) A.band.dual mother lampTest 400 b where
  J := MX49.J H i
  B₀ := C H i j v ^ 2/X
  F₀ := 1
  Z := 2^e.2
  K₀ := (K H i).n
  size := price57 a p hm
  hx := p.hX
  hj := Nat.cast_pos.mpr a.Jpos
  hJ := by
    change ((J H i:ℝ))^2 ≤ 2*((j*v:ℕ):ℝ)
    exact_mod_cast a.Jbound.trans (show j*v ≤ 2*(j*v) by omega)
  hr := by
    have hh : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by have := p.hh; omega)
    have hs := one_le_rpow hh (show 0 ≤ δ/3 by unfold δ; norm_num)
    rw [mul_one]
    exact le_mul_of_one_le_left (by positivity) hs
  cut := cutoff (MX49.center X (2^e.2) (2^m) (C H i j v))
  geo := fun _ hs => geo57 a p A hm hs
  loc := fun s _ _ hl _ hu => locate57 a p s hl hu
  shift := ⟨-log (C H i j v),fun u => by rw [← sub_eq_add_neg]; rfl⟩
  dual := rfl
  sign := by
    change (if neg then -e.1 else e.1) = 1 ∨ (if neg then -e.1 else e.1) = -1
    rcases a.sign with h|h <;> simp [h]
  p := mask (MX49.center X (2^e.2) (2^m) (C H i j v))
  fit := fit57 a p h hm
  tr := ⟨-log (MX49.center X (2^e.2) (2^m) (C H i j v)),fun u => by rw [← sub_eq_add_neg]; rfl⟩
  raw := fun x => by rw [cutoff,log_exp]
  small := p.small
theorem motion57 {D : ℕ} (a : Tile H i X (radius H i d D) U j v r e)
    (p : Scales57 H i X d U j v n r b)
    (ha : r.natAbs*(Qs d).n ≤ 8*(N H i).n)
    (hu : 32*(logScale H)^20*(H:ℝ)^α ≤ (H:ℝ)^δ)
    (hv : 4*(logScale H)^D*(H:ℝ)^β ≤ (H:ℝ)^δ) :
    Motion H i X d n U r := by
  have hh : (2:ℝ) ≤ H := by exact_mod_cast p.hh
  have hq : (0:ℝ) < (Qs d).n := by exact_mod_cast (Qs d).pos
  have hm : (0:ℝ) < (M H i).n := by exact_mod_cast (M H i).pos
  have hj : (0:ℝ) < J H i := by exact_mod_cast a.Jpos
  have hl : 0 < logScale H := log_pos (by linarith : (1:ℝ) < 2*H)
  have hab : (r.natAbs:ℝ) = |(r:ℝ)| := by simp
  have hr : |(r:ℝ)| *(Qs d).n ≤ 8*(N H i).n := by rw [← hab]; exact_mod_cast ha
  refine ⟨hr,?_,?_⟩
  · have hs := MX57.scale_table p.hi
    rw [div_le_iff₀ (by positivity)] at hs
    have hX := p.hX
    have hy : (X:ℝ) ≤ 32*(logScale H)^20*(M H i).n*((K H i).n*J H i) := by linarith
    apply le_of_mul_le_mul_right _ hm
    calc
      (U:ℝ)*X*(M H i).n = (U*(M H i).n:ℝ)*X := by ring
      _ ≤ ((Qs d).n*(H:ℝ)^α)*(32*(logScale H)^20*(M H i).n*((K H i).n*J H i)) := by
        apply mul_le_mul p.first hy <;> positivity
      _ = 32*(logScale H)^20*(H:ℝ)^α*((K H i).n*J H i)*(Qs d).n*(M H i).n := by ring
      _ ≤ _ := by gcongr
  · have ht : (N H i).n/((Qs d).n*(logScale H)^D:ℝ) < r.natAbs :=
      Nat.lt_of_floor_lt (by change radius H i d D < r.natAbs; have := a.far; omega)
    rw [div_lt_iff₀ (by positivity),hab] at ht
    have hx : C H i j v ≤ 4*((N H i).n:ℝ)*J H i := by
      have h₁ : (j:ℝ) ≤ 2*J H i := by exact_mod_cast a.left.span.2.2.le
      have h₂ : (v:ℝ) ≤ 2*J H i := by exact_mod_cast a.right.span.2.2.le
      unfold C
      rw [Nat.cast_mul,show (N H i).n = (K H i).n*J H i from rfl,Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) (by positivity))
        (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
    apply le_of_mul_le_mul_right _ hq
    apply p.second.trans
    calc
      _ ≤ 4*(|(r:ℝ)| *((Qs d).n*(logScale H)^D))*J H i*(H:ℝ)^β := by
        apply mul_le_mul_of_nonneg_right (hx.trans _) (by positivity)
        gcongr
      _ = 4*(logScale H)^D*(H:ℝ)^β*(|(r:ℝ)| *J H i)*(Qs d).n := by ring
      _ ≤ _ := by gcongr

variable (A : Bands23) (neg : Bool)
open MeasureTheory
theorem bounded57 (p : Scales57 H i X d U j v n r b)
    (hm : m ≤ n) (h : Motion H i X d n U r) (l : ℕ) (y : ℝ) (hy : (a.row A neg d n m).Active y) :
    vector X H i d j v U e r m l y ((H:ℝ)^δ) neg ∈ fixed.pars := by
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := a.active A neg y hy
  have hq : (0:ℝ) < (Qs d).n := by exact_mod_cast (Qs d).pos
  have hh := p.hh
  have hx := p.hx
  have hk := (K H i).pos
  have ht := (M H i).pos
  have hn := (N H i).pos
  have hj := a.Jpos
  have hr : 0 < |(r:ℝ)| := abs_pos.mpr (by exact_mod_cast (show r ≠ 0 by have := a.toPair.rpos; omega))
  have hh' : (2:ℝ)^m ≤ 2^n := pow_le_pow_right₀ (by norm_num) hm
  have ha : ((K H i).n:ℝ)*j ≤ 2*(N H i).n := by
    have hs := Nat.mul_le_mul_left (K H i).n a.left.span.2.2.le
    rw [mul_left_comm] at hs
    exact_mod_cast hs
  obtain ⟨hb,hu,hv⟩ := h
  have hz := pick_le (U:=U) (j:=j) (v:=v) (e:=e) l
  apply params (J:=(J H i:ℝ)) neg (by positivity) (by positivity) (by exact_mod_cast a.right.span.2.1)
    (by exact_mod_cast a.left.span.2.1) hq (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hr ha hb hz.1 hz.2 _ h₂ _ hu _ (hh'.trans hv)
  · rw [abs_of_pos (by linarith : 0 < y)]
    exact h₁
  · rw [mul_comm]
    apply p.first.trans
    rw [mul_comm ((Qs d).n:ℝ)]
    exact mul_le_mul_of_nonneg_right (passes hh).1 hq.le
  · have hc := a.cpos
    rw [mul_comm,← Nat.cast_mul,mul_comm ((H:ℝ)^δ)]
    exact (mul_le_mul_of_nonneg_right hh' hq.le).trans
      (p.second.trans (mul_le_mul_of_nonneg_left (passes hh).2 hc.le))
def samples57 (hd : 4 ≤ (Qs d).n) (p : Scales57 H i X d U j v n r b)
    (hm : m ≤ n) (h : Motion H i X d n U r) (hl : 5 ≤ (H:ℝ)^δ) :
    Samples H (a.row A neg d n m) fixed (Qs d).n where
  T := Set.Icc 0 (5*(Qs d).n:ℝ)
  hm := measurableSet_Icc
  hf := isCompact_Icc.measure_lt_top.ne
  hl := by
    rw [Real.volume_real_Icc,sub_zero,max_eq_left (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  hc := by
    intro y hy
    have ht := (a.active A neg y hy).1
    exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (Qs d).n],ht.2⟩
  L := (H:ℝ)^δ
  pos := by linarith
  lim := le_rfl
  sample y hy l _ := ⟨_,bounded57 a A neg p hm h l y hy,_,a.sheet_support A neg l y,
    a.column A neg hd (by linarith) l y⟩
def SpectralInput (H D : ℕ) : Prop :=
  ∀ {Q : Finset ℕ} (i X : ℕ) {W : ℕ} (hw : 0 < W) (k : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d : ℕ), 4 ≤ (Qs d).n →
  ∀ {r : ℤ} {U j v : ℕ} {e : ℤ × ℕ} (a : Tile H i X (radius H i d D) U j v r e),
    r.natAbs*(Qs d).n ≤ 8*(N H i).n →
  ∀ {b : ℝ} {n : ℕ}, Scales57 H i X d U j v n r b → ∀ m : ℕ,
    ‖chunk (cover H i hw X k hq d) (M H i).test X (radius H i d D)
      (N H i) (K H i) r j v (shell U j v e)‖ ≤ a.fee d n m b

theorem universal57 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (bands : Bands23) (D : ℕ) : ∀ᶠ H : ℕ in atTop, SpectralInput H D := by
  filter_upwards [normalized_bin57 L A R mother lampTest 400 (by norm_num) fixed bands,
    room,gradual D] with H est ht hslow
  intro Q i X W hw k hq d hd r U j v e a hr b n p m
  have hv := motion57 a p hr hslow.2.1 hslow.2.2
  rw [a.actual d]
  exact est i hw k hq d hd (a.track d) (a.bin d) (a.windows d n) rfl D a.far
    (a.bin d).index n m (sides_out n) b (Qs d).n (Nat.cast_nonneg _)
    (fun _ hh neg => data57 a p ht bands (Nat.le_of_lt_succ (mem_range.mp hh)) neg)
    (fun _ he neg => samples57 a bands neg hd p (Nat.le_of_lt_succ (mem_range.mp he)) hv hslow.1)

end MX57
