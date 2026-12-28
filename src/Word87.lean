import Price87
open Finset Filter
noncomputable section
namespace MX87
open MX MX19 MX48 MX19.Estimate.Spec
open MX87B (Picks binM slice binK layerCost)
open MX83 (jAxis mAxis interval83)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H X q d t n : ℕ} {e : Ax}
abbrev Triple := ℕ × ℕ × ℕ
def value (p : Triple) := p.1*p.2.1*p.2.2
def count (S : Finset Triple) (n : ℕ) := (S.filter fun p => value p = n).card
def cap : ℕ := (2^24)^2

theorem bounded (hh : (1:ℝ)<H) (hn : 0<n) (hu : n ≤ H^3)
    (hr : rough (cut H) n) (S : Finset Triple) : count S n ≤ cap := by
  let D := S.filter fun p => value p = n
  let f : Triple → ℕ × ℕ := fun p => (p.1,p.2.1)
  have inj : Set.InjOn f ↑D := by
    rintro ⟨a,b,c⟩ ha ⟨u,v,w⟩ hb h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have h₁ : a*b*c=n := (mem_filter.mp ha).2
    have h₂ : a*b*w=n := (mem_filter.mp hb).2
    have hp := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h₁.trans_ne hn.ne'))
    rw [Nat.eq_of_mul_eq_mul_left hp (h₁.trans h₂.symm)]
  have sub : D.image f ⊆ n.divisors ×ˢ n.divisors := by
    intro y hy
    obtain ⟨⟨a,b,c⟩,h,rfl⟩ := mem_image.mp hy
    have h₁ : a*b*c=n := (mem_filter.mp h).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b*c,by rw [←h₁,mul_assoc]⟩,hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨⟨a*c,by change n=b*(a*c);rw [←h₁];ring⟩,hn.ne'⟩⟩
  have hc := card_le_card sub
  rw [card_image_of_injOn inj,card_product] at hc
  have hl : n.divisors.card ≤ 2^24 := by
    have h := MX53.few hh hn hu hr
    unfold MX53.B at h
    exact_mod_cast h
  exact hc.trans (by unfold cap;rw [sq];exact Nat.mul_le_mul hl hl)

attribute [local irreducible] cap

def level (S : Finset Triple) (i : ℕ) := (S.image value).filter fun m => i<count S m

theorem lift_sum (S : Finset Triple) (A : Finset ℕ) (hs : S.image value ⊆ A)
    (hc : ∀ n ∈ S.image value, count S n ≤ cap) (f : ℕ → ℝ) :
    (∑ p ∈ S, f (value p)) = ∑ i ∈ range cap, ∑ n ∈ A.filter (· ∈ level S i), f n := by
  have he (i : ℕ) : A.filter (· ∈ level S i) = level S i := by
    ext n
    exact mem_filter.trans (and_iff_right_of_imp fun h => hs (mem_filter.mp h).1)
  simp_rw [he,level,sum_filter]
  rw [sum_comm (s:=range cap),←sum_fiberwise_of_maps_to (s:=S) (t:=S.image value)
    (g:=value) (fun p hp => mem_image_of_mem _ hp)]
  apply sum_congr rfl
  intro y hy
  have ha (p : Triple) (hp : p ∈ S.filter fun p => value p = y) :
      f (value p) = f y := by rw [(mem_filter.mp hp).2]
  have hl : (range cap).filter (fun i => i < count S y) = range (count S y) := by
    ext i
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le (hc y hy)
  rw [sum_congr rfl ha,←sum_filter,hl,sum_const,sum_const,card_range]
  rfl

def actual (H X t q : ℕ) (e : Ax) (S T : Finset Triple) :=
  ∑ j ∈ jAxis H e, ∑ m ∈ S, ∑ k ∈ T, interval83 H X t q (value k*(j*value m))

def pick (S T : Finset Triple) (i b : ℕ) : Picks := ⟨level S i,level T b⟩

theorem restore (S T : Finset Triple) (hs : S.image value ⊆ mAxis H e)
    (ht : T.image value ⊆ binK H e false)
    (cs : ∀ n ∈ S.image value, count S n ≤ cap)
    (ct : ∀ n ∈ T.image value, count T n ≤ cap) :
    -(1:ℝ)/4 * actual H X t q e S T =
      ∑ i ∈ range cap, ∑ b ∈ range cap, layerCost H X t q e false (pick S T i b) := by
  unfold actual layerCost
  simp only [←mul_sum]
  refine congrArg (fun u : ℝ => -(1:ℝ)/4 * u) ?_
  have hv (j : ℕ) :
      (∑ m ∈ S, ∑ k ∈ T, interval83 H X t q (value k*(j*value m))) =
      ∑ i ∈ range cap, ∑ b ∈ range cap, ∑ m ∈ binM H e (pick S T i b),
        ∑ k ∈ slice H e false (pick S T i b), interval83 H X t q (k*(j*m)) := by
    rw [lift_sum S _ hs cs (fun m => ∑ k ∈ T, interval83 H X t q (value k*(j*m)))]
    apply sum_congr rfl
    intro i hi
    dsimp only [binM,pick,MX87B.slice]
    refine Eq.trans ?_ (sum_comm (s:= (mAxis H e).filter (· ∈ level S i)) (t:=range cap)
      (f:=fun m b => ∑ k ∈ (binK H e false).filter (· ∈ level T b), interval83 H X t q (k*(j*m))))
    exact sum_congr rfl fun m _ => lift_sum T _ ht ct (fun k => interval83 H X t q (k*(j*m)))
  simp_rw [hv]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem many (S : Finset Triple) (hh : (1:ℝ)<H) (hs : ∀ n ∈ S.image value,
    0 < n ∧ n ≤ H^3 ∧ rough (cut H) n) : ∀ n ∈ S.image value, count S n ≤ cap :=
  fun n hn => bounded hh (hs n hn).1 (hs n hn).2.1 (hs n hn).2.2 S

theorem ordered (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX79.SW) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ} {e : Ax} {x : Four}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X B) → Point H x e → 13/100 ≤ MX48.slope x x.j →
    usable (width87 H x.prod B) (MX48.slope x x.j) (MX48.slope x x.k) →
    ∀ S T : Finset Triple, S.image value ⊆ mAxis H e → T.image value ⊆ binK H e false →
    (∑ q ∈ band (moduli H X B) d, |actual H X t q e S T|) ≤ 4 * (cap:ℝ)^2 * rate H := by
  filter_upwards [price87 base arith refs ls sw B,MX49.small B] with H h s
  intro X t d e x hx hX ht hd p hj hg S T hs hT
  have mp := MX87B.mp e
  have kp := MX87B.kp e false
  have ht₀ := p.hi
  rw [Four.prod,p.flat,mul_one] at ht₀
  have hk := kp.trans_le p.mid.1
  have hm := mp.trans_le p.outside.1
  have hj' := (MX87B.jp e).trans_le p.inner.1
  have hk₁ := Nat.le_mul_of_pos_right x.k hj'
  have hk₂ := Nat.le_mul_of_pos_right (x.k*x.j) hm
  have hm₁ := Nat.le_mul_of_pos_left x.u (Nat.mul_pos hk hj')
  have hvol : H ≤ H^3 := Nat.le_self_pow (by decide) H
  have cs := many S s.bigR (by
    intro n hn
    obtain ⟨a,b,c⟩ := mem_filter.mp (hs hn)
    have := (mem_Ico.mp a).2
    have := p.outside.1
    exact ⟨by omega,by omega,c⟩)
  have ct := many T s.bigR (by
    intro n hn
    have := (MX87B.insideK false (hT hn)).2
    have := p.mid.1
    obtain ⟨hp,_,_,hr⟩ := MX87B.klim (mem_filter.mp (hT hn)).1
    exact ⟨hp,by omega,hr⟩)
  let Q := band (moduli H X B) d
  have ha : (∑ q ∈ Q, |actual H X t q e S T|) ≤
      4 * ∑ q ∈ Q, ∑ i ∈ range cap, ∑ b ∈ range cap, |layerCost H X t q e false (pick S T i b)| := by
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    have hr := congrArg abs (restore (X:=X) (t:=t) (q:=q) S T hs hT cs ct)
    rw [abs_mul] at hr
    have hl := (abs_sum_le_sum_abs (fun i => ∑ b ∈ range cap, layerCost H X t q e false (pick S T i b)) (range cap)).trans
      (sum_le_sum (fun i _ => abs_sum_le_sum_abs (fun b => layerCost H X t q e false (pick S T i b)) (range cap)))
    rw [←hr] at hl
    norm_num at hl
    linarith
  refine ha.trans ?_
  rw [sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  calc
    _ ≤ ∑ i ∈ range cap, ∑ b ∈ range cap, rate H := by
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      exact sum_le_sum fun b _ => h hx hX ht hd p hj hg (pick S T i b)
    _ = _ := by rw [sum_const,card_range,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul];ring

end MX87
#print axioms MX87.ordered
