import Direct86
import HB86

open Finset Filter ArithmeticFunction
noncomputable section
namespace MX86
open MX MX48 MX19 MX19.Estimate.Spec
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 13000

def divRough (y : ℝ) (j : ℕ) : AF := keep y ((zeta : AF)^j)

theorem rough_all (y : ℝ) (j : ℕ) : divRough y j = (1 + MX48.F y)^j := by
  have h : 1 + MX48.F y = keep y (zeta : AF) := by
    ext n
    rw [ArithmeticFunction.add_apply,one_apply]
    by_cases h0 : n = 0
    · subst n; simp
    by_cases h1 : n = 1
    · subst n; simp [keep,MX48.F,rough, Nat.not_prime_one,zeta_apply]
    have h2 : 1 < n := by omega
    simp [keep,MX48.F,h1,h2,h0,zeta_apply]
  unfold divRough
  induction j with
  | zero =>
    rw [pow_zero,pow_zero]
    ext n
    by_cases hn : n = 1
    · subst n; simp [keep,rough,Nat.not_prime_one]
    simp [keep,one_apply,hn]
  | succ j ih => rw [pow_succ,keep_mul,ih,← h,pow_succ]

def test (H X t q : ℕ) : AF →+ ℝ where
  toFun f := ∑ i ∈ range t, large H (i+1) (f (i+1)) * residue X q (i+1)
  map_zero' := by simp [large]
  map_add' f g := by
    simp only [ArithmeticFunction.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold large
    split <;> ring

theorem test_one {H : ℕ} (hl : 1 ≤ Labels.lower H) (X t q : ℕ) :
    test H X t q 1 = 0 := by
  change (∑ i ∈ range t, large H (i+1) ((1:AF) (i+1)) * residue X q (i+1)) = 0
  apply sum_eq_zero
  intro i _
  by_cases h : Labels.lower H < i + 1
  · simp [large,h,one_apply,show i ≠ 0 by omega]
  simp [large,h]

theorem binomial3 (T : AF →+ ℝ) (e : T 1 = 0) (y : ℝ) :
    |T (MX48.F y ^ 1)| + |-(T (MX48.F y ^ 2))/2| + |T (MX48.F y ^ 3)/3| ≤
      3*|T (divRough y 1)| + 2*|T (divRough y 2)| + |T (divRough y 3)| := by
  let f := MX48.F y
  have h₁ : T f = T (divRough y 1) := by rw [rough_all,pow_one,map_add,e,zero_add]
  have h₂ : T (f^2) = T (divRough y 2) - T f - T f := by
    rw [rough_all,show (1+MX48.F y)^2 = 1 + f + f + f^2 by unfold f; ring]
    simp only [map_add,e]
    ring
  have h₃ : T (f^3) = T (divRough y 3) - 3*T (divRough y 2) + 3*T f := by
    rw [rough_all,show (1+MX48.F y)^3 = 1 + f + f + f + f^2 + f^2 + f^2 + f^3 by unfold f; ring]
    simp only [map_add,e]
    linarith only [h₂]
  rw [pow_one,h₃,h₂,h₁,abs_div,abs_div,abs_neg,abs_of_pos (show (0:ℝ)<2 by norm_num),
    abs_of_pos (show (0:ℝ)<3 by norm_num)]
  generalize T (divRough y 1) = a
  generalize T (divRough y 2) = b
  generalize T (divRough y 3) = c
  have u : |b-a-a| ≤ |b|+2*|a| := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self a,neg_le_abs a,le_abs_self b,neg_le_abs b]
  have v : |c-3*b+3*a| ≤ |c|+3*|b|+3*|a| := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self a,neg_le_abs a,le_abs_self b,neg_le_abs b,le_abs_self c,neg_le_abs c]
  linarith [abs_nonneg b,abs_nonneg c]

theorem first3 {H : ℕ} (hl : 1 ≤ Labels.lower H) (X t q : ℕ) :
    |early (MX55.fixed H) X t 4 q| + |early (MX55.fixed H) X t 5 q| +
      |early (MX55.fixed H) X t 6 q| ≤
      3*|test H X t q (divRough (cut H) 1)| + 2*|test H X t q (divRough (cut H) 2)| +
        |test H X t q (divRough (cut H) 3)| := by
  have a : early (MX55.fixed H) X t 4 q = test H X t q (MX48.F (cut H)^1) := by
    simp [test,early,atN,MX48.line,power]
  have b : early (MX55.fixed H) X t 5 q = -(test H X t q (MX48.F (cut H)^2))/2 := by
    simp only [test,early,atN,MX48.line,power, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_div, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    norm_num [large]
    split <;> ring
  have c : early (MX55.fixed H) X t 6 q = test H X t q (MX48.F (cut H)^3)/3 := by
    simp only [test,early,atN,MX48.line,power, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_div]
    apply sum_congr rfl
    intro i _
    norm_num [large]
    split <;> ring
  rw [a,b,c]
  exact binomial3 _ (test_one hl X t q) _

def front (H X t : ℕ) (Q : Finset ℕ) : ℝ :=
  ∑ q ∈ Q, (3*|test H X t q (divRough (cut H) 1)| + 2*|test H X t q (divRough (cut H) 2)| +
        |test H X t q (divRough (cut H) 3)|)

def last (H X t : ℕ) (Q : Finset ℕ) : ℝ :=
  cost (MX55.fixed H) X t Q 8 + cost (MX55.fixed H) X t Q 9 + cost (MX55.fixed H) X t Q 10

theorem six_le {H : ℕ} (hl : 1 ≤ Labels.lower H) (X t : ℕ) (b : ℝ) :
    MX85.six H X b t ≤ front H X t (moduli H X b) + last H X t (moduli H X b) := by
  have e : (range 7).erase 3 = ({0,1,2,4,5,6}:Finset ℕ) := by decide
  have v := Finset.sum_le_sum (s:=moduli H X b) (fun q _ => first3 hl X t q)
  simp only [sum_add_distrib] at v
  unfold MX85.six
  rw [e]
  norm_num [front,last,cost,sum_add_distrib]
  linarith only [v]

def total (H X : ℕ) (b : ℝ) (t : ℕ) := front H X t (moduli H X b) + last H X t (moduli H X b)
def maximum (H X : ℕ) (b : ℝ) :=
  (insert 0 ((Icc (H/3) (H/2)).image (total H X b))).max' (insert_nonempty ..)

theorem peak_le {H : ℕ} (hl : 1 ≤ Labels.lower H) (X : ℕ) (b : ℝ) :
    MX85.peak H X b ≤ maximum H X b := by
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl|hh
  · exact le_max' _ _ (mem_insert_self ..)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
  apply (six_le hl X t b).trans
  change total H X b t ≤ maximum H X b
  unfold maximum
  apply le_max'
  exact mem_insert_of_mem (mem_image_of_mem (total H X b) ht)

theorem exit86 (L : Foundations43) (A : RootInput) (R : References42)
    (ls : MX54.LS) (sw : MX79.SW) (abl : MX83.Positive83)
    {base b η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) :
    ∀ᶠ H : ℕ in atTop, 1 ≤ Labels.lower H → ∀ X, H ≤ X → X < 2*H →
    ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
    |original H X (moduli H X b) (coeff mask bad) (singular base X) φ| ≤
      36 * maximum H X b * (logScale H)^2 / (base*H) + MX85.remainder base H := by
  filter_upwards [Direct.MX85.exit85 (b:=b) L A R ls sw abl hb hd φ flat] with H h
  intro hl X hx hu mask bad inst hm
  apply (h X hx hu mask bad hm).trans
  exact add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (peak_le hl X b) (by norm_num : (0:ℝ)≤36))
    (sq_nonneg _)) (by positivity)) _

end MX86
#print axioms MX86.exit86
