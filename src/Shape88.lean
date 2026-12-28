import Prime88
import Lane88
open Finset Filter Real
noncomputable section
namespace MX88
open MX MX19 MX48 MX19.Estimate.Spec
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 22000
variable {H X t n q r i u : ℕ} {B : ℝ}
variable {a x : Vec r}


structure Cold (H : ℕ) (B : ℝ) (a x : Vec r) : Prop where
  live : Active H a x
  mono : Monotone x
  miss : ¬Noncentral H B a

def W (H : ℕ) (B : ℝ) (x : Vec r) := MX87.width87 H (mul x) (|B|+70)
def f (x : Vec r) (i : Fin r) := z (mul x) (x i)
def wide (H : ℕ) (B : ℝ) := 32*(|B|+550)*log (logScale H)/log 2
def ctr (H : ℕ) := logScale H/(2*log 2)

variable (e : Env H X t B) (h : Cold H B a x)

theorem ln2 : 0 < log 2 := Real.log_pos (by norm_num)

include h in
theorem length_x (i : Fin r) : 1 < mul x := (ra h.live.1 i).1.trans_le ((props h.live.1).2.2 i)

include h in
theorem logN (i : Fin r) : 0 < log (mul x) := log_pos (by exact_mod_cast length_x h i)

include h in
theorem sum_x : log (mul x) = ∑ i, log (x i) := by
  rw [mul,Nat.cast_prod,log_prod]
  intro i _
  have := (ra h.live.1 i).1
  positivity

include h in
theorem unit_x (i : Fin r) : ∑ j, f x j = 1 := by
  unfold f z
  rw [←sum_div,←sum_x h,div_self (logN h i).ne']

include h in
theorem growing : Monotone (f x) := by
  intro i j h'
  have hp := (ra h.live.1 i).1
  exact div_le_div_of_nonneg_right (log_le_log (by positivity)
    (by exact_mod_cast h.mono h' : (x i:ℝ) ≤ x j)) (logN h i).le

include e h in
theorem limits : 0 < W H B x ∧ W H B x < 1/100000 :=
  MX87.broad e.sm' e.room h.live.2.1 h.live.2.2

include e h in
theorem minimum (i : Fin r) : 13/100 ≤ f x i := minz e.room (ra h.live.1 i).1
  (ra h.live.1 i).2.1 (length_x h i) (h.live.2.2.trans (Nat.div_le_self ..))

include e h in
theorem ln_bounds : logScale H-21*log (logScale H) ≤ log (mul x) ∧
    log (mul x) ≤ logScale H := by
  have hl := e.room.pos
  have hh := zero_lt_one.trans e.sm.bigR
  have hp := (props h.live.1).1
  have ha := log_le_log (by positivity)
    (Nat.lt_of_floor_lt h.live.2.1 : (H:ℝ)/logScale H^20 < mul x).le
  rw [log_div hh.ne' (pow_pos hl _).ne',log_pow] at ha
  have he : logScale H=log 2+log H := log_mul (by norm_num) hh.ne'
  push_cast at ha
  exact ⟨by linarith [MX72.two_log e.room],(log_le_log (by positivity)
    (by exact_mod_cast (h.live.2.2.trans (Nat.div_le_self ..)) : (mul x:ℝ)≤H)).trans e.room.lo⟩

include h in
theorem rough_gap (i : Fin r) : a i * log 2 ≤ log (x i) ∧ log (x i) ≤ a i * log 2 + log 2 := by
  have v := upper (show x i ∈ ray H (a i) from cmem.mp h.live.1 i)
  simpa using lg (w:=1) v.1 (by simpa using v.2)

include h in
theorem multW (i : Fin r) : W H B x * log (mul x) = (|B|+500)*log (logScale H) := by
  rw [W,MX87.width87,div_mul_cancel₀ _ (logN h i).ne',
    abs_of_nonneg (by positivity : (0:ℝ) ≤ |B|+70)]
  ring

include e in
theorem wide_pos : 0 ≤ wide H B := by
  unfold wide
  have := MX72.two_log e.room
  have := ln2
  have hz := ln2.trans_le (MX72.two_log e.room)
  positivity

include e h in
theorem pair_gap (i j : Fin r) (hg : |f x i + f x j-1/2| ≤ W H B x) :
    |(↑(a i+a j:ℕ):ℝ)-ctr H| ≤ wide H B := by
  have ht := mul_le_mul_of_nonneg_right hg (logN h i).le
  rw [←abs_of_pos (logN h i),←abs_mul,abs_of_pos (logN h i),multW h i,abs_le] at ht
  unfold f z at ht
  rw [sub_mul,add_mul _ _ (log (mul x)),div_mul_cancel₀ _ (logN h i).ne',div_mul_cancel₀ _ (logN h i).ne'] at ht
  unfold wide ctr
  rw [abs_le,←neg_div,show logScale H/(2*log 2) = (logScale H/2)/log 2 by ring]
  push_cast
  obtain ⟨p,q⟩ := ln_bounds e h
  obtain ⟨b,c⟩ := rough_gap h i
  obtain ⟨d,g⟩ := rough_gap h j
  have hz := MX72.two_log e.room
  have hb := mul_nonneg (abs_nonneg B) (ln2.trans_le hz).le
  constructor <;> field_simp [ln2] <;> linarith [ht.1,ht.2,ln2]

include e h in
theorem single_gap (i : Fin r) (hg : |6*f x i-1| ≤ 24*W H B x) :
    |(a i:ℝ)-logScale H/(6*log 2)| ≤ wide H B := by
  have ht := mul_le_mul_of_nonneg_right hg (logN h i).le
  rw [←abs_of_pos (logN h i),←abs_mul,abs_of_pos (logN h i),mul_assoc,multW h i,abs_le] at ht
  unfold f z at ht
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ (logN h i).ne'] at ht
  unfold wide
  rw [abs_le]
  obtain ⟨p,q⟩ := ln_bounds e h
  obtain ⟨b,c⟩ := rough_gap h i
  have hz := MX72.two_log e.room
  have hb := mul_nonneg (abs_nonneg B) (ln2.trans_le hz).le
  constructor <;> field_simp [ln2] <;> linarith [ht.1,ht.2,ln2]


theorem shape5 {a x : Vec 5} (e : Env H X t B) (h : Cold H B a x) :
    |(↑(a 0+a 4:ℕ):ℝ)-ctr H| ≤ wide H B ∧
    |(↑(a 1+a 4:ℕ):ℝ)-ctr H| ≤ wide H B ∧ |(↑(a 2+a 4:ℕ):ℝ)-ctr H| ≤ wide H B ∧
    |(↑(a 0+a 1+a 2+a 3+a 4:ℕ):ℝ)-2*ctr H| ≤ wide H B := by
  have hs := unit_x h 0
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero] at hs
  change f x 0 + (f x 1 + (f x 2 + (f x 3 + (f x 4 + 0)))) = 1 at hs
  obtain ⟨l,u⟩ := limits e h
  have ch := MX87margin.cover5 (a:=f x 0) (b:=f x 1) (c:=f x 2) (d:=f x 3) (e:=f x 4)
    l u (by linarith) (minimum e h 0) (growing h (by decide)) (growing h (by decide)) (growing h (by decide)) (growing h (by decide))
  rcases ch with c|c|c|c|c|m
  · exact (h.miss (lane5_0 h.live.1 h.live.2 c)).elim
  · exact (h.miss (lane5_1 h.live.1 h.live.2 c)).elim
  · exact (h.miss (lane5_2 h.live.1 h.live.2 c)).elim
  · exact (h.miss (lane5_3 h.live.1 h.live.2 c)).elim
  · exact (h.miss (lane5_4 h.live.1 h.live.2 c)).elim
  refine ⟨pair_gap e h _ _ m.1,pair_gap e h 1 4 ?_,pair_gap e h _ _ m.2,?_⟩
  · rw [abs_le]
    constructor <;> linarith [(abs_le.mp m.1).1,(abs_le.mp m.2).2,
      growing h (show (0:Fin 5) ≤ 1 by decide),growing h (show (1:Fin 5) ≤ 2 by decide)]
  have he := sum_x h
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_zero] at he
  change log (mul x) = log (x 0)+(log (x 1)+(log (x 2)+(log (x 3)+(log (x 4)+0)))) at he
  obtain ⟨p,q⟩ := ln_bounds e h
  have hz := MX72.two_log e.room
  have hb := mul_nonneg (abs_nonneg B) (ln2.trans_le hz).le
  unfold wide ctr
  rw [abs_le]
  push_cast
  constructor <;> field_simp [ln2] <;> linarith [ln2,rough_gap h 0,rough_gap h 1,rough_gap h 2,rough_gap h 3,rough_gap h 4]

theorem shape6 {a x : Vec 6} (e : Env H X t B) (h : Cold H B a x) :
    ∀ i, |(a i:ℝ)-logScale H/(6*log 2)| ≤ wide H B := by
  have hs := unit_x h 0
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero] at hs
  change f x 0 + (f x 1 + (f x 2 + (f x 3 + (f x 4 + (f x 5 + 0))))) = 1 at hs
  obtain ⟨l,u⟩ := limits e h
  have ch := MX87margin.cover6 (a:=f x 0) (b:=f x 1) (c:=f x 2) (d:=f x 3) (e:=f x 4) (f:=f x 5)
    l u (by linarith) (minimum e h 0) (growing h (by decide)) (growing h (by decide)) (growing h (by decide)) (growing h (by decide)) (growing h (by decide))
  rcases ch with c|c|c|c|m
  · exact (h.miss (lane6_0 h.live.1 h.live.2 c)).elim
  · exact (h.miss (lane6_1 h.live.1 h.live.2 c)).elim
  · exact (h.miss (lane6_2 h.live.1 h.live.2 c)).elim
  · exact (h.miss (lane6_3 h.live.1 h.live.2 c)).elim
  intro i
  apply single_gap e h
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp m.1).1,(abs_le.mp m.2).2,
    growing h (Fin.zero_le i),growing h (show i ≤ (5:Fin 6) by omega)]

theorem shape7 {a x : Vec 7} (e : Env H X t B) (h : Cold H B a x) :
    False := by
  have hs := unit_x h 0
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero] at hs
  change f x 0 + (f x 1 + (f x 2 + (f x 3 + (f x 4 + (f x 5 + (f x 6 + 0)))))) = 1 at hs
  obtain ⟨l,u⟩ := limits e h
  have ch := MX87margin.cover7 (a:=f x 0) (b:=f x 1) (c:=f x 2) (d:=f x 3) (e:=f x 4) (f:=f x 5) (g:=f x 6)
    l u (by linarith) (minimum e h 0) (growing h (by decide)) (growing h (by decide)) (growing h (by decide)) (growing h (by decide)) (growing h (by decide)) (growing h (by decide))
  exact h.miss (lane7_0 h.live.1 h.live.2 ch)
end MX88
