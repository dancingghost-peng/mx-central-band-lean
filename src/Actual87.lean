import Cover87
import MergedB87
import MergedT87
open Finset Filter
noncomputable section
namespace MX87
open MX MX19 MX48 MX49 Real
open MX83 (kBase jBase size3 jAxis kStart)
open MX77 (m0)
open MX71 (oneBox)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
open scoped Classical

def width87 (H n : ℕ) (B : ℝ) :=
  (|B|+430)*log (logScale H)/log n

variable {H X d n j k m : ℕ} {B z b v : ℝ} {x : Four}

theorem width_ok (s : Small H (|B|+430)) (a : MX53.Room H)
    (hl : Labels.lower H < n) (hu : n ≤ H/2) :
    0 < width87 H n B ∧ width87 H n B < 1/100000 := by
  have h := (s.mass hl hu).1
  rw [logb,le_div_iff₀ (log_pos s.bigR)] at h
  have hp := log_pos s.bigR
  have hz := s.thin
  have hL := (log_pos (by norm_num : (1:ℝ)<2)).trans_le (MX72.two_log a)
  unfold ε at h hz
  have ht : 0 < log n := by linarith
  unfold width87
  exact ⟨by positivity,(div_lt_iff₀ ht).mpr (by linarith)⟩

theorem far (a : MX53.Room H) (hl : Labels.lower H < x.prod) (hp : 1 < x.prod)
    (hk : 0 < x.k) (hj : 0 < x.j)
    (h : 1/2 + width87 H x.prod B < MX48.slope x x.j + MX48.slope x x.k) :
    MX72.Far H B (x.k*x.j) := by
  have hn := log_pos (by exact_mod_cast hp : (1:ℝ)<x.prod)
  unfold MX48.slope width87 at h
  rw [←add_div] at h
  have h₁ := (lt_div_iff₀ hn).mp h
  rw [add_mul,div_mul_cancel₀ _ hn.ne'] at h₁
  have h₂ := log_le_log (by have := a.pos;have := a.big;positivity)
    (Nat.lt_of_floor_lt hl : (H:ℝ)/logScale H^20 < x.prod).le
  have hh : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H from lt_of_lt_of_le (by decide) a.big)
  rw [log_div hh.ne' (pow_pos a.pos 20).ne',log_pow] at h₂
  push_cast at h₂
  have h₃ : logScale H = log 2 + log H := log_mul (by norm_num) hh.ne'
  unfold MX72.Far
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  linarith [MX72.two_log a,log_nonneg a.oneL]

theorem gap (a : MX53.Room H) (hd : d ∈ bands (moduli H X B))
    (mx' : m*(x.k*x.j) ≤ H) (nx : x.k*x.j ≤ 4*n)
    (m0 : 0<m) (n0 : 0<n) (hp : 0<x.k*x.j)
    (hf : MX72.Far H B (x.k*x.j)) :
    m ≤ (Qs d).n ∧ logScale H ^ 400 ≤ (n:ℝ)/(Qs d).n := by
  have hl := a.pos
  have q0 := (Qs d).pos
  have p0 : 0 < (↑(x.k*x.j):ℝ) := by exact_mod_cast hp
  have mh := (log_le_log (by positivity)
    (by exact_mod_cast mx' : (m:ℝ)*↑(x.k*x.j) ≤ H)).trans a.lo
  have nh := log_le_log p0 (by exact_mod_cast nx : (↑(x.k*x.j):ℝ) ≤ 4*n)
  rw [log_mul (by positivity) p0.ne'] at mh
  rw [log_mul (by norm_num) (by positivity),show (4:ℝ)=2*2 by norm_num,
    log_mul (by norm_num) (by norm_num)] at nh
  obtain ⟨l,r⟩ := MX72.boundQ a hd
  have h₂ := MX72.two_log a
  have h₀ := log_nonneg a.oneL
  unfold MX72.Far at hf
  constructor
  · exact_mod_cast (log_le_log_iff (by positivity : (0:ℝ)<m)
      (by positivity : (0:ℝ)<(Qs d).n)).mp (by linarith)
  · rw [le_div_iff₀ (by positivity),
      ←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    push_cast
    linarith

theorem prime_axis (s : Small H B) (hj : logb H j ≤ 24/100) (hj₀ : 0 < j)
    {p : ℕ} (hp : 1 < p) (hu : p < 2*j) (hr : rough (cut H) p) : p.Prime := by
  have hh := s.bigR
  have hm : 0 < p := by omega
  have he := log_lt_log (by positivity) (by exact_mod_cast hu : (p:ℝ)<2*j)
  rw [log_mul (by norm_num) (by positivity)] at he
  rw [logb,div_le_iff₀ (log_pos hh)] at hj
  have ht := s.tiny
  unfold ε at ht
  have hlow : (p:ℝ) < cut H ^2 := by
    rw [cut,←log_lt_log_iff (by positivity) (by positivity),log_pow,log_rpow (zero_lt_one.trans hh)]
    push_cast
    linarith [log_pos hh]
  by_contra hnp
  have hi := hr p.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,hm.ne'⟩)
  have hv := hlow.trans_le (pow_le_pow_left₀ (by unfold cut;positivity) hi.le 2)
  exact (not_lt_of_ge (Nat.minFac_sq_le_self hm hnp)) (by exact_mod_cast hv)

def tag (j k m : ℕ) : Ax := ![j,0,k,m]
def alt (e : Ax) : Ax := ![0,e 0,e 1+e 2,e 3]
theorem scales (e : Ax) :
    (oneBox (alt e)).j = jBase e ∧
    (oneBox (alt e)).k.n = kBase e false ∧
    (oneBox (alt e)).m.n = m0 e := by
  simp [oneBox,alt,MX66G.baseK,jBase,kBase,kStart,m0,MX48.low,MX48.row,pow_add,mul_comm]

structure Point (H : ℕ) (x : Four) (e : Ax) : Prop where
  flat : x.v=1
  lo : Labels.lower H < x.prod
  hi : x.prod ≤ H/2
  inner : jBase e ≤ x.j ∧ x.j < 2*jBase e
  mid : kBase e false ≤ x.k ∧ x.k < 2*kBase e false
  outside : m0 e ≤ x.u ∧ x.u < 2*m0 e

theorem locate (hx : x.v=1) (hl : Labels.lower H < x.prod) (hu : x.prod ≤ H/2) :
    Point H x (tag (Nat.log 2 x.j) (Nat.log 2 x.k) (Nat.log 2 x.u)) := by
  have ht : 0<x.prod := by omega
  rw [Four.prod,hx,mul_one] at ht
  have hu' := (Nat.pos_of_mul_pos_right ht)
  have hh (r : ℕ) (hr : 0 < r) : 2^Nat.log 2 r ≤ r ∧ r < 2*2^Nat.log 2 r := by
    refine ⟨Nat.pow_log_le_self _ hr.ne',?_⟩
    rw [mul_comm,←pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) r
  refine ⟨hx,hl,hu,?_,?_,?_⟩
  · simpa [jBase,MX48.low,MX48.row,tag] using hh x.j (Nat.pos_of_mul_pos_left hu')
  · simpa [kBase,kStart,MX48.low,MX48.row,tag] using hh x.k (Nat.pos_of_mul_pos_right hu')
  · simpa [m0,MX48.low,MX48.row,tag] using hh x.u (Nat.pos_of_mul_pos_left ht)

theorem realize (s : Small H B) (a : MX53.Room H) (hd : d ∈ bands (moduli H X B))
    {e : Ax} (p : Point H x e) (hj : 13/100 ≤ MX48.slope x x.j)
    (g : usable (width87 H x.prod B) (MX48.slope x x.j) (MX48.slope x x.k)) :
    let n := size3 e false
    ((H:ℝ)/logScale H^20 < 16*(n:ℝ) ∧ n ≤ H) ∧
    (∀ q ∈ jAxis H e, Nat.Prime q) ∧
    (MX87B.Lengths87 H e false d (MX48.slope x x.j) (MX48.slope x x.k) (MX48.slope x x.u) ∨
      MX87T.Prepared H (alt e) d) := by
  intro n
  have jp := MX87B.jp e
  have kp := MX87B.kp e false
  have mp := MX87B.mp e
  have jp' := jp.trans_le p.inner.1
  have kp' := kp.trans_le p.mid.1
  have mp' := mp.trans_le p.outside.1
  have hn : 1 < x.prod := by
    have h := (s.mass p.lo p.hi).1
    rw [logb,le_div_iff₀ (log_pos s.bigR)] at h
    have h₁ : 0 < log x.prod := by unfold ε at h;linarith [log_pos s.bigR]
    have hp : 0 < x.prod := by have := p.lo;omega
    exact_mod_cast (log_lt_log_iff (by norm_num : (0:ℝ)<1) (by positivity : (0:ℝ)<x.prod)).mp (by simpa using h₁)
  have hz := log_pos (by exact_mod_cast hn : (1:ℝ)<x.prod)
  have sum : MX48.slope x x.j + MX48.slope x x.k + MX48.slope x x.u = 1 := by
    unfold MX48.slope
    rw [←add_div,←add_div,div_eq_iff hz.ne',one_mul,Four.prod,p.flat,mul_one]
    push_cast
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    ring
  have l₁ : 0 ≤ MX48.slope x x.u := div_nonneg (log_nonneg (by exact_mod_cast mp')) hz.le
  have l₂ : 0 ≤ MX48.slope x x.k := div_nonneg (log_nonneg (by exact_mod_cast kp')) hz.le
  have hlog := (log_pos (by norm_num : (1:ℝ)<2)).trans_le (MX72.two_log a)
  have hw : 0 ≤ width87 H x.prod B := by unfold width87;positivity
  obtain ⟨hjK,hsm,rt⟩ := split hw hj g
  have sj := s.drift p.lo p.hi jp p.inner.1 p.inner.2 (by linarith) (by linarith)
  have sk := s.drift p.lo p.hi kp p.mid.1 p.mid.2 l₂ (by linarith)
  have sm := s.drift p.lo p.hi mp p.outside.1 p.outside.2 l₁ (by linarith)
  have lt : x.prod ≤ H := by have := p.hi; omega
  have val : x.prod = x.k*x.j*x.u := by rw [Four.prod,p.flat,mul_one]
  have nlo : n ≤ H := by
    apply le_trans _ lt
    rw [val,mul_comm]
    exact Nat.mul_le_mul p.outside.1 (Nat.mul_le_mul p.mid.1 p.inner.1)
  have nhi : (H:ℝ)/logScale H^20 < 16*(n:ℝ) := by
    apply (Nat.lt_of_floor_lt p.lo : (H:ℝ)/logScale H^20 < x.prod).trans_le
    have hv := Nat.mul_le_mul (Nat.mul_le_mul p.mid.2.le p.inner.2.le) p.outside.2.le
    rw [val]
    exact_mod_cast hv.trans (by dsimp [n,size3];nlinarith [Nat.zero_le (m0 e*(kBase e false*jBase e))] :
      2*kBase e false*(2*jBase e)*(2*m0 e) ≤ 16*n)
  have hq := s.qlog (Q:=moduli H X B) (fun _ h => (mem_filter.mp h).2.1) (fun _ h => moduli_gt _ _ _ _ h) hd
  refine ⟨⟨nhi,nlo⟩,?_,?_⟩
  · intro q h
    obtain ⟨hr,hp,hf⟩ := mem_filter.mp h
    exact prime_axis s (sj.2.trans g.2.1.le) jp hp (mem_Ico.mp hr).2 hf
  have hf := far a p.lo hn kp' jp' g.1
  have mx : m0 e*(x.k*x.j) ≤ H := (Nat.mul_le_mul_right _ p.outside.1).trans
    (by rw [mul_comm,←val];exact lt)
  have nx : x.k*x.j ≤ 4*(kBase e false*jBase e) :=
    (Nat.mul_le_mul p.mid.2.le p.inner.2.le).trans (by ring_nf;exact le_rfl)
  obtain ⟨l,r⟩ := gap a hd mx nx mp (Nat.mul_pos kp jp) (Nat.mul_pos kp' jp') hf
  have te : 0 ≤ ε := by unfold ε;norm_num
  rcases rt with hr|hr
  · left
    exact ⟨s.big,s.tinyR,hq,⟨by linarith,le_rfl,hj,hjK,l₁,by linarith [g.1],by linarith [hr.1]⟩,
      sj.1,sj.2,by linarith,by linarith,sm.1,sm.2,l,r⟩
  right
  obtain ⟨ej,ek,em⟩ := scales e
  have vol : (oneBox (alt e)).m.n*(oneBox (alt e)).n.n ≤ H := by
    change (oneBox (alt e)).m.n*((oneBox (alt e)).k.n*(oneBox (alt e)).j) ≤ H
    rw [em,ek,ej];exact nlo
  have hs : x.k ≤ x.u := by
    have hk : MX48.slope x x.k ≤ MX48.slope x x.u := by linarith
    rw [MX48.slope,MX48.slope,div_le_div_iff_of_pos_right hz] at hk
    exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hk
  refine ⟨⟨⟨s.big,s.tinyR,hq,MX48.slope x x.u,MX48.slope x x.j,MX48.slope x x.k,0,
    ⟨by linarith,l₁,le_rfl,hj,hr,by linarith⟩,?_,?_,?_,?_,vol,?_,?_⟩⟩,?_,vol,?_⟩
  · rw [ej];exact sj.1
  · rw [ej];exact sj.2
  · rw [ek];linarith
  · rw [ek];linarith
  · rw [em];linarith
  · rw [em];linarith
  · unfold MX66G.FloorOK
    rw [em,ek,ej,← Nat.cast_mul,← Nat.cast_mul]
    exact nhi.le
  · rw [ek,em]
    have := p.mid.1
    have := p.outside.2
    omega
end MX87
#print axioms MX87.realize
