import Free88
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

open ArithmeticFunction
open MX87 (smooth87)
def dz (r : ℕ) : AF := (zeta : AF)^r
def muZ (Z : ℝ) : AF :=
  ⟨fun n => if smooth87 Z n then (moebius n:ℝ) else 0, by simp⟩
def bj (Z : ℝ) (j : ℕ) : AF := muZ Z ^ j

theorem tau_mono (hd : d ∣ n) (hn : 0 < n) : tau d ≤ tau n := by
  apply Nat.cast_le.mpr
  apply card_le_card
  exact fun x hx => Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hx).trans hd,hn.ne'⟩

theorem tau_one (hn : 0 < n) : 1 ≤ tau n := by
  unfold tau
  exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hn.ne'⟩⟩ : 0 < n.divisors.card)

theorem dz_rec (j n : ℕ) : dz (j+1) n = ∑ d ∈ n.divisors, dz j d := by
  unfold dz;rw [pow_succ,coe_mul_zeta_apply]

theorem dz_one (j : ℕ) : dz j 1 = 1 := by
  induction j with
  | zero => simp [dz]
  | succ j h => simp [dz_rec,h]

theorem dz_pos (j n : ℕ) : 0 ≤ dz j n := by
  induction j generalizing n with
  | zero => simp [dz,one_apply];split <;> norm_num
  | succ j h => rw [dz_rec]; exact sum_nonneg fun d _ => h d

theorem dz_bound (j : ℕ) (hn : 0 < n) : dz (j+1) n ≤ tau n ^ j := by
  induction j generalizing n with
  | zero => simp [dz,zeta_apply,hn.ne']
  | succ j h =>
    rw [dz_rec]
    apply le_trans (b:=∑ _d ∈ n.divisors, tau n ^ j)
    · exact sum_le_sum fun d hd => (h (Nat.pos_of_mem_divisors hd)).trans
        (pow_le_pow_left₀ (tn _) (tau_mono (Nat.dvd_of_mem_divisors hd) hn) _)
    rw [sum_const,nsmul_eq_mul,pow_succ'];rfl

theorem prime_dz (hp : p.Prime) (j : ℕ) : dz j p = j := by
  have hd : p.divisors = {1,p} := by
    ext d
    rw [Nat.mem_divisors, and_iff_left hp.ne_zero,mem_insert,mem_singleton]
    exact (Nat.dvd_prime hp)
  induction j with
  | zero => simp [dz,one_apply,hp.ne_one]
  | succ j h =>
    rw [dz_rec,hd,sum_pair hp.ne_one.symm,dz_one,h];push_cast;ring

theorem attached (hp : p.Prime) (hc : m.Coprime p) (j : ℕ) :
    dz j (m*p) = j * dz j m := by
  have h : (dz j).IsMultiplicative := isMultiplicative_zeta.natCast.pow
  rw [h.map_mul_of_coprime hc,prime_dz hp,mul_comm]

theorem smooth_down (h : smooth87 Z n) (hd : d ∣ n) (hn : 0<n) : smooth87 Z d := by
  intro p hp
  obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp hp
  exact h p (Nat.mem_primeFactors.mpr ⟨pr,pd.trans hd,hn.ne'⟩)

theorem rough_down (h : rough Z n) (hd : d ∣ n) (hn : 0<n) : rough Z d := by
  intro p hp
  obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp hp
  exact h p (Nat.mem_primeFactors.mpr ⟨pr,pd.trans hd,hn.ne'⟩)

theorem split_dense {u : ℕ} (hu : 0<u) (hv : 0<v) (su : smooth87 Z u) (rv : rough Z v) :
    MX87.dense Z (u*v) = u.divisors := by
  ext d
  constructor
  · intro hd
    obtain ⟨hm,hs⟩ := mem_filter.mp hd
    have hc : d.Coprime v := by
      apply Nat.coprime_of_dvd
      intro p hp hpd hpv
      exact (rv p (Nat.mem_primeFactors.mpr ⟨hp,hpv,hv.ne'⟩)).not_ge
        (hs p (Nat.mem_primeFactors.mpr ⟨hp,hpd,(Nat.pos_of_mem_divisors hm).ne'⟩))
    exact Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_right (Nat.dvd_of_mem_divisors hm),hu.ne'⟩
  intro hd
  have hh := Nat.dvd_of_mem_divisors hd
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hh.trans (dvd_mul_right _ _),by positivity⟩,
    smooth_down su hh hu⟩

theorem sieve (Z : ℝ) : muZ Z * (zeta:AF) = keep Z (zeta:AF) := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  obtain ⟨u,v,rfl,_,su,rv⟩ := MX87.split87 (Nat.pos_of_ne_zero hn) Z
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hn
  have eq : rough Z (u*v) ↔ u=1 := by
    constructor
    · intro h
      by_contra ne
      have hp := Nat.minFac_prime ne
      have hm := Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd u,hu⟩
      exact (rough_down h (dvd_mul_right u v) (Nat.pos_of_ne_zero hn) _ hm).not_ge (su _ hm)
    rintro rfl; simpa using rv
  have hem : (∑ d ∈ u.divisors, (moebius d:ℝ)) = (1:AF) u := by
    simpa only [coe_mul_zeta_apply,ArithmeticFunction.intCoe_apply] using congrArg (fun z : AF => z u) (coe_moebius_mul_coe_zeta (R:=ℝ))
  rw [coe_mul_zeta_apply]
  change (∑ d ∈ (u*v).divisors, if smooth87 Z d then (moebius d:ℝ) else 0) =
    if rough Z (u*v) then (zeta:AF) (u*v) else 0
  rw [←sum_filter]
  change (∑ d ∈ MX87.dense Z (u*v), (moebius d:ℝ)) = _
  rw [split_dense (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv) su rv,hem,one_apply]
  simp [eq,zeta_apply,hn]

theorem expand (j : ℕ) (Z : ℝ) : MX86.divRough Z j = bj Z j * dz j := by
  rw [bj,dz,←mul_pow,sieve,MX86.rough_all]
  have h : keep Z (zeta:AF) = 1+MX48.F Z := by
    simpa [MX86.divRough] using MX86.rough_all Z 1
  rw [h]

theorem major (Z : ℝ) (j n : ℕ) : |bj Z j n| ≤ dz j n := by
  induction j generalizing n with
  | zero => simp [bj,dz,one_apply];split <;> norm_num
  | succ j h =>
    unfold bj
    rw [pow_succ,mul_apply,dz_rec,Nat.sum_divisorsAntidiagonal (fun x y => (muZ Z^j) x * muZ Z y)]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro d hd
    have hh : |muZ Z (n/d)| ≤ 1 := by
      change |if smooth87 Z (n/d) then (moebius (n/d):ℝ) else 0| ≤ 1
      split
      · exact_mod_cast (abs_moebius_le_one (n:=n/d))
      norm_num
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans (h d)

theorem supported (h : bj Z j n ≠ 0) : smooth87 Z n := by
  induction j generalizing n with
  | zero =>
    by_cases he : n=1
    · simp [he,smooth87]
    simp [bj,one_apply,he] at h
  | succ j ih =>
    rw [bj,pow_succ,mul_apply] at h
    obtain ⟨⟨a,b⟩,ha,hb⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨he,hp⟩ := Nat.mem_divisorsAntidiagonal.mp ha
    change a*b=n at he
    subst n
    obtain ⟨f,g⟩ := mul_ne_zero_iff.mp hb
    have s : smooth87 Z b := by
      by_contra h'
      exact g (if_neg h' : (if smooth87 Z b then (moebius b:ℝ) else 0) = 0)
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hp
    simpa only [smooth87,Nat.primeFactors_mul h₁ h₂,forall_mem_union] using And.intro (ih f) s
end MX89
