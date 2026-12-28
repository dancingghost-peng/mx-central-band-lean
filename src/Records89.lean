import Bins89
import Tail89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

open MX79 (PrimeBand)
def safe (H X t i m : ℕ) := rough (right H i) m ∧ m.Coprime X ∧
  Labels.lower H < m*left H i ∧ m*right H i ≤ t ∧ tau m ≤ logScale H ^ 40
def coeff (H X t j i m : ℕ) := if safe H X t i m then dz j m / logScale H ^ 40 else 0
def goodM (H X t i : ℕ) := (Icc 1 t).filter (safe H X t i)
abbrev Triple := Σ _i : ℕ, ℕ × ℕ
def records (H X t : ℕ) := (indices H).sigma fun i => goodM H X t i ×ˢ band H i
def value (u : Triple) := u.2.1*u.2.2
def image89 (H X t : ℕ) := (records H X t).image value
def part (H t : ℕ) := (Ioc (Labels.lower H) t).filter
  (fun n => rough (Zed H) n ∧ ¬rough (cut H) n)
def rest (H X t : ℕ) := part H t \ image89 H X t

theorem parts {u : Triple} (h : u ∈ records H X t) :
    u.1 ∈ indices H ∧ u.2.1 ∈ Icc 1 t ∧ safe H X t u.1 u.2.1 ∧ u.2.2 ∈ band H u.1 := by
  obtain ⟨hi,hp⟩ := mem_sigma.mp h
  obtain ⟨hm,hq⟩ := mem_product.mp hp
  exact ⟨hi,(mem_filter.mp hm).1,(mem_filter.mp hm).2,hq⟩

theorem inside (hi : i ∈ indices H) (s : safe H X t i m) (hp : p ∈ band H i) :
    Labels.lower H < m*p ∧ m*p ≤ t := by
  obtain ⟨hl,hu⟩ := (ends hi).2.2 p hp
  exact ⟨s.2.2.1.trans_le (Nat.mul_le_mul_left _ hl),
    (Nat.mul_le_mul_left _ hu).trans s.2.2.2.1⟩

theorem unit (hi : i ∈ indices H) (s : safe H X t i m)
    (hm : 0<m) (hp : p ∈ band H i) : m.Coprime p := by
  apply Nat.coprime_of_dvd
  intro v hv hvm hvp
  have h := (Nat.prime_dvd_prime_iff_eq hv (inBand hp).2.2.1).mp hvp
  subst v
  exact (s.1 p (Nat.mem_primeFactors.mpr ⟨(inBand hp).2.2.1,hvm,hm.ne'⟩)).not_ge
    (Nat.cast_le.mpr ((ends hi).2.2 p hp).2)

theorem two_min (hi : i ∈ indices H) (s : safe H X t i m) (hm : 0<m)
    (hp : p ∈ band H i) (hv : v.Prime) (hd : v ∣ m*p) : p≤v := by
  rcases hv.dvd_mul.mp hd with h|h
  · have hv' := s.1 v (Nat.mem_primeFactors.mpr ⟨hv,h,hm.ne'⟩)
    exact ((ends hi).2.2 p hp).2.trans (Nat.cast_le.mp hv'.le)
  exact (Nat.prime_dvd_prime_iff_eq hv (inBand hp).2.2.1 |>.mp h).ge

theorem injective : Set.InjOn value ↑(records H X t) := by
  rintro ⟨i,m,p⟩ hf ⟨i',m',p'⟩ hg e
  obtain ⟨hi,hm,hs,hp⟩ := parts hf
  obtain ⟨hi',hm',hs',hp'⟩ := parts hg
  change m*p=m'*p' at e
  have h : p=p' := by
    apply le_antisymm
    · apply two_min hi hs (mem_Icc.mp hm).1 hp (inBand hp').2.2.1
      change p' ∣ m*p;rw [e];exact dvd_mul_left ..
    · apply two_min hi' hs' (mem_Icc.mp hm').1 hp' (inBand hp).2.2.1
      change p ∣ m'*p';rw [←e];exact dvd_mul_left ..
  have e' : i=i' := by
    have h1 : key H p = i := (inBand hp).2.2.2.2.2
    have h2 : key H p' = i' := (inBand hp').2.2.2.2.2
    rw [←h1,←h2,h]
  have hm : m=m' := Nat.eq_of_mul_eq_mul_right (by exact (inBand hp).1 : 0<p)
    (by simpa only [←h] using e)
  rw [e',hm,h]

theorem subset : image89 H X t ⊆ part H t := by
  intro n h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  obtain ⟨hi,hm,hs,hp⟩ := parts hu
  have hv := inside hi hs hp
  have hf : 0 < value u := Nat.mul_pos (mem_Icc.mp hm).1 (inBand hp).1
  refine mem_filter.mpr ⟨mem_Ioc.mpr hv,?_,?_⟩
  · intro v hv
    obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp hv
    exact (inBand hp).2.2.2.1.trans_le (Nat.cast_le.mpr (two_min hi hs (mem_Icc.mp hm).1 hp pr pd))
  intro hh
  exact (hh u.2.2 (Nat.mem_primeFactors.mpr ⟨(inBand hp).2.2.1,dvd_mul_left ..,hf.ne'⟩)).not_ge
    (inBand hp).2.2.2.2.1

theorem coefs (a : Scale H) (hj : 1≤j) (hj' : j≤3) (hi : i ∈ indices H) :
    MX78.CoeffWindow H X t (coeff H X t j i) (band H i) := by
  have hh := a.room.pos
  constructor
  · intro m hm
    have hp := tn m
    unfold coeff
    split
    next h =>
      refine ⟨div_nonneg (dz_pos ..) (by positivity),?_⟩
      refine le_trans (b:=tau m) ?_ (le_mul_of_one_le_left hp (by norm_num [MX53.B]))
      rw [div_le_iff₀ (by positivity)]
      refine (major_three hj hj' hm).trans ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left h.2.2.2.2 hp
    exact ⟨le_rfl,mul_nonneg (zero_le_one.trans MX53.bp) hp⟩
  intro m _ hn
  have h : safe H X t i m := by
    by_contra h;exact hn (if_neg h)
  exact ⟨h.2.1,fun _ => inside hi h⟩
end MX89
