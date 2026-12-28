import Clash89
import Records89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}


theorem firstPrime (hn : n ∈ part H t) (ht : t ≤ H/2) :
    n.minFac ∈ pool H := by
  obtain ⟨hw,hz,hy⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hw
  have hp := Nat.minFac_prime (show n≠1 by rintro rfl; exact hy (by simp [rough]))
  have hd := Nat.minFac_dvd n
  have hmin := hz _ (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)
  unfold rough at hy
  push Not at hy
  obtain ⟨p,hp',he⟩ := hy
  have hw := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp').two_le
    (Nat.dvd_of_mem_primeFactors hp')
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd (by omega : 0<n) hd).trans
    (by omega)⟩,hp,hmin,(Nat.cast_le.mpr hw).trans he⟩

theorem movedEdge (a : Scale H) (hp : p ∈ band H i) (hv : v ∈ band H i)
    (hle : p≤v) (hu : m*v≤H) : m*v-m*p ≤ rim H := by
  have ht : 0<T H := by linarith [a.th]
  have he := (spacing a hp hv).1
  apply Nat.le_floor
  rw [Nat.cast_sub (Nat.mul_le_mul_left m hle),Nat.cast_mul,Nat.cast_mul,le_div_iff₀ ht]
  have hm : (m:ℝ)*v ≤ H := by exact_mod_cast hu
  rw [←mul_sub,mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m)).trans hm

theorem noEdge (a : Scale H) (ht : t≤H/2) (hi : i ∈ indices H) (hp : p ∈ band H i)
    (hw : m*p ∈ Ioc (Labels.lower H) t) (he : m*p ∉ edges H t) :
    Labels.lower H < m*left H i ∧ m*right H i ≤ t := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hw
  obtain ⟨h₁,h₂,f⟩ := ends hi
  obtain ⟨h₃,h₄⟩ := f p hp
  have h5 : m*right H i ≤ H := by
    have hc := Nat.mul_le_mul_left m (spacing a hp h₂).2
    rw [mul_left_comm m 2 p] at hc
    omega
  have lb := movedEdge a h₁ hp h₃ (by omega : m*p≤H)
  have ub := movedEdge a hp h₂ h₄ h5
  simp only [edges,mem_union,mem_Icc] at he
  omega

theorem restored (a : Scale H) (hx : H≤X) (ht : t ≤ H/2)
    (hn : n ∈ part H t) (hd : n ∉ damage H X t) (hm : tau n ≤ logScale H^40) :
    n ∈ image89 H X t := by
  have hw := (mem_filter.mp hn).1
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hw
  obtain ⟨hed,hc,hs⟩ : n ∉ edges H t ∧ n ∉ clashes H ∧
      n ∉ MX78.spoiled (MX77.y0 H) X := by
    have h : n ∉ (edges H t ∪ clashes H) ∪ MX78.spoiled (MX77.y0 H) X :=
      fun he => hd (mem_inter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he⟩)
    simp only [mem_union,not_or] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  let p := n.minFac
  let i := key H p
  have hp : p ∈ pool H := firstPrime hn ht
  have hi : i ∈ indices H := mem_image_of_mem _ hp
  have hb : p ∈ band H i := mem_filter.mpr ⟨hp,rfl⟩
  have hpr := (inBand hb).2.2.1
  have hpos := hpr.pos
  let m := n/p
  have he : m*p = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have hdm : m ∣ n := ⟨p,he.symm⟩
  have hmp : 0<m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (he.trans_ne (by omega : n ≠ 0)))
  have hrs : rough (Zed H) n := (mem_filter.mp hn).2.1
  have cop : m.Coprime X := by
    apply Nat.coprime_of_dvd
    intro v hv hvm hvX
    have hdn := hvm.trans hdm
    have hz := a.low.trans_lt (hrs _ (Nat.mem_primeFactors.mpr ⟨hv,hdn,by omega⟩))
    exact hs (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,v,
      Nat.mem_primeFactors.mpr ⟨hv,hvX,by omega⟩,Nat.cast_lt.mp hz,hdn⟩)
  have hR : rough (right H i) m := by
    intro v hv
    obtain ⟨pr,hv,_⟩ := Nat.mem_primeFactors.mp hv
    by_contra! hle
    have hvp : p≤v := Nat.minFac_le_of_dvd pr.two_le (hv.trans hdm)
    have hvb : v ∈ band H i := by
      rw [complete a hi]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨((ends hi).2.2 p hb).1.trans hvp,
        Nat.cast_le.mp hle⟩,pr⟩
    have hvn : v ∈ neighbors H p := mem_filter.mpr ⟨hvb,hvp⟩
    apply hc
    exact mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨v,hvn,MX55.has_multiple (by omega)
      (by omega) (by rw [←he,mul_comm p];exact Nat.mul_dvd_mul_right hv p)⟩⟩
  obtain ⟨ha,hu'⟩ := noEdge (m:=m) a ht hi hb (he.symm ▸ hw) (by rwa [he])
  have hm' : m ∈ goodM H X t i :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hmp,(Nat.le_of_dvd (by omega : 0<n) hdm).trans hu⟩,
      hR,cop,ha,hu',(tau_mono hdm (by omega)).trans hm⟩
  exact mem_image.mpr ⟨⟨i,m,p⟩,mem_sigma.mpr ⟨hi,mem_product.mpr ⟨hm',hb⟩⟩,he⟩
end MX89
