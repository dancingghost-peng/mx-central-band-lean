import Delete72
import Sieve63
open Finset Filter
noncomputable section
namespace MX72
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX63.Central (localDen)
variable {P V Q : Finset ℕ} {v : ℕ}

def pack (v : ℕ) (S : Finset ℕ) := v*(∏ p ∈ S, p)

def pass (P : Finset ℕ) (q : ℕ) := ∀ p ∈ P, ¬p ∣ q
def sift (P : Finset ℕ) (v m : ℕ) := v ∣ m ∧ pass P (m/v)
def okP (H X : ℕ) (P : Finset ℕ) :=
  ∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ cut H ∧ ¬p ∣ X

theorem clear (hx : x ∈ keep H X t e) (hp : okP H X P) {S : Finset ℕ} (hs : S ⊆ P) :
    x.prod.Coprime (∏ p ∈ S, p) ∧ X.Coprime (∏ p ∈ S, p) := by
  obtain ⟨hn,hr⟩ := MX71.axes (mem_filter.mp (mem_filter.mp hx).1).1
  constructor
  · by_contra hh
    obtain ⟨p,hpr,hd,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    obtain ⟨p',hm,hg⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hg
    have hpp := hp p' (hs hm)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hpr hpp.1).mp hg
    exact (hr p (Nat.mem_primeFactors.mpr ⟨hpr,hd,hn.ne'⟩)).not_ge hpp.2.1
  by_contra hh
  obtain ⟨p,hpr,hd,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  obtain ⟨p',hm,hg⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hg
  have hpp := hp p' (hs hm)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hpr hpp.1).mp hg
  exact hpp.2.2 hd

theorem true_switch (hx : x ∈ keep H X t e) (ht : t < X) (hv : v ∣ X-x.prod) :
    0 < v ∧ 0 < (X-x.prod)/v ∧ X.Coprime v ∧ X.Coprime ((X-x.prod)/v) ∧
      X-x.prod = ((X-x.prod)/v)*v := by
  have hu := (mem_filter.mp (mem_filter.mp hx).1).2.2
  have he : X-x.prod = ((X-x.prod)/v)*v := (Nat.div_mul_cancel hv).symm
  have hp : 0 < X-x.prod := by omega
  have h := (Nat.coprime_self_sub_right (hu.trans ht.le)).mpr (mem_filter.mp hx).2.symm
  rw [he,Nat.coprime_mul_iff_right] at h
  exact ⟨Nat.pos_of_dvd_of_pos hv hp,Nat.div_pos (Nat.le_of_dvd hp hv) (Nat.pos_of_dvd_of_pos hv hp),
    h.2,h.1,he⟩

theorem sieve_row (m : ℕ) (hv : 0 < v) (hp : ∀ p ∈ P, Nat.Prime p) (k : ℕ) :
    (if sift P v m then (1:ℝ) else 0) ≤
    ∑ j ∈ range (2*k+1), ∑ S ∈ P.powersetCard j,
      (-1:ℝ)^j * (if pack v S ∣ m then 1 else 0) := by
  by_cases hh : v ∣ m
  · have h := MX63.Central.upper (X:=m) (n:=0) (q:=m/v)
      (show m-0 = m/v*v by rw [Nat.sub_zero,Nat.div_mul_cancel hh]) hv P hp k
    have eq (j : ℕ) :
        (∑ S ∈ P.powersetCard j, if pack v S ∣ m then (1:ℝ) else 0) =
          (((P.powersetCard j).filter fun S => pack v S ∣ m).card:ℝ) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp only [sift,hh,true_and,pass,←Finset.mul_sum,eq]
    unfold pack
    rw [Nat.sub_zero] at h
    exact_mod_cast h
  have he (S : Finset ℕ) : ¬pack v S ∣ m := fun f => hh ((dvd_mul_right v _).trans f)
  simp [sift,hh,he]

def D (H X t w : ℕ) (e : MX48.Ax) :=
  ∑ x ∈ keep H X t e, residue X w x.prod

def pop (H X t v : ℕ) (e : MX48.Ax) :=
  ((keep H X t e).filter (fun x => x.prod.Coprime v)).card

def den (v : ℕ) (S : Finset ℕ) := (Nat.totient v:ℝ) * ∏ p ∈ S, (localDen v p:ℝ)

theorem center_price (ht : t < X) (hp : okP H X P) (v : ℕ) (e : MX48.Ax)
    {S : Finset ℕ} (hs : S ⊆ P) :
    (∑ x ∈ keep H X t e, if pack v S ∣ X-x.prod then (1:ℝ) else 0) =
      D H X t (pack v S) e + (pop H X t v e:ℝ)/den v S := by
  have he : den v S = (Nat.totient (pack v S):ℝ) := by
    rw [pack,MX63.Central.price v (fun p h => (hp p (hs h)).1),Nat.cast_mul,Nat.cast_prod]
    rfl
  have hg : (pop H X t v e:ℝ)/den v S =
      ∑ x ∈ keep H X t e, if x.prod.Coprime v then 1/den v S else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one];rfl
  rw [hg,D,← sum_add_distrib,he]
  apply sum_congr rfl
  intro x hx
  have hu := (mem_filter.mp (mem_filter.mp hx).1).2.2
  have hc : x.prod.Coprime (pack v S) ↔ x.prod.Coprime v := by
    rw [pack,Nat.coprime_mul_iff_right,and_iff_left (clear hx hp hs).1]
  have hq : x.prod % pack v S = X % pack v S ↔ pack v S ∣ X-x.prod :=
    Nat.modEq_iff_dvd' (hu.trans ht.le)
  simp only [residue,hc,hq,sub_add_cancel]
end MX72
