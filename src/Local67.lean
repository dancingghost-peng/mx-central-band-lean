import Character50
import Series58
open Finset Filter
noncomputable section
namespace MX67
open MX MX19 MX58 MX19.Estimate MX19.Estimate.Spec
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {p c z t B W m n : ℕ} {a b sg : ℤ}

def e (c : ℕ) (a : ℤ) : ℂ := 𝐞 ((a:ℝ)/c)

theorem e_eq (hc : 0 < c) (h : (a : ZMod c) = b) : e c a = e c b := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b c).mp h
  have hh : (b:ℝ) - a = (c:ℝ)*k := by exact_mod_cast hk
  unfold e
  rw [show (b:ℝ)/c = (a:ℝ)/c + k by field_simp; linarith,
    AddChar.map_add_eq_mul,Circle.coe_mul,(MX50.integral_char _).mpr ⟨k,rfl⟩,mul_one]

theorem e_lift (hp : 0 < p) (x : ℤ) : e (p*c) (p*x) = e c x := by
  unfold e
  push_cast
  rw [mul_div_mul_left _ _ (by positivity : (p:ℝ) ≠ 0)]

theorem e_right (hc : 0 < c) (x : ℤ) (u : ℕ) (h : (a : ZMod c) = b) :
    e (u*c) (x+u*a) = e (u*c) (x+u*b) := by
  by_cases hu : u = 0
  · simp [hu]
  apply e_eq (Nat.mul_pos (Nat.pos_of_ne_zero hu) hc)
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b c).mp h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Nat.cast_mul]
  exact ⟨k,by linear_combination (u:ℤ)*hk⟩

theorem inverse (h : z.Coprime t) (hd : c ∣ t) :
    (z : ZMod c)*(Nat.gcdA z t : ZMod c) = 1 := by
  have ha := Nat.gcd_eq_gcd_ab z t
  rw [h.gcd_eq_one] at ha
  have hh := congrArg (Int.cast : ℤ → ZMod c) ha
  push_cast at hh
  rw [(ZMod.natCast_eq_zero_iff t c).mpr hd, zero_mul,add_zero] at hh
  exact hh.symm

theorem uniq {x y u : ZMod c} (h : u*x = 1) (k : u*y = 1) : x = y := by
  calc x = x*(u*y) := by rw [k,mul_one]
       _ = (u*x)*y := by ring
       _ = y := by rw [h,one_mul]

theorem cpmod (z c : ℕ) : (z%c).Coprime c ↔ z.Coprime c := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec c z,Nat.gcd_comm]

theorem invmod (hz : z.Coprime t) (h : c ∣ t) :
    (Nat.gcdA z t : ZMod c) = Nat.gcdA (z%c) c := by
  apply uniq (inverse hz h)
  have he := inverse ((cpmod z c).mpr (hz.of_dvd_right h)) (dvd_refl c)
  rwa [ZMod.natCast_mod] at he

theorem as_sum (a b : ℤ) (c : ℕ) :
    signedKl a b c = ∑ z ∈ unitsK c, e c (a*z+b*Nat.gcdA z c) := by
  simp [signedKl,e,invK]

theorem kl_eq (hc : 0 < c) {a' : ℤ} (h : (a:ZMod c) = a') :
    signedKl a b c = signedKl a' b c := by
  rw [as_sum,as_sum]
  apply sum_congr rfl
  intro z _
  apply e_eq hc
  push_cast
  rw [h]

def lifts (p c : ℕ) := (range (p*c)).filter (fun z => z.Coprime c)
def term (p c : ℕ) (a b : ℤ) (z : ℕ) :=
  e (p*c) (a*z+p*(b*Nat.gcdA (z%c) c))

theorem good (hp : p.Prime) (hc : 0 < c) (a b : ℤ) :
    (∑ z ∈ lifts p c with ¬p ∣ z, term p c a b z) = signedKl a (p*b) (p*c) := by
  have hs : ((lifts p c).filter (fun z => ¬p ∣ z)) = unitsK (p*c) := by
    ext z
    simp only [lifts,unitsK,mem_filter,Nat.coprime_mul_iff_right,
      show z.Coprime p ↔ ¬p ∣ z from Nat.coprime_comm.trans hp.coprime_iff_not_dvd]
    tauto
  rw [hs,as_sum]
  apply sum_congr rfl
  intro z hz
  have ha := invmod (mem_filter.mp hz).2 (dvd_mul_left c p)
  unfold term
  rw [mul_assoc (p:ℤ) b]
  apply e_right hc
  push_cast
  rw [ha]

theorem bad (hp : p.Prime) (hc : 0 < c) (a b : ℤ) :
    (∑ z ∈ lifts p c with p ∣ z, term p c a b z) =
    if c.Coprime p then signedKl (a*Nat.gcdA p c) b c else 0 := by
  split
  next h =>
    rw [as_sum]
    apply sum_bij (fun z _ => z%c)
    · intro z hz
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hc),
        (cpmod z c).mpr (mem_filter.mp (mem_filter.mp hz).1).2⟩
    · intro z hz w hw e'
      have u := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hz).2
      have v := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hw).2
      exact ((Nat.modEq_and_modEq_iff_modEq_mul h.symm).mp ⟨u.trans v.symm,e'⟩).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp (mem_filter.mp hz).1).1)
        (mem_range.mp (mem_filter.mp (mem_filter.mp hw).1).1)
    · intro t ht
      obtain ⟨hl,ht⟩ := mem_filter.mp ht
      let z := Nat.chineseRemainder h.symm 0 t
      have he : z.val%c = t := Eq.trans z.property.2 (Nat.mod_eq_of_lt (mem_range.mp hl))
      exact ⟨z.val,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        (Nat.chineseRemainder_lt_mul _ _ _ hp.ne_zero hc.ne'),
        (cpmod _ _).mp (by rw [he];exact ht)⟩,Nat.modEq_zero_iff_dvd.mp z.property.1⟩,he⟩
    · intro z hz
      obtain ⟨w,rfl⟩ := (mem_filter.mp hz).2
      unfold term
      rw [Nat.cast_mul,show a*((p:ℤ)*w)+p*(b*Nat.gcdA (p*w%c) c) =
        p*(a*w+b*Nat.gcdA (p*w%c) c) by ring,e_lift hp.pos]
      apply e_eq hc
      push_cast
      rw [show (a:ZMod c)*Nat.gcdA p c*(p*w) =
        a*w*((p:ZMod c)*Nat.gcdA p c) by ring,inverse h.symm (dvd_refl c),mul_one]
  next h =>
    apply sum_eq_zero
    intro z hz
    obtain ⟨hl,hd⟩ := mem_filter.mp hz
    exact (h ((mem_filter.mp hl).2.symm.of_dvd_right hd)).elim

end MX67
