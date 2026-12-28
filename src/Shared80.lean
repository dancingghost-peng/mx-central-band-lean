import Transform80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

open scoped FourierTransform
variable {s u' : ℕ}
structure RedBlue (X q d N b p r : ℕ) (S : Finset ℕ) : Prop where
  a : p ∈ usable X q N b
  b' : r ∈ usable X d N b
  red : p ∈ S
  blue : r ∉ S

theorem opposing (a : RedBlue X q d N b p r S) (a' : RedBlue X q d N b s u' S) :
    r.Coprime s :=
  (Nat.coprime_primes (prime_ok a.b') (prime_ok a'.a)).mpr
    (by intro he;exact a.blue (he.symm ▸ a'.red))

theorem combined (hq : 0<q) (hd : 0<d)
    (a : RedBlue X q d N b p r S) (a' : RedBlue X q d N b s u' S) :
    (r*u'*left q d).Coprime (p*s*right q d) := by
  have hg := Nat.gcd_pos_of_pos_left d hq
  have hx : left q d ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q d)
  have hy : right q d ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right q d)
  apply (MX65.coprime65 (opposing a a) (opposing a a') (opposing a' a) (opposing a' a')).mpr
  exact ⟨Nat.coprime_div_gcd_div_gcd hg, ((p_unit a.a).of_dvd_right hx).symm,
    ((p_unit a'.a).of_dvd_right hx).symm, (p_unit a.b').of_dvd_right hy,
    (p_unit a'.b').of_dvd_right hy⟩

def jointInv (q d p r s u' : ℕ) :=
  Nat.gcdA (r*u'*left q d) (p*s*right q d)
def det (q d p r s u' : ℕ) (i j : ℤ) :=
  i*gap q d p r*s*u' - j*gap q d s u'*p*r

theorem combined_dvd (hq : 0<q) (hd : 0<d)
    (a : RedBlue X q d N b p r S) (a' : RedBlue X q d N b s u' S) (i j : ℤ) :
    (p:ℤ)*s*right q d ∣ (X:ℤ)*(i*gap q d p r*inverse q d p r*s
      - j*gap q d s u'*inverse q d s u'*p - det q d p r s u' i j * jointInv q d p r s u') := by
  apply MX65.phase65 _ _ _ _ _
    (inv_dvd hq hd (p_unit a.a) (p_unit a.b') (opposing a a))
    (inv_dvd hq hd (p_unit a'.a) (p_unit a'.b') (opposing a' a'))
  have h := Nat.gcd_eq_gcd_ab (r*u'*left q d) (p*s*right q d)
  rw [(combined hq hd a a').gcd_eq_one] at h
  push_cast at h
  refine ⟨-Nat.gcdB (r*u'*left q d) (p*s*right q d),?_⟩
  unfold jointInv
  linear_combination -h

theorem paired (hq : 0<q) (hd : 0<d)
    (a : RedBlue X q d N b p r S) (a' : RedBlue X q d N b s u' S) (i j : ℤ) :
    (𝐞 ((i:ℝ)*X*gap q d p r*inverse q d p r/(p*right q d:ℝ) -
        (j:ℝ)*X*gap q d s u'*inverse q d s u'/(s*right q d:ℝ)):ℂ) =
    (𝐞 ((X:ℝ)*det q d p r s u' i j * jointInv q d p r s u'/(p*s*right q d:ℝ)):ℂ) := by
  obtain ⟨w,hw⟩ := combined_dvd hq hd a a' i j
  have h := congrArg (fun t : ℤ => (t:ℝ)) hw
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast] at h
  have hv := (params hq hd).2.2.1
  have hp := (prime_ok a.a).pos
  have hs := (prime_ok a'.a).pos
  refine Eq.trans ?_ (MX19.character_period _ w)
  congr 2
  field_simp
  linear_combination h

end MX80

