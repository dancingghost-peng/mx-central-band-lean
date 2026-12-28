import Turn80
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
variable {v z : ℕ}

theorem real_turn {A a : ℤ} (hp : 0<p) (hq : 0<q) (hv : 0<v)
    (he : ∃ k : ℤ, (z:ℤ)*p = X + (q:ℤ)*((X:ℤ)*A*a+(p:ℤ)*v*k)) (h : ℤ) :
    (𝐞 ((h:ℝ)*z/(q*v:ℝ)):ℂ) = (𝐞 ((h:ℝ)*X/(p*q*v:ℝ)):ℂ) *
      (𝐞 ((h:ℝ)*X*A*a/(p*v:ℝ)):ℂ) := by
  obtain ⟨k,hk⟩ := he
  have hs : (z:ℝ)*p = X + (q:ℝ)*((X:ℝ)*A*a+(p:ℝ)*v*k) := by exact_mod_cast hk
  have ha : (h:ℝ)*z/(q*v:ℝ) = (h:ℝ)*X/(p*q*v:ℝ) + (h:ℝ)*X*A*a/(p*v:ℝ) + (↑(h*k):ℝ) := by
    push_cast
    field_simp
    linear_combination (h:ℝ)*hs
  rw [ha,MX19.character_period,AddChar.map_add_eq_mul,Circle.coe_mul]

theorem id_gap (hc : (r:ZMod (q.gcd d)) = p) :
    (p:ℤ)-r = (q.gcd d:ℤ)*gap q d p r := by
  have ha := Nat.modEq_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff ..).mp hc)
  exact (Int.mul_ediv_cancel' ha).symm

theorem translate (hq : 0<q) (hd : 0<d) (hx : X.Coprime q) (hy : X.Coprime d)
    (hp : p.Coprime q) (hr : r.Coprime d) (hpr : r.Coprime p) (hl : 0<p)
    (hc : (r:ZMod (q.gcd d)) = p) (h : ℤ) :
    (𝐞 ((h:ℝ)*pole X q d p r/(q.lcm d:ℝ)):ℂ) =
      (𝐞 ((h:ℝ)*X/(p*(q.lcm d:ℝ))):ℂ) *
      (𝐞 ((h:ℝ)*X*gap q d p r*inverse q d p r/(p*right q d:ℝ)):ℂ) := by
  obtain ⟨hg,_,hv,ha,hb,hj⟩ := params hq hd
  have he := (pole_spec hq hd hx hy hp hr hc).2
  have he' := Nat.modEq_iff_dvd.mp he.1.symm
  have hf' := Nat.modEq_iff_dvd.mp he.2.symm
  rw [Nat.cast_mul] at he' hf'
  have hk := int_turn (g:=(q.gcd d:ℤ)) (by positivity) (q:=(q:ℤ)) (d:=(d:ℤ))
    (u:=(left q d:ℤ)) (v:=(right q d:ℤ))
    (by exact_mod_cast ha) (by exact_mod_cast hb) (id_gap hc) he' hf' (inv_dvd hq hd hp hr hpr)
  rw [hj,Nat.cast_mul,←mul_assoc (p:ℝ)]
  exact real_turn hl hq hv hk h

end MX80

