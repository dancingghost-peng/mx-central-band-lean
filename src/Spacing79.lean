import Core79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def row (X m g : ℕ) (P : Finset ℕ) := P.filter (fun p => g ∣ X-m*p)
theorem row_uniform (w : Window H X M N P Q) (hm : m ∈ Icc 1 M)
    (hc : X.Coprime g) (hp : p ∈ row X m g P) (hr : r ∈ row X m g P) :
    p ≡ r [MOD g] := by
  have ha (i : ℕ) (hi : i ∈ row X m g P) : m*i ≡ X [MOD g] :=
    (Nat.modEq_iff_dvd' (mem_Ico.mp (w.point hm (mem_filter.mp hi).1)).2.le).mpr
      (mem_filter.mp hi).2
  have he : (m*p).Coprime g := (ha p hp).gcd_eq.trans hc
  exact Nat.ModEq.cancel_left_of_coprime (Nat.coprime_mul_iff_left.mp he).1.symm
    ((ha p hp).trans (ha r hr).symm)

theorem spacing (w : Window H X M N P Q) (hm : m ∈ Icc 1 M)
    (hc : X.Coprime g) (hg : 0<g) (hG : 0 ≤ G) (h1 : G ≤ g) (h2 : G ≤ N) :
    G * (row X m g P).card ≤ 3*(N:ℝ) := by
  have hi : Set.InjOn (fun i => i/g) ↑(row X m g P) := by
    intro p hp r hr he
    have ha : p%g = r%g := row_uniform w hm hc hp hr
    have hb := Nat.div_add_mod p g
    change p/g = r/g at he
    rw [he,ha,Nat.div_add_mod] at hb
    exact hb.symm
  have hs : (row X m g P).image (fun i => i/g) ⊆ Icc 0 (2*N/g) := by
    intro i he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact mem_Icc.mpr ⟨Nat.zero_le _,Nat.div_le_div_right
      (mem_Icc.mp (w.ps (mem_filter.mp hp).1)).2⟩
  have hu := card_le_card hs
  rw [card_image_of_injOn hi,Nat.card_Icc,Nat.sub_zero] at hu
  have hh : (g:ℝ) * ↑(2*N/g) ≤ 2*N := by exact_mod_cast Nat.mul_div_le (2*N) g
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hG).trans
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (2*N/g) (α:=ℝ))]

end MX79

