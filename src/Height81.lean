import Slice81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}
variable {x y x' y' : Trip} {z z' : Trip × Trip} {D : Finset (Trip × Trip)}

def stretch (N : ℕ) (U : ℝ) : ℝ := 1+16*U/N

theorem stretch_one (N : ℕ) (hu : 0≤U) : 1 ≤ stretch N U :=
  le_add_of_nonneg_right (by positivity)

theorem stretch_mul (hn : 0<N) (U : ℝ) : 16*U ≤ (N:ℝ)*stretch N U := by
  unfold stretch
  rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
  exact le_add_of_nonneg_left (by positivity)

theorem row_high (hb : b≤2*N) (h : Row X N b q d S U x) :
    (x.1:ℝ) ≤ 2*N ∧ (x.2.1:ℝ) ≤ 2*N ∧ |(gap q d x.1 x.2.1:ℝ)| ≤ 2*N := by
  have hp := ((mem_Icc.mp (mem_filter.mp (band_ok h.rb.a)).1).2).trans hb
  have hr := ((mem_Icc.mp (mem_filter.mp (band_ok h.rb.b')).1).2).trans hb
  have hn : (x.1:ℤ)-x.2.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne)
  have he : gap q d x.1 x.2.1 ∣ (x.1:ℤ)-x.2.1 := by
    rw [id_gap h.eq];exact dvd_mul_left ..
  have ha : (gap q d x.1 x.2.1).natAbs ≤ 2*N :=
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr he)).trans (by omega)
  rw [←Int.cast_abs,←Int.natCast_natAbs]
  exact_mod_cast And.intro hp (And.intro hr ha)

theorem piece_high (hb : b≤2*N) (h : Row X N b q d S U x) (a : Row X N b q d S U y) :
    |(↑(x.2.2*gap q d x.1 x.2.1*y.1*y.2.1:ℤ):ℝ)| ≤ 8*U*(N:ℝ)^3 := by
  have ht := row_high hb a
  have hx := row_high hb h
  have hu : 0 ≤ U := (abs_nonneg _).trans h.bd
  push_cast
  simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
  apply le_trans (b:=U*(2*(N:ℝ))*(2*N)*(2*N))
  · gcongr
    · exact h.bd
    · exact hx.2.2
    · exact ht.1
    · exact ht.2.1
  exact le_of_eq (by ring)

theorem det_height (hn : 0<N) (hb : b≤2*N) (h : Pair X N b q d S U z) :
    |(delta81 q d z.1 z.2:ℝ)| ≤ (N:ℝ)^4*stretch N U := by
  rw [delta81,MX80.det,Int.cast_sub]
  apply (abs_sub ..).trans
  apply (add_le_add (piece_high hb h.l h.r) (piece_high hb h.r h.l)).trans
  convert mul_le_mul_of_nonneg_right (stretch_mul hn U) (by positivity : (0:ℝ)≤(N:ℝ)^3)
    using 1 <;> ring

theorem divisor_height (hn : 0<N) (hb : b≤2*N) (he : z ∈ other X N b q d S U)
    (hd : (m:ℤ) ∣ delta81 q d z.1 z.2) : (m:ℝ) ≤ (N:ℝ)^4*stretch N U := by
  obtain ⟨hp,hz⟩ := mem_filter.mp he
  have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_natCast] at ht
  have hi := det_height hn hb (of_pair hp)
  rw [←Int.cast_abs,←Int.natCast_natAbs] at hi
  exact (Nat.cast_le.mpr ht).trans hi

end MX81

