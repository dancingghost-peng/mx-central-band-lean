import Center79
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

def delta (g p r : ℕ) : ℝ :=
  (g.totient:ℝ) * (if (r:ZMod g) = (p:ZMod g) then (1:ℝ) else 0) - 1
def distinctSum (g p : ℕ) (P : Finset ℕ) :=
  ∑ r ∈ P, if p=r then 0 else delta g p r

theorem together (g p : ℕ) (P : Finset ℕ) :
    distinctSum g p P + (if p ∈ P then delta g p p else 0) = bias P (p:ZMod g) := by
  have he : (∑ r ∈ P, if p=r then delta g p r else 0) =
      if p ∈ P then delta g p p else 0 := by simp
  have hf : bias P (p:ZMod g) = ∑ r ∈ P, delta g p r := by
    rw [bias,column,mul_sum]
    simp only [delta,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [←he,hf,distinctSum,←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  split <;>simp

theorem one_point (h : Assum H) (hn : MX77.y0 H < N) (hg : (g:ℝ) ≤ gate H)
    (p : ℕ) (P : Finset ℕ) :
    |if p ∈ P then delta g p p else 0| ≤ 2*N/logScale H^(3400:ℝ) := by
  have hh := h.env.room
  have hr := hh.pos
  have ha : gate H ≤ (N:ℝ)/logScale H^(3400:ℝ) := by
    rw [le_div_iff₀ (by positivity),gate,←Real.rpow_add hr]
    exact (Real.rpow_le_rpow_of_exponent_le hh.oneL
      (by norm_num : (600:ℝ)+3400 ≤ 4002)).trans (h.power.trans (Nat.cast_le.mpr hn.le))
  split
  next _ =>
    rw [delta,if_pos rfl,mul_one]
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_one]
    have ht := (Nat.cast_le.mpr (Nat.totient_le g)).trans hg
    have hu : 1 ≤ gate H := Real.one_le_rpow hh.oneL (by norm_num)
    rw [mul_div_assoc]
    linarith
  rw [abs_zero];positivity

theorem omit_small (h : Assum H) (hx : H ≤ X) (hu : X < 2*H)
    (hn : MX77.y0 H < N) (hb : N ≤ b) (hb' : b ≤ 2*N)
    (hq : q ∈ Icc 1 X) (hg : (g:ℝ) ≤ gate H) (hd : g ∣ q)
    (hp : IsUnit (p:ZMod g)) :
    |distinctSum g p (usable X q N b)| ≤ 10*N/logScale H^(3400:ℝ) := by
  rw [eq_sub_of_add_eq (together g p (usable X q N b))]
  apply (abs_sub ..).trans
  exact (add_le_add (bias_small h hx hu hn hb hb' hq hg hd hp)
    (one_point h hn hg p _)).trans_eq (by ring)

end MX79

