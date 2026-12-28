import Size83
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

open MX48 (moduli bands band Qs Ax tile low oriented Perm cut rough)
open MX77 (m0 n0 breadth)
open MX55 (active55 sorted55 perm55)
variable {e : Ax} {a₀ y₀ : Four}

theorem gap83 (h : MX53.Room H) (hb : B ≤ breadth H)
    (hd : d ∈ bands (moduli H X B))
    (ha : a₀ ∈ tile H e) (ht : a₀.prod ≤ H)
    (hf : MX72.Far H (breadth H) (a₀.k*a₀.j*a₀.u)) :
    m0 e ≤ (Qs d).n ∧ logScale H^400 ≤ (n0 e:ℝ)/(Qs d).n := by
  have hh : d ∈ bands (moduli H X (breadth H)) :=
    image_subset_image (MX77.narrow h hb X) hd
  obtain ⟨l,r⟩ := MX72.boundQ h hh
  have h₂ := MX72.two_log h
  have h₀ := log_nonneg h.oneL
  obtain ⟨hx,hy⟩ := MX77.ranges ha
  have he : m0 e*(a₀.k*a₀.j*a₀.u) ≤ H :=
    (Nat.mul_le_mul_right _ hx.1).trans (by rw [←MX77.prod_eq];exact ht)
  have hp := Nat.zero_lt_one.trans (MX77.large ha).2
  have hl := h.pos
  have hq := (Qs d).pos
  have hm : 0 < m0 e := by unfold m0 low MX48.row; positivity
  have hn : 0 < n0 e := by unfold n0 low MX48.row; positivity
  have p0 : (0:ℝ)<↑(a₀.k*a₀.j*a₀.u) := by exact_mod_cast hp
  have mh := (log_le_log (by positivity)
    (by exact_mod_cast he : (↑(m0 e):ℝ)*↑(a₀.k*a₀.j*a₀.u) ≤ H)).trans h.lo
  have nh := log_le_log p0
    (by exact_mod_cast hy.2.le : (↑(a₀.k*a₀.j*a₀.u):ℝ) ≤ 8*n0 e)
  rw [log_mul (by positivity) p0.ne'] at mh
  rw [log_mul (by norm_num) (by positivity),show (8:ℝ)=2*2*2 by norm_num,
    log_mul (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num)] at nh
  unfold MX72.Far at hf
  constructor
  · exact_mod_cast (log_le_log_iff (by positivity : (0:ℝ)<m0 e)
      (by positivity : (0:ℝ)<(Qs d).n)).mp (by linarith)
  · rw [le_div_iff₀ (by positivity),
      ←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    push_cast
    linarith

end MX83

