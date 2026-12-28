import Factors81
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

variable {x y x' y' : Trip}
theorem single_large (hp : p.Prime) (hr : r.Prime) (ha : N≤p) (hb : N≤r)
    (hn : 0<n) (hu : n<N^2) (hx : p ∣ n) (hy : r ∣ n) : p=r := by
  by_contra he
  have h := ((Nat.coprime_primes hp hr).mpr he).mul_dvd_of_dvd_of_dvd hx hy
  exact (not_le_of_gt hu) ((sq N).le.trans ((Nat.mul_le_mul ha hb).trans (Nat.le_of_dvd hn h)))

theorem Row.short (h : Row X N b q d S U x) (hu : U < (N:ℝ)^2) :
    x.2.2.natAbs < N^2 := by
  have hi := h.bd.trans_lt hu
  rw [←Int.cast_abs,←Int.natCast_natAbs] at hi
  exact_mod_cast hi

theorem Row.gap_ne (h : Row X N b q d S U x) : gap q d x.1 x.2.1 ≠ 0 := by
  intro he
  have ha := id_gap h.eq
  rw [he,mul_zero,sub_eq_zero] at ha
  exact h.ne (by exact_mod_cast ha)

theorem determine (h : Row X N b q d S U x) (a : Row X N b q d S U y)
    (hz : delta81 q d x y = 0) (hz' : delta81 q d x y' = 0)
    (hr : y.1 = y'.1) (hb : y.2.1 = y'.2.1) : y=y' := by
  rw [delta81,MX80.det,sub_eq_zero] at hz hz'
  rw [←hr,←hb] at hz'
  have hp := h.red.pos
  have hq := h.blue.pos
  have hc := a.gap_ne
  have ht := hz.symm.trans hz'
  rw [mul_left_inj' (by positivity : (x.2.1:ℤ)≠0),
    mul_left_inj' (by positivity : (x.1:ℤ)≠0),mul_left_inj' hc] at ht
  exact Prod.ext hr (Prod.ext hb ht)

abbrev Tag := ℤ × (ℕ × ℕ) × (Bool × Bool)
def label (xy : Trip × Trip) : Tag :=
  let x := xy.1
  let y := xy.2
  (x.2.2, (y.1,y.2.1), decide (x.1=y.1),decide (x.2.1=y.2.1))

theorem recover (h : Row X N b q d S U x) (a : Row X N b q d S U y)
    (h' : Row X N b q d S U x') (a' : Row X N b q d S U y')
    (hz : delta81 q d x y = 0) (hz' : delta81 q d x' y' = 0)
    (hu : U < (N:ℝ)^2) (he : label (x,y) = label (x',y')) :
    (x,y) = (x',y') := by
  simp only [label,Prod.mk.injEq,decide_eq_decide] at he
  obtain ⟨hi,⟨hs,ht⟩,hr,hb⟩ := he
  have hn := Int.natAbs_pos.mpr h.nz
  have hl := h.short hu
  have hp : x.1=x'.1 := by
    by_cases hc : x.1=y.1
    · exact hc.trans (hs.trans (hr.mp hc).symm)
    exact single_large h.red h'.red h.loR h'.loR hn hl (red_div h a hz hc)
      (hi.symm ▸ red_div h' a' hz' (mt hr.mpr hc))
  have hq : x.2.1=x'.2.1 := by
    by_cases hc : x.2.1=y.2.1
    · exact hc.trans (ht.trans (hb.mp hc).symm)
    exact single_large h.blue h'.blue h.loB h'.loB hn hl (blue_div h a hz hc)
      (hi.symm ▸ blue_div h' a' hz' (mt hb.mpr hc))
  have hd : x=x' := Prod.ext hp (Prod.ext hq hi)
  subst x'
  exact Prod.ext rfl (determine h a hz hz' hs ht)

end MX81

