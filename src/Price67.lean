import Cell67
open Finset Filter
noncomputable section
namespace MX67
open MX MX19 MX58 MX19.Estimate MX19.Estimate.Spec
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {p c z t B W m n : ℕ} {a b sg : ℤ}

open Real
variable {A N P q : ℕ} {L η : ℝ}

theorem divisor_price (hp : p.Prime) (hn : 0 < n) :
    ((p*n).divisors.card:ℝ) ≤ p*(n.divisors.card:ℝ) := by
  have sub : (p*n).divisors ⊆ n.divisors ∪ n.divisors.image (p*·) := by
    intro d hd
    have hv := Nat.dvd_of_mem_divisors hd
    by_cases e' : p ∣ d
    · obtain ⟨k,rfl⟩ := e'
      exact mem_union_right _ (mem_image.mpr ⟨k,Nat.mem_divisors.mpr
        ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hv,hn.ne'⟩,rfl⟩)
    · exact mem_union_left _ (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr e').symm.dvd_of_dvd_mul_left hv,hn.ne'⟩)
  have h := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  rw [←two_mul] at h
  exact_mod_cast h.trans (Nat.mul_le_mul_right _ hp.two_le)

namespace Cell
variable {x : Cell}
abbrev Fit (x : Cell) (A P B : ℕ) (L η : ℝ) :=
  Size (B*x.W) B x.W P A x.D x.S x.Z x.F L η

theorem fit_lo (hp : p.Prime) (h : x.Fit A P (p*B) L η) :
    (x.lo p).Fit A P B (p*L) η := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have hL := le_mul_of_one_le_left (lower_L h).le hp'
  have hb := Nat.pos_of_mul_pos_left h.toLevel.bp
  have hw := h.toLevel.wp
  have lev : Level (B*x.W) B x.W P A :=
    ⟨rfl,h.sep.of_dvd_left (dvd_mul_left ..),h.square,h.base,h.shift,Nat.mul_pos hb hw,h.ha⟩
  refine ⟨lev,h.left.divided hp.pos,h.right,h.one.trans hL,?_,?_,h.da.trans hL,?_,
    fun l hl => (h.ds _ hl).trans hL,h.ep,?_,h.df.trans hL⟩
  · exact (Nat.cast_le.mpr (Nat.le_of_dvd h.toLevel.bp (dvd_mul_left ..))).trans (h.aux.trans hL)
  · exact (Nat.cast_le.mpr (divisors_le (Nat.mul_dvd_mul (dvd_mul_left ..) (dvd_refl _)) h.hn)).trans
      (h.dn.trans hL)
  · intro d hd
    have hg : p*d ∈ x.D := slice_mem hd
    exact (Nat.cast_le.mpr (divisors_le (Nat.mul_dvd_mul (dvd_refl A) (dvd_mul_left d p))
      (Nat.mul_pos h.ha (h.left.pos _ hg)))).trans ((h.dd _ hg).trans hL)
  · have hz := h.left.1
    exact (Real.rpow_le_rpow (by positivity : 0 ≤ x.Z/p)
      (div_le_self hz.le hp') h.ep.le).trans (h.dz.trans hL)

theorem fit_hi (hp : p.Prime) (he : η ≤ 1) (sf : Squarefree (p*B*x.W))
    (h : x.Fit A P (p*B) L η) : (x.hi p).Fit A P B (p*L) η := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have hL := le_mul_of_one_le_left (lower_L h).le hp'
  have eq : B*(p*x.W) = p*B*x.W := by ring
  have sq : Squarefree (B*(p*x.W)) := eq.symm ▸ sf
  have lev : Level (B*(p*x.W)) B (p*x.W) P A :=
    ⟨rfl,Nat.coprime_of_squarefree_mul sq,sq.squarefree_of_dvd (dvd_mul_left ..),
      h.base.trans (dvd_mul_left ..),h.shift,eq.symm ▸ h.hn,h.ha⟩
  refine ⟨lev,h.left,x.high_band hp.pos h.right,h.one.trans hL,?_,?_,h.da.trans hL,
    fun d hd => (h.dd _ hd).trans hL,?_,h.ep,h.dz.trans hL,?_⟩
  · exact (Nat.cast_le.mpr (Nat.le_of_dvd h.toLevel.bp (dvd_mul_left ..))).trans (h.aux.trans hL)
  · change ((B*(p*x.W)).divisors.card:ℝ) ≤ _
    rw [eq]; exact h.dn.trans hL
  · intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    exact (divisor_price hp (h.right.pos _ hn)).trans
      (mul_le_mul_of_nonneg_left (h.ds n hn) (by positivity))
  · change ((p:ℝ)*x.F)^η ≤ _
    rw [Real.mul_rpow (by positivity) h.right.1.le]
    have hh := Real.rpow_le_rpow_of_exponent_le hp' he
    rw [Real.rpow_one] at hh
    exact mul_le_mul hh h.df (Real.rpow_nonneg h.right.1.le _) (by positivity)

end Cell
end MX67
