import Key81
import Spacing81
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

theorem equal_mod (h : Pair X N b q d S U z) (ht : ¬twin z) :
    ∃ a : ℕ, N ≤ a ∧ a.Prime ∧ ¬ a ∣ (alpha q d (axes z)).natAbs ∧
      a ∣ (beta q d (axes z)).natAbs := by
  have ha := h.l.red
  have hb := h.l.blue
  by_cases he : z.1.1=z.2.1
  · have hi : z.1.2.1 ≠ z.2.2.1 := fun hh => ht ⟨he,hh⟩
    refine ⟨_,h.l.loB,hb,?_,?_⟩
    · simp only [alpha,axes,Int.natAbs_mul,Int.natAbs_natCast,hb.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hb h.r.red,Nat.prime_dvd_prime_iff_eq hb h.r.blue]
      have hx : z.1.2.1 ≠ z.2.1 := fun hu => h.l.rb.blue (hu.symm ▸ h.r.rb.red)
      exact not_or.mpr ⟨not_or.mpr ⟨ng_blue h.l,hx⟩,hi⟩
    simp only [beta,axes,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_left ..
  refine ⟨_,h.l.loR,ha,?_,?_⟩
  · simp only [alpha,axes,Int.natAbs_mul,Int.natAbs_natCast,ha.dvd_mul,
      Nat.prime_dvd_prime_iff_eq ha h.r.red,Nat.prime_dvd_prime_iff_eq ha h.r.blue]
    have hx : z.1.1 ≠ z.2.2.1 := fun hu => h.r.rb.blue (hu ▸ h.l.rb.red)
    exact not_or.mpr ⟨not_or.mpr ⟨ng_red h.l,he⟩,hx⟩
  simp only [beta,axes,Int.natAbs_mul,Int.natAbs_natCast]
  exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

theorem same_class {a : ℕ} {e : Axes} (ha : a.Prime) (hx : ¬a ∣ (alpha q d e).natAbs)
    (hy : a ∣ (beta q d e).natAbs)
    (he : axes z=e) (he' : axes z'=e)
    (ht : rank q d z = rank q d z') : (a:ℤ) ∣ z.1.2.2-z'.1.2.2 := by
  have hh := congrArg (fun v : Key => v.2.2) ht
  simp only [rank,linear_det,he,he'] at hh
  have hi : (z.1.2.2-z'.1.2.2)*alpha q d e = (z.2.2.2-z'.2.2.2)*beta q d e := by
    linear_combination hh
  have hb : a ∣ (z.1.2.2-z'.1.2.2).natAbs*(alpha q d e).natAbs := by
    rw [←Int.natAbs_mul,hi,Int.natAbs_mul];exact dvd_mul_of_dvd_right hy _
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact (ha.dvd_mul.mp hb).resolve_right hx

theorem fiber (hn : 0<N) (hu : 0≤U) (hd : ∀ z ∈ D, Pair X N b q d S U z)
    (hr : ∀ z ∈ D, ∀ w ∈ D, rank q d z=rank q d w)
    (ho : ∀ z ∈ D, ∀ w ∈ D, sortKey z=sortKey w) :
    Function.Injective (fun a : {x // x ∈ D} => a.val.1.2.2) ∧
    (D.card:ℝ) ≤ 2*U ∧ ((∀ z ∈ D, ¬twin z) → (D.card:ℝ) ≤ 1+2*U/N) := by
  have he (z) (hz : z∈D) (w) (hw : w∈D) : axes z=axes w :=
    unique_axes (hd z hz) (hd w hw) (hr z hz w hw) (ho z hz w hw)
  have hf : Set.InjOn (fun z : Duo => z.1.2.2) D :=
    fun z hz w hw => rank_data (hd z hz) (he z hz w hw) (hr z hz w hw)
  refine ⟨fun u v h => Subtype.ext (hf u.property v.property h),?_,?_⟩
  · apply le_trans _ (freq_card hu)
    apply Nat.cast_le.mpr
    exact card_le_card_of_injOn _ (fun z hz =>
      (mem_live ..).mpr ⟨(hd z hz).l.nz,(hd z hz).l.bd⟩) hf
  intro ht
  rcases D.eq_empty_or_nonempty with he'|⟨a,ha⟩
  · rw [he',card_empty,Nat.cast_zero];positivity
  obtain ⟨m,hm,hp,hq,hr'⟩ := equal_mod (hd a ha) (ht a ha)
  exact (separate hu hp.pos (fun z hz => (hd z hz).l.bd) hf
    (fun z hz w hw => same_class hp hq hr' (he z hz a ha) (he w hw a ha) (hr z hz w hw))).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Nat.cast_le.mpr hm)))

end MX81

