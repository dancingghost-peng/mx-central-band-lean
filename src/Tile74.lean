import Project74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

open MX48 (tile low high Ax)
open MX72 (keep D)
variable {e : Ax} {x : Four} {t : ℕ}

def m0 (e : Ax) := (low e).k*(low e).j
def n0 (e : Ax) := (low e).u*(low e).v
theorem lower (e : Ax) : 0 < m0 e ∧ 0 < n0 e := by
  change 0 < 2^(e 2)*2^(e 1) ∧ 0 < 2^(e 0)*2^(e 3)
  constructor <;> positivity

theorem ranges (hx : x ∈ tile H e) :
    (m0 e ≤ times (inn x) ∧ times (inn x) < 4*m0 e) ∧
    (n0 e ≤ times (out x) ∧ times (out x) < 4*n0 e) := by
  obtain ⟨⟨u,v⟩,k,j⟩ := tile_mem.mp hx
  have f {a b l s : ℕ} (ha : a ∈ roughAxis H l (2*l)) (hb : b ∈ roughAxis H s (2*s)) :
      l*s ≤ a*b ∧ a*b < 4*(l*s) := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp ha).1
    obtain ⟨h3,h4⟩ := mem_Ico.mp (mem_filter.mp hb).1
    exact ⟨Nat.mul_le_mul h1 h3,(Nat.mul_lt_mul_of_lt_of_lt h2 h4).trans_eq (by ring)⟩
  exact ⟨f k j,f u v⟩

def smallI (H X t : ℕ) (e : Ax) := (I H X t e).filter fun i => times i < 2*m0 e
def largeI (H X t : ℕ) (e : Ax) := (I H X t e).filter fun i => ¬ times i < 2*m0 e

theorem boxes (ht : t ≤ H/2) (hc : 6*(2*m0 e)*(2*n0 e) ≤ H^3) (X : ℕ) :
    Box H (m0 e) (2*n0 e) (smallI H X t e) (J H X t e) ∧
    Box H (2*m0 e) (2*n0 e) (largeI H X t e) (J H X t e) := by
  obtain ⟨hi,hj⟩ := two_cols ht X e
  obtain ⟨hm,hn⟩ := lower e
  have hs : (J H X t e).image times ⊆ Icc 1 (2*(2*n0 e)) := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := (ranges (tile_of hx)).2
    exact mem_Icc.mpr (by omega)
  have hh : 6*m0 e*(2*n0 e) ≤ H^3 := le_trans (by gcongr;omega) hc
  refine ⟨⟨hm,by omega,hh,?_,hs,fun _ h => hi _ (mem_filter.mp h).1,hj⟩,
    ⟨by omega,by omega,hc,?_,hs,fun _ h => hi _ (mem_filter.mp h).1,hj⟩⟩
  · intro i h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hu⟩ := mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_Icc.mpr ⟨(ranges (tile_of hx)).1.1,hu.le⟩
  intro i h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  obtain ⟨hy,hu⟩ := mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have := (ranges (tile_of hx)).1
  exact mem_Icc.mpr (by omega)

open MX48 (oriented Perm undo preserve)
theorem rotate (H X t q : ℕ) (e : Ax) (σ : Perm) :
    D H X t q e = D H X t q (oriented e σ) := by
  apply sum_bij' (fun x _ => undo σ.symm x) (fun x _ => undo σ x)
  · intro x h
    exact mem_filter.mpr ⟨MX71.reindex σ (mem_filter.mp h).1,
      by rw [preserve]; exact (mem_filter.mp h).2⟩
  · intro x h
    have ht := MX71.reindex σ.symm (mem_filter.mp h).1
    have ho : oriented (oriented e σ) σ.symm = e := by funext i;simp [oriented]
    exact mem_filter.mpr ⟨by rwa [ho] at ht,by rw [preserve];exact (mem_filter.mp h).2⟩
  · exact fun x _ => MX48.invert σ x
  · exact fun x _ => MX48.invert σ.symm x
  · intro x _;rw [preserve]

end MX74
