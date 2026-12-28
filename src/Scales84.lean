import Swap84

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

open MX48 (Scale)
def ms (e : Ax) : Scale := ⟨m0 e,mp e⟩
def ks (e : Ax) (δ : Bool) : Scale := ⟨kBase e δ,kp e δ⟩
def ns (e : Ax) (δ : Bool) : Scale := ⟨kBase e δ*jBase e,Nat.mul_pos (kp e δ) (jp e)⟩

theorem small_side {z : Two} (hz : z ∈ (cell H X e δ l hw κ).image out) :
    z = (times z,1) ∧ times z ∈ mAxis H e := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hm,_,_,hv,_⟩ := supp_iff.mp (cell_iff.mp hx).1
  simp only [times,out,hv,mul_one,hm,and_self]

theorem m_inside (hm : m ∈ Mset (cell H X e δ l hw κ)) :
    Inside (m0 e) m := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
  exact ⟨mp _,mem_Ico.mp (mem_filter.mp (small_side hz).2).1⟩

theorem m_span (hm : m ∈ Mset (cell H X e δ l hw κ)) :
    m ∈ (ms e).span ∧ (ms e).val m = 1 := by
  obtain ⟨_,ha,hb⟩ := m_inside hm
  exact Scale.inside ⟨ha,by change m≤4*m0 e;omega⟩

theorem inner_span {z : Two} (hz : z ∈ (cell H X e δ l hw κ).image inn) :
    (times z ∈ (ns e δ).span ∧ (ns e δ).val (times z) = 1) ∧
    (z.1 ∈ (ks e δ).span ∧ (ks e δ).val z.1 = 1) := by
  obtain ⟨hn,hp,_⟩ := live hz
  have h₁ : Inside (kBase e δ) z.1 := ⟨kp _ _,half_inside δ hn⟩
  have h₂ : Inside (jBase e) z.2 := ⟨jp _,mem_Ico.mp (mem_filter.mp hp).1⟩
  exact ⟨Scale.inside (MX48.product_span h₁ h₂),Scale.inside ⟨h₁.2.1,
    h₁.2.2.le.trans (Nat.mul_le_mul_right _ (by decide : 2≤4))⟩⟩

theorem beta_one (H X : ℕ) (e : Ax) (δ : Bool) (l : ℕ) (hw : 0<W) (κ : Key) (m : ℕ) :
    beta (cell H X e δ l hw κ) m ≤ 1 := by
  unfold beta
  have hi : (((cell H X e δ l hw κ).image out).filter fun o => times o=m)
      ⊆ {(m,1)} := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_filter.mp hz
    exact mem_singleton.mpr ((small_side ha).1.trans (by rw [hb]))
  exact_mod_cast (card_le_card hi).trans_eq (card_singleton _)

theorem beta_cost (h : MX53.Room H) (X : ℕ) (e : Ax) (δ : Bool) (l : ℕ)
    (hw : 0<W) (κ : Key) :
    beta2 (cell H X e δ l hw κ) ≤ (m0 e:ℝ)*logScale H := by
  let A := Mset (cell H X e δ l hw κ)
  have ha : A ⊆ Ico (m0 e) (2*m0 e) := fun _ hh => mem_Ico.mpr (m_inside hh).2
  have hh := card_le_card ha
  rw [Nat.card_Ico] at hh
  apply le_trans (b:=∑ _m ∈ A, (1:ℝ)^2)
  · exact sum_le_sum fun m _ =>
      pow_le_pow_left₀ (by unfold beta; positivity) (beta_one H X e δ l hw κ m) 2
  rw [sum_const,nsmul_eq_mul,one_pow,mul_one]
  exact (Nat.cast_le.mpr (by omega : A.card ≤ m0 e)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h.oneL)

end MX84

