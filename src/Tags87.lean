import Actual87
open Finset Real
noncomputable section
namespace MX87
open MX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

def narrow (t w : ℝ) := Icc ⌈t-w⌉₊ ⌊t+w⌋₊

theorem narrow_mem {n : ℕ} {t w : ℝ} (h : |(n:ℝ)-t| ≤ w) :
    n ∈ narrow t w := by
  rw [abs_le] at h
  exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith),Nat.le_floor (by linarith)⟩

theorem narrow_card {t w : ℝ} (hw : 0 ≤ w) : ((narrow t w).card:ℝ) ≤ 2*w+1 := by
  by_cases h : t+w < 0
  · rw [narrow,Nat.floor_of_nonpos h.le,Nat.card_Icc]
    exact (Nat.cast_le.mpr (show 0+1-⌈t-w⌉₊ ≤ 1 by omega)).trans (by push_cast;linarith)
  rw [narrow,Nat.card_Icc]
  by_cases ht : ⌈t-w⌉₊ ≤ ⌊t+w⌋₊+1
  · rw [Nat.cast_sub ht,Nat.cast_add,Nat.cast_one]
    linarith [Nat.le_ceil (t-w),Nat.floor_le (le_of_not_gt h)]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge ht),Nat.cast_zero]
  linarith

abbrev Five := ℕ × ℕ × ℕ × ℕ × ℕ
def code5 (x : Five) : Five :=
  let (a,b,c,d,e) := x
  (e,a+e,b+e,c+e,a+b+c+d+e)

theorem code5_inj : Function.Injective code5 := by
  rintro ⟨a,b,c,d,e⟩ ⟨u,v,w,s,t⟩ h
  simp only [code5,Prod.mk.injEq] at h ⊢
  omega

theorem tags5 (T : Finset Five) (l : ℕ) {t w : ℝ} (hw : 0 ≤ w)
    (h : ∀ x ∈ T, let (a,b,c,d,e) := x; e < l ∧ |(↑(a+e:ℕ):ℝ)-t| ≤ w ∧ |(↑(b+e:ℕ):ℝ)-t| ≤ w ∧
                  |(↑(c+e:ℕ):ℝ)-t| ≤ w ∧ |(↑(a+b+c+d+e:ℕ):ℝ)-2*t| ≤ w) :
    (T.card:ℝ) ≤ l*(2*w+1)^4 := by
  have sub : T.image code5 ⊆ range l ×ˢ narrow t w ×ˢ narrow t w ×ˢ narrow t w ×ˢ narrow (2*t) w := by
    intro y hy
    obtain ⟨⟨a,b,c,d,e⟩,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨he,ha,hb,hc,hd⟩ := h _ hx
    exact mem_product.mpr ⟨mem_range.mpr he,mem_product.mpr ⟨narrow_mem ha,mem_product.mpr
      ⟨narrow_mem hb,mem_product.mpr ⟨narrow_mem hc,narrow_mem hd⟩⟩⟩⟩
  have ha := card_le_card sub
  rw [card_image_of_injective T code5_inj,card_product,card_range,card_product,card_product,card_product] at ha
  apply (Nat.cast_le (α:=ℝ) |>.mpr ha).trans
  push_cast
  have hu := narrow_card (t:=t) hw
  rw [show (2*w+1)^4 = (2*w+1)*((2*w+1)*((2*w+1)*(2*w+1))) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hu (mul_le_mul hu
    (mul_le_mul hu (narrow_card hw) (by positivity) (by positivity)) (by positivity)
    (by positivity)) (by positivity) (by positivity)) (by positivity)

theorem tags6 (T : Finset (Fin 6 → ℕ)) {t w : ℝ} (hw : 0 ≤ w)
    (h : ∀ x ∈ T, ∀ i, |(x i:ℝ)-t| ≤ w) :
    (T.card:ℝ) ≤ (2*w+1)^6 := by
  have sub : T ⊆ Fintype.piFinset (fun _ : Fin 6 => narrow t w) := by
    intro x hx
    exact Fintype.mem_piFinset.mpr (fun i => narrow_mem (h x hx i))
  have ha := card_le_card sub
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin] at ha
  exact (Nat.cast_le.mpr ha).trans (by rw [Nat.cast_pow];exact pow_le_pow_left₀ (by positivity) (narrow_card hw) 6)
end MX87
#print axioms MX87.tags5
#print axioms MX87.tags6
