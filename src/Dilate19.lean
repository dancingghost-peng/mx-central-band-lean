import Slice19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

variable {D S : Finset ℕ} {Y Z V : ℝ} {p : Test} {level P r e a : ℕ}

theorem divide_support (h : ∀ i : ℤ, i ∉ intSet S → p.read (i/Y) = 0)
    (he : 0 < e) (i : ℤ) (hi : i ∉ intSet (slice S e)) : p.read (i/(Y/e)) = 0 := by
  have hn : (e:ℤ)*i ∉ intSet S := by
    intro hx
    obtain ⟨l,hl,hc⟩ := mem_image.mp hx
    have he' : 0 < (e:ℤ) := by exact_mod_cast he
    have hu : 0 ≤ i := by
      by_contra! h0
      have := mul_neg_of_pos_of_neg he' h0
      omega
    have hv : l = e*i.toNat := by exact_mod_cast (by simpa [Int.toNat_of_nonneg hu] using hc :
      (l:ℤ) = ((e*i.toNat:ℕ):ℤ))
    apply hi
    exact mem_image.mpr ⟨i.toNat,mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,by rw [hv]; simp⟩,
      by rw [hv,Nat.mul_div_cancel_left _ he]⟩,Int.toNat_of_nonneg hu⟩
  have hv := h _ hn
  rw [Int.cast_mul,Int.cast_natCast] at hv
  rw [div_div_eq_mul_div,mul_comm (i:ℝ)]
  exact hv

theorem divisors_le {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    m.divisors.card ≤ n.divisors.card :=
  card_le_card fun _ hx => Nat.mem_divisors.mpr
    ⟨(Nat.mem_divisors.mp hx).1.trans h,hn.ne'⟩

def shrink (b : MX18.Box level P r Y Z D S p) (he : 0 < e) (ha : 0 < a) :
    MX18.Box level P r (Y/a) (Z/e) (slice D e) (slice S a) p where
  N := b.N
  L := b.L
  U := b.U
  W := b.W
  pos := ⟨div_pos b.pos.1 (by positivity),div_pos b.pos.2.1 (by positivity),b.pos.2.2⟩
  dvd := b.dvd
  large := b.large
  cr := b.cr
  hd := by
    intro d hd
    obtain ⟨hp,hb,hc,hu⟩ := b.hd _ (slice_mem hd)
    refine ⟨slice_pos (fun j h => (b.hd j h).1) hd,?_,
      hc.of_dvd_right (dvd_mul_left d e), (divisors_le (dvd_mul_left _ _) hp).trans hu⟩
    push_cast at hb
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact hb
  hs := fun _ h => slice_pos b.hs h
  supp := divide_support b.supp ha
  cap := by
    intro d hd l hl
    have hp := Nat.mul_pos (b.hd _ (slice_mem hd)).1 (b.hs _ (slice_mem hl))
    exact (divisors_le (Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _)) hp).trans
      (b.cap _ (slice_mem hd) _ (slice_mem hl))
  hN := by
    apply le_trans _ b.hN
    exact mul_le_mul_of_nonneg_left
      (div_le_self b.pos.2.1.le (by exact_mod_cast he)) (by positivity)
  hL := by
    apply le_trans _ b.hL
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (div_le_self b.pos.1.le (by exact_mod_cast ha)) (by norm_num))
      (div_le_self b.pos.2.1.le (by exact_mod_cast he))
      (div_nonneg b.pos.2.1.le (by positivity)) (mul_nonneg (by norm_num) b.pos.1.le)
end MX19
