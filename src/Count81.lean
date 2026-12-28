import Recover81
import Expand81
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

def labels (N b : ℕ) (U : ℝ) : Finset Tag :=
  liveHz U ×ˢ (PrimeBand N b ×ˢ PrimeBand N b) ×ˢ (univ : Finset (Bool × Bool))

theorem hit {z : Trip × Trip} (hz : z ∈ zeros X N b q d S U) :
    Row X N b q d S U z.1 ∧ Row X N b q d S U z.2 ∧ delta81 q d z.1 z.2 = 0 := by
  rw [zeros,mem_filter,pairs,mem_product,row_iff,row_iff] at hz
  exact ⟨hz.1.1,hz.1.2,hz.2⟩

theorem tag_small (hu : U<(N:ℝ)^2) (X b q d : ℕ) (S : Finset ℕ) :
    (zeros X N b q d S U).card ≤ (labels N b U).card := by
  apply card_le_card_of_injOn label
  · intro z hz
    obtain ⟨h,k,_⟩ := hit hz
    exact mem_product.mpr ⟨(mem_live ..).mpr ⟨h.nz,h.bd⟩,
      mem_product.mpr ⟨mem_product.mpr ⟨band_ok k.rb.a,band_ok k.rb.b'⟩,mem_univ _⟩⟩
  rintro ⟨x,y⟩ hz ⟨x',y'⟩ hz' he
  obtain ⟨h,a,ha⟩ := hit hz
  obtain ⟨h',a',ha'⟩ := hit hz'
  exact recover h a h' a' ha ha' hu he

theorem freq_card (hu : 0≤U) : ((liveHz U).card:ℝ) ≤ 2*U := by
  have he := (mem_hz U 0).mpr (by simpa using hu)
  have hh := card_erase_add_one he
  rw [hz,Int.card_Icc] at hh
  have hf := Int.floor_nonneg.mpr hu
  have hk : ((liveHz U).card:ℤ) = 2*⌊U⌋ := by
    unfold liveHz hz;omega
  rw [←Int.cast_natCast,hk,Int.cast_mul,Int.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Int.floor_le _) (by norm_num)

theorem zero_count (w : Chart H X t M N b Q f) (hu : 0≤U) (hh : U<(N:ℝ)^2)
    (q d : ℕ) (S : Finset ℕ) :
    ((zeros X N b q d S U).card:ℝ) ≤ 32 * (N:ℝ)^2 * U := by
  apply (Nat.cast_le.mpr (tag_small hh X b q d S)).trans
  have ha := freq_card hu
  have hb := w.window.num
  rw [labels,card_product,card_product,card_product,show (univ : Finset (Bool × Bool)).card = 4
    by decide]
  push_cast
  apply le_trans (b:=2*U*((2*N*(2*(N:ℝ)))*4))
  · gcongr
  exact le_of_eq (by ring)

end MX81

