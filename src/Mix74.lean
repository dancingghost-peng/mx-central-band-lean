import Factor74
import Complete74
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

variable {a b : ℤ} {i j q s : ℕ} {e e' : ℕ × ℕ}

theorem gate_le (p : ℕ) (a : ℤ) (i : ℕ) : ‖gate p a i‖ ≤ 1 := by
  unfold gate;split <;> simp [ec_norm]

theorem gate_eq (hp : 0 < p) (he : Nat.ModEq p i j) (a : ℤ) :
    gate p a i = gate p a j := by
  by_cases h : j.Coprime p
  · have hi := cp he h
    rw [gate,gate,if_pos hi,if_pos h]
    exact ec_eq hp ((inv_congr hi h he).mul_left _)
  have hn : ¬i.Coprime p := fun g => h (cp he.symm g)
  simp [gate,h,hn]

def mix (p q : ℕ) (a b : ℤ) (i : ℕ) := gate p a i * conj (gate q b i)
theorem mix_period (hp : 0 < p) (hq : 0 < q) (a b : ℤ) :
    Cyclic (p*q) (mix p q a b) := by
  constructor
  · intro i
    rw [mix,norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (gate_le ..) (norm_nonneg _) (gate_le ..)
  intro i
  have h (l : ℕ) (hl : l ∣ p*q) : Nat.ModEq l (i+p*q) i := by
    rw [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd hl,add_zero,Nat.mod_mod]
  rw [mix,mix,gate_eq hp (h p (dvd_mul_right ..)),gate_eq hq (h q (dvd_mul_left ..))]

def L (d X : ℕ) (e e' : ℕ × ℕ) (h k : ℕ) :=
  mix e.1 e'.1 (piece d e.1 e.2 X h) (piece d e'.1 e'.2 X k)
def R (d X : ℕ) (e e' : ℕ × ℕ) (h k : ℕ) :=
  mix e.2 e'.2 (piece d e.2 e.1 X h) (piece d e'.2 e'.1 X k)

def corr (N d X : ℕ) (e e' : ℕ × ℕ) (h k : ℕ) :=
  ∑ u ∈ cells (2*N) d, wave d X e h u * conj (wave d X e' k u)

theorem corr_eq (hd : 0 < d) (v : Valid d e) (v' : Valid d e') (X N h k : ℕ) :
    corr N d X e e' h k =
      ∑ u ∈ cells (2*N) d, (L d X e e' h k u.1 * R d X e e' h k u.2) *
        phase d (diff d X (prod e) (prod e') h k) (u.1%d) := by
  apply sum_congr rfl
  intro u hu
  have he : compatible d u.1 u.2 := (mem_filter.mp hu).2
  have hi := inv_congr (mod_cp he.1) he.1 (Nat.mod_mod u.1 d)
  rw [wave_eq hd v he,wave_eq hd v' he,phase,ec_eq hd (hi.mul_left _),
    diff,sub_mul,ec_sub,map_mul,map_mul]
  unfold L R mix left right
  ring

theorem wave_le (d X : ℕ) (e : ℕ × ℕ) (h : ℕ) (u : ℕ × ℕ) :
    ‖wave d X e h u‖ ≤ 1 := by
  unfold wave; split <;> simp [E,Circle.norm_coe]

theorem corr_zero (hd : 0 < d) (hn : d ≤ N) (e e' : ℕ × ℕ) (X h k : ℕ) :
    ‖corr N d X e e' h k‖ ≤ 6*N^2/(d:ℝ) := by
  apply le_trans _ (cell_bound hd hn)
  apply (norm_sum_le ..).trans
  rw [←mul_one ((cells (2*N) d).card:ℝ),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro u _
  rw [norm_mul,RCLike.norm_conj]
  exact mul_le_one₀ (wave_le ..) (norm_nonneg _) (wave_le ..)

end MX74
