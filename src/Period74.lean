import Sign74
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

variable {f : ℕ → ℂ} {l : ℕ}
structure Cyclic (l : ℕ) (f : ℕ → ℂ) : Prop where
  one : ∀ i, ‖f i‖ ≤ 1
  period : ∀ i, f (i+l) = f i

def neg (d h n : ℕ) : ℂ := 𝐞 (-((h:ℝ)*n)/d)
def slice (f : ℕ → ℂ) (N d h : ℕ) :=
  ∑ n ∈ range N, f (n+1) * neg d h (n+1)
def cf (f : ℕ → ℂ) (N d h : ℕ) := slice f N d h / (d:ℂ)

theorem delta_bound {g : ℕ → ℂ} (hg : ∀ i, ‖g i‖ ≤ 1) (l N : ℕ) :
    ‖(∑ i ∈ range N, g (i+l)) - ∑ i ∈ range N, g i‖ ≤ 2*l := by
  have a := sum_range_add g l N
  have b := sum_range_add g N l
  rw [add_comm l N] at a
  have e : (∑ i ∈ range N, g (i+l)) - ∑ i ∈ range N, g i =
      (∑ i ∈ range l, g (N+i)) - ∑ i ∈ range l, g i := by
    simp_rw [Nat.add_comm _ l]
    linear_combination (norm := abel) b - a
  rw [e,two_mul]
  apply (norm_sub_le ..).trans
  have hb (v : ℕ → ℕ) : ‖∑ i ∈ range l, g (v i)‖ ≤ (l:ℝ) := by
    apply (norm_sum_le ..).trans
    simpa using sum_le_sum (s:=range l) (fun i _ => hg (v i))
  exact add_le_add (hb (N+·)) (hb id)

theorem neg_add (d h n l : ℕ) : neg d h (n+l) = neg d h n * neg d h l := by
  unfold neg
  rw [Nat.cast_add,mul_add,show -((h:ℝ)*n+h*l)= -(h*n:ℝ) + -(h*l:ℝ) by ring,add_div,AddChar.map_add_eq_mul,Circle.coe_mul]

theorem slice_bound (hf : Cyclic l f) (N d h : ℕ) :
    ‖slice f N d h‖ * ‖neg d h l-1‖ ≤ 2*l := by
  let g := fun i => f (i+1)*neg d h (i+1)
  have hg (i : ℕ) : ‖g i‖ ≤ 1 := by
    rw [show g i = f (i+1)*neg d h (i+1) from rfl,norm_mul,neg,Circle.norm_coe,mul_one]
    exact hf.one _
  have he (i : ℕ) : g (i+l) = g i * neg d h l := by
    unfold g
    rw [Nat.add_right_comm i l 1,hf.period,neg_add d h (i+1),mul_assoc]
  have hs := delta_bound hg l N
  simp only [he,←sum_mul] at hs
  rw [←norm_mul,mul_sub,mul_one]
  exact hs

theorem move_freq (hd : 0 < d) (hl : l.Coprime d) (hh : h ∈ freq d) :
    l*h%d ∈ freq d := by
  refine mem_erase.mpr ⟨?_,mem_range.mpr (Nat.mod_lt _ hd)⟩
  intro e
  have ht := hl.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero e)
  exact (fs hh).2.not_ge (Nat.le_of_dvd (fs hh).1 ht)

theorem charge (hf : Cyclic l f) (hd : 0 < d) (hl : l.Coprime d) (hh : h ∈ freq d) (N : ℕ) :
    ‖cf f N d h‖ ≤ 2*l*(1/(nearInt d (l*h%d):ℝ)) := by
  have hj := move_freq hd hl hh
  have hp := (distance hd hj).1
  have ht := (mul_le_mul_of_nonneg_left (MX54.denom hd (mem_erase.mp hj).1)
    (norm_nonneg (slice f N d h))).trans (slice_bound hf N d h)
  rw [cf,norm_div,Complex.norm_natCast,←mul_div_assoc,mul_one,div_le_div_iff₀
    (by positivity) (by positivity)]
  rwa [←mul_div_assoc,div_le_iff₀ (by positivity)] at ht

end MX74
