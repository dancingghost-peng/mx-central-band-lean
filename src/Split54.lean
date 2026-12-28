import Phase54
import Size54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
open MX52 MX52A

variable {C : Finset Four} {Q : Finset ℕ} {q : ℕ}
def mixY (C : Finset Four) (q y : ℕ) :=
  (MX19.center C q:ℂ)^2 - 2*(MX19.center C q:ℂ)*(hits C q y).card

def atom (s t : MX48.Scale) (C : Finset Four) (X : ℕ) (h : ℤ) (q y : ℕ) :=
  (s.val q:ℂ)*freqTerm t.test q (root X q y) h * mixY C q y

def single (s t : MX48.Scale) (C : Finset Four) (X : ℕ) (h : ℤ) :=
  ∑ q ∈ block s.n, ∑ y ∈ units q, atom s t C X h q y

def linear (s t : MX48.Scale) (C : Finset Four) (X : ℕ) (h : ℤ) (q : ℕ) :=
  ∑ y ∈ units q, (s.val q:ℂ)*freqTerm t.test q (root X q y) h *
    (MX19.center C q:ℂ)*(hits C q y).card

def square (s t : MX48.Scale) (C : Finset Four) (X : ℕ) (h : ℤ) (q : ℕ) :=
  (s.val q:ℂ)*(MX19.center C q:ℂ)^2 * ∑ y ∈ units q, freqTerm t.test q (root X q y) h

theorem single_split (s t : MX48.Scale) (C : Finset Four) (X : ℕ) (h : ℤ) :
    single s t C X h =
    (∑ q ∈ block s.n, square s t C X h q) - 2* ∑ q ∈ block s.n, linear s t C X h q := by
  rw [single,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  rw [square,linear,mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  unfold atom mixY
  ring

theorem linear_pair (s t : MX48.Scale) (C : Finset Four) (X : ℕ) (h : ℤ) (hp : 0 < q) :
    linear s t C X h q =
      ∑ x ∈ C.image inn, ∑ y ∈ C.image inn, row s t (times y) (times x) X h q := by
  let f (y : ℕ) := (s.val q:ℂ)*freqTerm t.test q (root X q y) h * (MX19.center C q:ℂ)
  have he := project C hp f
  simp only [nsmul_eq_mul] at he
  rw [linear]
  apply (sum_congr rfl (fun y _ => mul_comm (f y) ((hits C q y).card:ℂ))).trans
  rw [he]
  apply sum_congr rfl
  intro x _
  unfold f MX19.center
  rw [Complex.ofReal_sum,mul_sum]
  by_cases hx : (times x).Coprime q
  · rw [if_pos hx]
    apply sum_congr rfl
    intro y _
    unfold row
    split_ifs <;> first | (exfalso;tauto) | simp
  simp [hx,row]

theorem corr_expand (s t : MX48.Scale) (p : Cover C Q) (X : ℕ)
    (hs : p.qs = block s.n) (hp : p.ψ₀ = s.val) :
    corrections p t.test X =
    ∑ q ∈ block s.n, ∑ y ∈ units q, (s.val q:ℂ)*high X q y t.test * mixY C q y := by
  unfold corrections raw
  rw [hs,hp]
  simp only [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro y _
  unfold mixY
  ring

end MX54
