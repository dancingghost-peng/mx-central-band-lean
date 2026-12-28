import Euler72
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

namespace Shift
variable {A : Finset ℕ} {M N p r : ℕ}


def tri (M : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range M, ∑ j ∈ range (2*M), f (1+i+j)

theorem sandwich (f : ℕ → ℝ) (h : ∀ m, 0 ≤ f m) (M : ℕ) :
    (M:ℝ)*(∑ m ∈ Icc M (2*M), f m) ≤ tri M f ∧
    tri M f ≤ (M:ℝ)*(∑ m ∈ Icc 1 (3*M), f m) := by
  have he (g : ℕ → ℝ) (i : ℕ) :
      (∑ j ∈ range (2*M), g (1+i+j)) =
        ∑ m ∈ (range (2*M)).image (fun j => 1+i+j), g m := by
    rw [sum_image]
    intro j _ k _ hh
    exact Nat.add_left_cancel hh
  have hx (u : ℝ) : (M:ℝ)*u = ∑ _ ∈ range M, u := by simp
  constructor
  · rw [hx]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    rw [he]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => h _)
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    exact mem_image.mpr ⟨m-(1+i),mem_range.mpr (by omega),by omega⟩
  rw [hx]
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  rw [he]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => h _)
  intro m hm
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  have := mem_range.mp hj
  exact mem_Icc.mpr ⟨by omega,by omega⟩

def E (w h n : ℕ) : ℂ := 𝐞 ((n:ℝ)*h/w)
def G (w h T : ℕ) : ℂ := ∑ i ∈ range T, (𝐞 (-((h:ℝ)*i)/w):ℂ)
def amp (M w h : ℕ) : ℂ :=
  (𝐞 (-(h:ℝ)/w):ℂ)*G w h M*G w h (2*M)
def physical (M w c : ℕ) : ℂ :=
  ∑ i ∈ range M, ∑ j ∈ range (2*M), if Nat.ModEq w (1+i+j) c then (1:ℂ) else 0
def side (M w c : ℕ) := ∑ h ∈ (range w).erase 0, amp M w h * E w h c

theorem piece (c i j : ℕ) (hw : 0 < w) :
    (w:ℂ)*(if Nat.ModEq w (1+i+j) c then (1:ℂ) else 0) =
    ∑ h ∈ range w, (𝐞 (-(h:ℝ)/w):ℂ)*(𝐞 (-((h:ℝ)*i)/w):ℂ)*
      (𝐞 (-((h:ℝ)*j)/w):ℂ)*E w h c := by
  have hh := MX50.char_sum ((c:ℤ)-↑(1+i+j:ℕ)) hw
  have hp : w ∣ ((c:ℤ)-↑(1+i+j:ℕ)).natAbs ↔ Nat.ModEq w (1+i+j) c := by
    rw [Nat.modEq_iff_dvd,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  simp only [hp] at hh
  apply Eq.trans _ ((hh.symm).trans ?_)
  · split <;> simp
  apply sum_congr rfl
  intro h _
  unfold E
  simp only [←Circle.coe_mul,←AddChar.map_add_eq_mul]
  congr 2
  push_cast
  ring

theorem transform (M c : ℕ) (hw : 0 < w) :
    (w:ℂ)*physical M w c = 2*M^2 + side M w c := by
  have h : (w:ℂ)*physical M w c = ∑ h ∈ range w, amp M w h * E w h c := by
    unfold physical
    simp only [mul_sum,piece c _ _ hw]
    simp_rw [sum_comm (s:=range (2*M)) (t:=range w)]
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    rw [amp,G,G]
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
  rw [h,←add_sum_erase _ _ (mem_range.mpr hw)]
  have hz : amp M w 0 * E w 0 c = 2*(M:ℂ)^2 := by
    simp [amp,G,E];ring
  rw [hz];rfl
end Shift
end MX73
