import Slice82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

variable {z : Block} {i : Site}
def mainScale (A : ℝ) (g : ℕ) := A / g
def smooth (z : Block) (i : Site) :=
  bump (i.1/mainScale z.2.1 z.1) * bump (i.2/mainScale z.2.2 z.1)

def twist (X : ℕ) (i : Site) (a : Key) : ℂ :=
  if (a.2.1*i.1).Coprime (a.1*i.2) then
    (𝐞 ((X:ℝ)*a.2.2 * Nat.gcdA (a.2.1*i.1) (a.1*i.2) / ((a.1:ℝ)*i.2)):ℂ)
  else 0

theorem spin_up (hg : 0<g) (hi : i.1.Coprime i.2) (a : Key) (X : ℕ) :
    kSpin X (up g i).1 (up g i).2 a = twist X i a := by
  have hf : left (up g i).1 (up g i).2 = i.1 := congrArg Prod.fst (down_up hg hi)
  have hs : right (up g i).1 (up g i).2 = i.2 := congrArg Prod.snd (down_up hg hi)
  simp only [kSpin,valid,hf,hs,twist]

theorem scale_cast (q g : ℕ) (A : ℝ) : ((g*q:ℕ):ℝ)/A = q/mainScale A g := by
  rw [Nat.cast_mul,mainScale,div_div_eq_mul_div,mul_comm]

theorem input_spec (h : Stage H B) (hm : margin H B) (hz : z∈inputs H B) :
    0<z.1 ∧ (z.1:ℝ) ≤ gate H ∧
    (0<z.2.1 ∧ gate H ≤ z.2.1 ∧ z.2.1 ≤ top H B ∧
      (H:ℝ)^(1/2:ℝ) ≤ 2*z.2.1*V H B) ∧
    (0<z.2.2 ∧ gate H ≤ z.2.2 ∧ z.2.2 ≤ top H B ∧
      (H:ℝ)^(1/2:ℝ) ≤ 2*z.2.2*V H B) := by
  obtain ⟨hg,hi⟩ := mem_product.mp hz
  have hl := h.room.pos
  exact ⟨(mem_Icc.mp hg).1,(Nat.cast_le.mpr (mem_Icc.mp hg).2).trans
    (Nat.floor_le (by unfold gate;positivity)),
    scale_ok h hm (mem_product.mp hi).1,scale_ok h hm (mem_product.mp hi).2⟩

theorem support_axis (_hg : 0<g) (ha : 0<A) (ht : A ≤ top H B)
    (hb : bump (q/mainScale A g) ≠ 0) : q∈space H B ∧ g*q∈space H B := by
  rw [←scale_cast] at hb
  obtain ⟨h₁,h₂⟩ := bump_strip hb
  rw [lt_div_iff₀ ha] at h₁
  rw [div_lt_iff₀ ha] at h₂
  have hp : 0<g*q := by
    have hu : 0 < ((g*q:ℕ):ℝ) := by linarith
    exact_mod_cast hu
  have hq : 0<q := Nat.pos_of_ne_zero (by intro e; simp [e] at hp)
  have hh : g*q ∈ space H B := mem_Icc.mpr ⟨hp,Nat.le_floor (by linarith)⟩
  exact ⟨mem_Icc.mpr ⟨hq,(Nat.le_of_dvd hp (dvd_mul_left ..)).trans (mem_Icc.mp hh).2⟩,hh⟩

end MX82

