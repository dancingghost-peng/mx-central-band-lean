import Line80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def pole (X q d p r : ℕ) :=
  if h : ∃ m ∈ range (q.lcm d), simultaneous X p r q d m then h.choose else 0

theorem pole_spec (hq : 0<q) (hd : 0<d) (hx : X.Coprime q) (hy : X.Coprime d)
    (hp : p.Coprime q) (hr : r.Coprime d) (hc : (r:ZMod (q.gcd d)) = p) :
    pole X q d p r < q.lcm d ∧ simultaneous X p r q d (pole X q d p r) := by
  have h := (common hq hd hx hy hp hr hc).exists
  rw [pole,dif_pos h]
  exact ⟨mem_range.mp h.choose_spec.1,h.choose_spec.2⟩

theorem all_hits (hp : p.Coprime q) (hr : r.Coprime d)
    (he : simultaneous X p r q d a) (m : ℕ) :
    simultaneous X p r q d m ↔ a ≡ m [MOD q.lcm d] := by
  constructor
  · intro h
    exact Nat.mod_lcm (congruence hp he.1 h.1) (congruence hr he.2 h.2)
  intro h
  exact ⟨((h.symm.of_dvd (Nat.dvd_lcm_left q d)).mul_right p).trans he.1,
    ((h.symm.of_dvd (Nat.dvd_lcm_right q d)).mul_right r).trans he.2⟩

theorem pulse_line (hq : 0<q) (hd : 0<d) (hx : X.Coprime q) (hy : X.Coprime d)
    (hp : p.Coprime q) (hr : r.Coprime d) (H M : ℕ) :
    weight H M (pulse X q d p r) =
    mark q d p r * (line H M (q.lcm d) (pole X q d p r) - (q.lcm d:ℝ)⁻¹*line H M 1 0) := by
  rw [weight,line_one,MX79.samples,line,mul_sum,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro m _
  unfold pulse joint mark
  by_cases hc : (r:ZMod (q.gcd d)) = p
  · have hh := all_hits hp hr (pole_spec hq hd hx hy hp hr hc).2 m
    rw [if_pos hc]
    by_cases h : simultaneous X p r q d m
    · rw [if_pos h,if_pos (hh.mp h)];ring
    rw [if_neg h,if_neg (mt hh.mpr h)];ring
  rw [if_neg hc,if_neg (mt (compat hx) hc)]
  ring

end MX80

