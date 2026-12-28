import Plain66
namespace MX66P
open Finset MX58 MX66
open scoped Classical
set_option autoImplicit false

theorem flat_flow {L T : ℝ} (s : Scene) (i : s.I) (w : Finset ℕ) (hw : w ⊆ (s.selected i).mask)
    (a : Flow ((s.selected i).levelN w) L T) (u : ℕ) :
    (a.row u).c = 1 :=
  no_character s i w hw _ ((dvd_mul_right ..).trans (a.row u).div)

theorem flow_size {L T : ℝ} (s : Scene) (i : s.I) (w : Finset ℕ) (hw : w ⊆ (s.selected i).mask)
    (a : Flow ((s.selected i).levelN w) L T) :
    a.I.card ≤ ((s.selected i).levelN w).divisors.card := by
  have hc := flat_flow s i w hw a
  have ht (u : ℕ) (hu : u ∈ a.I) : a.ident u = 0 := by
    have h := a.range u hu
    rw [hc u] at h
    omega
  apply card_le_card_of_injOn (fun u => (a.row u).m1 * (a.row u).m2)
  · intro u hu
    exact Nat.mem_divisors.mpr ⟨(dvd_mul_left ..).trans (a.row u).div,
      (s.selected i |>.level hw).hn.ne'⟩
  · intro u hu v hv he
    apply a.inj hu hv
    simp only [hc,ht u hu,ht v hv,one_mul,he]
end MX66P
