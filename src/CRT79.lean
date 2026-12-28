import Subtract79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def simultaneous (X p r q d m : ℕ) := m*p ≡ X [MOD q] ∧ m*r ≡ X [MOD d]

theorem solve [NeZero q] (hx : X.Coprime q) (hp : p.Coprime q) :
    ∃ a : ℕ, a*p ≡ X [MOD q] :=
  ⟨_,(MX69.unit_hits hx hp _).mpr rfl⟩

theorem compat (hx : X.Coprime q) (h : simultaneous X p r q d m) :
    (r:ZMod (q.gcd d)) = p := by
  have ha := h.1.of_dvd (Nat.gcd_dvd_left q d)
  have hb := h.2.of_dvd (Nat.gcd_dvd_right q d)
  have ht : (m*p).Coprime (q.gcd d) := ha.gcd_eq.trans (hx.of_dvd_right (Nat.gcd_dvd_left ..))
  exact (ZMod.natCast_eq_natCast_iff ..).mpr
    (Nat.ModEq.cancel_left_of_coprime (Nat.coprime_mul_iff_left.mp ht).1.symm
      (hb.trans ha.symm))

theorem congruence (hp : p.Coprime q) {a b : ℕ}
    (ha : a*p ≡ X [MOD q]) (hb : b*p ≡ X [MOD q]) :
    a ≡ b [MOD q] := by
  rw [mul_comm] at ha hb
  exact Nat.ModEq.cancel_left_of_coprime hp.symm (ha.trans hb.symm)

theorem common (hq : 0<q) (hd : 0<d) (hx : X.Coprime q) (hy : X.Coprime d)
    (hp : p.Coprime q) (hr : r.Coprime d) (he : (r:ZMod (q.gcd d)) = p) :
    ∃! m, m ∈ range (q.lcm d) ∧ simultaneous X p r q d m := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨a,ha⟩ := solve hx hp
  obtain ⟨b,hb⟩ := solve hy hr
  have h := (ZMod.natCast_eq_natCast_iff ..).mp he
  have hg : a ≡ b [MOD q.gcd d] :=
    congruence (hp.of_dvd_right (Nat.gcd_dvd_left ..))
      (ha.of_dvd (Nat.gcd_dvd_left ..))
      ((h.symm.mul_left b).trans (hb.of_dvd (Nat.gcd_dvd_right ..)))
  let z := Nat.chineseRemainder' hg
  have hz : z.val < q.lcm d := Nat.chineseRemainder'_lt_lcm hg hq.ne' hd.ne'
  have hl := (z.property.1.mul_right p).trans ha
  have hu := (z.property.2.mul_right r).trans hb
  refine ⟨z.val,⟨mem_range.mpr hz,hl,hu⟩,?_⟩
  rintro m ⟨hm,ha',hb'⟩
  have eq : m % (q.lcm d) = z.val % (q.lcm d) :=
    Nat.mod_lcm (congruence hp ha' hl) (congruence hr hb' hu)
  rwa [Nat.mod_eq_of_lt (mem_range.mp hm),Nat.mod_eq_of_lt hz] at eq

theorem joint_count (hq : 0<q) (hd : 0<d) (hx : X.Coprime q) (hy : X.Coprime d)
    (hp : p.Coprime q) (hr : r.Coprime d) :
    (∑ m ∈ range (q.lcm d), if simultaneous X p r q d m then (1:ℝ) else 0) =
      if (r:ZMod (q.gcd d)) = p then 1 else 0 := by
  split
  next he =>
    obtain ⟨m,hm,hu⟩ := common hq hd hx hy hp hr he
    rw [sum_eq_single_of_mem m hm.1,if_pos hm.2]
    exact fun a ha hne => if_neg (fun h => hne (hu a ⟨ha,h⟩))
  next he =>
    exact sum_eq_zero (fun _ _ => if_neg (fun h => he (compat hx h)))

end MX79

