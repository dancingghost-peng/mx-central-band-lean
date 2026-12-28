import Facts60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

namespace Scene
variable (s : Scene) {b : Tuple}

def build (a : s.Valid b) (tag : Bool × ℕ) : Lane where
  K := s.K
  Q := s.Q
  M := s.M
  N := s.N
  J₁ := b.j
  J₂ := b.l
  g := b.g
  j := b.j₀
  v := b.l₀
  P := b.P
  r := b.r
  A := s.X/b.V
  V := b.V
  B := b.B
  c := b.c
  e := b.e
  b := Classical.choose a.sol
  b' := Classical.choose (Classical.choose_spec a.sol)
  U := s.U
  bandId := tag.2
  flip := tag.1
  coeff := b.coeff
  large₁ := (s.short _ a.hj).1.one_lt
  large₂ := (s.short _ a.hl).1.one_lt
  hg := Nat.gcd_pos_of_pos_left _ (s.short _ a.hj).1.pos
  hj := by unfold Tuple.j₀;split;decide;exact (s.short _ a.hj).1.pos
  hv := by unfold Tuple.l₀;split;decide;exact (s.short _ a.hl).1.pos
  hp := Nat.lcm_pos (s.short _ a.hj).1.pos (s.short _ a.hl).1.pos
  ha := Nat.div_pos (Nat.le_of_dvd s.xp a.vd) a.vp
  hV := a.vp
  hb := a.bp
  hc := (s.aux _ a.hc).1.pos
  he := (s.aux _ a.he).1.pos
  hr := a.hn
  hQ := s.hQ
  j₁ := a.shortP.1
  j₂ := a.shortP.2.1
  first := a.shortP.2.2.1
  last := a.shortP.2.2.2.1
  cp := a.shortP.2.2.2.2.1
  sq := a.shortP.2.2.2.2.2
  clean := by
    rw [a.recover]
    exact a.clean.mul_left (((s.short _ a.hj).2.symm.mul_right
      (s.short _ a.hl).2.symm).of_dvd_right (Nat.lcm_dvd_mul ..))
  aux := a.auxP
  dc := (dvd_mul_right ..).trans (Nat.dvd_lcm_left ..)
  de := (dvd_mul_right ..).trans (Nat.dvd_lcm_right ..)
  left := (Int.natCast_dvd_natCast.mpr (show b.c ∣ b.T₁ from
    (dvd_mul_right ..).trans (dvd_mul_right ..))).trans
      (Classical.choose_spec (Classical.choose_spec a.sol)).1
  right := (Int.natCast_dvd_natCast.mpr (show b.e ∣ b.T₂ from
    (dvd_mul_right ..).trans (dvd_mul_right ..))).trans
      (Classical.choose_spec (Classical.choose_spec a.sol)).2.1
  crt := (Classical.choose_spec (Classical.choose_spec a.sol)).2.2
  wt := b.coeff_le

def lane (i : s.Input) : Lane := s.build (s.valid (mem_sigma.mp i.property).1) i.val.2

theorem commonX (i : s.Input) : (s.lane i).A*(s.lane i).V=s.X :=
  (s.valid (mem_sigma.mp i.property).1).recover

theorem units (a : s.Valid b) (tag : Bool × ℕ) (k : ℕ) :
    k ∈ (s.build a tag).good ↔ k ∈ s.K.span ∧ k.Coprime b.B ∧ k.Coprime (b.r.natAbs*s.X) := by
  change k ∈ s.K.span.filter (fun k => k.Coprime b.B ∧
    k.Coprime (b.r.natAbs*(s.X/b.V*b.V))) ↔ _
  rw [mem_filter,a.recover]

theorem crt_equiv (a : s.Valid b) (tag : Bool × ℕ) (k : ℕ) (n : ℤ) :
    b.r*b.T₁ ∣ n-(k:ℤ)*b.j ∧ b.r*b.T₂ ∣ n-(k:ℤ)*b.l ↔ ∃ t, n=(s.build a tag).n k t := by
  have common (z : ℤ) : (b.V:ℤ)*b.B ∣ z ↔ (b.T₁:ℤ) ∣ z ∧ (b.T₂:ℤ) ∣ z := by
    rw [←Nat.cast_mul,←a.common,←Int.natAbs_dvd_natAbs,←Int.natAbs_dvd_natAbs,
      ←Int.natAbs_dvd_natAbs]
    simp only [Int.natAbs_natCast,Nat.lcm_dvd_iff]
  have e := Classical.choose_spec (Classical.choose_spec a.sol)
  have h₂ : b.r*b.T₂ ∣ (b.j:ℤ)+b.r*Classical.choose a.sol-b.l := by
    rw [e.2.2,add_sub_cancel_left]
    exact mul_dvd_mul_left _ e.2.1
  have h := crt_line (n:=n) (k:=(k:ℤ)) a.hn common e.1 h₂
  rw [← mul_assoc b.r (b.V:ℤ) (b.B:ℤ)] at h
  exact h
end Scene

end MX60
