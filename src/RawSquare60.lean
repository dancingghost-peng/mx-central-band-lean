import Full60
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
variable (s : Scene)
def guard (r : ℤ) (k : ℕ) (n : ℤ) (j c : ℕ) :=
  r.natAbs.Coprime j ∧ k.Coprime c ∧ k.Coprime (r.natAbs*s.X) ∧
    IsCoprime n ((k*j:ℕ):ℤ) ∧ accept r c s.X (n-(k:ℤ)*j)

def leg (r : ℤ) (k : ℕ) (n : ℤ) (j c : ℕ) (h : ℤ) : ℂ :=
  let q := (n-(k:ℤ)*j)/(r*c)
  if s.guard r k n j c then
    (((s.Q.n:ℝ)/s.M.n:ℝ):ℂ) * fQ s.Q s.M h q *
    (𝐞 ((h:ℝ)*(Int.gcdA n q*s.X:ℤ)/q):ℂ)
  else 0

def outer (k : ℕ) (n : ℤ) :=
  (s.K.val k:ℂ)*(one.bump ((n:ℝ)/s.N.n):ℂ)

def couple (p : Seed) (x : ℤ × ℤ) (k : ℕ) (n : ℤ) :=
  s.outer k n * (s.leg p.1 k n p.2.1.1 p.2.2.1 x.1 *
    star (s.leg p.1 k n p.2.1.2 p.2.2.2 x.2))

theorem cp {a j l : ℕ} : a.Coprime (j.lcm l) ↔ a.Coprime j ∧ a.Coprime l :=
  ⟨fun h => ⟨h.of_dvd_right (Nat.dvd_lcm_left ..),h.of_dvd_right (Nat.dvd_lcm_right ..)⟩,
   fun h => (h.1.mul_right h.2).of_dvd_right (Nat.lcm_dvd_mul ..)⟩

theorem both_guards (p : Seed) (k : ℕ) (n : ℤ) :
    s.guard p.1 k n p.2.1.1 p.2.2.1 ∧ s.guard p.1 k n p.2.1.2 p.2.2.2 ↔
    p.1.natAbs.Coprime (bare p).P ∧
    (k.Coprime p.2.2.1 ∧ k.Coprime p.2.2.2 ∧ k.Coprime (p.1.natAbs*s.X)) ∧
    s.test p k n ∧ IsCoprime n ((k*(bare p).P:ℕ):ℤ) := by
  simp only [guard,test,bare,marked,Tuple.P,Int.isCoprime_iff_nat_coprime,
    Int.natAbs_natCast,Nat.coprime_mul_iff_right,cp]
  tauto

def keep (p : Seed) (k : ℕ) :=
   k.Coprime p.2.2.1 ∧ k.Coprime p.2.2.2 ∧ k.Coprime (p.1.natAbs*s.X)
theorem couple_eq (p : Seed) (x : ℤ × ℤ) (k : ℕ) (n : ℤ) :
    s.couple p x k n = if p.1.natAbs.Coprime (bare p).P ∧ s.keep p k ∧ s.test p k n
      then (s.K.val k:ℂ)*s.body (bare p) x k n else 0 := by
  have g := s.both_guards p k n
  unfold couple leg outer keep body
  dsimp only
  by_cases e : s.guard p.1 k n p.2.1.1 p.2.2.1 ∧ s.guard p.1 k n p.2.1.2 p.2.2.2
  · obtain ⟨ha,hb,ht,hu⟩ := g.mp e
    rw [if_pos e.1,if_pos e.2,if_pos ⟨ha,hb,ht⟩,if_pos hu]
    simp only [bare,marked,star_mul,show ∀ x : ℝ, star (x:ℂ)=(x:ℂ) from fun x => Complex.conj_ofReal x,
      ←opposite,sub_eq_add_neg,AddChar.map_add_eq_mul,Circle.coe_mul,Complex.ofReal_pow]
    ring
  · have z : s.leg p.1 k n p.2.1.1 p.2.2.1 x.1 *
        star (s.leg p.1 k n p.2.1.2 p.2.2.2 x.2) = 0 := by
      rcases not_and_or.mp e with h|h <;> simp [leg,h]
    unfold leg at z
    dsimp only at z
    rw [z,mul_zero]
    split_ifs <;> first | simp;done | exfalso;tauto
end Scene
end MX60
