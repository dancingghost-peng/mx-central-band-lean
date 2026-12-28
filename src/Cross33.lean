import Mirror33
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup

structure Newforms33 (s : Seeds32) : Prop where
  hecke : ∀ {q}, Squarefree q → ∀ {h f}, keep32 s q h f →
    GoodEigen33 q ((s q h).F f) ((s q h).L f)
  fricke : ∀ {q}, Squarefree q → ∀ {h k f}, rightWeight32 s q h k f →
    Reflect33 q h k ((s q h).F f)
  distinct : ∀ {n}, Squarefree n → ∀ {q r}, q ∣ n → r ∣ n → ∀ {h k f g},
    rightWeight32 s q h k f → rightWeight32 s r h k g → (q,f) ≠ (r,g) →
    ∃ p, p.Prime ∧ Nat.Coprime n p ∧ (s q h).L f p ≠ (s r h).L g p

variable {U : CuspSpace32} {J : Factors33} {n p k : ℕ} {h : Bool} {F G : Field31}

variable {s : Seeds32}
theorem away33 (a : Forms33 U phase33) (c : Primitive33 s U) (b : Newforms33 s)
    (sf : Squarefree n) {q : ℕ} (hq : q ∣ n) {f : ℕ} (hf : rightWeight32 s q h k f)
    [Fact p.Prime] (cp : Nat.Coprime n p) {d : ℕ} (hd : d ∣ n/q) :
    Eigen33 p (dilate31 d ((s q h).F f)) ((s q h).L f p) := by
  have sq := sf.squarefree_of_dvd hq
  have dn := hd.trans (Nat.div_dvd_of_dvd hq)
  exact eigenup33 a sq (c.member sq hf) (ne_zero_of_dvd_ne_zero sf.ne_zero dn)
    (cp.of_dvd_left dn) (b.hecke sq hf.1 p (cp.of_dvd_left hq))

theorem cross33 (a : Forms33 U phase33) (c : Primitive33 s U) (b : Newforms33 s)
    (sf : Squarefree n) {q r : ℕ} (hq : q ∣ n) (hr : r ∣ n) {f g : ℕ}
    (hf : rightWeight32 s q h k f) (hg : rightWeight32 s r h k g) (ne : (q,f) ≠ (r,g)) :
    Separate32 (μ33 n) (n/q) (n/r) ((s q h).F f) ((s r h).F g) := by
  have sq := sf.squarefree_of_dvd hq
  have sr := sf.squarefree_of_dvd hr
  have u := c.member sq hf
  have v := c.member sr hg
  constructor
  · intro d hd e he
    exact (int33 _ _ _).mpr (a.int sf (old_at33 a sf hq u (Nat.dvd_of_mem_divisors hd))
      (old_at33 a sf hr v (Nat.dvd_of_mem_divisors he)))
  intro d hd e he
  obtain ⟨p,hp,cp,neq⟩ := b.distinct sf hq hr hf hg ne
  let _ : Fact p.Prime := ⟨hp⟩
  have sp := (Nat.squarefree_mul cp).mpr ⟨sf,hp.squarefree⟩
  have h1 := Nat.dvd_of_mem_divisors hd
  have h2 := Nat.dvd_of_mem_divisors he
  have i := old_at33 a sf hq u h1
  have j := old_at33 a sf hr v h2
  obtain ⟨m,hm,_,w⟩ := reflectup33 sf hq h1 (b.fricke sq hf)
  obtain ⟨B,hB,wb⟩ := a.fricke sf j
  have t := mirror33 a sp i j (old_at33 a sf hq u hm) hB w wb (away33 a c b sf hq hf cp hm)
  have t' := congrArg (star : ℂ → ℂ) (mixed33 a sp j i (away33 a c b sf hr hg cp h2))
  rw [swap33,star_mul,swap33,mul_comm _ (star _),t] at t'
  have diff : ((Real.sqrt p * (s q h).L f p:ℝ):ℂ) ≠
      star (((Real.sqrt p * (s r h).L g p:ℝ):ℂ)) := by
    have hz := hp.pos
    rw [Complex.star_def,Complex.conj_ofReal]
    exact fun e => neq (mul_left_cancel₀ (by positivity : Real.sqrt p ≠ 0)
      (Complex.ofReal_injective e))
  exact (mul_eq_zero.mp (sub_mul _ _ _ |>.trans (sub_eq_zero.mpr t'))).resolve_left
    (sub_ne_zero.mpr diff)

theorem inner33 (a : Forms33 U phase33) (c : Primitive33 s U) (b : Newforms33 s) :
    Inner32 s Ω33 where
  unit _ sf _ _ hf := c.norm sf hf
  cover q _ sf h f hf := mass33 a (c.member (left33 sf)
    (show rightWeight32 s q h ((s q h).k f) f from ⟨hf,fun _ => rfl⟩)) sf
  hecke q _ sf h f hf := same33 a (c.member (left33 sf)
    (show rightWeight32 s q h ((s q h).k f) f from ⟨hf,fun _ => rfl⟩))
      (b.hecke (left33 sf) hf) sf
  cross _ sf q _ hq hr h f _ hf hg eq ne :=
    cross33 a c b sf hq hr
      (show rightWeight32 s q h ((s q h).k f) f from ⟨hf,fun _ => rfl⟩)
      ⟨hg,fun u => (eq u).symm⟩ ne

end Spec

end Estimate
end MX19
