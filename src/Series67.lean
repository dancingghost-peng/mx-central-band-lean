import Scale67
open Finset Filter
noncomputable section
namespace MX67
open MX MX19 MX58 MX19.Estimate MX19.Estimate.Spec
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {p c z t B W m n : ℕ} {a b sg : ℤ}

open Real
abbrev Table := ℕ → ℕ → ℕ → ℂ

def Realizes (B W : ℕ) (sg : ℤ) (F : ℝ → ℂ) (T : Table) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → HasSum (summand W B sg m n F) (T W m n)

def raiseAt (p : ℕ) (T : Table) : Table :=
  fun W m n => (√p:ℂ)*((if p ∣ m then T W (m/p) n else 0) - T (p*W) m (p*n))

def pair (p q : ℕ) (T : Table) : Table :=
  if p=q then raiseAt p T else raiseAt p (raiseAt q T)

variable {F : ℝ → ℂ} {T : Table}

theorem base (h : ∀ m n : ℕ, 0 < m → 0 < n → GeomSum42 W sg F m n (T W m n)) :
    Realizes 1 W sg F T := by
  intro m n hm hn
  have he : summand W 1 sg m n F = fun c : ℕ => if 0 < c ∧ W ∣ c then
      klSigned sg m n c / (c:ℂ) * F (√((m:ℝ)*n)/c) else 0 := by
    funext c
    by_cases hc : 0 < c
    · have hk : kreis 1 c sg m n = klSigned sg m n c := by
        unfold kreis
        refine (kl_eq hc (a':=sg*m) ?_).trans (coeff_eq _ _ m n c sg rfl rfl)
        have ha := inverse (Nat.coprime_one_left c) (dvd_refl c)
        simp only [Nat.cast_one,one_mul] at ha
        push_cast
        rw [ha,mul_one]
      simp [summand,kernel,hk]
    · simp [summand,hc]
  rw [he]
  exact h m n hm hn

theorem raise_sum (hp : p.Prime) (hb : B.Coprime p) (hB : 0 < B)
    (hs : sg=1 ∨ sg= -1) (lo : Realizes B W sg F T) (hi : Realizes B (p*W) sg F T) :
    Realizes (p*B) W sg F (raiseAt p T) := by
  intro m n hm hn
  have hz : HasSum (fun c => if p ∣ m then summand W B sg (m/p) n F c else 0)
      (if p ∣ m then T W (m/p) n else 0) := by
    by_cases hd : p ∣ m
    · simp only [if_pos hd]
      exact lo _ n (Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos) hn
    · simp only [if_neg hd]
      exact hasSum_zero
  have hi' : HasSum (summand (p*W) B sg m (p*n) F ∘ (fun c => p*c))
      (T (p*W) m (p*n)) := by
    have inj : Function.Injective (fun c => p*c) :=
      fun _ _ e' => Nat.eq_of_mul_eq_mul_left hp.pos e'
    refine (inj.hasSum_iff ?_).mpr (hi m _ hm (Nat.mul_pos hp.pos hn))
    intro c hc
    have h : ¬ p*W ∣ c := fun hd => hc (by
      obtain ⟨u,hu⟩ := (dvd_mul_right p W).trans hd
      exact ⟨u,hu.symm⟩)
    simp [summand,h]
  rw [show summand W (p*B) sg m n F = _ from funext (step hB hp hb hs W m n F)]
  exact (hz.sub hi').mul_left _

theorem one (hp : p.Prime) (hs : sg=1 ∨ sg= -1)
    (lo : Realizes 1 W sg F T) (hi : Realizes 1 (p*W) sg F T) :
    Realizes p W sg F (raiseAt p T) := by
  simpa only [mul_one] using raise_sum hp (Nat.coprime_one_left p) Nat.one_pos hs lo hi

theorem two {q : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : sg=1 ∨ sg= -1)
    (sf : Squarefree (p.lcm q*W)) (a : ∀ L, Squarefree L → Realizes 1 L sg F T) :
    Realizes (p.lcm q) W sg F (pair p q T) := by
  unfold pair
  split
  next he =>
    subst q
    simp only [Nat.lcm_self] at sf ⊢
    exact one hp hs (a W (sf.squarefree_of_dvd (dvd_mul_left ..))) (a _ sf)
  next he =>
    have hh := (Nat.coprime_primes hp hq).mpr he
    rw [hh.lcm_eq_mul] at sf ⊢
    have sq1 := sf.squarefree_of_dvd (Nat.mul_dvd_mul (dvd_mul_left q p) (dvd_refl W))
    have sq2 := sf.squarefree_of_dvd (Nat.mul_dvd_mul (dvd_mul_right p q) (dvd_refl W))
    rw [mul_comm p q,mul_assoc] at sf
    exact raise_sum hp hh.symm hq.pos hs
      (one hq hs (a _ (sq1.squarefree_of_dvd (dvd_mul_left ..))) (a _ sq1))
      (one hq hs (a _ sq2) (a _ sf))

theorem Realizes.value (a : Realizes B W sg F T) (hm : 0 < m) (hn : 0 < n) :
    geometricSide W (kernel W B sg) (fun y => F (y/√B)) m n = T W m n :=
  (a m n hm hn).tsum_eq
end MX67
