import Cost67
open Finset Filter
noncomputable section
namespace MX67
open MX MX19 MX58 MX19.Estimate MX19.Estimate.Spec
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {p c z t B W m n : ℕ} {sg : ℤ}

open Real MX18 MX49
variable {P A U N q : ℕ} {L η C V t : ℝ} {χ : ℝ → ℂ} {s : Seeds32}

/-- The remaining grouping is at infinity only. The sums are tied to the
fixed columns and lines used by the backward formula. -/
structure Grouping (a : Ordinary s sg) (W N : ℕ) (L η : ℝ) (χ : ℝ → ℂ) where
  packet : ∀ M, W ∣ M → M ∣ N → ∀ j, Packet M L η χ sg j
  group : ∀ M (d : W ∣ M) (e : M ∣ N) (t : ℝ) (m n : ℕ), 0 < m → 0 < n →
    HasSum (fun j => (packet M d e j).eval t m n) (a.spec (shiftTest χ t) M m n)

structure Supply (N B W A : ℕ) (L η : ℝ) (χ : ℝ → ℂ) (sg : ℤ) where
  p : ℕ
  q : ℕ
  hp : p.Prime
  hq : q.Prime
  hb : B = p.lcm q
  clean : B.Coprime A
  sf : Squarefree N
  small : η ≤ 1
  seed : Seeds32
  source : Ordinary seed sg
  part : Grouping source W N (B*L) η χ
  test : ∀ t, Geometric42 (shiftTest χ t)
  sign : sg=1 ∨ sg= -1

variable (a : Supply N B W A L η χ sg)
include a

theorem pay_single (hc : Controls χ sg V) (P : ℕ) (t : ℝ) :
    Cell.Pays (a.source.spec (shiftTest χ t)) A P W N 1 (B*L) η
      ((1+|t|)^208*(9216*((B:ℝ)*L)^12*ram A*V)) := by
  intro x d e' h
  rw [one_mul] at e'
  have h' : Size x.W 1 x.W P A x.D x.S x.Z x.F (B*L) η := by
    unfold Cell.Fit at h
    rwa [one_mul] at h
  have k (u : ℝ) := ordinary a.source (a.test u) x.W (a.sf.squarefree_of_dvd e')
  let r : Trace x.W 1 x.W (B*L) η χ sg :=
    { packet := a.part.packet x.W d e'
      entry := fun u m n hm hn => by
        rw [(k u).value hm hn]
        exact a.part.group _ d e' u m n hm hn }
  rw [← Cell.realizes h (k t)]
  have hh := trace_bound r h' hc x.v x.u t
  have eq : cut 1 χ = χ := by ext y;simp [MX58.cut]
  rw [eq] at hh
  simp only [Nat.cast_one,Real.sqrt_one,div_one]
  exact hh.trans (le_of_eq (by unfold Cell.fee;ring))

theorem switch_scalar {D S : Finset ℕ} {Z F : ℝ} (h : Size N B W P A D S Z F L η)
    (hc : Controls χ sg V) (v u : ℕ → ℂ) (t : ℝ) :
    ‖contract D S A v u (geometricSide W (kernel W B sg) (fun y => shiftTest χ t (y/√B)))‖ ≤
    (1+|t|)^208*(9216*(4*L^25)*ram A*V*MX58.budget P N Z F D S v u) := by
  let x : Cell := ⟨W,D,S,Z,F,v,u⟩
  have f : x.Fit A P B L η := by change Size (B*W) B W P A D S Z F L η; rwa [←h.prod]
  have sfx : Squarefree (B*W) := h.prod ▸ a.sf
  have tt := ordinary a.source (a.test t)
  have hh : Realizes B W sg (shiftTest χ t) (pair a.p a.q (a.source.spec (shiftTest χ t))) := by
    have uu := a.hb
    have hu : Squarefree (a.p.lcm a.q * W) := by rw [←uu];exact sfx
    have e := two a.hp a.hq a.sign hu tt
    rw [←uu] at e
    exact e
  have h₀ := hc.1
  have hl := lower_L h
  have hr := lower_ram h
  have hb := h.toLevel.bp
  have c' := pay_single a hc P t
  have e := show (a.p.lcm a.q).Coprime A from a.hb ▸ a.clean
  have hC : 0 ≤ (1+|t|)^208*(9216*((B:ℝ)*L)^12*ram A*V) := by positivity
  have hL : (↑(a.p.lcm a.q):ℝ)*L = (B:ℝ)*L := by rw [←a.hb]
  have hr' := Cell.pair_pay a.hp a.hq e a.small a.sf hC
    (L:=L) (T:=a.source.spec (shiftTest χ t)) (P:=P) (U:=W) (by rw [hL];exact c')
  rw [←a.hb] at hr'
  change ‖contract x.D x.S A x.v x.u (geometricSide x.W (kernel x.W B sg)
    (fun y => shiftTest χ t (y/√B)))‖ ≤ _
  rw [Cell.realizes f hh]
  apply (hr' x (dvd_refl W) (dvd_of_eq h.prod.symm) f).trans
  apply (mul_le_mul_of_nonneg_left (Cell.fee_full f) (by positivity)).trans
  have hb' : (B:ℝ)*((B:ℝ)*L)^12 ≤ L^25 := by
    rw [mul_pow,←mul_assoc,←pow_succ',show 25=13+12 by decide,pow_add L]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.aux _) (by positivity)
  have hbz : 0 ≤ MX58.budget P N Z F D S v u := Real.sqrt_nonneg _
  change _ * (√B * MX58.budget P (B*W) Z F D S v u) ≤ _
  rw [←h.prod]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb'
    (show 0 ≤ (1+|t|)^208*9216*4*ram A*V*MX58.budget P N Z F D S v u by positivity)
    |>.trans (le_of_eq (by ring)))
  apply le_of_eq
  linear_combination 4*((1+|t|)^208*(9216*((B:ℝ)*L)^12*ram A*V))*MX58.budget P N Z F D S v u *
    (Real.mul_self_sqrt (by positivity : 0 ≤ (B:ℝ)))
end MX67
