import Bridge59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open MX49
variable {H : ℕ} {Q K f z : ℝ}

theorem cancel_prime (P : Finset ℕ) (hp : P.Nonempty) :
    ∑ t ∈ P.powerset, (-1:ℂ)^t.card = 0 := by
  have h := Finset.prod_add (fun _ : ℕ => (-1:ℂ)) (fun _ => 1) P
  simpa [hp.ne_empty] using h.symm

/-- The spectral level W is deliberately absent. After fixing the modulus
and the two signed arguments, the physical frequency is independent of W. -/
def Grid.payload (g : Grid H Q K f z) (s : Index) :=
  let d := g.d s.1
  let c := s.2.2.2
  (d.r.K, d.r.P, c, d.p s.2.1, d.Y, d.σ, d.u, direction d.neg (d.r.num s.2.1 c),
    direction d.neg s.2.2.1)

def unpack (a : MX48.Scale × ℕ × ℕ × Ax × ℝ × ℝ × ℤ × ℤ × ℤ) : ℂ :=
  let (K,P,c,p,Y,σ,u,m,l) := a
  (phi K P).f (log c) * freq (p.test (c/((K.n:ℝ)*P))) Y σ (c/P) P u m l

theorem eval_payload (g : Grid H Q K f z) (s : Index) :
    g.atCell s = g.w s.1 * unpack (g.payload s) := by
  simp only [Grid.atCell,Grid.payload,unpack,Box.scale,mul_assoc]

structure Sieve (g : Grid H Q K f z) where
  omitSet : Finset Index
  sub : omitSet ⊆ g.cells
  reps : Finset Index
  primes : Index → Finset ℕ
  hit : ∀ i ∈ reps, (primes i).Nonempty
  decode : Index → Σ _ : Index, Finset ℕ
  bij : Set.BijOn decode ↑omitSet ↑(reps.sigma fun i => (primes i).powerset)
  same : ∀ i ∈ omitSet, g.payload i = g.payload (decode i).1
  signs : ∀ i ∈ omitSet, g.w i.1 = (-1:ℂ)^(decode i).2.card*g.w (decode i).1.1

theorem remove_extra (g : Grid H Q K f z) (e : Sieve g) :
    (∑ s ∈ g.cells \ e.omitSet, g.atCell s) = g.signed := by
  have he : ∑ s ∈ e.omitSet, g.atCell s = 0 := by
    apply Eq.trans (b:=∑ t ∈ e.reps.sigma (fun i => (e.primes i).powerset),
      (-1:ℂ)^t.2.card * g.atCell t.1)
    · apply sum_bij (fun s _ => e.decode s)
      · exact fun _ hs => e.bij.1 hs
      · intro i hi j hj h
        exact e.bij.2.1 hi hj h
      · intro y hy
        obtain ⟨x,hx,h⟩ := e.bij.2.2 hy
        exact ⟨x,hx,h⟩
      intro s hs
      rw [eval_payload,eval_payload,e.same s hs,e.signs s hs,mul_assoc]
    rw [Finset.sum_sigma]
    apply sum_eq_zero
    intro i hi
    change ∑ t ∈ (e.primes i).powerset, (-1:ℂ)^t.card*g.atCell i = 0
    rw [←sum_mul,cancel_prime _ (e.hit i hi), zero_mul]
  rw [←on_cells,←sum_sdiff e.sub, he, add_zero]

end MX59
