import Index68
open Finset Filter MeasureTheory Real
noncomputable section
namespace MX68
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX49 MX58 MX67
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {N j x y : ℕ} {L η ξ Z : ℝ} {sg : ℤ} {s : Seeds32}

variable {a : Sources31} {ε K : ℝ}
local notation "Slot" => MX19.Estimate.Spec.Disc

def enlarge {q : ℕ} {f : Forms q} (d : Drappeau f (2^j) K η) (hl : K ≤ L) :
    Drappeau f (ht58 j) L η where
  basis := d.basis
  D := d.D
  sub := d.sub
  scale := d.scale
  norm := d.norm
  coeff := d.coeff
  ht := ht_ge j
  hk := d.hk.trans hl
  he := d.he
  prop47 S v F hF hs := by
    have h : 0 ≤ F := by linarith
    have hk := d.hk
    have hL := hk.trans hl
    have hj : (2:ℝ)^j ≤ ht58 j := by
      unfold ht58
      linarith [pow_pos (by norm_num : (0:ℝ)<2) j]
    apply (d.prop47 S v F hF hs).trans
    gcongr

def reprice {q M R : ℕ} {f : Forms q} {C : ℝ} (o : BM f M C)
    (hc : 0 ≤ C) (hl : C ≤ L) : OldVector f R M L where
  xi := (o.old R hc).xi
  nn := hc.trans hl
  bm k hk d hd := ((o.old R hc).bm k hk d hd).trans
    (mul_le_mul_of_nonneg_right hl (by positivity))

theorem eig_bound (a : Sources31) (sf : Squarefree N) (sg : ℤ) (i : Slot N)
    (k : ℕ) (hk : k ∈ (a.native i).shell sg i.1) (n : ℕ) (hn : 0 < n) :
    |(a.native i).eig k n| ≤ n.divisors.card*(n:ℝ)^(7/64:ℝ) := by
  obtain ⟨h,h',_⟩ := (a.native i).shell_mem.mp hk
  apply ((a.new (qNew i) (sf.squarefree_of_dvd (q_dvd i)) i.2.2).point k h h' n hn).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold amp
  split
  · exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  exact le_rfl

variable (b : a.Budget ε K) (sf : Squarefree N) (m : a.Match N sg)
  (hl : K ≤ L) (hp : ∀ d, d ∣ N → Estimate.Spec.price K ε d ≤ L)

def column (b : a.Budget ε K) (sf : Squarefree N) (m : a.Match N sg)
    (hl : K ≤ L) (hp : ∀ d, d ∣ N → Estimate.Spec.price K ε d ≤ L) (i : Slot N) : MX58.Disc N L (ht58 i.1) (Estimate.allowance ε) := by
  let lib := a.books31 b sg sf
  have old := (mem_product.mp i.2.1.property.1).2
  have he : 0 ≤ Estimate.Spec.price K ε (oldM i) := by
    have := lib.hk
    unfold Estimate.Spec.price; positivity
  exact {
    q := qNew i
    R := N/qNew i
    M := oldM i
    hq := (slots i).1
    ne := Nat.pos_of_mem_divisors old
    eq := (slots i).2.2.1
    dv := (slots i).2.2.2
    f := (lib.level i).d.f
    dr := enlarge ((lib.level i).d.sieve lib.hk lib.he) hl
    bm := reprice (lib.old i) he (hp (oldM i) (Nat.dvd_of_mem_divisors old))
    eig := eig_bound a sf sg i
    other := lib.coefficient i
    ls := fun S F band hf v => idx_sieve i b sf hl S F band hf v m }

theorem original (i : Slot N) (k n : ℕ) :
    (column b sf m hl hp i).orig k n = (a.books31 b sg sf).coefficient i k n :=
  (a.books31 b sg sf).coefficient_eq (χ:=0) (sgn:=sg) i k n

theorem mat (i : Slot N) (χ : ℝ → ℂ) (t : ℝ) (x y : ℕ) :
    (column b sf m hl hp i).mat ((a.books31 b sg sf).discTest χ sg i t) x y =
      (a.books31 b sg sf).discrete χ sg t x y i := by
  unfold MX58.Disc.mat tensor
  simp only [original]
  rfl

theorem modes (i : Slot N) (χ : ℝ → ℂ) (t : ℝ)
    (k : ℕ) (hk : k ∈ (a.native i).shell sg i.1) :
    Mode χ sg t i.1 ((a.books31 b sg sf).discTest χ sg i t k) := by
  let lib := a.books31 b sg sf
  let v := lib.level i
  have h := v.d.params k (v.d.inc hk)
  have he : i.1 = indexD i.2.2 (v.d.k k) (v.d.ν k) := a.grades31 b sg sf i k hk
  have hs := ((a.native i).shell_mem.mp hk).2.2.1
  change Mode _ _ _ _ (transformD χ sg i.2.2 (v.d.k k) (v.d.ν k) (v.parity k) t)
  unfold transformD
  split
  next e =>
    rw [if_pos e] at h
    apply Mode.hol _ (hs.resolve_left (by simp [e])) h.1 h.2.1
    simpa only [indexD,e,if_true] using he
  next e =>
    rw [if_neg e] at h
    apply Mode.realLine _ _ (imaginary h.1)
    · split
      · simp
      rcases v.sign k hk with hp'|hp' <;> simp [hp']
    · simp only [indexD,if_neg e] at he
      simpa only [← he] using order_height (v.d.ν k)

end MX68
