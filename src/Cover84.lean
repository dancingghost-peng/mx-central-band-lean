import Scales84

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}
open MX48 (Scale qspan)
def cover (H X : ℕ) (e : Ax) (δ : Bool) (l : ℕ) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (d : ℕ) :
    Cover (cell H X e δ l hw κ) (band Q d) where
  qs := (Qs d).span.erase 1
  ms := (ms e).span
  ψ₀ := (Qs d).val
  ψ := (ms e).val
  qsub := fun _ h => (qspan hq h).1
  msub := fun _ h => (m_span h).1
  qhi := fun _ h => (qspan hq h).2.ge
  mhi := fun _ h => (m_span h).2.ge
  qlo := fun _ _ => ContDiffBump.nonneg _
  mlo := fun _ _ => ContDiffBump.nonneg _
theorem smooth (hq : ∀ q ∈ Q, 1 < q) :
    Smooth (cover H X e δ l hw κ hq d) (ms e).test := by
  refine ⟨?_,fun _ => rfl,?_,?_⟩
  · intro q h
    obtain ⟨hne,hq'⟩ := mem_erase.mp h
    have := (mem_Icc.mp hq').1
    have : 0 < (Qs d).n := (Qs d).pos
    omega
  · intro m hm
    apply Scale.vanishes
    change m ∉ Icc (((ms e).n+1)/2) (5*(ms e).n) at hm
    rw [mem_Icc] at hm
    rcases (show 2*m ≤ (ms e).n ∨ 5*(ms e).n < m by omega) with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  · intro m hm
    change Complex.ofReal ((ms e).bump m) = 0
    rw [Scale.vanishes _ _ (Or.inl (by
      have : (m:ℝ) < 0 := by exact_mod_cast hm
      linarith [Nat.cast_nonneg (α:=ℝ) (ms e).n])),Complex.ofReal_zero]

def outer {h : Cover (cell H X e δ l hw κ) (band Q d)} (R : ℕ) : Window h R where
  T := ((records h R).image Rec.r) ×ˢ (ns e δ).span ×ˢ (ks e δ).span
  W := fun t => (ns e δ).val t.2.1 * (ks e δ).val t.2.2
  B := MX48.mult (cell H X e δ l hw κ)
  incl := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have hy := (mem_sigma.mp (mem_sigma.mp (mem_filter.mp hx).1).2).2
    obtain ⟨ha,hb⟩ := mem_product.mp hy
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_product.mpr
      ⟨(inner_span (mem_filter.mp ha).1).1.1,(inner_span (mem_filter.mp hb).1).2.1⟩⟩
  pos := fun _ _ => mul_nonneg (ContDiffBump.nonneg _) (ContDiffBump.nonneg _)
  major := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have hy := (mem_sigma.mp (mem_sigma.mp (mem_filter.mp hx).1).2).2
    obtain ⟨ha,hb⟩ := mem_product.mp hy
    change 1 ≤ (ns e δ).val (times x.2.2.1) * (ks e δ).val x.2.2.2.1
    rw [(inner_span (mem_filter.mp ha).1).1.2,(inner_span (mem_filter.mp hb).1).2.2,one_mul]
  mult := fun n => by exact_mod_cast MX48.mult_bound _ n

def radius (H : ℕ) (e : Ax) (δ : Bool) (d : ℕ) :=
  ⌊((ns e δ).n:ℝ)/((Qs d).n*logScale H^400)⌋₊
def charge (H X : ℕ) (e : Ax) (δ : Bool) (l : ℕ) (hw : 0<W) (κ : Key)
    (hq : ∀ q ∈ Q,1<q) (d : ℕ) :=
  chargeWindow (ms e).test X (outer (h:=cover H X e δ l hw κ hq d) (radius H e δ d))

theorem energy_le (hq : ∀ q ∈ Q, 1 < q) (hc : ∀ q∈Q, X.Coprime q) :
    energy (cell H X e δ l hw κ) X (band Q d) ≤ charge H X e δ l hw κ hq d := by
  let c := cover H X e δ l hw κ hq d
  have hq' : ∀ q∈band Q d, 1<q ∧ X.Coprime q := fun q ht =>
    ⟨hq q (mem_filter.mp ht).1,hc q (mem_filter.mp ht).1⟩
  apply (enlarge c hq').trans
  have hp := smooth (d:=d) (κ:=κ) (hw:=hw) (H:=H) (X:=X) (e:=e) (δ:=δ) (l:=l) hq
  have he := congrArg Complex.re (poisson_first c _ hp X)
  rw [Complex.ofReal_re] at he
  rw [he]
  exact (charge_le c _ X (radius H e δ d) hp).trans
    (window_le _ _ (outer (h:=c) (radius H e δ d)) (independent84 H X e δ l hw κ))

end MX84

