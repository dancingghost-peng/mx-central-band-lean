import Rest76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

open MX73 (once goodV)
open MX75 (chosen)
open MX72 (switched)
variable {y z w a b i j : ℕ}

def lo (H u : ℕ) := H/(2*u)
def hi (H l : ℕ) := (2*H)/l

theorem quotient_range (_hm : 0 < m) (hh : H ≤ 2*m) (hb : m ≤ 2*H)
    (hl : 0 < l) (hq : q ∈ Icc l u) (hd : q ∣ m) :
    m/q ∈ Icc (lo H u) (hi H l) := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hq
  have hp := hl.trans_le h1
  have hu : 0 < u := hp.trans_le h2
  have hf := Nat.div_mul_cancel hd
  have he : H ≤ m/q * (2*u) := by
    calc
      _ ≤ 2*m := hh
      _ = m/q*(2*q) := by rw [mul_left_comm,hf]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
  exact mem_Icc.mpr ⟨(Nat.div_le_div_right he).trans
    (Nat.mul_div_cancel _ (by positivity : 0 < 2*u)).le,
    (Nat.le_div_iff_mul_le hl).mpr ((Nat.mul_le_mul_left _ h1).trans (hf.le.trans hb))⟩

theorem unmarked (hw : w ≤ Z)
    (ha : residual Y Z q) (hd : q ∣ m) (hn : ¬ bad Y m) :
    clean Y Z q ∧ pass (chosen X Y w) q := by
  have hc := dichotomy ha (fun ⟨p,hp,h⟩ => hn ⟨p,hp,h.trans hd⟩)
  exact ⟨hc,fun p hp => by
    obtain ⟨h,h1,h2⟩ := MX75.ip (mem_filter.mp hp).1
    exact hc p h h1 (h2.trans hw)⟩

theorem pick (hy : Y ≤ y) (hw : W ≤ Z) (ha : clean Y Z q)
    (hd : q ∣ m) (hn : ¬ bad Y m) (hf : ¬pass (chosen X y W) m) :
    ∃ p ∈ Icc (y+1) Z, once (m/q) p := by
  by_contra hg
  apply hf
  intro p hp hpm
  obtain ⟨h,h1,h2⟩ := MX75.ip (mem_filter.mp hp).1
  have hl := hy.trans_lt h1
  have hu := h2.trans hw
  have he := Nat.mul_div_cancel' hd
  have hf : p ∣ m/q := (h.dvd_mul.mp (show p ∣ q*(m/q) by rwa [he])).resolve_left
    (ha p h hl hu)
  exact hg ⟨p,mem_Icc.mpr ⟨h1,hu⟩,h,hf,fun h' =>
    hn ⟨p,hl,h'.trans (show m/q ∣ m from ⟨q,Nat.div_mul_cancel hd |>.symm⟩)⟩⟩

def V (H X l u y Z : ℕ) := goodV X (lo H u) (hi H l) (y+1) Z

theorem marked (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2) (hl : 0 < l)
    (hy : Y ≤ y) (hw : w ≤ Z) (hW : W ≤ Z)
    (hq : Q ⊆ Icc l u) (ha : ∀ q ∈ Q, residual Y Z q)
    (he : x ∈ pool H X t B) (hn : ¬ bad Y (X-x.prod))
    (hf : ¬ pass (chosen X y W) (X-x.prod)) :
    reads Q (X-x.prod) ⊆ switched (chosen X Y w) Q (V H X l u y Z) (X-x.prod) := by
  intro q h
  obtain ⟨hg,hd⟩ := mem_filter.mp h
  obtain ⟨_,hb,hc⟩ := pool_mem he
  have hm : 0 < X-x.prod := by omega
  have hp := (Nat.coprime_self_sub_right (by omega : x.prod ≤ X)).mpr hc.symm
  obtain ⟨h1,h2⟩ := unmarked (X:=X) hw (ha q hg) hd hn
  have hh : X.Coprime ((X-x.prod)/q) :=
    hp.of_dvd_right ⟨q,(Nat.div_mul_cancel hd).symm⟩
  exact mem_filter.mpr ⟨hg,hd,mem_filter.mpr ⟨quotient_range hm (by omega) (by omega)
    hl (hq hg) hd,hh,pick hy hW h1 hd hn hf⟩,h2⟩

end MX76
