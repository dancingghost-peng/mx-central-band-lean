import Lift68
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

abbrev Key (N : ℕ) := PairAt N × Bool

def names (d : Key N) : ℕ × ℕ × ℕ := (d.1.val.1, d.1.val.2, d.2.toNat)

theorem legal (d : Key N) : names d ∈ N.divisors ×ˢ (N.divisors ×ˢ range 2) := by
  have h := mem_product.mp d.1.property.1
  exact mem_product.mpr ⟨h.1,mem_product.mpr ⟨h.2,mem_range.mpr
    (show d.2.toNat < 2 by cases d.2 <;> decide)⟩⟩

theorem names_inj : Function.Injective (names (N:=N)) := by
  intro d e h
  simp only [names, Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext (Prod.ext h.1 h.2.1))
    (by have := h.2.2; cases hd : d.2 <;> cases he : e.2 <;> simp_all)

def enc (d : Key N) : ℕ := (Fintype.equivFin (Key N) d).val

theorem enc_inj : Function.Injective (enc (N:=N)) :=
  fun _ _ he => (Fintype.equivFin _).injective (Fin.ext he)

def decode (hn : 0 < N) (k : ℕ) : Key N :=
  if h : k < Fintype.card (Key N) then (Fintype.equivFin _).symm ⟨k,h⟩
  else (⟨(1,1),by simp [Nat.mem_divisors,hn.ne']⟩,false)

theorem coded (hn : 0 < N) (d : Key N) : decode hn (enc d) = d := by
  unfold decode enc
  rw [dif_pos ((Fintype.equivFin (Key N) d).isLt)]
  exact (Fintype.equivFin _).symm_apply_apply d

def groups (N : ℕ) := univ.image (enc (N:=N))

theorem tagged (hn : 0 < N) : Set.InjOn (fun k => names (decode hn k)) ↑(groups N) := by
  intro i hi l hl e
  obtain ⟨v,_,rfl⟩ := mem_image.mp hi
  obtain ⟨w,_,rfl⟩ := mem_image.mp hl
  have he := names_inj e
  rw [coded,coded] at he
  exact congrArg enc he

structure Funds (N : ℕ) (K ε L Z : ℝ) : Prop where
  dr : K ≤ L
  old : ∀ d, d ∣ N → Estimate.Spec.price K ε d ≤ L
  lines : 2*Z*(N.divisors.card:ℝ) ≤ L

variable (b : a.Budget ε K) (sf : Squarefree N) (m : a.Match N sg)
    (hz : lower113 Z) (hs : sg=1 ∨ sg= -1) (pay : Funds N K ε L Z)

def pack (b : a.Budget ε K) (sf : Squarefree N) (m : a.Match N sg)
    (hz : lower113 Z) (hs : sg=1 ∨ sg= -1) (pay : Funds N K ε L Z)
    (ξ : ℝ) (j : ℕ) :
    Packet N L (Estimate.allowance ε) (cutoff ξ) sg j where
  G := groups N
  code k := names (decode (Nat.pos_of_ne_zero sf.ne_zero) k)
  inj := tagged _
  valid _ _ := legal _
  a k := column b sf m pay.dr pay.old (j,decode (Nat.pos_of_ne_zero sf.ne_zero) k)
  h t k := (a.books31 b sg sf).discTest (cutoff ξ) sg
    (j,decode (Nat.pos_of_ne_zero sf.ne_zero) k) t
  modes t k _ := modes b sf (sg:=sg) (j,decode (Nat.pos_of_ne_zero sf.ne_zero) k) (cutoff ξ) t
  flow := fibre hz (Nat.pos_of_ne_zero sf.ne_zero) pay.lines j
  y := weight (cutoff ξ) sg j
  wave t u k _ := mode _ _ _ t u k
  loc t _ _ hx hy := loc hz _ pay.lines hs ξ t hx hy j

theorem eval (ξ t : ℝ) (hx : 0 < x) (hy : 0 < y) (j : ℕ) :
    (pack b sf m hz hs pay ξ j).eval t x y =
    (∑ d : Key N, (a.books31 b sg sf).discrete (cutoff ξ) sg t x y (j,d)) +
      cpart N (cutoff ξ) sg t x y j := by
  rw [Packet.eval]
  refine congrArg₂ (· + ·) ?_ (match_cont hz (Nat.pos_of_ne_zero sf.ne_zero)
    pay.lines hs ξ t hx hy j)
  simp only [pack,groups,sum_image enc_inj.injOn,coded,mat]

end MX68
