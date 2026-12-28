import Price69
open Finset Filter
noncomputable section
namespace MX69
open MX MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)

open MX48 (Qs)
open MX66 (poly bandPrimes)
open MX53 (B)
open Real
variable {H X d c : ℕ} {i : Shape}

def legs (H X : ℕ) (e : MX48.Ax) (a b : Four) (u : Bool) :=
   part H X e a b u ×ˢ core H X (box e u).j a.j b.j

theorem physical {e : MX48.Ax} {u : Bool} (f : Frame H (box e u) d) (a b : Four) :
    Light (legs H X e a b u) (4*(box e u).n.n) := by
  intro z h
  let i := box e u
  obtain ⟨hp,hj⟩ := mem_product.mp h
  obtain ⟨⟨lp,up⟩,rp,_⟩ := partOK a b u hp
  obtain ⟨⟨lq,uq⟩,_,rq,_⟩ := bounds hj
  have lower : i.n.n ≤ pn z := Nat.mul_le_mul lp lq
  have upper : pn z ≤ 4*i.n.n :=
    (Nat.mul_le_mul up.le uq.le).trans (by unfold Shape.n;dsimp [i];apply le_of_eq;ring)
  have hn := i.n.pos.trans_le lower
  have hn' : i.n.n ≤ H := (Nat.le_mul_of_pos_left _ i.m.pos).trans f.vol
  have hl : 4*H ≤ H^3 := by
    have := f.big
    rw [pow_succ]; exact Nat.mul_le_mul_right H (by nlinarith)
  have ht := MX53.few f.h hn (show pn z ≤ H^3 by omega) (MX53.rough_prod rp rq)
  refine ⟨mem_Icc.mpr ⟨hn,upper⟩,(Nat.cast_le.mpr (fiberN _ hn)).trans ?_⟩
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) ht 2

def firstZero (H X d : ℕ) (i : Shape) (F : Finset UVJ) :=
  ∑ c ∈ bandPrimes X (poly H 1200), ∑ q ∈ modSet X d,
    ((Qs d).val q:ℂ) * MX19.freqTerm i.m.test q 0 0 * (mass F (c*q):ℂ)

def V (i : Shape) (d : ℕ) := (i.m.n:ℝ)/(Qs d).n * (i.n.n:ℝ)^2

theorem coeff (d : ℕ) (i : Shape) (q : ℕ) (hq : q ∈ modSet X d) :
    ‖((Qs d).val q:ℂ) * MX19.freqTerm i.m.test q 0 0‖ ≤
      10*(i.m.n:ℝ)/(Qs d).n := by
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (MX50.shape_le (Qs d) q)).trans
  apply (MX53.freq_bound i.m q).trans
  have hp := (Qs d).pos
  have he := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hq₀ : 0 < q := by omega
  have hq₁ : ((Qs d).n:ℝ) ≤ 2*q := by exact_mod_cast (show (Qs d).n ≤ 2*q by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hq₁ (Nat.cast_nonneg (α:=ℝ) i.m.n)]

theorem aux_count (H X : ℕ) :
    ((bandPrimes X (poly H 1200)).card:ℝ) ≤ 2*Real.log H^1200 := by
  let s := bandPrimes X (poly H 1200)
  have h : s ⊆ Icc 1 (2*poly H 1200) := fun c hc =>
    mem_Icc.mpr ⟨(mem_filter.mp hc).2.1.pos,(mem_Icc.mp (mem_filter.mp hc).1).2⟩
  have e : s.card ≤ 2*poly H 1200 := (card_le_card h).trans (by simp [Nat.card_Icc])
  apply le_trans (Nat.cast_le.mpr e)
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)

theorem budget (ls : LS) (f : Frame H i d) (a : Room H)
    (hx : H ≤ X) (hu : X < 2*H) (P : Finset UV) (r t : ℕ) (hs : P.card ≤ i.k.n)
    (ht : Light (P ×ˢ core H X i.j r t) (4*i.n.n)) :
    Real.log H^2798 * ‖firstZero H X d i (P ×ˢ core H X i.j r t)‖ ≤
      16000 * B^4 * V i d := by
  let L := Real.log H
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one a.log
  let W := 10*(i.m.n:ℝ)/(Qs d).n
  let U := (2*L)^2 * (10*(5*i.n.n / limit H)*(4*i.n.n * B^4))
  have hW : 0 ≤ W := by unfold W; positivity
  have hp : 0 < limit H := by unfold limit; exact pow_pos hl _
  have hU : 0 ≤ U := by unfold U; positivity
  have h : ‖firstZero H X d i (P ×ˢ core H X i.j r t)‖ ≤ 2*L^1200*(W*U) := by
    unfold firstZero
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (g:=fun _ => W*U) ?_).trans
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (aux_count H X) (mul_nonneg hW hU)
    intro c hc
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (along_q ls f a hx hu hc P r t hs ht) hW)
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mass_nn _ _)]
    exact mul_le_mul_of_nonneg_right (coeff d i q hq) (mass_nn _ _)
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg hl.le 2798)).trans
  have hq := (Qs d).pos
  change L^2798 * (2*L^1200 * (W*U)) ≤ _
  unfold U W V limit
  change L^2798 * (2*L^1200 * (10*(i.m.n:ℝ)/(Qs d).n *
    ((2*L)^2 * (10*(5*i.n.n / L^4000)*(4*i.n.n * B^4))))) ≤ _
  exact le_of_eq (by field_simp;ring)

theorem zero69 (ls : LS) (sw : ∀ᶠ H in atTop, AP H) :
    ∀ᶠ H : ℕ in atTop, ∀ {X d : ℕ} {e : MX48.Ax} {u : Bool},
    Frame H (box e u) d → H ≤ X → X < 2*H → ∀ a b : Four,
    Real.log H^2798 * ‖firstZero H X d (box e u) (legs H X e a b u)‖ ≤
      16000 * B^4 * V (box e u) d := by
  filter_upwards [rooms sw] with H h
  intro X d e u f hx hu a b
  exact budget ls f h hx hu (part H X e a b u) a.j b.j (partSize ..) (physical f a b)

end MX69
