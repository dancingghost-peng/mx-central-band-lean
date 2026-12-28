import Expand90
open MeasureTheory Filter Real
open scoped Topology UpperHalfPlane ENNReal ContDiff Classical
noncomputable section
namespace MX90
open Finset MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
attribute [local irreducible] code32 origin32 key32
variable {N i j x y k : ℕ} {h : Bool} {s r : Seeds32} {U : ℝ} {sg : ℤ}

abbrev Tag := ℕ × ℝ × Bool
def entry (s : Seeds32) (N : ℕ) (h : Bool) (w : Tag → ℂ) (x y i : ℕ) :=
  w (key s N h i) * row s N h i x * star (row s N h i y)

theorem weighted (sf : Squarefree N) (a : Ready42 s) (b : Ready42 r) (w : Tag → ℂ)
    (hx : 0 < x) (hy : 0 < y) (U : ℝ) (h : Bool) :
    ∑ i ∈ rows s N h U, entry s N h w x y i =
    ∑ j ∈ rows r N h U, entry r N h w x y j := by
  let z (i j : ℕ) := if key s N h i = key r N h j then
    w (key s N h i) * (link N h s r i j * row r N h j x) * star (row s N h i y) else 0
  calc
    _ = ∑ i ∈ rows s N h U, ∑ j ∈ rows r N h U, z i j := by
      refine sum_congr rfl fun i hi => ?_
      rw [entry,rotated sf a b hi hx]
      simp only [slice,z,sum_filter,mul_sum,sum_mul,ite_mul,zero_mul,mul_ite,mul_zero]
    _ = ∑ j ∈ rows r N h U, ∑ i ∈ rows s N h U, z i j := sum_comm
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      rw [entry,rotated sf b a hj hy,star_sum,mul_sum]
      unfold slice
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      dsimp only [z]
      by_cases q : key s N h i = key r N h j
      · rw [if_pos q,if_pos q.symm,star_mul',q,link,link,swap33]
        ring
      rw [if_neg q,if_neg (Ne.symm q)]

def dw (h : Bool) (a : Tag) :=
  drWeight h a.1 a.2.1 * (normBK42 h a.1 a.2.1)^2

def vec (h : Bool) (b : ℕ → ℂ) (x : ℕ) :=
  b x * (Real.sqrt x:ℂ) / (normDr42 h x:ℂ)

theorem square (s : Seeds32) (N : ℕ) (h : Bool) (J : Finset ℕ) (b : ℕ → ℂ) (i : ℕ) (hi : s.live32 N h i) :
    (↑(drWeight h ((Tab s N h).k i) ((Tab s N h).ν i) *
      ‖∑ n ∈ J, b n * (Real.sqrt n:ℂ) * (fixedCols42 s N h).dr i n‖^2 : ℝ) : ℂ) =
    ∑ x ∈ J, ∑ y ∈ J, vec h b x * star (vec h b y) *
      entry s N h (fun t => (dw h t:ℂ)) x y i := by
  let k := (Tab s N h).k i
  let ν := (Tab s N h).ν i
  let C := normBK42 h k ν
  have id (x : ℕ) : b x * (Real.sqrt x:ℂ) * (fixedCols42 s N h).dr i x =
      vec h b x * (row s N h i x * C) := by
    change b x * _ * ((Tab s N h).modes.mode i x / (normDr42 h x:ℂ)) =
      _ * ((Tab s N h).modes.mode i x / (C:ℂ) * C)
    have hc : 0 < C := (normalization42 (Tab s N h) hi one_pos).1
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc.ne'),vec];ring
  have m : dw h (key s N h i) = drWeight h k ν * C^2 := by
    cases h <;> simp [dw,key,k,ν,C,drWeight,normBK42]
  have cn (x : ℂ) : ((‖x‖^2:ℝ):ℂ) = x * star x := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul,cn]
  simp only [id,star_sum,sum_mul,mul_sum]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [entry,m,star_mul',Complex.ofReal_mul,Complex.ofReal_pow,Complex.star_def,
    Complex.conj_ofReal,k,ν]
  ring

theorem sieve_transport (a : Ready42 s) (b : Ready42 r) (sf : Squarefree N)
    {C α : ℝ} (d : Dr42 (fixedCols42 r N h) C α) :
    Dr42 (fixedCols42 s N h) C α := by
  intro U L u l I J m v f
  let T := rows r N h U
  apply le_trans _ (d U L u l T J (Columns42.height u) v f)
  apply le_of_eq
  have ix : I = rows s N h U :=
    Finset.ext fun i => (m i).trans (Columns42.height u i).symm
  subst I
  apply Complex.ofReal_injective
  have q (z : Seeds32) :
      (↑(∑ i ∈ rows z N h U, drWeight h ((Tab z N h).k i) ((Tab z N h).ν i) *
        ‖∑ n ∈ J, f n * (Real.sqrt n:ℂ) * (fixedCols42 z N h).dr i n‖^2 : ℝ) : ℂ) =
      ∑ x ∈ J, ∑ y ∈ J, vec h f x * star (vec h f y) *
        ∑ i ∈ rows z N h U, entry z N h (fun t => (dw h t:ℂ)) x y i := by
    rw [Complex.ofReal_sum]
    simp only [mul_sum]
    conv_rhs =>
      arg 2
      ext x
      rw [sum_comm]
    rw [sum_comm (s:=J)]
    exact sum_congr rfl fun i hi => square z N h J f i (live hi)
  dsimp only [T]
  rw [q,q]
  have pos (x : ℕ) (e : x ∈ J) : 0 < x := by
    have : 0 < (x:ℝ) := lt_trans (by linarith) ((v x).mp e).1
    exact_mod_cast this
  exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
    rw [weighted sf a b _ (pos x hx) (pos y hy)]
end MX90
