import Cross90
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


def row (s : Seeds32) (N : ℕ) (h : Bool) (i : ℕ) (x : ℕ) :=
  (fixedCols42 s N h).bk i x

theorem wm (u : s.live32 N h i) (v : r.live32 N h j)
    (e : key s N h i = key r N h j) : weight32 r N h ((Tab s N h).k i) j := by
  refine ⟨v,fun t => ?_⟩
  subst h
  simp only [key,if_true,Prod.mk.injEq] at e
  exact e.1.symm

def slice (s r : Seeds32) (N : ℕ) (h : Bool) (U : ℝ) (i : ℕ) :=
  (rows r N h U).filter fun j => key s N h i = key r N h j

theorem projection (sf : Squarefree N) (a : Ready42 s) (b : Ready42 r)
    (hi : i ∈ rows s N h U) :
    pull33 (s.field32 N h i) = pull33
    (∑ j ∈ slice s r N h U i, link N h s r i j • r.field32 N h j) := by
  let K := (Tab s N h).k i
  have hi' : weight32 s N h K i := ⟨live hi,fun _ => rfl⟩
  have si := a.basis.member N sf h K i hi'
  let I := slice s r N h U i
  have ok (j : ℕ) (hj : j ∈ I) : weight32 r N h K j :=
    wm (live hi) (live (mem_filter.mp hj).1) (mem_filter.mp hj).2
  have mem (j : ℕ) (hj : j ∈ I) := b.basis.member N sf h K j (ok j hj)
  let A := ∑ j ∈ I, link N h s r i j • r.field32 N h j
  have HA : A ∈ U39 N h K := by
    convert (cusp33 regular38).forms.linear N h K I (link N h s r i) (r.field32 N h) mem using 1
    funext x y
    simp [A,Finset.sum_apply]
  have T := submem34 si HA
  have z : pet32 (μ33 N) (s.field32 N h i-A) (s.field32 N h i-A) = 0 := by
    apply b.basis.total N sf h K _ T
    intro j hj
    rw [← swap33,subpair34 regular38 sf si HA (b.basis.member N sf h K j hj)]
    have g (d) (hd : d ∈ I) : pet32 (μ33 N) (r.field32 N h d) (r.field32 N h j) =
        if d=j then 1 else 0 := b.basis.gram N sf h K d j (ok d hd) hj
    have e : pet32 (μ33 N) A (r.field32 N h j) =
        ∑ d ∈ I, link N h s r i d * (if d=j then 1 else 0) := by
      rw [show A = ∑ d ∈ I, link N h s r i d • r.field32 N h d from rfl,
        sumPet39 sf I _ _ mem (b.basis.member N sf h K j hj)]
      exact sum_congr rfl fun d hd => by rw [g d hd]
    have nz : link N h s r i j ≠ 0 → j ∈ I := by
      intro w
      have eq : key s N h i = key r N h j := by
        cases h
        · exact matchKey sf a b (live hi) hj.1 w
        · have v : (Tab r N true).k j = (Tab s N true).k i := hj.2 rfl
          simp [key,v]
      exact mem_filter.mpr ⟨sits hj.1 eq.symm hi,eq⟩
    rw [e]
    change star (link N h s r i j - _) = 0
    by_cases q : link N h s r i j = 0
    · simp [q]
    · simp [nz q]
  exact sub_eq_zero.mp (show pull33 (s.field32 N h i) - pull33 A = 0 from
    vanish36 (cusp33 regular38).forms sf T (reg38.cont _ T.1) z)

theorem canon (_a : Ready42 s) (hi : s.live32 N h i) (hn : 0 < x) (ht : 0 < U) :
    scaled31 (s.field32 N h i) x U =
    row s N h i x * normBK42 h ((Tab s N h).k i) ((Tab s N h).ν i) *
      shape31 h ((Tab s N h).k i) ((Tab s N h).ν i) U := by
  have p := (fixedCols42 s N h).projectionB i hi x hn U ht
  change 1 * _ = _ at p
  rw [one_mul] at p
  exact p

theorem rotated (sf : Squarefree N) (a : Ready42 s) (b : Ready42 r)
    (hi : i ∈ rows s N h U) (hx : 0 < x) :
    row s N h i x = ∑ j ∈ slice s r N h U i, link N h s r i j * row r N h j x := by
  let I := slice s r N h U i
  let c := link N h s r i
  let B := Tab s N h
  obtain ⟨t,ht,hz⟩ := shape31_some (B.admissible i (live hi))
  have hy : 0 < t/x := by positivity
  have e (u : ℝ) : tone31 x u * s.field32 N h i u (t/x) =
      ∑ j ∈ I, c j * (tone31 x u * r.field32 N h j u (t/x)) := by
    have q := congrFun (projection sf a b hi) (⟨⟨u,t/x⟩,hy⟩ : ℍ)
    change s.field32 N h i u (t/x) = (∑ j ∈ I, c j • r.field32 N h j) u (t/x) at q
    rw [q]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  have hv (j) (w : j ∈ I) := live (s:=r) (N:=N) (h:=h) (mem_filter.mp w).1
  have ints (j) (w : j ∈ I) :
      IntervalIntegrable (fun u => c j * (tone31 x u * r.field32 N h j u (t/x))) volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.const_mul
    exact Continuous.mul (by unfold tone31;fun_prop) ((Tab r N h).cont j (hv j w) _ hy)
  have eq : scaled31 (s.field32 N h i) x t =
      ∑ j ∈ I, c j * scaled31 (r.field32 N h j) x t := by
    rw [scaled31,four31]
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum ints,mul_sum]
    exact sum_congr rfl fun j _ => by rw [intervalIntegral.integral_const_mul,mul_left_comm];rfl
  have same (j) (w : j ∈ I) :
      scaled31 (r.field32 N h j) x t =
      row r N h j x * normBK42 h (B.k i) (B.ν i) * shape31 h (B.k i) (B.ν i) t := by
    rw [canon b (hv j w) hx ht]
    have q : key s N h i = key r N h j := (mem_filter.mp w).2
    cases h <;> simp [key] at q
    · simp [B,normBK42,shape31,q.1]
    · simp [B,normBK42,shape31,q]
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (normalization42 B (live hi) hx).1.ne')
  apply mul_right_cancel₀ hz
  rw [← canon a (live hi) hx ht,eq,sum_mul,sum_mul]
  exact sum_congr rfl fun j w => by rw [same j w];simp only [c,mul_assoc]

end MX90
