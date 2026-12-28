import Axes88
open Finset Filter Real
noncomputable section
namespace MX88
open MX MX19 MX48 MX19.Estimate.Spec
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 22000
variable {H X t n q r i u : ℕ} {B : ℝ}
variable {a x : Vec r}


open MX87 (Triple value)
def mono (A : Finset ℕ) : Finset Triple := A ×ˢ ({1} ×ˢ {1})
def pair (A B : Finset ℕ) : Finset Triple := A ×ˢ (B ×ˢ {1})
def tri (A B C : Finset ℕ) : Finset Triple := A ×ˢ (B ×ˢ C)

structure Span (H : ℕ) (S : Finset Triple) (b : ℕ) : Prop where
  mem : ∀ w ∈ S, 1 < value w ∧ rough (cut H) (value w) ∧
      2^b ≤ value w ∧ value w < 8*2^b

theorem upper {n i : ℕ} (h : n ∈ ray H i) :
    2^i ≤ n ∧ n < 2*2^i := mem_Ico.mp (mem_filter.mp h).1

theorem one (H i : ℕ) : Span H (mono (ray H i)) i := by
  constructor
  rintro ⟨a,b,c⟩ h
  simp only [mono,mem_product,mem_singleton] at h
  obtain ⟨ha,rfl,rfl⟩ := h
  obtain ⟨l,m,_⟩ := in_ray.mp ha
  obtain ⟨u,v⟩ := upper ha
  simp only [value,mul_one]
  exact ⟨l,m,u,by omega⟩

theorem two (H i j : ℕ) : Span H (pair (ray H i) (ray H j)) (i+j) := by
  constructor
  rintro ⟨a,b,c⟩ h
  simp only [pair,mem_product,mem_singleton] at h
  obtain ⟨ha,hb,rfl⟩ := h
  obtain ⟨l,m,_⟩ := in_ray.mp ha
  obtain ⟨l',m',_⟩ := in_ray.mp hb
  obtain ⟨u,v⟩ := upper ha
  obtain ⟨u',v'⟩ := upper hb
  simp only [value,mul_one,pow_add]
  refine ⟨one_lt_mul_of_lt_of_le l l'.le,MX53.rough_prod m m',Nat.mul_le_mul u u',?_⟩
  exact (Nat.mul_lt_mul_of_lt_of_lt v v').trans_le (by nlinarith [Nat.zero_le (2^i*2^j)])

theorem three (H i j k : ℕ) :
    Span H (tri (ray H i) (ray H j) (ray H k)) (i+j+k) := by
  constructor
  rintro ⟨a,b,c⟩ h
  simp only [tri,mem_product] at h
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨l,m,_⟩ := in_ray.mp ha
  obtain ⟨l',m',_⟩ := in_ray.mp hb
  obtain ⟨l'',m'',_⟩ := in_ray.mp hc
  obtain ⟨u,v⟩ := upper ha
  obtain ⟨u',v'⟩ := upper hb
  obtain ⟨u'',v''⟩ := upper hc
  simp only [value,pow_add]
  refine ⟨one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le l l'.le) l''.le,
    MX53.rough_prod (MX53.rough_prod m m') m'',Nat.mul_le_mul (Nat.mul_le_mul u u') u'',?_⟩
  exact (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt v v') v'').trans_eq (by ring)

def parts (S : Finset Triple) (d : ℕ) := S.filter (fun x => Nat.log 2 (value x) = d)
def grid3 (b : ℕ) := Ico b (b+3)
variable {S T : Finset Triple} {b c l : ℕ}

theorem pieces (s : Span H S b) (f : Triple → ℝ) :
    ∑ x ∈ S, f x = ∑ i ∈ grid3 b, ∑ x ∈ parts S i, f x := by
  refine (sum_fiberwise_of_maps_to (s:=S) (g:=fun x => Nat.log 2 (value x)) ?_ f).symm
  intro x hx
  obtain ⟨h,_,u,v⟩ := s.mem _ hx
  rw [grid3,mem_Ico]
  constructor
  · exact Nat.le_log_of_pow_le (by decide) u
  · apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_add,mul_comm]
    exact v

def block (H X t j : ℕ) (S T : Finset Triple) (q : ℕ) :=
  ∑ p ∈ ray H j, ∑ m ∈ S, ∑ k ∈ T, hit H X t q (value k*(p*value m))

theorem subdivide (s : Span H S b) (v : Span H T c) :
    block H X t l S T q =
    ∑ i ∈ grid3 b, ∑ j ∈ grid3 c, block H X t l (parts S i) (parts T j) q := by
  unfold block
  have h (p : ℕ) :
      (∑ m ∈ S, ∑ k ∈ T, hit H X t q (value k*(p*value m))) =
      ∑ i ∈ grid3 b, ∑ j ∈ grid3 c, ∑ m ∈ parts S i, ∑ k ∈ parts T j,
        hit H X t q (value k*(p*value m)) := by
    rw [pieces s]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun m _ => pieces v _
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem swap : block H X t l S T q = block H X t l T S q := by
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun m _ => congrArg (hit H X t q) (by ring)

theorem lg {a u w : ℕ} (hu : 2^a ≤ u) (hv : u < 2^w*2^a) :
    a*log 2 ≤ log u ∧ log u ≤ a*log 2 + w*log 2 := by
  have ha : (0:ℝ)<2^a := by positivity
  have hp := (show 0 < u from lt_of_lt_of_le (by positivity) hu)
  have h₁ := log_le_log ha (by exact_mod_cast hu : (2:ℝ)^a ≤ u)
  have h₂ := log_le_log (by positivity) (by exact_mod_cast hv.le : (u:ℝ) ≤ 2^w*2^a)
  rw [log_pow] at h₁
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at h₂
  exact ⟨h₁,by linarith⟩

theorem close {a u v w : ℕ} (hu : 2^a ≤ u) (hv : u < 2^w*2^a)
    (hu' : 2^a ≤ v) (hv' : v < 2^w*2^a) : |log u-log v| ≤ w*log 2 := by
  obtain ⟨x,y⟩ := lg hu hv
  obtain ⟨p,q⟩ := lg hu' hv'
  rw [abs_le];constructor <;> linarith
end MX88
