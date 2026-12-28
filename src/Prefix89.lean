import Sieve89
import Pay89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

open ArithmeticFunction
open MX88 (normQ)
def raw (H X t q : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ Ioc (Labels.lower H) t, f n * residue X q n

theorem actual (f : AF) (H X t q : ℕ) : MX86.test H X t q f = raw H X t q f := by
  change (∑ i ∈ range t, large H (i+1) (f (i+1))*residue X q (i+1)) = _
  simp only [large,ite_mul,zero_mul,←sum_filter]
  unfold raw
  apply sum_bij (fun i _ => i+1)
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact mem_Ioc.mpr ⟨hb,mem_range.mp ha⟩
  · intros;omega
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by omega⟩
  · intros;rfl

theorem add_norm (Q : Finset ℕ) (f g : ℕ → ℝ) :
    normQ Q f ≤ normQ Q g + normQ Q (fun q => f q - g q) := by
  unfold normQ;rw [←sum_add_distrib]
  exact sum_le_sum fun q _ => by simpa using abs_add_le (g q) (f q-g q)

theorem price_of (a : Room H) (hx : H ≤ X) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H)
    (f : ℕ → ℝ) :
    normQ Q (fun q => raw H X t q f) ≤
      ∑ n ∈ Ioc (Labels.lower H) t, |f n| * price H X n := by
  refine (MX88.nc Q _ (fun n q => f n * residue X q n)).trans ?_
  apply sum_le_sum
  intro n hn
  have h := (mem_Ioc.mp hn).2
  have hh := a.big
  unfold normQ price
  simp only [abs_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_left ((residue_sum Q (by omega : n<X)).trans
    (add_le_add le_rfl (MX55.sum_phi a hq))) (abs_nonneg _)

def piece (b f : ℕ → ℝ) (D n : ℕ) :=
  ∑ d ∈ n.divisors.filter (· ≤ D), b d * f (n/d)

theorem move_d (f : ℕ → ℝ) (X q : ℕ) (hd : 0<d) (t : ℕ) :
    (∑ n ∈ (Icc 1 t).filter (d ∣ ·), f (n/d)*residue X q n) = MX88.line88 f X d q t := by
  symm
  unfold MX88.line88
  apply sum_bij (fun v _ => d*v)
  · intro v hv
    obtain ⟨h1,h2⟩ := mem_Icc.mp hv
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd h1,by rw [mul_comm];exact (Nat.le_div_iff_mul_le hd).mp h2⟩,dvd_mul_right ..⟩
  · intro i _ j _ h;exact Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    obtain ⟨h,hd'⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    exact ⟨n/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hd') hd,Nat.div_le_div_right h2⟩,Nat.mul_div_cancel' hd'⟩
  · intro i _;simp [Nat.mul_div_cancel_left _ hd]

theorem prefix89 (b f : ℕ → ℝ) (D t X q : ℕ) :
    (∑ n ∈ Icc 1 t, piece b f D n * residue X q n) =
    ∑ d ∈ Icc 1 D, b d * MX88.line88 f X d q t := by
  have he (n : ℕ) (hn : n ∈ Icc 1 t) :
      n.divisors.filter (· ≤ D) = (Icc 1 D).filter (· ∣ n) := by
    ext d
    have hp := (mem_Icc.mp hn).1
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hp,h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,by omega⟩,h.1.2⟩⟩
  unfold piece
  simp_rw [sum_mul]
  calc
    _ = ∑ n ∈ Icc 1 t, ∑ d ∈ Icc 1 D, if d ∣ n then b d*f (n/d)*residue X q n else 0 :=
      sum_congr rfl fun n h => by rw [he n h,sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [←sum_filter,←move_d f X q (mem_Icc.mp hd).1,mul_sum]
      exact sum_congr rfl fun n _ => mul_assoc .. 

theorem piece_eq (b f : ℕ → ℝ) (D H X q : ℕ) (ht : Labels.lower H ≤ t) :
    raw H X t q (piece b f D) =
      ∑ d ∈ Icc 1 D, b d * MX88.strip88 f X d q (Labels.lower H) t := by
  simp only [MX88.strip88,mul_sub,sum_sub_distrib,←prefix89]
  unfold raw
  have he : Icc 1 t = Icc 1 (Labels.lower H) ∪ Ioc (Labels.lower H) t := by
    ext i;simp only [mem_union,mem_Icc,mem_Ioc];omega
  rw [he,sum_union (by exact disjoint_left.mpr fun n h₁ h₂ =>
    (mem_Ioc.mp h₂).1.not_ge (mem_Icc.mp h₁).2)]
  ring
end MX89
