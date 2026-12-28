import Invert74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

def cells (N d : ℕ) := meet (Icc 1 N) d

theorem cp {a b : ℕ} (he : Nat.ModEq d a b) (hb : b.Coprime d) : a.Coprime d :=
  Nat.coprime_iff_gcd_eq_one.mpr (he.gcd_eq.trans hb.gcd_eq_one)

theorem mod_cp {i : ℕ} (hi : i.Coprime d) : (i%d).Coprime d :=
  cp (Nat.mod_mod _ _) hi

theorem map_cells (hd : 0 < d) (f g : ℕ → ℂ) (v : ℕ → ℂ) (N : ℕ) :
    (∑ u ∈ cells N d, (f u.1*g u.2)*v (u.1%d)) =
      ∑ a ∈ unitsK d, column f N d a * column g N d a * v a := by
  rw [←sum_fiberwise_of_maps_to (s:=cells N d) (g:=fun u => u.1%d) (t:=unitsK d)
    (fun u hu => mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),
      mod_cp (mem_filter.mp hu).2.1⟩)]
  apply sum_congr rfl
  intro a ha
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  have h0 := Nat.mod_eq_of_lt (mem_range.mp ha)
  have eq : ((cells N d).filter fun u => u.1%d=a) =
      ((Icc 1 N).filter fun i => Nat.ModEq d i a) ×ˢ
      ((Icc 1 N).filter fun j => Nat.ModEq d j a) := by
    ext u
    simp only [cells,meet,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨hi,hj⟩,_,_,he⟩,ht⟩
      have hz : Nat.ModEq d u.1 a := ht.trans h0.symm
      exact ⟨⟨hi,hz⟩,hj,he.symm.trans hz⟩
    rintro ⟨⟨hi,he⟩,hj,hj'⟩
    exact ⟨⟨⟨hi,hj⟩,cp he hc,cp hj' hc,he.trans hj'.symm⟩,
      (show u.1%d=a%d from he).trans h0⟩
  apply Eq.trans (b:=∑ u ∈ (cells N d).filter (fun u => u.1%d=a), f u.1*g u.2*v a)
  · exact sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]
  rw [eq,←sum_mul,column,column,←sum_filter,←sum_filter,sum_product,sum_mul_sum]

theorem cell_bound (hd : 0 < d) (hn : d ≤ N) : ((cells (2*N) d).card:ℝ) ≤ 6*N^2/(d:ℝ) := by
  let I := Icc 1 (2*N)
  have h : (I.card:ℝ) = 2*N := by
    unfold I
    rw [Nat.card_Icc,Nat.add_sub_cancel];push_cast <;> rfl
  have he : ((cells (2*N) d).card:ℝ) =
      ∑ i ∈ I, ((I.filter fun j => compatible d i j).card:ℝ) := by
    rw [←mul_one ((cells (2*N) d).card:ℝ),←nsmul_eq_mul,←sum_const,cells,meet,sum_filter,sum_product]
    apply sum_congr rfl
    intro i _
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  apply le_trans (b:=∑ _i ∈ I, (2*N/(d:ℝ)+1))
  · apply sum_le_sum
    intro i _
    have hh := class_size (N:=2*N) (s:=I.filter fun j => compatible d i j) hd
      (fun _ hj => (mem_Icc.mp (mem_filter.mp hj).1).2)
      (fun j hj k hk => (mem_filter.mp hj).2.2.2.symm.trans (mem_filter.mp hk).2.2.2)
    push_cast at hh;exact hh
  rw [sum_const,nsmul_eq_mul,h]
  have hg : 1 ≤ (N:ℝ)/d := (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  apply le_trans (b:=2*N*(3*((N:ℝ)/d)))
  · rw [mul_div_assoc];gcongr;linarith
  exact le_of_eq (by ring)

end MX74
