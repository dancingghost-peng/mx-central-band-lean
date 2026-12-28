import Bridge69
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

open MX65 (down fiber)
variable {c q X : ℕ}

def B0 (F : Finset UVJ) (q : ℕ) : ℝ := ∑ t ∈ F, if (pn t).Coprime q then 1 else 0

section
variable [NeZero c] [NeZero q]
theorem push_pile (F : Finset UVJ) (f : (ZMod (c*q))ˣ → ℂ) :
    ∑ x, (pile F (c*q) x:ℂ)*f x =
      ∑ t ∈ F, if h : (pn t).Coprime (c*q) then f (ZMod.unitOfCoprime _ h) else 0 := by
  simp only [pile,Complex.ofReal_sum,sum_mul,apply_ite (fun t : ℝ => (t:ℂ)),Complex.ofReal_one,
    Complex.ofReal_zero,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  split
  · rename_i h
    let z := ZMod.unitOfCoprime (pn t) h
    have eq (x : (ZMod (c*q))ˣ) : ((pn t:ZMod (c*q)) = x.val) ↔ z=x := by
      rw [←Units.val_inj]; simp [z]
    simp only [eq,sum_ite_eq,mem_univ,if_true,z]
  rename_i h
  apply sum_eq_zero
  intro x _
  apply if_neg
  intro he
  exact h ((ZMod.isUnit_iff_coprime ..).mp (he.symm ▸ x.isUnit))

theorem pile_mass {F : Finset UVJ} (hc : ∀ t ∈ F, (pn t).Coprime c) :
    ∑ x, pile F (c*q) x = B0 F q := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have h := push_pile F (c:=c) (q:=q) (fun _ => 1)
  simp only [mul_one] at h
  rw [h,B0,Complex.ofReal_sum]
  apply sum_congr rfl
  intro t ht
  by_cases hp : (pn t).Coprime q
  · rw [dif_pos ((hc t ht).mul_right hp),if_pos hp,Complex.ofReal_one]
  rw [dif_neg (fun h => hp (Nat.coprime_mul_iff_right.mp h).2),if_neg hp,Complex.ofReal_zero]

theorem down_sum (c q : ℕ) [NeZero c] [NeZero q]
    (f : ℕ → ℂ) (w : (ZMod (c*q))ˣ → ℝ) :
    ∑ y : (ZMod q)ˣ, ((∑ x ∈ fiber (down c q) y, w x:ℝ):ℂ)*f (reprU y) =
      ∑ x, (w x:ℂ)*f (reprU (down c q x)) := by
  rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=down c q)
    (fun i _ => mem_univ _) (fun x => (w x:ℂ)*f (reprU (down c q x)))]
  apply sum_congr rfl
  intro y _
  rw [Complex.ofReal_sum,sum_mul]
  apply sum_congr (by ext x;simp [fiber])
  intro x h
  rw [(mem_filter.mp h).2]

omit [NeZero c] [NeZero q] in
theorem shift_repr (n : ℕ) (h : n.Coprime (c*q)) :
    reprU (down c q (ZMod.unitOfCoprime n h)) = n%q := by
  rw [MX65.lower_class,reprU,ZMod.coe_unitOfCoprime,ZMod.val_natCast]

def lin (F : Finset UVJ) (q : ℕ) (g : ℕ → ℂ) :=
    ∑ t ∈ F, if (pn t).Coprime q then g (pn t%q) else 0

def pairs (F : Finset UVJ) (c q : ℕ) (g : ℕ → ℂ) :=
    ∑ t ∈ F, ∑ z ∈ F, if (pn t).Coprime q ∧ pn z%(c*q)=pn t%(c*q) then
      g (pn t%q) else 0

theorem single {F : Finset UVJ} (g : ℕ → ℂ) (hc : ∀ t ∈ F, (pn t).Coprime c) :
    ∑ y : (ZMod q)ˣ, ((∑ x ∈ fiber (down c q) y, pile F (c*q) x : ℝ):ℂ)*g (reprU y) =
    lin F q g := by
  rw [down_sum,push_pile]
  apply sum_congr rfl
  intro t ht
  by_cases h : (pn t).Coprime q
  · rw [dif_pos ((hc t ht).mul_right h),shift_repr,if_pos h]
  rw [dif_neg (fun h' => h (Nat.coprime_mul_iff_right.mp h').2),if_neg h]

theorem quad {F : Finset UVJ} (g : ℕ → ℂ) (hc : ∀ t ∈ F, (pn t).Coprime c) :
    ∑ y : (ZMod q)ˣ, ((∑ x ∈ fiber (down c q) y, pile F (c*q) x ^ 2 : ℝ):ℂ)*g (reprU y) =
    pairs F c q g := by
  rw [down_sum]
  simp only [Complex.ofReal_mul,sq,mul_assoc]
  rw [push_pile]
  apply sum_congr rfl
  intro t ht
  by_cases h : (pn t).Coprime q
  · rw [dif_pos ((hc t ht).mul_right h),shift_repr,pile,Complex.ofReal_sum,sum_mul]
    apply sum_congr rfl
    intro z _
    rw [ZMod.coe_unitOfCoprime]
    simp only [ZMod.natCast_eq_natCast_iff,Nat.ModEq]
    split
    · rename_i he
      rw [if_pos (And.intro h he),Complex.ofReal_one,one_mul]
    rename_i he
    rw [if_neg (fun hh => he hh.2),Complex.ofReal_zero,zero_mul]
  rw [dif_neg (fun h' => h (Nat.coprime_mul_iff_right.mp h').2)]
  exact (sum_eq_zero fun z _ => if_neg (fun he => h he.1)).symm
end

def unitTrace (q : ℕ) (g : ℕ → ℂ) := ∑ y ∈ MX19.units q, g y

theorem trace [NeZero q] (g : ℕ → ℂ) :
    ∑ y : (ZMod q)ˣ, g (reprU y) = unitTrace q g := by
  refine sum_bij' (fun y _ => reprU y)
    (fun z hz => ZMod.unitOfCoprime z (mem_filter.mp hz).2) ?_ ?_ ?_ ?_ ?_
  · exact fun y _ => repr_mem y
  · intros;exact mem_univ _
  · intro y _
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime,reprU,ZMod.natCast_zmod_val]
  · intro z hz
    rw [reprU,ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp
      (mem_filter.mp hz).1)]
  · intros;rfl
end MX69
