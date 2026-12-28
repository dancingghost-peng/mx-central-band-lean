import Line69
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

variable {q c m X : ℕ}

def hits (F : Finset UVJ) (X q m : ℕ) :=
  ∑ t ∈ F, residue X q (pn t*m)

def cell (F : Finset UVJ) (X c q m : ℕ) : ℝ :=
  if h : 0 < c ∧ 0 < q then
    letI : NeZero c := ⟨h.1.ne'⟩
    letI : NeZero q := ⟨h.2.ne'⟩
    ∑ y : (ZMod q)ˣ, if reprU y*m % q = X%q then MX65.lifted c q y (pile F (c*q)) else 0
  else 0

theorem cell_nn (F : Finset UVJ) (X c q m : ℕ) : 0 ≤ cell F X c q m := by
  unfold cell
  split
  · apply sum_nonneg
    intro y _
    split
    · exact sum_nonneg fun _ _ => sq_nonneg _
    exact le_rfl
  exact le_rfl

theorem unit_hits [NeZero q] (hx : X.Coprime q) (hm : m.Coprime q) (y : (ZMod q)ˣ) :
    reprU y*m % q = X%q ↔ y = ZMod.unitOfCoprime X hx * (ZMod.unitOfCoprime m hm)⁻¹ := by
  change (reprU y*m ≡ X [MOD q]) ↔ _
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,reprU,ZMod.natCast_zmod_val,
    eq_mul_inv_iff_mul_eq,←Units.val_inj,Units.val_mul,ZMod.coe_unitOfCoprime,ZMod.coe_unitOfCoprime]

theorem mask [NeZero c] [NeZero q] (hxc : (X.Coprime q)) (hm : m.Coprime q)
    {n : ℕ} (hn : n.Coprime c) :
    let y := ZMod.unitOfCoprime X hxc * (ZMod.unitOfCoprime m hm)⁻¹
    (∑ x ∈ MX65.fiber (MX65.down c q) y,
      if (n:ZMod (c*q)) = x.val then (1:ℝ) else 0)
      - (∑ x : (ZMod (c*q))ˣ, if (n:ZMod (c*q)) = x.val then (1:ℝ) else 0) / q.totient =
      residue X q (n*m) := by
  intro y
  by_cases h : n.Coprime q
  · let x := ZMod.unitOfCoprime n (hn.mul_right h)
    have eq (t : (ZMod (c*q))ˣ) : ((n:ZMod (c*q)) = t.val) ↔ x=t := by
      rw [←Units.val_inj]; simp [x]
    have e : MX65.down c q x = y ↔ n*m%q = X%q := by
      rw [show MX65.down c q x = ZMod.unitOfCoprime n h from MX65.lower_class _]
      change _ ↔ (n*m ≡ X [MOD q])
      unfold y
      rw [eq_mul_inv_iff_mul_eq,←Units.val_inj,Units.val_mul,
        ZMod.coe_unitOfCoprime,ZMod.coe_unitOfCoprime,ZMod.coe_unitOfCoprime,
        ←ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
    simp only [eq,sum_ite_eq,mem_univ,if_true,MX65.fiber,mem_filter,true_and,e,
      residue,if_pos (h.mul_left hm)]
  have h₀ (x : (ZMod (c*q))ˣ) : (n:ZMod (c*q)) ≠ x.val := by
    intro he
    have : n.Coprime (c*q) := (ZMod.isUnit_iff_coprime ..).mp (he.symm ▸ x.isUnit)
    exact h (Nat.coprime_mul_iff_right.mp this).2
  have he : n*m%q ≠ X%q := fun he =>
    h (Nat.coprime_mul_iff_left.mp (show (n*m).Coprime q from
      (Nat.ModEq.gcd_eq (show n*m ≡ X [MOD q] from he)).trans hxc)).1
  have hc : ¬(n*m).Coprime q := fun he => h (Nat.coprime_mul_iff_left.mp he).1
  simp only [if_neg (h₀ _),sum_const_zero,zero_div,sub_zero,residue,if_neg he,if_neg hc]

theorem per_m (F : Finset UVJ) (hx : X.Coprime q) (hq : 0 < q) (hc : c.Prime)
    (hF : ∀ t ∈ F, (pn t).Coprime c) (m : ℕ) :
    hits F X q m ^ 2 ≤ (c:ℝ) * cell F X c q m := by
  by_cases hm : m.Coprime q
  · have : NeZero c := ⟨hc.ne_zero⟩
    have : NeZero q := ⟨hq.ne'⟩
    let y := ZMod.unitOfCoprime X hx * (ZMod.unitOfCoprime m hm)⁻¹
    have h : cell F X c q m = MX65.lifted c q y (pile F (c*q)) := by
      rw [cell,dif_pos (show 0<c ∧ 0<q from ⟨hc.pos,hq⟩)]
      simp only [unit_hits hx hm,sum_ite_eq',mem_univ,if_true,y]
    have he : (∑ x ∈ MX65.fiber (MX65.down c q) y, pile F (c*q) x)
        - (∑ x, pile F (c*q) x)/q.totient = hits F X q m := by
      unfold pile
      rw [sum_comm,sum_comm (s:=univ),sum_div,←sum_sub_distrib]
      exact sum_congr rfl fun t ht => mask hx hm (hF t ht)
    rw [h,←he]
    exact MX65.lift_square hc y _
  have he : hits F X q m = 0 := by
    apply sum_eq_zero
    intro t _
    have ht : ¬(pn t*m).Coprime q := fun h' => hm (Nat.coprime_mul_iff_left.mp h').2
    have hn : pn t*m%q ≠ X%q := fun e =>
      ht ((Nat.ModEq.gcd_eq (show pn t*m ≡ X [MOD q] from e)).trans hx)
    rw [residue,if_neg hn,if_neg ht,sub_zero]
  rw [he,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (Nat.cast_nonneg _) (cell_nn ..)

theorem pos_eq (F : Finset UVJ) (s : MX48.Scale) (X c q : ℕ) :
    posSum s F X c q = ∑ m ∈ s.span, s.val m * cell F X c q m := by
  by_cases hh : 0 < c ∧ 0 < q
  · simp only [posSum,cell,dif_pos hh,posLine,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro y _
    split <;> ring
  simp [posSum,cell,hh]
end MX69
