import Period69
open Finset Filter
noncomputable section
namespace MX69
open MX MX48 MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)

-- Transport the MX54 conductor argument to ordered triples.
def mass (C : Finset UVJ) (q : ℕ) : ℝ :=
  if h : 0 < q then letI : NeZero q := ⟨h.ne'⟩; energy C q else 0
theorem mass_eq {q : ℕ} [NeZero q] {C : Finset UVJ} (h : 0 < q) : mass C q = energy C q := dif_pos h
theorem mass_nn (C : Finset UVJ) (q : ℕ) : 0 ≤ mass C q := by
  unfold mass
  split
  · exact sum_nonneg fun _ _ => sq_nonneg _
  exact le_rfl

variable {d q v Y : ℕ}
def value (C : Finset UVJ) (v : ℕ) {d : ℕ} (χ : Ch d) :=
  ∑ x ∈ C, if (pn x).Coprime v then χ (pn x) else (0:ℂ)
def packet (C : Finset UVJ) (v d : ℕ) :=
  (d:ℝ)/d.totient * ∑ χ ∈ prim d, ‖value C v χ‖^2
theorem packet_nn (C : Finset UVJ) (v d : ℕ) : 0 ≤ packet C v d := by
  unfold packet
  positivity

theorem lifted (C : Finset UVJ) (e : q=d*v) (hd : d ∣ q) (χ : Ch d) :
    wave C (changeLevel hd χ) = value C v χ := by
  unfold wave value
  apply sum_congr rfl
  intro x _
  by_cases hx : (pn x).Coprime q
  · rw [if_pos (hx.of_dvd_right (show v ∣ q by rw [e];exact dvd_mul_left ..))]
    have hu := (ZMod.isUnit_iff_coprime ..).mpr hx
    rw [←hu.unit_spec,changeLevel_eq_cast_of_dvd,hu.unit_spec,ZMod.cast_natCast hd]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime ..).mp hx)]
  split
  · rename_i h
    exact (χ.map_nonunit (mt (ZMod.isUnit_iff_coprime ..).mp
      (fun hc => hx (e.symm ▸ Nat.coprime_mul_iff_right.mpr ⟨hc,h⟩)))).symm
  rfl

theorem primitive_bound (C : Finset UVJ) (hq : 0 < q) (e : q=d*v) :
    (∑ χ ∈ ((univ : Finset (Ch q)).erase 1).filter (fun χ => χ.conductor = d),
      ‖wave C χ‖^2) ≤ ∑ χ ∈ prim d, ‖value C v χ‖^2 := by
  have hd : d ∣ q := by rw [e];exact dvd_mul_right ..
  let S := (univ : Finset (Ch d)).filter fun χ => χ.IsPrimitive
  have hu : ((univ : Finset (Ch q)).erase 1).filter (fun χ => χ.conductor = d)
      ⊆ S.image (changeLevel hd) := by
    intro χ h
    have he := (mem_filter.mp h).2
    clear e h
    subst d
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩,
      χ.changeLevel_primitiveCharacter⟩
  have : NeZero q := ⟨hq.ne'⟩
  apply (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans
  rw [sum_image (changeLevel_injective hd).injOn]
  apply sum_le_sum
  intro χ _
  rw [lifted C e]


def ticket (C : Finset UVJ) (Y v d : ℕ) :=
  10*(v:ℝ)/(Y*v.totient) * packet C v d
theorem ticket_nn (C : Finset UVJ) (Y v d : ℕ) : 0 ≤ ticket C Y v d :=
  mul_nonneg (by positivity) (packet_nn ..)

theorem one_ticket (C : Finset UVJ) (hq : 0 < q) (hy : 0 < Y) (hl : Y ≤ 10*q)
    (he : q=d*v) :
    (∑ χ ∈ ((univ : Finset (Ch q)).erase 1).filter (fun χ => χ.conductor = d),
      ‖wave C χ‖^2) / q.totient ≤ ticket C Y v d := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (by rw [he];exact dvd_mul_right ..) hq
  have hv : 0 < v := Nat.pos_of_dvd_of_pos (by rw [he];exact dvd_mul_left ..) hq
  have ha := Nat.totient_pos.mpr hd
  have hb := Nat.totient_pos.mpr hv
  have hc := Nat.totient_pos.mpr hq
  apply (div_le_div_of_nonneg_right (primitive_bound C hq he) (Nat.cast_nonneg _)).trans
  rw [ticket,packet,←mul_assoc,div_eq_mul_one_div,mul_comm _ (1 / (q.totient:ℝ))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : d.totient*v.totient ≤ q.totient := he.symm ▸ Nat.totient_super_multiplicative d v
  calc
    _ = (Y:ℝ)*(d.totient*v.totient) := by ring
    _ ≤ (10*(q:ℝ))*q.totient := mul_le_mul (by exact_mod_cast hl) (by exact_mod_cast h)
      (by positivity) (by positivity)
    _ = _ := by rw [he];push_cast;ring

theorem by_level (C : Finset UVJ) (hq : 0 < q) (hl : Y ≤ 10*q) (hu : q ≤ Y) :
    mass C q ≤
    ∑ v ∈ Icc 1 Y, ∑ d ∈ Icc 2 (Y/v), if q=d*v then ticket C Y v d else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  let S := (univ : Finset (Ch q)).erase 1
  have hm (χ : Ch q) (h : χ ∈ S) :
      q/χ.conductor ∈ Icc 1 Y ∧ χ.conductor ∈ Icc 2 (Y/(q/χ.conductor)) ∧
        q=χ.conductor*(q/χ.conductor) := by
    have he := (Nat.mul_div_cancel' χ.conductor_dvd_level).symm
    have hp := χ.conductor_ne_zero
    have hn := mt χ.eq_one_iff_conductor_eq_one.mpr (mem_erase.mp h).1
    have hv : 0 < q/χ.conductor := Nat.pos_of_dvd_of_pos (show q/χ.conductor ∣ q from
      ⟨χ.conductor,by rw [mul_comm];exact he⟩) hq
    exact ⟨mem_Icc.mpr ⟨hv,(Nat.div_le_self ..).trans hu⟩,
      mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le hv).mpr (he.ge.trans hu)⟩,he⟩
  rw [mass_eq hq,variance C hq,←sum_fiberwise_of_maps_to (s:=S) (t:=Icc 1 Y)
    (g:=fun χ => q/χ.conductor) (fun χ h => (hm χ h).1),sum_div]
  apply sum_le_sum
  intro v _
  rw [←sum_fiberwise_of_maps_to (s:=S.filter (fun χ => q/χ.conductor = v)) (t:=Icc 2 (Y/v)) (g:=fun χ : Ch q => χ.conductor)
    (fun χ h => (mem_filter.mp h).2 ▸ (hm χ (mem_filter.mp h).1).2.1),sum_div]
  apply sum_le_sum
  intro d _
  split
  · rename_i he
    apply le_trans _ (one_ticket C hq (hq.trans_le hu) hl he)
    exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (fun χ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
      (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  rename_i he
  rw [sum_eq_zero,zero_div]
  intro χ h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
  exact (he (by rw [←h₂,←h₄];exact (hm χ h₃).2.2)).elim

theorem regroup (C : Finset UVJ) {s : Finset ℕ} (hs : ∀ q ∈ s, 0 < q ∧ Y ≤ 10*q ∧ q ≤ Y) :
    (∑ q ∈ s, mass C q) ≤
    ∑ v ∈ Icc 1 Y, 10*(v:ℝ)/(Y*v.totient) * ∑ d ∈ Icc 2 (Y/v), packet C v d := by
  apply (sum_le_sum fun q h => by_level C (hs q h).1 (hs q h).2.1 (hs q h).2.2).trans
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  rw [mul_sum,sum_comm]
  apply sum_le_sum
  intro d _
  rw [sum_ite_eq']
  split
  · exact le_rfl
  exact ticket_nn ..

end MX69
