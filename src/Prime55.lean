import Pivot55
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

variable {e : Ax} {v : ℕ}
def invs (c : Base) : ℝ :=
  ((c.1.1:ℝ)⁻¹*(c.1.2:ℝ)⁻¹)*((c.2.1:ℝ)⁻¹*(c.2.2:ℝ)⁻¹)
def carriers (H : ℕ) :=
  let f := Icc 1 H
  (f ×ˢ f) ×ˢ (f ×ˢ f)

theorem moved55 {c : Base} (hp : 0 < mass55 c) (hu : mass55 c ≤ H) : c ∈ carriers H := by
  have step {a b : ℕ} (h : 0 < a*b) (g : a*b ≤ H) :
      (a,b) ∈ Icc 1 H ×ˢ Icc 1 H := by
    have ha := Nat.pos_of_ne_zero (left_ne_zero_of_mul h.ne')
    have hb := Nat.pos_of_ne_zero (right_ne_zero_of_mul h.ne')
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right _ hb).trans g⟩,
      mem_Icc.mpr ⟨hb,(Nat.le_mul_of_pos_left _ ha).trans g⟩⟩
  have ha := Nat.pos_of_ne_zero (left_ne_zero_of_mul hp.ne')
  have hb := Nat.pos_of_ne_zero (right_ne_zero_of_mul hp.ne')
  exact mem_product.mpr ⟨step ha ((Nat.le_mul_of_pos_right _ hb).trans hu),
    step hb ((Nat.le_mul_of_pos_left _ ha).trans hu)⟩

theorem single55 (sw : PrimeSW H) (a : Room H) (ht : t ≤ H) (hv : 0 < v) (hv' : v ≤ H)
    {χ : Ch d} (hd : 2 ≤ d) (hu : (d:ℝ) ≤ (logScale H)^400) (hχ : χ ∈ prim d)
    (c : Base) :
    ‖∑ x ∈ (live55 H t v e).filter (fun x => freeze x=c), χ (x.prod:ZMod d)‖ ≤
      size H 404 * invs c := by
  let S := choices (live55 H t v e) c
  have he : ∑ x ∈ (live55 H t v e).filter (fun x => freeze x=c), χ (x.prod:ZMod d) =
      χ (mass55 c) * ∑ p ∈ S, χ p := by
    unfold S choices
    rw [sum_image,mul_sum]
    · apply sum_congr rfl
      intro x hx
      rw [← fact x,(mem_filter.mp hx).2,Nat.cast_mul,map_mul]
    intro x hx y hy eq
    have hh := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact (undo55 x).symm.trans (by rw [hh,show pick x = pick y from eq,undo55])
  rw [he,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  by_cases hs : S.Nonempty
  · let l := S.min' hs
    let u := S.max' hs
    have hl : l ∈ S := min'_mem _ hs
    have hr : u ∈ S := max'_mem _ hs
    obtain ⟨_,_,_,_,hc,hz⟩ := data55 hr
    have hy : u ≤ 25*H := ((Nat.le_mul_of_pos_left _ hc).trans hz).trans (by omega)
    have eq : S = (Icc l u).filter fun p => p.Prime ∧ p.Coprime v := by
      ext p
      rw [mem_filter,mem_Icc]
      exact ⟨fun h => ⟨⟨min'_le _ _ h,le_max' _ _ h⟩,(data55 h).1,(data55 h).2.2.1⟩,
        fun h => convex55 hl hr h.1.1 h.1.2 h.2.1 h.2.2⟩
    rw [eq]
    apply (sw d hd hu χ hχ v hv (by nlinarith) l u (data55 hl).2.1 (min'_le _ _ hr) hy).trans
    have hf : invs c = (mass55 c:ℝ)⁻¹ := by
      simp only [invs,mass55,times,Nat.cast_mul,mul_inv]
    rw [hf,size]
    have hL := a.pos
    field_simp
    exact_mod_cast (show u*mass55 c ≤ H by rw [mul_comm];exact hz.trans ht)
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,norm_zero]
  have hL := a.pos
  unfold size invs;positivity

end MX55
