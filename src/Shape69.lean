import Prime69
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

open Real
variable {H X d v f₀ r t : ℕ} {i : Shape}

theorem remove_divs (a : AP H) (hp : 0 < limit H) (hd : 2 ≤ d) (hu : (d:ℝ) ≤ limit H)
    {χ : Ch d} (hc : χ ∈ prim d) {l u E : ℕ} (hl : MX48.cut H < (l:ℝ))
    (hl₂ : 2 ≤ l) (hlu : l ≤ u) (ht : u ≤ 2*H)
    (he : 0 < E) (hE : E ≤ H^8) (hdv : MX50.Divs H)
    (hg : MX50.T H * limit H ≤ MX48.cut H) :
    ‖∑ p ∈ (Icc l u).filter (fun p => p.Prime ∧ p.Coprime E), χ p‖ ≤
      2*u/limit H := by
  let S := (Icc l u).filter Nat.Prime
  have hi : S.filter (fun x => ¬x.Coprime E) ⊆ E.divisors := by
    intro x h
    obtain ⟨hx,hn⟩ := mem_filter.mp h
    exact Nat.mem_divisors.mpr ⟨not_not.mp (mt (mem_filter.mp hx).2.coprime_iff_not_dvd.mpr hn),he.ne'⟩
  have he₁ : ‖∑ x ∈ S.filter (fun x => ¬x.Coprime E), χ x‖ ≤ MX50.T H := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun (x : ℕ) _ => χ.norm_le_one (x:ZMod d)).trans
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr (card_le_card hi)).trans (hdv E hE)
  have he₂ := sum_filter_add_sum_filter_not S (fun x => x.Coprime E) (fun x => χ (x:ZMod d))
  unfold S at he₂
  rw [filter_filter] at he₂
  rw [eq_sub_of_add_eq he₂]
  apply (norm_sub_le _ _).trans
  have hh : MX50.T H ≤ (u:ℝ)/limit H :=
    (le_div_iff₀ hp).mpr (hg.trans (hl.le.trans (Nat.cast_le.mpr hlu)))
  apply (add_le_add (interval a hp hd hu hc hl hl₂ hlu ht) (he₁.trans hh)).trans
  exact le_of_eq (by ring)

theorem primes (f : Frame H i f₀) (a : AP H) (hp : 0 < limit H)
    (hd : 2 ≤ d) (hu : (d:ℝ) ≤ limit H) {χ : Ch d} (hc : χ ∈ prim d)
    (he : 0 < X*v) (hE : X*v ≤ H^8) (hdv : MX50.Divs H)
    (hg : MX50.T H * limit H ≤ MX48.cut H) :
    ‖∑ p ∈ (core H X i.j r t).filter (fun p => p.Coprime v), χ p‖ ≤
      4*i.j/limit H := by
  let S := (core H X i.j r t).filter fun p => p.Coprime v
  change ‖∑ p ∈ S, χ p‖ ≤ _
  by_cases hs : S.Nonempty
  · let l := S.min' hs
    let u := S.max' hs
    have hl : l ∈ S := min'_mem _ hs
    have hU : u ∈ S := max'_mem _ hs
    have lc := (mem_filter.mp hl).1
    have uc := (mem_filter.mp hU).1
    have pl := ((actual f X r t).prime l lc).1
    have hlc : MX48.cut H < (l:ℝ) :=
      (bounds lc).2.2.1 l (Nat.mem_primeFactors.mpr ⟨pl,dvd_refl _,pl.ne_zero⟩)
    have eq : S = (Icc l u).filter (fun p => p.Prime ∧ p.Coprime (X*v)) := by
      ext p
      constructor
      · intro h
        obtain ⟨hm,hv⟩ := mem_filter.mp h
        have hw := (actual f X r t).prime p hm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨min'_le _ _ h,le_max' _ _ h⟩,hw.1,hw.2.mul_right hv⟩
      intro h
      obtain ⟨hi,hp',hcp⟩ := mem_filter.mp h
      obtain ⟨lo,hi⟩ := mem_Icc.mp hi
      obtain ⟨cp,cv⟩ := Nat.coprime_mul_iff_right.mp hcp
      have hlt := mem_Ico.mp (mem_filter.mp lc).2.1
      have hut := mem_Ico.mp (mem_filter.mp uc).2.1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr
        ⟨(bounds lc).1.1.trans lo,hi.trans_lt (bounds uc).1.2⟩,hp'.one_lt,?_⟩,
        mem_Ico.mpr ⟨hlt.1.trans lo,hi.trans_lt hut.2⟩,cp⟩,cv⟩
      rw [hp'.primeFactors]
      simpa [MX48.cut] using hlc.trans_le (Nat.cast_le.mpr lo)
    have uj : u ≤ 2*i.j := (bounds uc).1.2.le
    have uh : i.j ≤ H := (Nat.le_mul_of_pos_left i.j i.k.pos).trans
      ((Nat.le_mul_of_pos_left _ i.m.pos).trans f.vol)
    rw [eq]
    apply (remove_divs a hp hd hu hc hlc pl.two_le (min'_le _ _ hU)
      (uj.trans (Nat.mul_le_mul_left _ uh)) he hE hdv hg).trans
    exact div_le_div_of_nonneg_right (by linarith [show (u:ℝ) ≤ 2*i.j by exact_mod_cast uj]) hp.le
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,norm_zero]
  positivity

theorem small_conductors (f : Frame H i f₀) (a : AP H) (hp : 0 < limit H)
    (he : 0 < X*v) (hE : X*v ≤ H^8) (hdv : MX50.Divs H)
    (hg : MX50.T H * limit H ≤ MX48.cut H) (P : Finset UV) (hs : P.card ≤ i.k.n) :
    Local (P ×ˢ core H X i.j r t) v (4*i.n.n) (limit H) := by
  intro d hd hu χ hc
  unfold value
  rw [sum_product]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => 4*(i.j:ℝ)/limit H) ?_).trans
  · rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity :
      0 ≤ 4*(i.j:ℝ)/limit H)).trans
    unfold Shape.n
    push_cast
    exact le_of_eq (by ring)
  intro p _
  by_cases h : (pk p).Coprime v
  · have heq (j : ℕ) :
        (if (pn (p,j)).Coprime v then χ (pn (p,j)) else 0) =
          χ (pk p) * (if j.Coprime v then χ j else 0) := by
      change (if (pk p*j).Coprime v then χ (↑(pk p*j)) else 0) = _
      by_cases hj : j.Coprime v
      · rw [if_pos (h.mul_left hj),if_pos hj,Nat.cast_mul,map_mul]
      rw [if_neg (fun hh => hj (Nat.coprime_mul_iff_left.mp hh).2),if_neg hj,mul_zero]
    simp_rw [heq]
    rw [←mul_sum,←sum_filter,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (primes f a hp hd hu hc he hE hdv hg)
  simp only [pn,Nat.coprime_mul_iff_left,h,false_and,if_false,sum_const_zero,norm_zero]
  positivity
end MX69
