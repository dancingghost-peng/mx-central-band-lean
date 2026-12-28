import Grid19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000

open MX
namespace Grid
variable (g : Grid)
def cap := (g.all.image Four.prod).sup (fun n => (g.all.filter fun x => x.prod = n).card)
def width (t : ℕ) := 2*(15*t/g.W+1)
def div2 (X : ℕ) := ∑ n ∈ range X, (((X-n).divisors.card:ℝ)^2)
def mainCost (Q : Finset ℕ) := ∑ q ∈ Q, 1/(Nat.totient q:ℝ)
def endpoint (Q : Finset ℕ) (X t : ℕ) :=
  (g.cap:ℝ)/4 * (Real.sqrt ((g.width t:ℝ)*div2 X) + g.width t*mainCost Q)

theorem fringe_size (lo t : ℕ) :
    ((g.fringe lo t).image Four.prod).card ≤ g.width t := by
  have hs : (g.fringe lo t).image Four.prod ⊆
      Icc lo (lo + 15*t/g.W) ∪ Icc (t-15*t/g.W) t := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact g.fringe_loc hx
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  rw [Nat.card_Icc,Nat.card_Icc,width]
  omega

theorem endpoint_le (Q : Finset ℕ) (lo : ℕ) {X t : ℕ} (ht : t < X) :
    ∑ q ∈ Q, |signedRows (g.fringe lo t) X q t| ≤ g.endpoint Q X t := by
  let D := g.fringe lo t
  let E := D.image Four.prod
  have hs : D ⊆ g.all := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have he : E ⊆ range X := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (((mem_filter.mp (mem_filter.mp hx).1).2.2).trans_lt ht)
  have hM : 0 ≤ mainCost Q := sum_nonneg (fun _ _ => by positivity)
  have hw : (E.card:ℝ) ≤ g.width t := by exact_mod_cast g.fringe_size lo t
  let f := fun n : ℕ => ((X-n).divisors.card:ℝ)
  have hsum : ∑ n ∈ E, f n ≤ Real.sqrt ((g.width t:ℝ)*div2 X) := by
    apply Real.le_sqrt_of_sq_le
    have h := sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) f
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
    exact h.trans (mul_le_mul hw (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  apply (boundary_bound D Q ht).trans
  unfold boundaryCharge
  rw [← sum_fiberwise_of_maps_to (s:=D) (t:=E) (g:=Four.prod)
    (fun x hx => mem_image_of_mem _ hx)]
  calc
    _ ≤ ∑ n ∈ E, (g.cap:ℝ)/4 * (f n + mainCost Q) := by
      apply sum_le_sum
      intro n hn
      have hn' : n ∈ g.all.image Four.prod := image_mono Four.prod hs hn
      have hc : (D.filter fun x => x.prod = n).card ≤ g.cap :=
        (card_le_card (filter_subset_filter (fun x : Four => x.prod = n) hs)).trans
          (le_sup (f:=fun n => (g.all.filter fun x => x.prod = n).card) hn')
      change (∑ x ∈ D with x.prod = n, (1/4:ℝ)*(f x.prod + mainCost Q)) ≤ _
      rw [sum_congr rfl (g:=fun _ => (1/4:ℝ)*(f n+mainCost Q))
        (fun x hx => by rw [(mem_filter.mp hx).2]),sum_const,nsmul_eq_mul]
      have hfn : 0 ≤ f n := Nat.cast_nonneg _
      apply (mul_le_mul_of_nonneg_right (show ((_ : ℕ):ℝ) ≤ g.cap by exact_mod_cast hc)
        (show 0 ≤ 1/4*(f n+mainCost Q) by positivity)).trans
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,endpoint]
      exact mul_le_mul_of_nonneg_left (add_le_add hsum (mul_le_mul_of_nonneg_right hw hM))
        (by positivity)

theorem split (lo t X q : ℕ) :
    signedRows (g.active lo t) X q t =
      (∑ k ∈ g.good lo t, signedRows (g.cell k) X q t) +
        signedRows (g.fringe lo t) X q t := by
  let A := g.active lo t
  let I := g.good lo t
  let D := A.filter fun x => g.key x ∈ I
  have he (k : Key) (hk : k ∈ I) : (D.filter fun x => g.key x = k) = g.cell k := by
    ext x
    constructor
    · intro h
      obtain ⟨hx,hk'⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,hk'⟩
    · intro h
      obtain ⟨hx,hk'⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨hx,(mem_filter.mp hk).2 x h⟩,hk' ▸ hk⟩,hk'⟩
  unfold signedRows
  rw [← sum_filter_add_sum_filter_not A (fun x => g.key x ∈ I)]
  congr 1
  rw [← sum_fiberwise_of_maps_to (s:=D) (t:=I) (g:=g.key)
    (fun _ h => (mem_filter.mp h).2)]
  exact sum_congr rfl (fun k hk => by rw [he k hk])
end Grid
end MX19
