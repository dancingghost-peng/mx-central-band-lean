import Sum61
open Finset
noncomputable section
namespace MX61
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A MX59 MX60
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 16000

variable {s : Scene} {C : ℕ}

def per (s : Scene) (C : ℕ) :=
  (s.C.card:ℝ)*(cost s + s.C.card*(cost s/(C:ℝ)^2))

theorem sum_aux (hC : 0 < C) (hc : ∀ d ∈ s.C, C ≤ d) :
    ∑ c ∈ s.C, ∑ d ∈ s.C, cost s / (mult c d:ℝ)^2 ≤ per s C := by
  have hp := cost_pos s
  unfold per
  apply le_trans (b:= ∑ _ ∈ s.C, (cost s+s.C.card*(cost s/(C:ℝ)^2)))
  · apply sum_le_sum;intro c h
    apply le_trans (b:=∑ d ∈ s.C, ((if c=d then cost s else 0) + cost s/(C:ℝ)^2))
    · apply sum_le_sum;intro d hd
      by_cases he : c=d
      · simp [mult,he];positivity
      rw [if_neg he,mult,if_neg he,zero_add]
      have := hc d hd
      gcongr
    rw [sum_add_distrib,sum_ite_eq,if_pos h,sum_const,nsmul_eq_mul]
  rw [sum_const,nsmul_eq_mul]

theorem zero61 (hu : ∀ j ∈ s.S, s.U < j)
    (hC : 0 < C) (hc : ∀ d ∈ s.C, C ≤ d) :
    ‖s.determinantZero‖ ≤ (2*s.R:ℝ)*s.S.card*per s C := by
  let A : Finset ℤ := (both s.R).erase 0
  let Z (p : Seed) := if p.2.1.1 = p.2.1.2 then cost s/(mult p.2.2.1 p.2.2.2:ℝ)^2 else 0
  rw [Scene.determinantZero]
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ p ∈ s.seeds, Z p)
  · apply sum_le_sum
    rintro ⟨r,⟨j,l⟩,c,d⟩ hp
    simp only [Scene.seeds,mem_product,mem_erase] at hp
    obtain ⟨⟨hr,_⟩,⟨hj,hl⟩,hc',hd'⟩ := hp
    exact one_seed hr hj hl hc' hd' (hu _ hj)
  have hs (r : ℤ) : (∑ p ∈ (s.S ×ˢ s.S) ×ˢ (s.C ×ˢ s.C), Z (r,p))
        ≤ (s.S.card:ℝ)*per s C := by
    rw [sum_product,sum_product]
    apply le_trans (b:=∑ j ∈ s.S, per s C)
    · apply sum_le_sum;intro j hj
      rw [sum_eq_single_of_mem j hj]
      · rw [sum_product];simpa [Z] using sum_aux hC hc
      intro l hl hne
      simp [Z,Ne.symm hne]
    rw [sum_const,nsmul_eq_mul]
  rw [Scene.seeds,sum_product]
  refine (sum_le_sum (fun r (_ : r ∈ A) => hs r)).trans ?_
  have ht : A.card = 2*s.R := MX49.Tile.card_freq _
  rw [sum_const,nsmul_eq_mul,ht,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem positive61 (hu : ∀ j ∈ s.S, s.U < j)
    (hC : 0 < C) (hc : ∀ d ∈ s.C, C ≤ d) :
    s.second ≤ (2*s.R:ℝ)*s.S.card*per s C + ‖s.complete‖ := by
  have h := norm_add_le s.determinantZero s.complete
  rw [add_comm s.determinantZero,←s.second_eq,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg s.second_nonneg] at h
  exact h.trans (add_le_add_left (zero61 hu hC hc) _)

open Filter
/-- The real second square at every physical cell. No input for its zero determinant. -/
theorem all61 :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {i d X W L : ℕ} (f : MX57.Frame H i d) (hw : 0 < W) (κ : Key)
        (hx : H ≤ X) (_ : X < 2*H) (_ : MX57.Good H i) (_ : 0 < L)
        (hl : 2*(L:ℝ) ≤ speed H),
      let s := rowSeven f hw κ hx (reach H i d L) (bandPrimes X L) (actual_primes f hl X)
      s.Original H →
      s.second ≤ (2*s.R:ℝ)*s.S.card*per s L +
        (C₀*(H:ℝ)^(-(1/5000:ℝ))*reference (nomQ H)
        (nomK H (rowF f) (rowZ H i)) (J H i) + D/(H:ℝ)^31) := by
  obtain ⟨C₀,D,hc,hd,h⟩ := full60
  refine ⟨C₀,D,hc,hd,?_⟩
  filter_upwards [h] with H h
  intro i d X W L f hw κ hx hu hg hp hl s o
  have hs (j : ℕ) (hj : j ∈ s.S) : s.U < j := by
    have h1 : 2*firstCut H i d < J H i := f.first_info.2.2.2.2
    have h2 : J H i ≤ j := (MX49.axis (show j ∈ shortAxis (cell H i hw X κ) from hj)).span.2.1
    change firstCut H i d < j
    omega
  have hc' (c : ℕ) (hc : c ∈ s.C) : L ≤ c := (mem_Icc.mp (mem_filter.mp hc).1).1
  exact (positive61 hs hp hc').trans (add_le_add_right (h f hw κ hx hu hg hp hl o) _)
#print axioms all61
end MX61
