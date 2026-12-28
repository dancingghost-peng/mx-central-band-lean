import Original60
import Join60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000
namespace Scene
variable (s : Scene) {c : ℕ} (hc : c ∈ s.C)

def single (h : c ∈ s.C) : Scene := { s with
  C := {c}
  aux := by intro d hd;rw [mem_singleton.mp hd];exact s.aux c h }

theorem single_path {b : Tuple} (hb : b ∈ (s.single hc).paths) : b ∈ s.paths := by
  obtain ⟨hm,ho⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨?_,ho⟩
  rw [s.pool_mem]
  obtain ⟨ha,he⟩ := ((s.single hc).pool_mem _).mp hm
  obtain ⟨h₁,h₂⟩ := mem_product.mp ha
  obtain ⟨h₃,h₄⟩ := mem_product.mp h₂
  obtain ⟨h₅,h₆⟩ := mem_product.mp h₄
  have he' : ∀ x ∈ (s.single hc).C, x ∈ s.C := by
    intro x hx;rw [mem_singleton.mp hx];exact hc
  exact ⟨mem_product.mpr ⟨h₁,mem_product.mpr ⟨h₃,mem_product.mpr
    ⟨he' _ h₅,he' _ h₆⟩⟩⟩,he⟩

def single_raw {H : ℕ} (h : s.Original H) : (s.single hc).Original H := by
  intro i
  have e := mem_sigma.mp i.val.property
  let j : s.Input := ⟨i.val.val,mem_sigma.mpr ⟨s.single_path hc e.1,e.2⟩⟩
  have he : s.lane j = (s.single hc).lane i.val := rfl
  have hj : j ∈ s.live := mem_filter.mpr ⟨mem_univ _,by
    rw [he];exact (mem_filter.mp i.property).2⟩
  exact h ⟨j,hj⟩

def same (p : Seed) := p.2.2.1=p.2.2.2
def diag := ∑ p ∈ s.seeds, if same p ∧ ordered (bare p) then s.direct p else 0

theorem single_seeds : (s.single hc).seeds =
    s.seeds.filter (fun p => same p ∧ p.2.2.1=c) := by
  apply Finset.ext;intro p
  simp only [seeds,single,mem_product,mem_singleton,same]
  grind

def part (c : ℕ) := ∑ p ∈ s.seeds, if (same p ∧ p.2.2.1=c) then
    (if ordered (bare p) then s.direct p else 0) else 0
theorem one_part : s.part c = (s.single hc).square := by
  rw [square,s.single_seeds hc,sum_filter]
  rfl
theorem diag_eq : s.diag = ∑ c ∈ s.C, s.part c := by
  unfold part
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro p hp
  have hm := (mem_product.mp (mem_product.mp (mem_product.mp hp).2).2).1
  rw [sum_eq_single_of_mem p.2.2.1 hm]
  · split_ifs <;> first | rfl | exfalso;tauto
  · intro d _ hd
    exact if_neg (fun e => hd e.2.symm)
end Scene
end MX60
