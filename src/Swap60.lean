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
def turnSeed (p : Seed) : Seed := (p.1,p.2.1.swap,p.2.2.swap)
theorem turn_back (p : Seed) : turnSeed (turnSeed p)=p := rfl
theorem turnP (p : Seed) : (bare (turnSeed p)).P=(bare p).P := Nat.lcm_comm ..
namespace Scene
variable (s : Scene) (p : Seed)

theorem turn_mem (hp : p ∈ s.seeds) : turnSeed p ∈ s.seeds := by
  simp only [seeds,turnSeed,Prod.swap,mem_product] at hp ⊢
  tauto

theorem turn_support {x : ℤ × ℤ} (hx : x ∈ s.support (bare p)) :
    x.swap ∈ s.support (bare (turnSeed p)) := by
  obtain ⟨hm,hn⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hm).symm,?_⟩
  have he : (bare (turnSeed p)).diff x.swap = - (bare p).diff x := by
    by_cases h : p.2.1.1 = p.2.1.2
    · simp [Tuple.diff,Tuple.l₀,Tuple.j₀,bare,turnSeed,marked,h]
    · simp [Tuple.diff,Tuple.l₀,Tuple.j₀,bare,turnSeed,marked,h,Ne.symm h]
  rw [he]
  exact neg_ne_zero.mpr hn

theorem turn_body (x : ℤ × ℤ) (k : ℕ) (n : ℤ) :
    s.body (bare (turnSeed p)) x.swap k n = star (s.body (bare p) x k n) := by
  rw [body,body]
  simp only [turnP]
  split
  · simp only [turnSeed,bare,marked,Prod.swap,star_mul,star_star,←opposite,neg_sub,
      show ∀ x : ℝ, star (x:ℂ)=(x:ℂ) from fun x => Complex.conj_ofReal x]
    ring
  · rw [star_zero]

theorem turn_direct : s.direct (turnSeed p) = star (s.direct p) := by
  have hk : s.baseK (turnSeed p)=s.baseK p := by
    apply Finset.ext;intro k
    rw [baseK,baseK,mem_filter,mem_filter]
    simp only [turnSeed,Prod.swap]
    tauto
  rw [direct,direct,star_sum,hk]
  symm
  refine sum_bij' (fun x _ => x.swap) (fun x _ => x.swap)
    (fun _ hx => s.turn_support p hx) (fun _ hx => s.turn_support (turnSeed p) hx)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro x _
  rw [star_sum]
  apply sum_congr rfl;intro k _
  rw [star_mul,star_sum,show star (s.K.val k:ℂ)=(s.K.val k:ℂ) from Complex.conj_ofReal _,mul_comm]
  congr 1
  apply sum_congr rfl;intro n _
  have ht : s.test (turnSeed p) k n ↔ s.test p k n := and_comm
  rw [s.turn_body]
  split_ifs <;> first | simp;done | exfalso;tauto
end Scene
end MX60
