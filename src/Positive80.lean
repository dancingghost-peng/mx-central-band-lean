import Exit80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

variable {k : ℕ}
def tile (H X N b : ℕ) (F : Kernel) (x : ℕ × ℕ) :=
  if (x.1.gcd x.2:ℝ) ≤ gate H then MX79.restrict X N b x.1 x.2 (F x.1 x.2) else 0
def second (H X N b : ℕ) (Q : Finset ℕ) (F : Kernel) :=
  ∑ x ∈ Q ×ˢ Q, tile H X N b F x ^ 2

theorem second_pos (H X N b : ℕ) (Q : Finset ℕ) (F : Kernel) :
    0 ≤ second H X N b Q F := sum_nonneg fun _ _ => sq_nonneg _

theorem second_cs (H X N b : ℕ) (F : Kernel) (hc : ∀ q ∈ Q, |c q| ≤ 1) :
    grid H X N b Q c F ^2 ≤ (Q.card:ℝ)^2 * second H X N b Q F := by
  let a := fun x : ℕ × ℕ => c x.1*c x.2
  have he : grid H X N b Q c F =
      ∑ x ∈ Q ×ˢ Q, a x * tile H X N b F x := by
    rw [grid,sum_product]
    refine sum_congr rfl (fun q _ => sum_congr rfl (fun d _ => ?_))
    simp [a,tile]
  have ha : ∑ x ∈ Q ×ˢ Q, a x ^2 ≤ (Q.card:ℝ)^2 := by
    apply le_trans (b:=∑ _x ∈ Q ×ˢ Q, (1:ℝ))
    · apply sum_le_sum
      intro x hx
      obtain ⟨hl,hr⟩ := mem_product.mp hx
      unfold a
      rw [←sq_abs,abs_mul]
      exact pow_le_one₀ (by positivity)
        (mul_le_one₀ (hc _ hl) (abs_nonneg _) (hc _ hr))
    simp [sq]
  rw [he]
  exact (sum_mul_sq_le_sq_mul_sq _ a (tile H X N b F)).trans
    (mul_le_mul_of_nonneg_right ha (second_pos H X N b Q F))

theorem second_obstruction (B : ℝ) (sw : SW) (hk : 4≤k) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f, ∃ hm : 0<M, ∃ S ∈ (PrimeBand N b).powerset,
        Chart H X t M N b Q f ∧ Strict H M N B k Q ∧
        ((H:ℝ)*N/logScale H^(313:ℝ))^2 <
          16*((H:ℝ)*V H B^2 * second H X N b Q (mask S (sideKernel H X M N B k hm))) := by
  filter_upwards [red_obstruction B sw hk,stages B] with H he h
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,hm,S,hS,w,hv,ha⟩ := he hx hu hq ht hd
  refine ⟨M,N,b,f,hm,S,hS,w,hv,?_⟩
  have hl := h.room.pos
  apply lt_of_lt_of_le (pow_lt_pow_left₀ ha (by positivity) (by decide : 2 ≠ 0))
  rw [mul_pow,show (4:ℝ)^2=16 by norm_num]
  exact mul_le_mul_of_nonneg_left
    ((second_cs H X N b _ (fun q _ => sign_unit X t (PrimeBand N b) f q)).trans
      (mul_le_mul_of_nonneg_right (countV h hq) (second_pos ..))) (by norm_num)

end MX80

