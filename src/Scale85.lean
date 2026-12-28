import Frame85
open Finset Filter
noncomputable section
namespace MX85
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
open Real

open MX83 (kBase jBase kStart)
variable {H i d t X l W : ℕ} {e : Ax} {δ : Bool} {y : Four} {B : ℝ}
variable {hw : 0 < W} {κ : Key}

/-- The code is used only for scales. It does not give an old row with the same support. -/
def spec (e : Ax) (δ : Bool) : Ax :=
  ![0, e 0, (e 2 + e 1) + if δ then 1 else 0, e 3]
def code (e : Ax) (δ : Bool) : ℕ := Encodable.encode (spec e δ)

theorem dims_eq (H : ℕ) (e : Ax) (δ : Bool) : dims H (code e δ) = spec e δ := by
  have hn : ¬ ∃ pm, useful H (spec e δ) pm := by
    rintro ⟨pm,x,hx,_⟩
    obtain ⟨⟨hu,hv⟩,hk,hj⟩ := tile_mem.mp hx
    have hr (j : Fin 4) : MX48.vec x j ∈ roughAxis H (2^(oriented (spec e δ) pm j))
        (2*2^(oriented (spec e δ) pm j)) := by
      fin_cases j
      · exact hu
      · exact hj
      · exact hk
      · exact hv
    have ht := hr (pm 0)
    rw [oriented,Function.comp_apply,Equiv.symm_apply_apply] at ht
    change _ ∈ roughAxis H (2^0) (2*2^0) at ht
    have := (mem_Ico.mp (mem_filter.mp ht).1).2
    have := (mem_filter.mp ht).2.1
    omega
  rw [dims,MX48.σ,code,decode,chosen,dif_neg hn]
  rfl

structure Align (H i : ℕ) (e : Ax) (δ : Bool) : Prop where
  m : M H i = MX84.ms e
  k : K H i = MX84.ks e δ
  j : J H i = jBase e
  n : N H i = MX84.ns e δ

theorem align (H : ℕ) (e : Ax) (δ : Bool) : Align H (code e δ) e δ := by
  have hm : (M H (code e δ)).n = (MX84.ms e).n := by
    simp [M,sizes,dims_eq,MX48.low,MX48.row,spec,MX84.ms,MX77.m0]
  have hk : (K H (code e δ)).n = (MX84.ks e δ).n := by
    cases δ <;> simp [K,sizes,dims_eq,MX48.low,MX48.row,spec,MX84.ks,kBase,kStart,pow_add]
    ring
  have hj : J H (code e δ) = jBase e := by simp [J,sizes,dims_eq,MX48.low,MX48.row,spec,jBase]
  have ext {a b : MX48.Scale} (he : a.n = b.n) : a = b := by
    cases a;cases b;congr
  exact ⟨ext hm,ext hk,hj,ext (congrArg₂ (·*·) hk hj)⟩

namespace Align
variable (s : Align H i e δ)
include s
theorem frame85 (g : MX84.Geom84 H (e,δ) d) : Nonempty (Frame H i d) := by
  have a : MX83.Lengths H e δ d g.z g.b g.w := g.data
  refine ⟨⟨a.big,a.tiny,a.q,0,g.z,g.b,g.w,a.box,?_,?_,?_,?_,?_,?_,⟨?_,?_⟩⟩⟩
  · rw [s.j];exact a.Jl
  · rw [s.j];exact a.Jh
  · rw [s.k];exact a.Kl
  · rw [s.k];exact a.Kh
  · rw [s.m,zero_add]
    exact le_trans (by unfold ε;linarith : g.w-4*ε ≤ g.w-2*ε) a.Ml
  · rw [s.m,zero_add];exact a.Mh
  · rw [s.m];exact a.mq
  · rw [MX50.rate,s.n];exact a.rate

theorem axis85 (hy : MX83.Setup H t B e y) {j : ℕ}
    (hj : j ∈ shortAxis (MX84.cell H X e δ l hw κ)) : Axes H i X j := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  obtain ⟨_,hp,hx⟩ := MX84.live ha
  have hv : Inside (J H i) a.2 := by
    rw [s.j]; exact ⟨MX84.jp _,mem_Ico.mp (mem_filter.mp hp).1⟩
  exact ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2,hv,(hy.prime _ hp).squarefree,
    Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hx⟩

theorem price85 (d : ℕ) : MX53.nearCap H i d = MX84.price H e δ d := by
  rw [MX53.nearCap,MX50.rate,s.n];rfl

end Align
end MX85
