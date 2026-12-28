import Crest79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

open MX19
def Live (t M : ℕ) (f : ℕ → ℝ) := M ∈ Icc 1 t ∧ f M ≠ 0 ∧
    ∀ m ∈ Icc 1 t, f m ≠ 0 → m ≤ M

theorem anchor (t : ℕ) (f : ℕ → ℝ) (hn : ∃ m ∈ Icc 1 t, f m ≠ 0) :
    ∃ M, Live t M f := by
  let T := (Icc 1 t).filter fun m => f m ≠ 0
  have hs : T.Nonempty := by obtain ⟨m,hm,hh⟩ := hn;exact ⟨m,mem_filter.mpr ⟨hm,hh⟩⟩
  have hm := mem_filter.mp (max'_mem T hs)
  exact ⟨T.max' hs,hm.1,hm.2,fun m h ha => le_max' T m (mem_filter.mpr ⟨h,ha⟩)⟩

theorem where_live (hf : MX78.CoeffWindow H X t f P) (hl : Live t M f) :
    placed H t M P := by
  obtain ⟨hm,hn,ha⟩ := hl
  exact ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2,(hf.2 M hm hn).2⟩

theorem on_top (hr : MX53.Room H) (ht : t ≤ H/2) (hp : P.Nonempty)
    (hf : MX78.CoeffWindow H X t f P) (hl : Live t M f) :
    ∀ m ∈ Icc 1 t, f m ≠ 0 → m ≤ M ∧ win H M m = 1 := by
  intro m hm hh
  obtain ⟨p,hp⟩ := hp
  have ha := where_live hf hl
  exact ⟨hl.2.2 m hm hh,flat hr ha.1 (hl.2.2 m hm hh) ht ((hf.2 m hm hh).2 p hp).1
    (ha.2.2 p hp).2⟩

theorem actual_scale (h : MX53.Room H) (ht : t ≤ H/2) (hp : P.Nonempty)
    (ps : P ⊆ Icc N (2*N)) (hw : placed H t M P) :
    (H:ℝ)/(2*logScale H^20) < (M:ℝ)*N ∧ M*N ≤ H/2 := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨hi,hj⟩ := mem_Icc.mp (ps hp)
  obtain ⟨hl,hu⟩ := hw.2.2 p hp
  have he := h.pos
  have ht' : (H:ℝ)/(logScale H)^20 < ↑(M*(2*N)) :=
    (Nat.floor_lt (by positivity)).mp (hl.trans_le (Nat.mul_le_mul_left M hj))
  push_cast at ht'
  rw [div_lt_iff₀ (by positivity)] at ht' ⊢
  exact ⟨by linarith,(Nat.mul_le_mul_left M hi).trans (hu.trans ht)⟩

end MX79

