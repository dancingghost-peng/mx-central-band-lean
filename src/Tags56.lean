import Frame56
open Finset Filter
noncomputable section
namespace MX56
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
open Real


variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}

open MX55
variable {e : Ax} {x : Four} {t : ℕ}

def chosenW (H : ℕ) (e : Ax) : Prop :=
  ∃ perm, Good H (Encodable.encode (oriented e perm))
def picked (H : ℕ) := (activeTags H).filter (chosenW H)
def remaining (H : ℕ) := (activeTags H).filter fun e => ¬chosenW H e

theorem fixed_key (h : excluded H e) :
    dims H (Encodable.encode e) = e := by
  unfold excluded at h
  simp only [dims,MX48.σ,decode,chosen,dif_neg h]
  rfl

theorem outside_turn (h : excluded H e) (perm : Perm) :
    excluded H (oriented e perm) := by
  rintro ⟨ρ,x,hx,ht⟩
  have e' : oriented (oriented e perm) ρ = oriented e (perm.trans ρ) := rfl
  exact h ⟨perm.trans ρ,x,by rwa [←e'],ht⟩

theorem axes_tile (H : ℕ) (x : Four) (e : Ax) :
    x ∈ MX48.tile H e ↔ ∀ l, MX48.vec x l ∈ roughAxis H (2^(e l)) (2*2^(e l)) := by
  rw [MX48.tile,tile_mem]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩ l
    fin_cases l
    · exact a
    · exact d
    · exact c
    · exact b
  · intro g
    exact ⟨⟨g 0,g 3⟩,g 2,g 1⟩

theorem rotate (perm : Perm) (hx : x ∈ MX48.tile H e) :
    undo perm.symm x ∈ MX48.tile H (oriented e perm) := by
  apply (axes_tile ..).mpr
  intro l
  rw [undo,MX48.axes]
  exact (axes_tile ..).mp hx (perm.symm l)

theorem tile_turn (H X t q : ℕ) (e : Ax) (perm : Perm) :
    tileSum H X t q e = tileSum H X t q (oriented e perm) := by
  rw [raw_tile,raw_tile]
  apply sum_bij' (fun x _ => undo perm.symm x) (fun y _ => undo perm y)
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨rotate perm ha,by rwa [preserve]⟩
  · intro y hy
    obtain ⟨ha,hb⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨?_,by rwa [preserve]⟩
    have he : oriented (oriented e perm) perm.symm = e := by
      funext l
      simp [oriented]
    have hr := rotate perm.symm ha
    rwa [he,Equiv.symm_symm] at hr
  · exact fun x _ => invert perm x
  · exact fun y _ => invert perm.symm y
  · intro x _
    rw [preserve]

theorem tile_prefix (hw : 0 < W) (he : excluded H e) (ht : t ≤ H/2) (X q : ℕ) :
    prefixSum (modelError (R4 ((lab H (Encodable.encode e)).actual hw)) X q) t =
     -(1:ℝ)/4 * tileSum H X t q e := by
  rw [Grid.prefix_active (lo:=Labels.lower H) ((lab H (Encodable.encode e)).grid hw)
    _ rfl ht,raw_tile]
  have eq : ((lab H (Encodable.encode e)).grid hw).active (Labels.lower H) t = active55 H t e := by
    simp only [Grid.active,Labels.grid,Labels.rows,lab,singleton_biUnion,active55,MX48.tile,fixed_key he]
  rw [eq,signedRows,mul_sum]
  apply sum_congr rfl
  intro y hy
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hy
  exact if_pos ⟨by omega,h₂⟩

theorem picked_of_point (he : e ∈ activeTags H) (hx : x ∈ MX48.tile H e)
    (hl : Labels.lower H < x.prod) (ht : x.prod ≤ H/2)
    (hw : WBox (MX48.slope x x.u) (MX48.slope x x.j) (MX48.slope x x.k) (MX48.slope x x.v)) :
    e ∈ picked H := by
  have hu := (mem_filter.mp (mem_filter.mp he).1).2
  refine mem_filter.mpr ⟨he,Equiv.refl _,?_⟩
  change Good H (Encodable.encode e)
  exact ⟨x,by rwa [fixed_key hu],hl,ht,hw⟩

theorem w_real : ∀ᶠ H : ℕ in atTop, ∃ x : Four, targets H x ∧
    MX48.key x ∈ picked H ∧ ∀ y ∈ MX48.tile H (MX48.key x), isW y := by
  filter_upwards [MX55.occurs] with H h
  obtain ⟨x,hx,hm,hl,ht,he,ha⟩ := h
  have hxt : x ∈ MX48.tile H (MX48.key x) := by
    apply (axes_tile ..).mpr
    intro l
    have hu : Rough (MX48.cut H) (MX48.vec x l) := by
      obtain ⟨_,a,b,c,d⟩ := mem_full.mp hm
      fin_cases l
      · exact a
      · exact b
      · exact c
      · exact d
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by have := hu.1;omega),
      by change MX48.vec x l < 2*2^Nat.log 2 (MX48.vec x l);rw [←pow_succ']
         exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩,hu⟩
  obtain ⟨h1,h2,h3,h4,_,_,_,_,_,_,_,hw,_⟩ := ha x hxt
  exact ⟨x,hx,picked_of_point he hxt hl ht
    ⟨(slopes (by omega) hxt).1,by linarith,h2.le,h3.le,h4.le,hw⟩,ha⟩

end MX56
