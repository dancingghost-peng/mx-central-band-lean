import Actual87
import Guard87
import Norm87
import Grid71
open Finset Filter
noncomputable section
namespace MX87
open MX MX19 MX48 MX66 MX66G MX66J MX19.Estimate.Spec
open MX87B (Picks binM slice layerCost)
open MX87T (Rect87 oneLegs onePart)
open MX83 (jBase kBase jAxis)
open MX77 (m0)
open MX71 (oneBox edge)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000
variable {H W X q d t : ℕ} {e : Ax} {l : Picks} {hw : 0<W} {κ : Key}

def outer87 (H X W : ℕ) (e : Ax) (l : Picks) (κ : Key) :=
  (binM H e l).filter fun m => m.Coprime X ∧ digit W (m0 e) m = κ.2.1.1
def lo87 (H W : ℕ) (e : Ax) (l : Picks) (κ : Key) : Rect87 :=
  ⟨0,edge W (jBase e) κ.2.1.2,
    (slice H e false l).filter fun k => digit W (kBase e false) k = κ.2.2.1⟩
def hi87 (W : ℕ) (e : Ax) (κ : Key) : Rect87 :=
  ⟨2*kBase e false,edge W (jBase e) (κ.2.1.2+1),∅⟩
def legs87 (H X W : ℕ) (e : Ax) (l : Picks) (κ : Key) :=
  oneLegs H X (alt e) (lo87 H W e l κ) (hi87 W e κ)

theorem outer_span {m : ℕ} (h : m ∈ outer87 H X W e l κ) :
    (oneBox (alt e)).m.n ≤ m ∧ m < 2*(oneBox (alt e)).m.n := by
  rw [(scales e).2.2]
  exact mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1

theorem leg_iff {k j v : ℕ} (h : 0 < W) :
    ((k,v),j) ∈ legs87 H X W e l κ ↔
      v=1 ∧ k ∈ slice H e false l ∧ digit W (kBase e false) k = κ.2.2.1 ∧
      k.Coprime X ∧ j ∈ jAxis H e ∧ digit W (jBase e) j = κ.2.1.2 ∧ j.Coprime X := by
  have eq : (low (alt e)).k = kBase e false := (scales e).2.1
  unfold legs87 oneLegs onePart
  rw [eq,(scales e).1,mem_product]
  have hj : j ∈ MX66G.core H X (jBase e) (lo87 H W e l κ).j (hi87 W e κ).j ↔
      j ∈ jAxis H e ∧ digit W (jBase e) j = κ.2.1.2 ∧ j.Coprime X := by
    rw [MX66G.core,mem_filter,MX71.tick h (MX87B.jp e)]
    rfl
  rw [hj]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨u,hu,hh⟩ := mem_image.mp ha
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    obtain ⟨hc,hl⟩ := mem_filter.mp hu
    exact ⟨rfl,(mem_filter.mp hl).1,(mem_filter.mp hl).2,(mem_filter.mp hc).2.2,hb⟩
  rintro ⟨rfl,hs,hd,hx,hj'⟩
  refine ⟨mem_image.mpr ⟨k,mem_filter.mpr ⟨?_,mem_filter.mpr ⟨hs,hd⟩⟩,rfl⟩,hj'⟩
  obtain ⟨hl,hr⟩ := MX87B.insideK false (mem_filter.mp hs).1
  have hu := (mem_filter.mp (mem_filter.mp hs).1).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hr⟩,(mem_filter.mp hu).2⟩,
    mem_Ico.mpr ⟨Nat.zero_le _,hr⟩,hx⟩

theorem cost_eq (hk : κ ∈ (MX87B.grid H X e false l hw).good (Labels.lower H) t)
    (hne : (MX87B.cell H X e false l hw κ).Nonempty) :
    signedRows (MX87B.cell H X e false l hw κ) X q t =
      -(1:ℝ)/4 * MX69.row (legs87 H X W e l κ) X q (outer87 H X W e l κ) (fun _ => 1) := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨sa,hz,_,_,_,hv⟩ := MX87B.cell_iff.mp ha
  rw [(MX87B.supp_iff.mp sa).2.2.2.1] at hv
  unfold signedRows MX69.row MX69.hits
  simp only [one_mul]
  rw [←sum_product',mul_sum]
  refine sum_bij (fun x _ => (x.u,((x.k,1),x.j))) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨sx,_,hu,hj,hk',_⟩ := MX87B.cell_iff.mp hx
    obtain ⟨hm,hp,hs,_,cm,cj,ck⟩ := MX87B.supp_iff.mp sx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hm,cm,hu⟩,(leg_iff hw).mpr ⟨rfl,hs,hk',ck,hp,hj,cj⟩⟩
  · intro x hx y hy h
    have u := (MX87B.supp_iff.mp (MX87B.cell_iff.mp hx).1).2.2.2.1
    have v := (MX87B.supp_iff.mp (MX87B.cell_iff.mp hy).1).2.2.2.1
    cases x;cases y;simp_all only [Prod.mk.injEq]
  · rintro ⟨m,⟨k,v⟩,j⟩ h
    obtain ⟨hm,hs⟩ := mem_product.mp h
    obtain ⟨hl,hx,hd⟩ := mem_filter.mp hm
    obtain ⟨rfl,hs,hk',ck,hp,hj,cj⟩ := (leg_iff hw).mp hs
    exact ⟨⟨m,j,k,1⟩,MX87B.cell_iff.mpr ⟨MX87B.supp_iff.mpr
      ⟨hl,hp,hs,rfl,hx,cj,ck⟩,hz,hd,hj,hk',hv⟩,rfl⟩
  · intro x hx
    obtain ⟨hl,hu⟩ := (mem_filter.mp hk).2 x hx
    rw [if_pos ⟨by omega,hu⟩]
    simp [MX66G.pn,MX66G.pk,Four.prod,(MX87B.supp_iff.mp (MX87B.cell_iff.mp hx).1).2.2.2.1]

def rate (H : ℕ) := (logScale H)^161 * MX55.size H 191 + 40*MX53.B^3*MX55.size H 18

theorem price87 (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX79.SW) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ} {e : Ax} {x : Four}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X B) → Point H x e → 13/100 ≤ MX48.slope x x.j →
    usable (width87 H x.prod B) (MX48.slope x x.j) (MX48.slope x x.k) →
    ∀ l : Picks, (∑ q ∈ band (moduli H X B) d, |layerCost H X t q e false l|) ≤ rate H := by
  filter_upwards [MX87R.box87 refs.weil ls sw B,MX87T.K1.whole_bound base arith refs ls
    (MX83.sw69 sw) B,MX49.small B,MX53.room53] with H hb ht' s a
  intro X t d e x hx hX ht hd p hj hg l
  obtain ⟨hv,prime,ha|ha⟩ := realize s a hd p hj hg
  · exact hb (y:=x) hx hX ht ⟨prime⟩ ha hv l
  have hw : 0 < MX50.width H := Nat.ceil_pos.mpr (pow_pos a.pos _)
  have hq : band (moduli H X B) d ⊆ Icc 1 H := by
    intro q h
    have h₁ := mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1
    exact mem_Icc.mpr ⟨by omega,h₁.2⟩
  apply MX87B.from_layer a hv.2 l hw hx hX ht hq
  intro κ hk
  have hp := a.pos
  have hh := ht' ha (fun _ h => (mem_filter.mp h).2.1) (moduli_gt H X B) hd hx hX
    (fun _ h => (mem_filter.mp h).2.2.1) (lo87 H (MX50.width H) e l κ) (hi87 (MX50.width H) e κ)
    (outer87 H X (MX50.width H) e l κ) (fun _ h => outer_span h)
  by_cases he : (MX87B.cell H X e false l hw κ).Nonempty
  · refine le_trans ?_ (hh.trans ?_)
    · apply sum_le_sum
      intro q h
      rw [cost_eq hk he,abs_mul]
      apply mul_le_of_le_one_left (abs_nonneg _)
      norm_num
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ a.oneL (by decide : 191 ≤ 200))
  · change MX87B.total (MX87B.cell H X e false l hw κ) _ _ _ ≤ _
    rw [not_nonempty_iff_eq_empty.mp he]
    simp [MX87B.total,signedRows]
    unfold MX55.size
    positivity
end MX87
#print axioms MX87.price87
