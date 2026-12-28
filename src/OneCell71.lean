import OneGrid71
import OneSum71
open Finset Filter
noncomputable section
namespace MX71
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ}
open MX19
open MX48 (tile low)
variable {W l a b m : ℕ} {hw : 0 < W} {κ : Key} {x : Four} {t : ℕ}
open MX48 (rough cut)
open MX53 (Room few rough_prod)
open MX54 (high_room tlarge)
open MX55 (fiber_three size short_bound width_le)
open MX50 (width Divs)
variable {Q : Finset ℕ}

namespace K1
def rect (H X : ℕ) (e : MX48.Ax) (a b : Four) :=
  prods H e a b ×ˢ (core H X (low e).k a.k b.k ×ˢ core H X (low e).j a.j b.j)
def tag (x : Four) : UV × UV := ((x.u,x.v),x.k,x.j)
def recov (y : UV × UV) : Four := ⟨y.1.1,y.2.2,y.2.1,y.1.2⟩

theorem gem (hκ : κ ∈ (grid H X e hw).keys) :
    x ∈ (grid H X e hw).cell κ ↔ tag x ∈ rect H X e (border e W κ 0) (border e W κ 1) := by
  have hz : 0 = κ.1 := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hκ
    rfl
  have hu : 0 < (low e).u := by dsimp [low,MX48.row];positivity
  have hj : 0 < (low e).j := by dsimp [low,MX48.row];positivity
  have hk : 0 < (low e).k := by dsimp [low,MX48.row];positivity
  have hv : 0 < (low e).v := by dsimp [low,MX48.row];positivity
  rw [Grid.cell,mem_filter]
  change (x ∈ body H X e ∧
    (0,(digit W (low e).u x.u,digit W (low e).j x.j),
      (digit W (low e).k x.k,digit W (low e).v x.v)) =
    (κ.1,(κ.2.1.1,κ.2.1.2),(κ.2.2.1,κ.2.2.2))) ↔ _
  simp only [body,mem_filter,MX48.tile,tile_mem,unit,Nat.coprime_mul_iff_left,
    Prod.mk.injEq,hz.symm,true_and, tick hw hu,tick hw hj,tick hw hk,tick hw hv,
    tag,rect,mem_product,prods]
  unfold seg MX66G.core
  simp only [mem_filter]
  simp only [border,Nat.add_zero]
  constructor
  · rintro ⟨⟨⟨⟨l,r⟩,k,j⟩,p,v⟩,⟨ul,uj⟩,uk,ur⟩
    exact ⟨⟨⟨l,ul⟩,⟨r,ur⟩⟩,⟨k,uk,p⟩,j,uj,v⟩
  · rintro ⟨⟨⟨l,ul⟩,⟨r,ur⟩⟩,⟨k,uk,p⟩,j,uj,v⟩
    exact ⟨⟨⟨⟨l,r⟩,k,j⟩,p,v⟩,⟨ul,uj⟩,uk,ur⟩

theorem rect_sum (H X q : ℕ) (e : MX48.Ax) (a b : Four) :
    (∑ y ∈ rect H X e a b, residue X q (pk y.2 * pk y.1)) = whole H X e a b q := by
  unfold whole MX69.row
  rw [←fold_pk]
  simp only [rect,sum_product,MX69.hits,oneLegs,onePart]
  apply sum_congr rfl
  intro p _
  rw [sum_image (by intro k _ l _ he; exact congrArg Prod.fst he)]
  simp only [pn,pk,mul_one]
  rfl

theorem cell_eq (hκ : κ ∈ (grid H X e hw).keys) (q : ℕ) :
    let a := border e W κ 0
    let b := border e W κ 1
    (∑ x ∈ (grid H X e hw).cell κ, residue X q x.prod) = whole H X e a b q := by
  intro a b
  rw [←rect_sum]
  apply sum_bij' (fun x _ => tag x) (fun y _ => recov y)
    (fun _ h => (gem hκ).mp h) (fun y h => (gem hκ).mpr h)
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact fun _ _ => rfl

theorem good_eq (hκ : κ ∈ (grid H X e hw).good (Labels.lower H) t) (q : ℕ) :
    let a := border e W κ 0
    let b := border e W κ 1
    signedRows ((grid H X e hw).cell κ) X q t =
      -(1:ℝ)/4 * whole H X e a b q := by
  intro a b
  obtain ⟨ha,hb⟩ := mem_filter.mp hκ
  have h := cell_eq ha q
  dsimp only at h
  unfold a b
  rw [←h,mul_sum,signedRows]
  refine sum_congr rfl fun x hx => ?_
  have hc := hb x hx
  exact if_pos ⟨by omega,hc.2⟩

theorem good_sum (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Single H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q)
    {W : ℕ} {hw : 0 < W} {t : ℕ} {κ : Key}, κ ∈ (grid H X e hw).good (Labels.lower H) t →
      (∑ q ∈ MX48.band Q d, |signedRows ((grid H X e hw).cell κ) X q t|) ≤
        MX55.size H 200 := by
  filter_upwards [whole_bound base arith refs ls sw B] with H h
  intro e Q d X w hm hq hb hx hu hX W hw t κ hk
  let a := border e W κ 0
  let b := border e W κ 1
  have ha := h w hm hq hb hx hu hX a b
  apply le_trans _ ha
  apply sum_le_sum
  intro q _
  have he := good_eq hk q
  dsimp only at he
  rw [he,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
end K1
end MX71
