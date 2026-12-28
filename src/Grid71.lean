import Box71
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
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ} {t z : UVJ}
open MX19
open MX48 (tile low)
variable {W l a b m r : ℕ} {hw : 0 < W} {κ : Key} {x : Four}

def unit (X : ℕ) (x : Four) := (x.u*x.v*x.j).Coprime X

def body (H X : ℕ) (e : MX48.Ax) := (tile H e).filter (unit X)

def grid (H X : ℕ) (e : MX48.Ax) (hw : 0 < W) : Grid where
  all := body H X e
  labels := {0}
  label := fun _ => 0
  base := fun _ => low e
  W := W
  hw := hw
  member := fun _ _ => mem_singleton_self _
  span := by
    intro x hx
    obtain ⟨⟨hu,hv⟩,hk,hj⟩ := tile_mem.mp (mem_filter.mp hx).1
    exact ⟨Labels.axis_span hu ⟨by dsimp [low,MX48.row]; positivity,le_rfl⟩,
      Labels.axis_span hj ⟨by dsimp [low,MX48.row]; positivity,le_rfl⟩,
      Labels.axis_span hk ⟨by dsimp [low,MX48.row]; positivity,le_rfl⟩,
      Labels.axis_span hv ⟨by dsimp [low,MX48.row]; positivity,le_rfl⟩⟩

def edge (W l a : ℕ) := (a*l+W-1)/W

theorem tick (hw : 0 < W) (hl : 0 < l) :
    digit W l m = a ↔ m ∈ Ico (edge W l a) (edge W l (a+1)) := by
  have h (k : ℕ) : edge W l k ≤ m ↔ k ≤ digit W l m := by
    rw [edge,digit,Nat.le_div_iff_mul_le hl,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hw,
      Nat.succ_mul,mul_comm m W]
    omega
  rw [mem_Ico,h,←not_le,h]
  omega

def border (e : MX48.Ax) (W : ℕ) (κ : Key) (δ : ℕ) : Four :=
  ⟨edge W (low e).u (κ.2.1.1+δ),edge W (low e).j (κ.2.1.2+δ),
   edge W (low e).k (κ.2.2.1+δ),edge W (low e).v (κ.2.2.2+δ)⟩

def outer (H : ℕ) (e : MX48.Ax) (a b : Four) :=
  (roughAxis H (low e).k (2*(low e).k)).filter fun m => m ∈ Ico a.k b.k

def rect (H X : ℕ) (e : MX48.Ax) (a b : Four) :=
  outer H e a b ×ˢ (pairs H X e a b ×ˢ core H X (low e).j a.j b.j)

def tag (x : Four) : ℕ × UVJ := (x.k, (x.u,x.v), x.j)
def recov (y : ℕ × UVJ) : Four := ⟨y.2.1.1,y.2.2,y.1,y.2.1.2⟩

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
    tag,rect,mem_product,pairs]
  unfold outer MX66G.core
  simp only [mem_filter]
  simp only [border,Nat.add_zero]
  constructor
  · rintro ⟨⟨⟨⟨l,r⟩,k,j⟩,⟨p,q⟩,v⟩,⟨ul,uj⟩,uk,ur⟩
    exact ⟨⟨k,uk⟩,⟨⟨l,ul,p⟩,⟨r,ur,q⟩⟩,j,uj,v⟩
  · rintro ⟨⟨k,uk⟩,⟨⟨l,ul,p⟩,⟨r,ur,q⟩⟩,j,uj,v⟩
    exact ⟨⟨⟨⟨l,r⟩,k,j⟩,⟨p,q⟩,v⟩,⟨ul,uj⟩,uk,ur⟩
end MX71
