import Shape24
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

open Family
variable {q P r X a b k M S₀ : ℕ} {D S : Finset ℕ} {Y Z κ : ℝ} {p : Test}
variable {f : NewLevel q} {B : MX18.Box q P r Y Z D S p}

def dg (f : NewLevel q) (B : MX18.Box q P r Y Z D S p) :=
  diagonalT f.T * B.W / floorT
def ng (f : NewLevel q) (B : MX18.Box q P r Y Z D S p) :=
  |32*((B.L:ℝ)+1)*B.U*tauMax B.N*testCost p p.dual f.C| / floorT

structure RawKeep (f : NewLevel q) (B : MX18.Box q P r Y Z D S p) (X : ℕ) (κ : ℝ) where
  G : ℝ
  W : ℝ
  L : ℕ
  V : ℕ
  prim : Primary f G W
  hx : 0 < X
  cp : P.Coprime X
  bits : X^2 < 2^L
  tau : ∀ l ∈ S, l.divisors.card ≤ V
  hs : ∀ l ∈ S, (l:ℝ) ≤ 2*Y
  xcap : pointCap X L G W ≤ κ
  diagonal : dg f B * B.U * V ≤ κ
  kernel : ng f B * (B.U:ℝ)^2 ≤ κ

theorem RawKeep.nonneg (u : RawKeep f B X κ) : 0 ≤ κ :=
  (pointCap_nn _ _ u.prim.g u.prim.w).trans u.xcap

theorem scaled_area (hy : 0 < Y) (hz : 0 < Z)
    (ha : (1:ℝ) ≤ a) (hb : 1 ≤ (b:ℝ)) (hk : 1 ≤ (k:ℝ)) (r P : ℕ) :
    (a:ℝ)*(((Y/a)^2+4*r*(Z/b/k)*(Y/a))/P) ≤ (Y^2+4*r*Z*Y)/P := by
  have h₀ : (0:ℝ) < a := by linarith
  have h₁ := div_le_self hy.le ha
  have h₂ : Z/b/k ≤ Z := (div_le_self (by positivity) hk).trans (div_le_self hz.le hb)
  rw [← mul_div_assoc, mul_add, sq (Y/_), ← mul_assoc, mul_div_cancel₀ _ h₀.ne',
    mul_left_comm (a:ℝ),mul_div_cancel₀ _ h₀.ne',sq Y]
  gcongr
def dataOf (B : MX18.Box q P r Y Z D S p) := (B.N,B.L,B.U,B.W)
theorem dataY {Y' : ℝ} (e : Y = Y') (h : MX18.Box q P r Y Z D S p = MX18.Box q P r Y' Z D S p)
    (b : MX18.Box q P r Y Z D S p) : dataOf (h.mp b) = dataOf b := by subst Y'; rfl
theorem dataS {S' : Finset ℕ} (e : S = S') (h : MX18.Box q P r Y Z D S p = MX18.Box q P r Y Z D S' p)
    (b : MX18.Box q P r Y Z D S p) : dataOf (h.mp b) = dataOf b := by subst S'; rfl

theorem RawKeep.one (u : RawKeep f B X κ)
    (hb : 0 < b) (ha : 0 < a) (hk : k ∈ Div q (smallX b X)) :
    Real.sqrt a * retainFee f B 1 X b a k ≤ κ * eight D X P r Y Z := by
  have hx := u.hx
  have hk' := Nat.pos_of_mem_divisors (mem_filter.mp hk).1
  let x := smallX b X/k
  let B' := subbox B hb hx ha hk'
  have data : dataOf B' = dataOf B := by
    unfold B' subbox dst
    dsimp only
    rw [dataY (div_one _),dataY (congrArg (fun z : ℝ => Y/a/z) (Nat.cast_one (R:=ℝ))),
      dataS (slice_one _)]
    rfl
  simp only [dataOf, Prod.mk.injEq] at data
  obtain ⟨hn',hl',hu',hw'⟩ := data
  have hu := x_piece hb hx hk
  have hp : 0 ≤ f.pointPrice x :=
    (sum_nonneg fun i hi => mul_nonneg (f.hw i hi) (sq_nonneg _)).trans (f.point hu.1)
  have hv : 0 ≤ move X P := zero_le_one.trans (move_ge _ _)
  have hcap : f.pointPrice x ≤ κ * move X P :=
    (point_sum u.prim hu.1 (Nat.le_of_dvd hx hu.2) (Nat.zero_lt_of_lt B.large)
      B.dvd (u.cp.of_dvd_right hu.2) u.bits).trans (mul_le_mul_of_nonneg_right u.xcap hv)
  have hs (l : ℕ) (hl : l ∈ slice S a) : l.divisors.card ≤ u.V :=
    (divisors_le (dvd_mul_left _ _) (B.hs _ (slice_mem hl))).trans (u.tau _ (slice_mem hl))
  have hD : ((dst D b X k).card:ℝ) ≤ D.card := by
    exact_mod_cast (slice_card _ _).trans (slice_card _ _)
  have ht := floorT_pos
  have hg := diag_pos f.T
  have hd : 0 ≤ dg f B := by unfold dg; positivity
  have hn : 0 ≤ ng f B := by unfold ng; positivity
  have hy := B.pos.1
  have hz := B.pos.2.1
  have hi := (small_pos hb hx).1
  have eq₁ : f.firstFactor B' x 1 = Real.sqrt (f.pointPrice x * dg f B) := by
    unfold NewLevel.firstFactor dg
    rw [hw']
    congr 1
    ring
  let area := ((Y/a)^2 + 4*r*(Z/(smallB b X:ℝ)/k)*(Y/a))/P
  have eq₂ : f.secondFactor B' x = Real.sqrt (f.pointPrice x * ng f B * area) := by
    unfold NewLevel.secondFactor ng area
    rw [hl',hu',hn']
    change Real.sqrt (f.pointPrice x *
      |32*((B.L:ℝ)+1)*B.U*tauMax B.N*testCost p p.dual f.C / P| * _ / floorT) = _
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg P : (0:ℝ) ≤ P)]
    congr 1
    ring
  have ar : (a:ℝ)*area ≤ (Y^2+4*r*Z*Y)/P :=
    scaled_area hy hz (by exact_mod_cast ha) (by exact_mod_cast hi) (by exact_mod_cast hk') _ _
  rw [retainFee,dif_pos (show 0 < b ∧ 0 < X ∧ 0 < a ∧ 0 < k from ⟨hb,hx,ha,hk'⟩)]
  apply (mul_le_mul_of_nonneg_left (f.summed B' hu.1 1 hs) (Real.sqrt_nonneg _)).trans
  rw [eq₁,eq₂,hu',eight,mul_add,mul_add]
  exact add_le_add (sqrt_diag (by positivity) hp hd (by positivity) (by positivity) hv
    (by positivity) (by positivity) u.nonneg hcap u.diagonal hD
    (right_count hy.le ha (fun l hl => ⟨B.hs l hl,u.hs l hl⟩)))
    (sqrt_geom (by positivity) hp hn (by positivity) hv (by positivity)
      (by unfold area; positivity) u.nonneg hcap u.kernel hD ar)

theorem RawKeep.all (u : RawKeep f B X κ) (C : ℝ) (hS : 0 < S₀) (hM : M ∣ S₀) :
    invoice q M X (oldFee C S₀) (retainFee f B 1 X) ≤
      nOld M X * (C^2*(κ*eight D X P r Y Z)) := by
  have hv := eight_nn D X P r Y Z
  have hk := u.nonneg
  apply invoice_le u.hx (by positivity)
  intro b hb a ha k h
  have he : (b:ℝ) ≤ S₀ := by exact_mod_cast Nat.le_of_dvd hS ((Nat.mem_divisors.mp hb).1.trans hM)
  have hf : 1 ≤ (S₀:ℝ) := by exact_mod_cast hS
  have hh : Real.sqrt b ≤ (S₀:ℝ) := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  rw [old_pair hS,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (u.one (Nat.pos_of_mem_divisors hb)
    (Nat.pos_of_mem_divisors ha) h) (by positivity)).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by gcongr)) (by positivity))

end Estimate
end MX19
