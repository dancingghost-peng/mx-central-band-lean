import OneFrame71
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
open MX48 (moduli bands band oriented Perm undo preserve invert)
open MX55 (active55 tileSum highTile activeTags)

open MX18 MX59 MX58 MX52A MX66P
def onePart (H X : ℕ) (e : MX48.Ax) (a b : Four) : Finset UV :=
   (core H X (low e).k a.k b.k).image fun k => (k,1)

theorem oneOK (a b : Four) {p : UV} (hp : p ∈ onePart H X e a b) :
    ((oneBox e).k.n ≤ pk p ∧ pk p < 2*(oneBox e).k.n) ∧
      rough (cut H) (pk p) ∧ (pk p).Coprime X := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
  simp only [pk,mul_one]
  exact ⟨(bounds hk).1,(bounds hk).2.2⟩

theorem oneSize (H X : ℕ) (e : MX48.Ax) (a b : Four) :
    (onePart H X e a b).card ≤ (oneBox e).k.n :=
  card_image_le.trans (coreSize ..)

def oneLegs (H X : ℕ) (e : MX48.Ax) (a b : Four) :=
   onePart H X e a b ×ˢ core H X (oneBox e).j a.j b.j

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
theorem oneSquared {s₀ : Seeds32} (ref68 : References42) (ready68 : Ready42 s₀) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X L : ℕ} (_ : Single H e)
        (_hm : ∀ q ∈ Q, Thin H B q) (_hq : ∀ q ∈ Q, 1 < q) (_hd : d ∈ bands Q)
        (hx : H ≤ X) (_ : X < 2*H) (_ : 0 < L) (hl : 2*(L:ℝ) ≤ speed H)
        (a b : Four),
      Nonempty (Frame H (oneBox e) d) ∧
      ∀ f : Frame H (oneBox e) d,
        let s := scene f (actual f X a.j b.j) hx (rad63 H (oneBox e) d L)
          (bandPrimes X L) (prime63 f hl X)
        (L:ℝ)*‖raw s (onePart H X e a b)‖^2 ≤ D*(s.N.n:ℝ)^4 := by
  obtain ⟨A,D,ha,hd,h⟩ := secondPriceP68 ref68 ready68
  have hp : 0 ≤ MX53.B := zero_le_one.trans MX53.bp
  refine ⟨64*(MX53.B^3*factor63 A D),by unfold factor63;positivity,?_⟩
  filter_upwards [h,MX49.small B] with H h hs
  intro e Q d X L w hm hq hband hx hu hl' hl a b
  refine ⟨w.make hs hm hq hband,?_⟩
  intro f s
  have price := h f (actual f X a.j b.j) hx hu w.physical.1 w.physical.2.2 hl' hl
  have hsup : Support s (onePart H X e a b) :=
    support f a.j b.j hx _ _ _ _ (fun p hp => ⟨(oneOK a b hp).1,(oneOK a b hp).2.1⟩)
  have hj : s.S.card*s.K.n ≤ s.N.n := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (coreSize ..)
  have he := transfer hsup (oneSize ..) hj
  have hr : s.R*(L*s.Q.n) ≤ 32*s.N.n := Nat.div_mul_le_self _ _
  have hjp := (oneBox e).jp
  apply rate (K:=(s.K.n:ℝ)) (J:=((oneBox e).j:ℝ)) (Q:=(s.Q.n:ℝ)) (R:=(s.R:ℝ))
    (by positivity) (by positivity) (by unfold factor63;positivity)
    (by exact_mod_cast (show s.N.n = s.K.n*(oneBox e).j from rfl))
    (by exact_mod_cast hr) (by positivity)
  apply he.trans
  rw [mul_assoc (MX53.B^3)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left price (by positivity)) (by positivity)


theorem logOne71 (base : Foundations43) (arith : Arithmetic47) (ref68 : References42) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      let L := MX66.poly H 1200
      0 < L ∧ ∃ hl : 2*(L:ℝ) ≤ speed H,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Single H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ bands Q)
        (hx : H ≤ X) (_ : X < 2*H) (a b : Four),
      Nonempty (Frame H (oneBox e) d) ∧
      ∀ f : Frame H (oneBox e) d,
        let s := scene f (actual f X a.j b.j) hx (rad63 H (oneBox e) d L)
          (bandPrimes X L) (prime63 f hl X)
        (Real.log H)^600 * ‖raw s (onePart H X e a b)‖ ≤ D*(s.N.n:ℝ)^2 := by
  let A := base.spectral.decomp.blocks
  let C := (arith.previous pnt44_unconditional).classical41 base.valence
  let T := (A.modes reg38).chain regular38 reg38 A.first40 (A.good41 C)
  obtain ⟨D,hd,h⟩ := oneSquared ref68 (A.ready42 T) B
  refine ⟨Real.sqrt (2*D),by positivity,?_⟩
  filter_upwards [h,poly_range 1200] with H h h'
  refine ⟨h'.1,h'.2,?_⟩
  intro e Q d X w hm hq hb hx hu a b
  obtain ⟨hf,he⟩ := h w hm hq hb hx hu h'.1 h'.2 a b
  exact ⟨hf,fun f => floorRate h'.1 hd (he f)⟩



end MX71
