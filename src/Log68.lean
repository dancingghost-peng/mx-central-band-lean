import Close68
import Price66
import EndPNT45
import End47
section
open Finset
noncomputable section
namespace MX66G
open Filter MX66J MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A MX59 MX66 MX58
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

open Real
variable {H d X L : ℕ} {i : Shape}

theorem secondPriceP68 {s₀ : Seeds32} (ref68 : References42) (ready68 : Ready42 s₀) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {i : Shape} {d X L : ℕ} (f : Frame H i d) (ax : Short i X)
        (hx : H ≤ X) (_ : X < 2*H) (_ : FloorOK H i) (_ : i.k.n ≤ 4*i.m.n)
        (_ : 0 < L) (hl : 2*(L:ℝ) ≤ speed H),
      let s := scene f ax hx (rad63 H i d L) (bandPrimes X L) (prime63 f hl X)
      s.second ≤ factor63 A D * reference (Qs d).n i.k.n i.j := by
  obtain ⟨A,D,ha,hd,h⟩ := normalized63P68 ref68 ready68
  refine ⟨A,D,ha,hd,?_⟩
  filter_upwards [h] with H h
  intro i d X L f ax hx hu hg hkm hp hl s
  have hm := i.m.pos
  have hk := i.k.pos
  have hq := (Qs d).pos
  have hj := i.jp
  have hr : 1 ≤ reference (Qs d).n i.k.n i.j := by
    unfold reference
    exact_mod_cast (show 1 ≤ (Qs d).n*i.k.n*i.j^2 by
      exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h0 : 0 ≤ reference (Qs d).n i.k.n i.j := by linarith
  have hv : D/(H:ℝ)^31 ≤ D * reference (Qs d).n i.k.n i.j := by
    apply le_trans _ (le_mul_of_one_le_right hd hr)
    exact div_le_self hd (one_le_pow₀ f.h.le)
  have he : A*(H:ℝ)^(-(1/5000:ℝ))*reference (nomQ H)
      (nomK H (expoF f) (expoZ H i)) i.j ≤ A * reference (Qs d).n i.k.n i.j := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (physicalPrice f) ha
  apply (h f ax hx hu hg hp hl).trans
  unfold factor63
  rw [add_mul,add_mul,add_assoc]
  refine add_le_add ?_ (add_le_add he hv)
  change 38400*MX66J.cap^2*((i.k.n:ℝ)/(L*(i.m.n:ℝ)))*((L:ℝ)*(Qs d).n*i.k.n*i.j^2) ≤ _
  calc
    _ = 38400*MX66J.cap^2*((i.k.n:ℝ)/i.m.n)*reference (Qs d).n i.k.n i.j := by
      unfold reference; field_simp
    _ ≤ 38400*MX66J.cap^2*4*reference (Qs d).n i.k.n i.j := by
      have : (i.k.n:ℝ)/i.m.n ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hkm)
      gcongr
    _ = _ := by ring

end MX66G
end
end
section
open Finset
noncomputable section
namespace MX66G
open Filter MX66J MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A MX59 MX66 MX58
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

theorem product63P68 {s₀ : Seeds32} (ref68 : References42) (ready68 : Ready42 s₀) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X L : ℕ} (_ : Witness H e)
        (_hm : ∀ q ∈ Q, Thin H B q) (_hq : ∀ q ∈ Q, 1 < q) (_hd : d ∈ bands Q)
        (hx : H ≤ X) (_ : X < 2*H) (_ : 0 < L) (hl : 2*(L:ℝ) ≤ speed H)
        (a b : Four) (u : Bool),
      Nonempty (Frame H (box e u) d) ∧
      ∀ f : Frame H (box e u) d,
        let s := scene f (actual f X a.j b.j) hx (rad63 H (box e u) d L)
          (bandPrimes X L) (prime63 f hl X)
        (L:ℝ)*‖raw s (part H X e a b u)‖^2 ≤ D*(s.N.n:ℝ)^4 := by
  obtain ⟨A,D,ha,hd,h⟩ := secondPriceP68 ref68 ready68
  have hp : 0 ≤ MX53.B := zero_le_one.trans MX53.bp
  refine ⟨64*(MX53.B^3*factor63 A D),by unfold factor63;positivity,?_⟩
  filter_upwards [h,MX49.small B] with H h hs
  intro e Q d X L w hm hq hband hx hu hl' hl a b u
  refine ⟨w.make u hs hm hq hband,?_⟩
  intro f s
  have price := h f (actual f X a.j b.j) hx hu (w.physical u).1 (w.physical u).2.2 hl' hl
  have hsup : Support s (part H X e a b u) :=
    support f a.j b.j hx _ _ _ _ (fun p hp => ⟨(partOK a b u hp).1,(partOK a b u hp).2.1⟩)
  have hj : s.S.card*s.K.n ≤ s.N.n := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (coreSize ..)
  have he := transfer hsup (partSize ..) hj
  have hr : s.R*(L*s.Q.n) ≤ 32*s.N.n := Nat.div_mul_le_self _ _
  have hjp := (box e u).jp
  apply rate (K:=(s.K.n:ℝ)) (J:=((box e u).j:ℝ)) (Q:=(s.Q.n:ℝ)) (R:=(s.R:ℝ))
    (by positivity) (by positivity) (by unfold factor63;positivity)
    (by exact_mod_cast (show s.N.n = s.K.n*(box e u).j from rfl))
    (by exact_mod_cast hr) (by positivity)
  apply he.trans
  rw [mul_assoc (MX53.B^3)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left price (by positivity)) (by positivity)

end MX66G
end
end

open Finset Filter
noncomputable section
namespace MX66P
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX59 MX58 MX66 MX66G MX66J
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000


set_option maxRecDepth 30000 in
theorem logProduct68 (base : Foundations43) (arith : Arithmetic47) (ref68 : References42) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      let L := MX66.poly H 1200
      0 < L ∧ ∃ hl : 2*(L:ℝ) ≤ speed H,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Witness H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ bands Q)
        (hx : H ≤ X) (_ : X < 2*H) (a b : Four) (u : Bool),
      Nonempty (Frame H (box e u) d) ∧
      ∀ f : Frame H (box e u) d,
        let s := scene f (actual f X a.j b.j) hx (rad63 H (box e u) d L)
          (bandPrimes X L) (prime63 f hl X)
        (Real.log H)^600 * ‖raw s (part H X e a b u)‖ ≤ D*(s.N.n:ℝ)^2 := by
  let A := base.spectral.decomp.blocks
  let C := (arith.previous pnt44_unconditional).classical41 base.valence
  let T := (A.modes reg38).chain regular38 reg38 A.first40 (A.good41 C)
  obtain ⟨D,hd,h⟩ := product63P68 ref68 (A.ready42 T) B
  refine ⟨Real.sqrt (2*D),by positivity,?_⟩
  filter_upwards [h,poly_range 1200] with H h h'
  refine ⟨h'.1,h'.2,?_⟩
  intro e Q d X w hm hq hb hx hu a b u
  obtain ⟨hf,he⟩ := h w hm hq hb hx hu h'.1 h'.2 a b u
  exact ⟨hf,fun f => floorRate h'.1 hd (he f)⟩


end MX66P
