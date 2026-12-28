import Tape68
section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

namespace Scene
variable (s : Scene) {H : ℕ} {Q K f z : ℝ}

theorem lengthsP68 (a : s.Check H Q K f z) (i : s.I) (sp : SpectraP68 H (s.selected i)) :
    Lengths H Q K f z (s.selected i) := by
  let v := s.selected i
  have hh := a.hh
  have ht := a.big
  have hg : 0 < (v.g:ℝ) := by exact_mod_cast v.hg
  have hp : 0 < (v.P:ℝ) := by exact_mod_cast v.hp
  have hv : 1 ≤ (v.V:ℝ) := by exact_mod_cast v.hV
  have hy := v.hb
  have hz : 0 < (H:ℝ)^z := by positivity
  let J := (H:ℝ)^z
  obtain ⟨h₁,h₂,hc,_⟩ := s.pool_size i
  have he := s.live_props i
  obtain ⟨hl,hu⟩ := a.short _ h₁
  obtain ⟨hr,hw⟩ := a.short _ h₂
  change J ≤ (v.J₁:ℝ) at hl
  change (v.J₁:ℝ) ≤ 2*J at hu
  change J ≤ (v.J₂:ℝ) at hr
  change (v.J₂:ℝ) ≤ 2*J at hw
  have hj : (v.P:ℝ)*v.g=v.J₁*(v.J₂:ℝ) := by rw [v.first,v.j₂];push_cast;ring
  have hm : (v.C:ℝ)*v.g ≤ s.K.n*(2*J)*(2*J) := by
    rw [v.vol]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (s.K.n:ℝ)))
      hw (by positivity) (by positivity)
  have hD : v.Z*v.g ≤ 4*v.e*J*v.U := by
    apply (mul_le_mul_of_nonneg_right (v.heightZ he.1) hg.le).trans
    have hd : v.topD*v.g=((v.c:ℝ)*v.J₂+v.e*v.J₁)*v.U := by
      rw [Lane.topD,Lane.a,v.j₁,v.j₂];push_cast;ring
    rw [hd]
    have ho : (v.c:ℝ) ≤ v.e := by exact_mod_cast he.2.1
    apply le_trans (b:=((v.e:ℝ)*(2*J)+v.e*(2*J))*v.U)
    · gcongr
    · exact le_of_eq (by ring)
  have he' : v.e ∈ s.C := (s.valid (mem_sigma.mp i.val.property).1).he
  refine ⟨a.hu,sp.aux.trans (sp.cost.trans (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hh) (by unfold eps;norm_num))),v.y_le.trans a.q,a.k,?_,hl,?_,a.sq,
    ?_,?_,?_,?_,a.u,a.kmax⟩
  · exact hm.trans ((le_of_eq (by ring :
      (s.K.n:ℝ)*(2*J)*(2*J)=4*s.K.n*J^2)).trans
      (mul_le_mul_of_nonneg_right a.mult (sq_nonneg J)))
  · apply le_trans (b:=(v.J₁:ℝ))
    · exact_mod_cast Nat.le_of_dvd (by have := v.large₁;omega : 0 < v.J₁)
        (show v.g ∣ v.J₁ from ⟨v.j,by rw [mul_comm];exact v.j₁⟩)
    exact hu.trans (mul_le_mul_of_nonneg_right ht hz.le)
  · change v.Z ≤ T H*(v.U*J/v.g)
    rw [←mul_div_assoc,le_div_iff₀ hg]
    apply hD.trans
    rw [mul_assoc (4*(v.e:ℝ)),mul_comm J]
    exact mul_le_mul_of_nonneg_right (a.aux _ he') (by positivity)
  · apply le_trans _ (a.thin _ he')
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ hp hz]
    apply le_of_mul_le_mul_right _ hg
    have h₀ : J*J ≤ (v.P:ℝ)*v.g := by rw [hj];gcongr
    calc
      _ = v.Z*v.g*J := by ring
      _ ≤ 4*v.e*J*v.U*J := mul_le_mul_of_nonneg_right hD hz.le
      _ = 4*v.e*v.U*(J*J) := by ring
      _ ≤ 4*v.e*v.U*((v.P:ℝ)*v.g) := mul_le_mul_of_nonneg_left h₀ (by positivity)
      _ = _ := by change 4*v.e*v.U*((v.P:ℝ)*v.g)=4*v.e*v.U*v.P*v.g;ring
  · have hX : (v.A:ℝ)*v.V=s.X := by exact_mod_cast s.commonX i.val
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hv).trans
      ((le_of_eq hX).trans (a.X.trans (mul_le_mul_of_nonneg_right ht (by positivity))))
  · change v.C*v.B*v.Y ≤ (T H)^3*H*(v.U*J/v.g)
    rw [←mul_div_assoc,le_div_iff₀ hg]
    have hd : v.C*v.B*v.Y*v.g = v.C*v.g*s.Q.n*v.c/v.V := by
      change v.C*v.B*((s.Q.n:ℝ)*v.c/(v.V*v.B))*v.g = _
      field_simp
    rw [hd]
    have := v.posC
    apply (div_le_self (by positivity : 0 ≤ v.C*v.g*s.Q.n*v.c) hv).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity :
      0 ≤ (s.Q.n:ℝ))) (by positivity : 0 ≤ (v.c:ℝ))).trans
    have h := mul_le_mul_of_nonneg_right (a.prod _ hc) hz.le
    change 4*(s.K.n:ℝ)*J*s.Q.n*v.c*J ≤ (T H)^3*H*v.U*J at h
    apply le_trans _ (h.trans _)
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)
end Scene

end MX66
end
end

section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

namespace Scene
variable (s : Scene) {H : ℕ} {Q K f z : ℝ}
theorem table_eqP68 (a : TapeP68 H Q K f z s.I) (he : a.s=s.selected) :
    a.sum=s.expanded := by
  rw [←s.live_eq,TapeP68.sum,Fintype.sum_sigma,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [←show a.s i=s.selected i by rw [he]]
  unfold Lane.total
  conv_rhs => rw [←sum_coe_sort]
  rfl
end Scene

end MX66
end
end

section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

namespace Scene
variable (s : Scene) {H : ℕ} {Q K f z : ℝ}

def assembleP68 (a : s.Check H Q K f z) (l : s.Counts H z) (b : (∀ i : s.I, SpectraP68 H (s.selected i)))
    (ha : Q*K=(H:ℝ)^(1+f-z)) (hr : Range59 f z) (hu : f ≤ 12/100)
    (hz : z ≤ 1) (hk : (H:ℝ)^(26/100:ℝ) ≤ K) : TapeP68 H Q K f z s.I where
  s := s.selected
  phys := s.physical a
  spec := b
  len := fun i => s.lengthsP68 a i (b i)
  hh := a.hh
  hp := a.hp
  hk := a.hk
  axis := ha
  room := hr
  upper := hu
  lower := hk
  zmax := hz
  tags := s.count l

theorem assembledP68 (a : s.Check H Q K f z) (l : s.Counts H z) (b : (∀ i : s.I, SpectraP68 H (s.selected i)))
    (ha : Q*K=(H:ℝ)^(1+f-z)) (hr : Range59 f z) (hu : f ≤ 12/100)
    (hz : z ≤ 1) (hk : (H:ℝ)^(26/100:ℝ) ≤ K) :
    (s.assembleP68 a l b ha hr hu hz hk).sum=s.expanded := s.table_eqP68 _ rfl

end Scene
theorem main60P68 :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop, ∀ {Q K f z : ℝ} (s : Scene),
      s.Check H Q K f z → s.Counts H z → (∀ i : s.I, SpectraP68 H (s.selected i)) →
      Q*K=(H:ℝ)^(1+f-z) → Range59 f z → f ≤ 12/100 → z ≤ 1 →
      (H:ℝ)^(26/100:ℝ) ≤ K →
      ‖s.expanded‖ ≤ C*(H:ℝ)^(-save)*reference Q K ((H:ℝ)^z) + D/(H:ℝ)^32 := by
  obtain ⟨C,D,hc,hd,h⟩ := tape_boundP68
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [h] with H hh
  intro Q K f z s a l b ha hr hu hz hk
  rw [←s.assembledP68 a l b ha hr hu hz hk]
  exact hh _

end MX66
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

open Real MeasureTheory FourierTransform
theorem row63P68 {s₀ : Seeds32} (ref68 : References42) (ready68 : Ready42 s₀) :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {i : Shape} {d X R : ℕ} {C : Finset ℕ} (f : Frame H i d) (ax : Short i X) (hx : H ≤ X) (_ : X < 2*H) (a : Aux H i d R X C)
        (_ : FloorOK H i) (_ : R ≤ i.j) (_ : ∀ c ∈ C, (c:ℝ) ≤ speed H),
      let s := scene f ax hx R C a.prime
      ‖s.expanded‖ ≤ C₀*(H:ℝ)^(-save)*reference (nomQ H)
        (nomK H (expoF f) (expoZ H i)) ((H:ℝ)^(expoZ H i)) + D/(H:ℝ)^32 := by
  obtain ⟨C₀,D,hc',hd,h⟩ := main60P68
  refine ⟨C₀,D,hc',hd,?_⟩
  filter_upwards [h,slow,MX68.onAux ref68 ready68] with H h slowH supply
  intro i d X R C f ax hx hu a hg hR hc s
  obtain ⟨ha,hs,hr'⟩ := data63 f slowH ax hx hu a hR hc
  have checks := MX67S.checks67 f slowH.large ax hx hu a hg ha
  have paid : MX68.Paid H s := supply f ax hx hu a hg hR hc
  let o (i : s.I) : SpectraP68 H (s.selected i) :=
    ⟨MX67S.localSize s checks (MX67S.numbers s ha) i, paid i⟩
  obtain ⟨hr,hup,hz,hk⟩ := margin63 f
  exact h s checks
    (s.makeCounts ha hs hr') o (nominal (by have := f.big;omega)) hr hup hz hk


theorem full63P68 {s₀ : Seeds32} (ref68 : References42) (ready68 : Ready42 s₀) :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {i : Shape} {d X L : ℕ} (f : Frame H i d) (ax : Short i X)
        (hx : H ≤ X) (_ : X < 2*H) (_ : FloorOK H i) (_ : 0 < L)
        (hl : 2*(L:ℝ) ≤ speed H),
      let s := scene f ax hx (rad63 H i d L) (bandPrimes X L) (prime63 f hl X)
      ‖s.complete‖ ≤ C₀*(H:ℝ)^(-(1/5000:ℝ))*reference (nomQ H)
        (nomK H (expoF f) (expoZ H i)) (i.j) + D/(H:ℝ)^31 := by
  obtain ⟨C₀,D,hc,hd,h⟩ := row63P68 ref68 ready68
  refine ⟨2*C₀,2*D,by positivity,by positivity,?_⟩
  filter_upwards [h,slow] with H h h'
  intro i d X L f ax hx hu hg hp hl s
  have a := aux63 f h' hl X
  have he : (s.C.card:ℝ) ≤ speed H := by
    have ha : s.C ⊆ Icc 1 (2*L) := fun c hc => mem_Icc.mpr
      ⟨(a.prime c hc).1.pos,(mem_Icc.mp (mem_filter.mp hc).1).2⟩
    exact (Nat.cast_le.mpr (card_le_card ha)).trans (by simpa using hl)
  rw [←row_jD f]
  apply le_trans _ (reduce_price h' hc hd (by unfold reference nomQ nomK;positivity) he)
  refine s.combine ?_ ?_
  · rw [←s.square_eq]
    exact h f ax hx hu a hg (rad63_le f hp) (band_size hl)
  intro c hmem
  rw [←(s.single hmem).square_eq]
  exact h f ax hx hu (singleton63 a hmem) hg (rad63_le f hp)
    (by intro t ht;rw [mem_singleton.mp ht];exact band_size hl c hmem)


theorem all63P68 {s₀ : Seeds32} (ref68 : References42) (ready68 : Ready42 s₀) :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {i : Shape} {d X L : ℕ} (f : Frame H i d) (ax : Short i X)
        (hx : H ≤ X) (_ : X < 2*H) (_ : FloorOK H i) (_ : 0 < L)
        (hl : 2*(L:ℝ) ≤ speed H),
      let s := scene f ax hx (rad63 H i d L) (bandPrimes X L) (prime63 f hl X)
      s.second ≤ (2*s.R:ℝ)*s.S.card*per s L +
        (C₀*(H:ℝ)^(-(1/5000:ℝ))*reference (nomQ H)
        (nomK H (expoF f) (expoZ H i)) (i.j) + D/(H:ℝ)^31) := by
  obtain ⟨C₀,D,hc,hd,h⟩ := full63P68 ref68 ready68
  refine ⟨C₀,D,hc,hd,?_⟩
  filter_upwards [h] with H h
  intro i d X L f ax hx hu hg hp hl s
  have hs (j : ℕ) (hj : j ∈ s.S) : s.U < j := by
    have h1 : 2*freq H i d < i.j := f.first_info.2.2.2.2
    have h2 : i.j ≤ j := (ax.bounds j hj).1
    change freq H i d < j
    omega
  have hc' (c : ℕ) (hc : c ∈ s.C) : L ≤ c := (mem_Icc.mp (mem_filter.mp hc).1).1
  exact (positive61 hs hp hc').trans (add_le_add_right (h f ax hx hu hg hp hl) _)

theorem normalized63P68 {s₀ : Seeds32} (ref68 : References42) (ready68 : Ready42 s₀) :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {i : Shape} {d X L : ℕ} (f : Frame H i d) (ax : Short i X)
        (hx : H ≤ X) (_ : X < 2*H) (_ : FloorOK H i) (_ : 0 < L)
        (hl : 2*(L:ℝ) ≤ speed H),
      let s := scene f ax hx (rad63 H i d L) (bandPrimes X L) (prime63 f hl X)
      s.second ≤ 38400*MX66J.cap^2*((s.K.n:ℝ)/(L*(s.M.n:ℝ)))*target s L (i.j) +
        (C₀*(H:ℝ)^(-(1/5000:ℝ))*reference (nomQ H)
        (nomK H (expoF f) (expoZ H i)) (i.j) + D/(H:ℝ)^31) := by
  obtain ⟨C₀,D,hc,hd,h⟩ := all63P68 ref68 ready68
  refine ⟨C₀,D,hc,hd,?_⟩
  filter_upwards [h] with H h
  intro i d X L f ax hx hu hg hp hl s
  have hs : s.S.card ≤ 2*i.j := by
    have hh : s.S ⊆ Icc 1 (2*i.j) := fun j hj => mem_Icc.mpr
      ⟨(s.short j hj).1.pos,
        (ax.bounds j hj).2.le⟩
    exact (card_le_card hh).trans (by rw [Nat.card_Icc];omega)
  have ht : s.C.card ≤ 2*L := by
    have hh : s.C ⊆ Icc 1 (2*L) := fun j hj => mem_Icc.mpr
      ⟨(s.aux j hj).1.pos,(mem_Icc.mp (mem_filter.mp hj).1).2⟩
    exact (card_le_card hh).trans (by rw [Nat.card_Icc];omega)
  have hr : s.R * (L*s.Q.n) ≤ 32*(s.K.n*i.j) :=
    Nat.div_mul_le_self (32*(i.n).n) (L*(Qs d).n)
  exact (h f ax hx hu hg hp hl).trans (add_le_add_left (small hp hs ht hr) _)

end MX66G
end
end

section
open Finset
noncomputable section
namespace MX66P
open Filter MX MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A Real
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5200000

open MX66J MX18 MX59 MX66 MX58 MX66G
theorem normalized65P68 {s₀ : Seeds32} (ref68 : References42) (ready68 : Ready42 s₀) :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {i : Shape} {d X L : ℕ} {B : ℝ} {Q : Finset ℕ} (w : Packed H i)
        (sm : MX49.Small H B) (hm : ∀ q ∈ Q, Thin H B q)
        (hq : ∀ q ∈ Q, 1 < q) (hd : d ∈ bands Q) (a b : ℕ)
        (hx : H ≤ X) (_ : X < 2*H) (_ : 0 < L)
        (hl : 2*(L:ℝ) ≤ speed H),
      let f := w.frame sm hm hq hd
      let ax := actual f X a b
      let s := scene f ax hx (rad63 H i d L) (bandPrimes X L) (prime63 f hl X)
      s.second ≤ 38400*MX66J.cap^2*((s.K.n:ℝ)/(L*(s.M.n:ℝ)))*target s L (i.j) +
        (C₀*(H:ℝ)^(-(1/5000:ℝ))*reference (nomQ H)
        (nomK H (expoF f) (expoZ H i)) (i.j) + D/(H:ℝ)^31) := by
  obtain ⟨C,D,hc,hd,h⟩ := normalized63P68 ref68 ready68
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [h] with H h
  intro i d X L B Q w sm hm hq hn a b hx hu hp hl
  let f := w.frame sm hm hq hn
  exact h f (actual f X a b) hx hu w.physical.1 hp hl
end MX66P
end
end

