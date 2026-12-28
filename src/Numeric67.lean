import Projected67

-- Arithmetic parts of the size records of drafts 60 and 66, now independent of Raw.
open Finset Filter
noncomputable section
namespace MX67S
open MX59 MX49 MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58 MX66
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000
variable (s : Scene) {H : ℕ} {Q K f z : ℝ}

structure Numeric (H : ℕ) where
  L : ℝ
  η : ℝ
  one : 1 ≤ L
  cost : L ≤ (H:ℝ)^(eps/100)
  ep : 0 < η
  aux : ∀ i : s.I, ((s.selected i).B:ℝ) ≤ L
  dn : ∀ i : s.I, ∀ w ⊆ (s.selected i).mask,
    (((s.selected i).levelN w).divisors.card:ℝ) ≤ L
  da : ∀ i : s.I, ((s.selected i).A.divisors.card:ℝ) ≤ L
  dd : ∀ i : s.I, ∀ d ∈ (s.selected i).labels,
    (((s.selected i).A*d).divisors.card:ℝ) ≤ L
  ds : ∀ i : s.I, ∀ l ∈ Icc 1 ((s.selected i).cut H), (l.divisors.card:ℝ) ≤ L
  dz : ∀ i : s.I, (s.selected i).topD^η ≤ L
  df : ∀ i : s.I, ((s.selected i).cut H:ℝ)^η ≤ L

structure LocalSize (H : ℕ) (s : MX66.Lane) where
  L : ℝ
  η : ℝ
  one : 1 ≤ L
  cost : L ≤ (H:ℝ)^(eps/100)
  ep : 0 < η
  aux : (s.B:ℝ) ≤ L
  dn : ∀ w ⊆ s.mask, ((s.levelN w).divisors.card:ℝ) ≤ L
  da : (s.A.divisors.card:ℝ) ≤ L
  dd : ∀ d ∈ s.labels, ((s.A*d).divisors.card:ℝ) ≤ L
  ds : ∀ l ∈ Icc 1 (s.cut H), (l.divisors.card:ℝ) ≤ L
  dz : s.Z^η ≤ L
  df : (s.cut H:ℝ)^η ≤ L
  low : ((s.ξ (1/2))^2)⁻¹ ≤ (H:ℝ)^16
  high : 80*π*s.ξ (s.cut H) ≤ slack eps H

def numbers (a : s.Coarse H) : Numeric s H := by
  have hh := a.big.pos
  have hp : 1 ≤ speed H := by linarith [a.big.tiny]
  have hr : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have hd (n k : ℕ) (hk : k ≤ 16) (hn : n ≤ H^k) :
      (n.divisors.card:ℝ) ≤ speed H^16 :=
    (a.big.divisor n (hn.trans (Nat.pow_le_pow_right hh hk))).trans
      (le_self_pow₀ hp (by decide))
  refine ⟨speed H^16,dust,one_le_pow₀ hp,a.big.room (by decide),
    by unfold dust;norm_num,fun i => (s.limits a i).B.trans (pow_le_pow_right₀ hp (by decide)),
    ?_,fun i => hd _ 2 (by decide) (s.limits a i).A,?_,?_,?_,?_⟩
  · intro i w hw
    let v := s.selected i
    have e := s.limits a i
    have hb : v.B ≤ H := by exact_mod_cast e.B.trans (a.big.tiny_le (by decide))
    have hw' : factor w ∣ v.R := prod_primes_dvd v.R
      (fun _ hp => (prime_of_mask hw hp).1.prime)
      (fun _ hp => (prime_of_mask hw hp).2.1)
    apply hd _ 8 (by decide)
    exact (Nat.mul_le_mul hb (Nat.mul_le_mul
      ((Nat.le_of_dvd v.posR hw').trans e.R) e.P)).trans (by ring_nf;try exact le_rfl)
  · intro i d hd'
    let v := s.selected i
    have e := s.limits a i
    have htop : (d:ℝ) ≤ 2*v.topD := ((v.label_band.2 _ hd').2).trans
      (by gcongr;exact v.heightZ (s.live_props i).1)
    have ht : (d:ℝ) ≤ (H:ℝ)^6 := by
      rw [pow_succ']
      exact htop.trans (mul_le_mul (by linarith [a.big.large.big]) e.top
        (by unfold Lane.topD;positivity) (by positivity))
    apply hd _ 8 (by decide)
    exact (Nat.mul_le_mul e.A (show d ≤ H^6 by exact_mod_cast ht)).trans (by rw [←pow_add])
  · exact fun i l hl => hd _ 10 (by decide) ((mem_Icc.mp hl).2.trans (s.limits a i).F)
  · intro i
    exact Scene.dust_le (by unfold Lane.topD;positivity)
      ((s.limits a i).top.trans (pow_le_pow_right₀ hr (by decide)))
  · intro i
    exact Scene.dust_le (by positivity) (by exact_mod_cast
      ((s.limits a i).F.trans (Nat.pow_le_pow_right hh (by decide : 10 ≤ 16))))

def localSize (a : s.Check H Q K f z) (b : Numeric s H) (i : s.I) : LocalSize H (s.selected i) where
  L := b.L
  η := b.η
  one := b.one
  cost := b.cost
  ep := b.ep
  aux := b.aux i
  dn := b.dn i
  da := b.da i
  dd := b.dd i
  ds := b.ds i
  dz := (rpow_le_rpow (s.selected i).label_band.1.le
    ((s.selected i).heightZ (s.live_props i).1) b.ep.le).trans (b.dz i)
  df := b.df i
  low := (s.selected i).fit_bottom (a.bottom i)
  high := by
    let v := s.selected i
    have h := v.heightZ (s.live_props i).1
    have hw := (s.physical a i).width
    apply v.fit_top _ hw
    apply le_trans _ (a.topSpec i)
    have := v.posY
    have := v.posC
    have := v.hb
    have hW : 0 ≤ MX66.window H := by unfold MX66.window;positivity
    change 80*π*Real.sqrt ((v.A:ℝ)*v.Z*MX66.window H/(v.C*v.B*v.Y)) ≤
      80*π*Real.sqrt ((v.A:ℝ)*v.topD*MX66.window H/(v.C*v.B*v.Y))
    gcongr

end MX67S

open Finset
noncomputable section
namespace MX67S
open MX66G
open Filter MX66J MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A MX59 MX66 MX58
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

open Real MeasureTheory FourierTransform
variable {H d R X L : ℕ} {i : Shape} (f : Frame H i d) {C : Finset ℕ}
theorem checks67 (h : MX66.Large H) (ax : Short i X)
    (hx : H ≤ X) (hu : X < 2*H) (a : Aux H i d R X C) (hg : FloorOK H i) :
    let s := scene f ax hx R C a.prime
    s.Coarse H → s.Check H (nomQ H) (nomK H (expoF f) (expoZ H i)) (expoF f) (expoZ H i) := by
  intro s o
  have hp : 0 < H := by have := f.big;omega
  have hj : 0 < (H:ℝ)^expoZ H i := by positivity
  have hx' : (X:ℝ) ≤ 2*H := by exact_mod_cast hu.le
  have ha (u : s.I) :
      5*(s.selected u).C/(s.selected u).Y ≤ (H:ℝ)^5 ∧
      4*(s.selected u).C^2*(s.selected u).B ≤ (H:ℝ)^16 := by
    apply envelope _ h.big (show ((s.selected u).B:ℝ) ≤ H from (s.limits o u).B.trans (o.big.tiny_le (by decide)))
    · have hv : (s.selected u).V ≤ X := Nat.le_of_dvd s.xp (s.valid
        (mem_sigma.mp u.val.property).1).vd
      exact (Nat.cast_le.mpr hv).trans hx'
    obtain ⟨hl,hr,_,_⟩ := s.pool_size u
    exact c_maxD f rfl (ax.bounds _ hl).2.le
      (ax.bounds _ hr).2.le
  obtain ⟨hb,ht,hq,hk,hm,hy,hw',hs⟩ := base_ratesD f
  refine ⟨hp,by unfold nomQ;positivity,by unfold nomK;positivity,hb,hx',ht,hq,hk,
    span60D f h.big,hm,fun _ hj => axis63 f ax hj,hy,?_,a.step,
    f.first_info.1,hw',hs,pulse60D f,phase60D f h hg hu,h.drift,fun c hc => prod60D f c
    (a.span c hc),a.span,fun c hc => thin60D f c (a.span c hc),
    fun u => (ha u).1,fun u => (ha u).2,?_⟩
  · change ((i.k).n:ℝ)*(2*(H:ℝ)^expoZ H i)/(i.n).n ≤ 12
    have hn := (i.n).pos
    rw [div_le_iff₀ (by positivity),row_nD f]
    nlinarith [mul_pos (show (0:ℝ) < (i.k).n by exact_mod_cast (i.k).pos) hj]
  · intro u
    let v := s.selected u
    obtain ⟨hl,hr,hc,_⟩ := s.pool_size u
    have he : v.e ∈ C := (s.valid (mem_sigma.mp u.val.property).1).he
    have hX : (v.A:ℝ)*v.V=X := by exact_mod_cast (show v.A*v.V=X from s.commonX u.val)
    apply v.top_limit hj (axis63 f ax hl).1 (axis63 f ax hr).1 (a.same _ hc _ he) _ h.budget
    rw [hX]
    exact phase60D f h hg hu



end MX67S
