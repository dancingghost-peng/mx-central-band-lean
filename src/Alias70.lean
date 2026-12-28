import Phase70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

def mods (s : Scene) := s.Q.span.filter (fun q => q.Coprime s.X)
def Gate (n k j c q : ℕ) : Prop :=
  n.Coprime q ∧ k*j ≠ n ∧ k*j%(c*q)=n%(c*q)
def Meets (n k j c q : ℕ) (r : ℤ) : Prop :=
  (n:ℤ)-(k:ℤ)*j = r*c*q

structure Context (s : Scene) (n k j c : ℕ) : Prop where
  cp : 0 < c
  convert : ∀ {q : ℕ} {r : ℤ}, r ≠ 0 → s.Q.n ≤ 2*q → Meets n k j c q r →
    r ∈ rt s ∧ (s.guard r k n j c ↔ (k*j).Coprime q ∧ q.Coprime s.X)

theorem extract (h : q ∈ mods s) : 1 < q ∧ s.Q.n ≤ 2*q ∧ q.Coprime s.X := by
  obtain ⟨hq,hx⟩ := mem_filter.mp h
  have := (mem_Icc.mp hq).1
  have := s.hQ
  exact ⟨by omega,by omega,hx⟩

theorem from_q (a : Context s n k j c) (hq : q ∈ mods s) (g : Gate n k j c q) :
    ∃ r ∈ rt s, Meets n k j c q r ∧ s.guard r k n j c := by
  obtain ⟨hn,ne,he⟩ := g
  have me : k*j ≡ n [MOD c*q] := he
  obtain ⟨r,h⟩ := Nat.modEq_iff_dvd.mp me
  have tr : Meets n k j c q r := by
    unfold Meets
    push_cast at h
    rw [h];ring
  have nr : r ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at h
    exact ne (Nat.cast_injective (R:=ℤ) (sub_eq_zero.mp h).symm)
  obtain ⟨_,hl,hx⟩ := extract hq
  obtain ⟨hr,hr'⟩ := a.convert nr hl tr
  exact ⟨r,hr,tr,hr'.mpr ⟨(me.of_dvd (dvd_mul_left q c)).gcd_eq.trans hn,hx⟩⟩

theorem visible {z : ℤ} (hv : s.Q.bump z ≠ 0) :
    ∃ q ∈ s.Q.span, z = (q:ℤ) := by
  have h1 : ¬(2*z ≤ (s.Q.n:ℤ)) := by
    intro h
    exact hv (s.Q.vanishes _ (.inl (by exact_mod_cast h)))
  have h2 : ¬(5*(s.Q.n:ℤ) < z) := by
    intro h
    exact hv (s.Q.vanishes _ (.inr (by exact_mod_cast h)))
  exact ⟨z.toNat,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩

theorem from_r (a : Context s n k j c) (hr : r ∈ rt s) {h : ℤ}
    (leg : s.leg r k n j c h ≠ 0) :
    ∃ q ∈ mods s, Meets n k j c q r ∧ Gate n k j c q := by
  have g : s.guard r k n j c := by
    by_contra e
    simp [Scene.leg,e] at leg
  have hg := g.2.2.2.2
  have hv : s.Q.bump (((n:ℤ)-(k:ℤ)*j)/(r*c):ℤ) ≠ 0 := by
    intro e
    simp only [Scene.leg,if_pos g,MX49.fQ,e,Complex.ofReal_zero,zero_mul,mul_zero,ne_eq,
      not_true_eq_false] at leg
  obtain ⟨q,hq,eq⟩ := visible hv
  have he : Meets n k j c q r := by
    unfold Meets
    rw [←eq,Int.mul_ediv_cancel' hg.1]
  have hx := hg.2
  rw [eq,Int.natAbs_natCast] at hx
  have hq' : q ∈ mods s := mem_filter.mpr ⟨hq,hx⟩
  obtain ⟨qp,hl,_⟩ := extract hq'
  have hr' := (mem_erase.mp hr).1
  have hj := ((a.convert hr' hl he).2.mp g).1
  have me : k*j ≡ n [MOD c*q] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨r,?_⟩
    push_cast
    rw [show (n:ℤ)-(k:ℤ)*j=r*c*q from he]
    ring
  refine ⟨q,hq',he,(me.of_dvd (dvd_mul_left q c)).gcd_eq.symm.trans hj,?_,me⟩
  intro e
  have cp := a.cp
  have nz : r*(c:ℤ)*q ≠ 0 := mul_ne_zero (mul_ne_zero hr' (by positivity)) (by positivity)
  apply nz
  unfold Meets at he
  rw [←he,←Nat.cast_mul,e,sub_self]
end MX70
