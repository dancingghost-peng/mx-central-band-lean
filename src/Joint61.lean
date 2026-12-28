import Weights61
open Finset
noncomputable section
namespace MX61
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A MX59 MX60
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 16000

variable {s : Scene} {r n : ℤ} {j l k c d : ℕ} {x : ℤ × ℤ}

def mult (c d : ℕ) := if c = d then 1 else d
theorem mpos (c : ℕ) (hd : d.Prime) : 0 < mult c d := by
  unfold mult;split
  · exact Nat.one_pos
  exact hd.pos

theorem part {a b : ℤ} (hc : c.Prime) (hd : d.Prime) (eq : c*a = (d:ℤ)*b) :
    (mult c d:ℤ) ∣ a := by
  unfold mult
  split
  · simp
  next h =>
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    have he := congrArg Int.natAbs eq
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
    exact (hd.dvd_mul.mp (show d ∣ c * a.natAbs by rw [he];exact dvd_mul_right ..)).resolve_left
      (fun hv => h ((Nat.prime_dvd_prime_iff_eq hd hc).mp hv).symm)

def zeros (s : Scene) (r : ℤ) (j l c d : ℕ) :=
   (MX49.plane s.U).filter (fun x => (bare (r,(j,l),(c,d))).diff x = 0)

theorem lock (hj : j ∈ s.S) (hl : l ∈ s.S) (hc : c ∈ s.C)
    (hu : s.U < j) (hx : x ∈ zeros s r j l c d) :
    j = l ∧ c*x.1 = (d:ℤ)*x.2 ∧ 0 < x.1.natAbs ∧ x.1.natAbs ≤ s.U := by
  obtain ⟨h,e⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_both.mp (mem_product.mp h).1
  have hjp := (s.short j hj).1
  have hlp := (s.short l hl).1
  have cpj := (s.aux c hc).2.2 j hj
  have hcp := (s.aux c hc).1.pos
  by_cases w : j = l
  · refine ⟨w,?_,ha,hb⟩
    simpa [bare,marked,Tuple.diff,Tuple.j₀,Tuple.l₀,w,sub_eq_zero] using e
  simp only [bare,marked,Tuple.diff,Tuple.j₀,Tuple.l₀,sub_eq_zero] at e
  change ((c * (if j=l then 1 else l):ℕ):ℤ)*x.1 = ((d*(if j=l then 1 else j):ℕ):ℤ)*x.2 at e
  rw [if_neg w, if_neg w] at e
  have he := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
  have hdl : j ∣ c*l*x.1.natAbs := by rw [he];exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  rcases hjp.dvd_mul.mp hdl with hz|hz
  · rcases hjp.dvd_mul.mp hz with hw|hw
    · exact False.elim ((not_le.mpr cpj) (Nat.le_of_dvd hcp hw))
    · exact False.elim (w ((Nat.prime_dvd_prime_iff_eq hjp hlp).mp hw))
  exact False.elim ((not_le.mpr (hb.trans_lt hu)) (Nat.le_of_dvd ha hz))

theorem scale_sum (hj : j ∈ s.S) (hc : c ∈ s.C) (hd : d ∈ s.C)
    (hu : s.U < j) (r : ℤ) :
    ∑ x ∈ zeros s r j j c d, wt (wid s) x.1.natAbs ≤ 2*(wid s / mult c d) := by
  let f (x : ℤ × ℤ) := x.1/(mult c d:ℤ)
  have hcp := (s.aux c hc).1
  have hdp := (s.aux d hd).1
  have hm := mpos c hdp
  have key (x) (hx : x ∈ zeros s r j j c d) : (mult c d:ℤ)*f x=x.1 :=
    Int.mul_ediv_cancel' (part hcp hdp (lock hj hj hc hu hx).2.1)
  have hi : Set.InjOn f (zeros s r j j c d) := by
    intro a ha b hb he
    have h₁ := (lock hj hj hc hu ha).2.1
    have h₂ := (lock hj hj hc hu hb).2.1
    have h₃ : a.1 = b.1 := by rw [←key a ha,←key b hb,he]
    exact Prod.ext h₃ (mul_left_cancel₀ (by exact_mod_cast hdp.ne_zero : (d:ℤ) ≠ 0)
      (h₁.symm.trans ((congrArg (fun t : ℤ => (c:ℤ)*t) h₃).trans h₂)))
  have hp := wp s
  have he (x) (hx : x ∈ zeros s r j j c d) : (mult c d)*(f x).natAbs = x.1.natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs (key x hx)
  have hr (x) (hx : x ∈ zeros s r j j c d) : f x ≠ 0 ∧ (f x).natAbs ≤ s.U := by
    have hh := (lock hj hj hc hu hx).2.2
    have hv := he x hx
    constructor
    · intro hz;rw [hz] at hv;simp at hv;omega
    · exact (Nat.le_mul_of_pos_left _ hm).trans (hv.le.trans hh.2)
  apply le_trans _ (weight_sum _ _ f hi hr (by positivity : 0 < wid s / mult c d))
  apply le_of_eq
  apply sum_congr rfl;intro x hx
  rw [←he x hx,Nat.cast_mul,wt,wt]
  field_simp

def quot (r : ℤ) (k j c : ℕ) (n : ℤ) := (n-(k:ℤ)*j)/(r*c)

theorem active {h : ℤ} (ha : s.leg r k n j c h ≠ 0) :
    r*c*quot r k j c n = n-(k:ℤ)*j ∧ 0 < quot r k j c n ∧ quot r k j c n ≤ (5:ℤ)*s.Q.n := by
  have hg : s.guard r k n j c := by
    by_contra hb;exact ha (by simp [Scene.leg,hb])
  have he : s.Q.bump ((quot r k j c n:ℤ):ℝ) ≠ 0 := by
    intro h0
    exact ha (by simp [Scene.leg, hg, fQ, show s.Q.bump (((n-k*(j:ℤ))/(r*c):ℤ):ℝ) = 0 from h0])
  obtain ⟨h₁,h₂⟩ := q_window _ _ he
  have hp : (0:ℝ) < s.Q.n := by exact_mod_cast s.Q.pos
  exact ⟨Int.mul_ediv_cancel' hg.2.2.2.2.1, by exact_mod_cast (by linarith : (0:ℝ) < quot r k j c n),
    by exact_mod_cast h₂⟩

theorem positions (hr : r ≠ 0) (hc : c ∈ s.C) (hd : d ∈ s.C) (k j : ℕ) (x : ℤ × ℤ) :
    let E := s.places.filter fun n => s.couple (r,(j,j),(c,d)) x k n ≠ 0
    (E.card:ℝ) ≤ 5*(s.Q.n:ℝ)/(mult c d:ℝ) := by
  intro E
  have hm := mpos c (s.aux d hd).1
  let f (n : ℤ) := quot r k j c n/(mult c d:ℤ)
  have good (n : ℤ) (hn : n ∈ E) :
      r*c*quot r k j c n = n-(k:ℤ)*j ∧
      (mult c d:ℤ)*f n = quot r k j c n ∧
      0 < quot r k j c n ∧ quot r k j c n ≤ (5:ℤ)*s.Q.n := by
    have hz := (mem_filter.mp hn).2
    have ha := active (show s.leg r k n j c x.1 ≠ 0 from fun e => hz (by simp [Scene.couple,e]))
    have hb := active (show s.leg r k n j d x.2 ≠ 0 from fun e => hz (by simp [Scene.couple,e]))
    have h := ha.1.trans hb.1.symm
    rw [mul_assoc,mul_assoc] at h
    exact ⟨ha.1,Int.mul_ediv_cancel' (part (s.aux c hc).1 (s.aux d hd).1 (mul_left_cancel₀ hr h)),ha.2⟩
  have hi : Set.InjOn f E := by
    intro n hn m hv eq
    obtain ⟨e1,e2,_⟩ := good n hn
    obtain ⟨e3,e4,_⟩ := good m hv
    rw [←e2,eq,e4,e3] at e1
    omega
  let M := ((5:ℤ)*s.Q.n)/(mult c d:ℤ)
  have hp : (0:ℤ) < mult c d := by exact_mod_cast hm
  have hb : E.image f ⊆ Icc 1 M := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    obtain ⟨_,he,h₁,h₂⟩ := good n hn
    apply mem_Icc.mpr
    constructor
    · by_contra! he';have hn' := mul_nonpos_of_nonneg_of_nonpos hp.le (show f n ≤ 0 by omega)
      omega
    · exact (Int.le_ediv_iff_mul_le hp).mpr (by rw [mul_comm,he];exact h₂)
  have hcard := card_le_card hb
  rw [card_image_of_injOn hi,Int.card_Icc] at hcard
  have hn : 0 ≤ M := Int.ediv_nonneg (by positivity) hp.le
  have hf : (E.card:ℤ) ≤ M := by omega
  have hh := (Int.le_ediv_iff_mul_le hp).mp hf
  rw [le_div_iff₀ (by positivity : 0 < (mult c d:ℝ))]
  exact_mod_cast hh

end MX61
