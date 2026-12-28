import Setup
/-! Integer frequencies after the two Poisson transforms in manuscript 18. -/
namespace MX18
open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

structure Point where
  u : ℤ
  v : ℤ
  z : ℤ
  deriving DecidableEq

def mass (p : Point) : ℤ := p.u * p.v

/-- The inverse w and transform indices are existential. The spectral level contains P. -/
def Lift (r c d e a : ℤ) (p : Point) : Prop :=
  0 ≤ p.z ∧ p.z < c ∧ ∃ w : ℤ, p.z * w ≡ 1 [ZMOD c] ∧
    p.u ≡ r * d * p.z + a*c [ZMOD r*c] ∧
    p.v ≡ r * e * w - a*c [ZMOD r*c]

variable {r c d e a P : ℤ} {p t : Point}

/-- (6). No assumption that r is invertible modulo c. -/
theorem product_congruence (h : Lift r c d e a p) :
    mass p ≡ r^2*d*e - a^2*c^2 [ZMOD r*c] := by
  obtain ⟨_,_,w,hw,hu,hv⟩ := h
  refine (hu.mul hv).trans ?_
  obtain ⟨n,hn⟩ := Int.modEq_iff_add_fac.mp hw
  apply Int.modEq_iff_add_fac.mpr
  refine ⟨r*d*e*n - a*e*w + a*d*p.z, ?_⟩
  linear_combination r^2*d*e * hn

theorem nonzero_mass (h : Lift r c d e a p)
    (hP : 1 < P) (hc : P ∣ c) (hr : IsCoprime P r)
    (hd : IsCoprime P d) (he : IsCoprime P e) : mass p ≠ 0 := by
  intro hzero
  have H := (product_congruence h).of_dvd (dvd_mul_of_dvd_right hc r)
  rw [hzero] at H
  have hdiv := Int.modEq_zero_iff_dvd.mp H.symm
  have hdiv' : P ∣ r*r*d*e := by
    rw [← sq]
    exact (sub_add_cancel (r^2*d*e) (a^2*c^2)) ▸
      dvd_add hdiv (dvd_mul_of_dvd_right (hc.trans (dvd_pow_self c (by decide : 2 ≠ 0))) _)
  have hi := Int.isUnit_iff.mp ((((hr.mul_right hr).mul_right hd).mul_right he).isUnit_of_dvd hdiv')
  omega

theorem mass_inj {x y m : ℤ} (h : x ≡ y [ZMOD m])
    (hq : x / m = y / m) : x = y := by
  change x % m = y % m at h
  exact (Int.emod_add_mul_ediv x m).symm.trans
    (by rw [hq,h,Int.emod_add_mul_ediv])

/-- A slightly weaker fibre bound gcd(c,d) suffices even when c and r overlap. -/
theorem fibre_congr (hp : Lift r c d e a p) (ht : Lift r c d e a t)
    (hr : r ≠ 0) (heq : p.u = t.u) :
    (c.gcd d : ℤ) * p.z ≡ (c.gcd d : ℤ) * t.z [ZMOD c] := by
  obtain ⟨_,_,_,_,hu,_⟩ := hp
  obtain ⟨_,_,_,_,hu',_⟩ := ht
  rw [heq] at hu
  have hh := (hu.symm.trans hu').add_right_cancel' (a*c)
  rw [mul_assoc, mul_assoc] at hh
  have hd := Int.ModEq.mul_left_cancel' hr hh
  rw [Int.gcd_eq_gcd_ab]
  simp only [add_mul, mul_assoc]
  have hz : c * (c.gcdA d * p.z) ≡ c * (c.gcdA d * t.z) [ZMOD c] :=
    (dvd_mul_right c _).modEq_zero_int.trans (dvd_mul_right c _).zero_modEq_int
  apply hz.add
  simpa only [mul_left_comm d (c.gcdB d)] using hd.mul_left (c.gcdB d)

def tag (c d : ℤ) (p : Point) : ℕ :=
  (((c.gcd d : ℤ) * p.z) / c).toNat

theorem tag_lt (hp : Lift r c d e a p) : tag c d p < c.gcd d := by
  have hc : 0 < c := hp.1.trans_lt hp.2.1
  have hg : 0 < (c.gcd d : ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_left d hc.ne'
  have h := (Int.ediv_lt_iff_lt_mul hc).mpr (mul_lt_mul_of_pos_left hp.2.1 hg)
  unfold tag
  omega

theorem tag_inj (hp : Lift r c d e a p) (ht : Lift r c d e a t)
    (hr : r ≠ 0) (heq : p.u = t.u) (h : tag c d p = tag c d t) : p.z = t.z := by
  have hc : 0 < c := hp.1.trans_lt hp.2.1
  have hg : 0 < (c.gcd d : ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_left d hc.ne'
  have h1 := Int.ediv_nonneg (mul_nonneg hg.le hp.1) hc.le
  have h2 := Int.ediv_nonneg (mul_nonneg hg.le ht.1) hc.le
  unfold tag at h
  exact mul_left_cancel₀ hg.ne' (mass_inj (fibre_congr hp ht hr heq) (by omega))

/-- Count a fixed nonzero product using signed divisors and the fibre tag. -/
theorem fixed_product (S : Finset Point) (m : ℤ) (hm : m ≠ 0) (hr : r ≠ 0)
    (hs : ∀ p ∈ S, Lift r c d e a p ∧ mass p = m) :
    S.card ≤ m.natAbs.divisors.card * (2 * c.gcd d) := by
  let T := m.natAbs.divisors ×ˢ (range 2 ×ˢ range (c.gcd d))
  let code := fun p : Point => (p.u.natAbs, (if p.u < 0 then 1 else 0 : ℕ), tag c d p)
  suffices S.card ≤ T.card by simpa [T] using this
  apply card_le_card_of_injOn code
  · intro p hp
    obtain ⟨hl,hprod⟩ := hs p hp
    have hdiv : p.u ∣ m := ⟨p.v, hprod.symm⟩
    have hn : m.natAbs ≠ 0 := by omega
    simp only [code, T, mem_coe, mem_product, mem_range, Nat.mem_divisors]
    exact ⟨⟨Int.natAbs_dvd_natAbs.mpr hdiv, hn⟩, by split <;> decide, tag_lt hl⟩
  · intro p hp t ht hcode
    obtain ⟨hp',H⟩ := hs p hp
    obtain ⟨ht',G⟩ := hs t ht
    simp only [code, Prod.mk.injEq] at hcode
    have hu : p.u = t.u := by
      obtain ⟨h1,h2,_⟩ := hcode
      split_ifs at h2 <;> omega
    have hz := tag_inj hp' ht' hr hu hcode.2.2
    unfold mass at H G
    have hne : p.u ≠ 0 := by intro he; rw [he,zero_mul] at H; exact hm H.symm
    have hv : p.v = t.v := mul_left_cancel₀ hne (by rw [H,hu,G])
    cases p; cases t; simp_all only


/-- Shell count with explicit divisor cap and exactly one power of the common
denominator in the congruence spacing.  T bounds both signed frequencies. -/
theorem shell_count (S : Finset Point) (T : ℤ) (D : ℕ)
    (hP : 1 < P) (hc : P ∣ c) (hr : IsCoprime P r)
    (hd : IsCoprime P d) (he : IsCoprime P e)
    (hr0 : 0 < r) (hc0 : 0 < c)
    (hs : ∀ p ∈ S, Lift r c d e a p ∧ |p.u| ≤ T ∧ |p.v| ≤ T)
    (hD : ∀ m : ℤ, m ≠ 0 → |m| ≤ T^2 → m.natAbs.divisors.card ≤ D) :
    S.card ≤ D * (2 * c.gcd d) * ((2*T^2/(r*c)).toNat + 1) := by
  have hm : ∀ p ∈ S, |mass p| ≤ T^2 := by
    intro p hp
    obtain ⟨_,hu,hv⟩ := hs p hp
    rw [mass, abs_mul, sq]
    exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  have hrc := mul_pos hr0 hc0
  let key := fun p : Point => ((mass p + T^2)/(r*c)).toNat
  refine (card_le_mul_card_image_of_maps_to (f := key)
    (t := range ((2*T^2/(r*c)).toNat + 1)) ?_ (D * (2 * c.gcd d)) ?_).trans (by rw [card_range])
  · intro p hp
    have h := (abs_le.mp (hm p hp)).2
    have hq := Int.ediv_le_ediv hrc (show mass p + T^2 ≤ 2*T^2 by linarith)
    simp only [mem_range,key]
    omega
  · intro k _
    by_cases hx : ∃ p ∈ S, key p = k
    · obtain ⟨p,hp,hk⟩ := hx
      have h0 := nonzero_mass (hs p hp).1 hP hc hr hd he
      refine (fixed_product (a:=a) (e:=e) _ (mass p) h0 hr0.ne' ?_).trans
        (Nat.mul_le_mul_right _ (hD _ h0 (hm p hp)))
      intro t ht
      obtain ⟨ht,hkt⟩ := mem_filter.mp ht
      refine ⟨(hs t ht).1, add_right_cancel (show mass t + T^2 = mass p + T^2 from ?_)⟩
      apply mass_inj (((product_congruence (hs t ht).1).trans
        (product_congruence (hs p hp).1).symm).add_right (T^2))
      have hn1 := Int.ediv_nonneg (show 0 ≤ mass p + T^2 by linarith [(abs_le.mp (hm p hp)).1]) hrc.le
      have hn2 := Int.ediv_nonneg (show 0 ≤ mass t + T^2 by linarith [(abs_le.mp (hm t ht)).1]) hrc.le
      unfold key at hk hkt
      omega
    · have h0 : S.filter (fun p => key p = k) = ∅ := by
        ext p
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun h => hx ⟨p,h⟩
      rw [h0,card_empty]
      exact Nat.zero_le _
end MX18
