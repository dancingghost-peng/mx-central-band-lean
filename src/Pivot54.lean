import Interval54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}

def pivot (t : Two) := t.2.minFac
def leftPair (t : Two) : Two := (t.1,t.2/pivot t)
def attachP (b : Two) (p : ℕ) : Two := (b.1,b.2*p)
theorem restore (t : Two) : attachP (leftPair t) (pivot t) = t := by
  simp [leftPair,attachP,pivot,Nat.div_mul_cancel (Nat.minFac_dvd _)]
theorem product (t : Two) : times (leftPair t)*pivot t = times t := by
  rw [← show times (attachP (leftPair t) (pivot t)) = times (leftPair t)*pivot t by
    unfold times attachP;dsimp;ring,restore]

def rowP (s : Finset Two) (b : Two) :=
  (s.filter fun t => leftPair t=b).image pivot
theorem at_row {s : Finset Two} {b : Two} {p : ℕ} (h : p ∈ rowP s b) :
    attachP b p ∈ s ∧ (b.2*p).minFac=p := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  obtain ⟨ht,rfl⟩ := mem_filter.mp ht
  refine ⟨by rwa [restore],?_⟩
  change pivot (attachP (leftPair t) (pivot t)) = pivot t
  rw [restore]

theorem row_facts {b : Two} {p : ℕ} (h : p ∈ rowP (allowed H i hw X κ v) b) :
    p.Prime ∧ MX48.cut H < (p:ℝ) ∧ p.Coprime (X*v) ∧
    Squarefree (b.2*p) ∧ rough (MX48.cut H) (b.2*p) ∧ 0 < b.2 ∧
    times b*p ≤ 5*(N H i).n := by
  obtain ⟨h₁,h₂⟩ := at_row h
  obtain ⟨hx,hv⟩ := mem_filter.mp h₁
  have ha : Axes H i X (b.2*p) := axis (mem_image_of_mem Prod.snd hx)
  have hp : p.Prime := h₂ ▸ Nat.minFac_prime (ne_of_gt ha.big)
  have hu := zero_lt_one.trans ha.big
  have he := (inn_info hx).2.2.2
  change b.1*(b.2*p) ≤ _ at he
  have hc := (Nat.coprime_mul_iff_left.mp hv).2
  refine ⟨hp,ha.rough _ (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left ..,hu.ne'⟩),
    Nat.coprime_mul_iff_right.mpr ⟨ha.cop.of_dvd_left (dvd_mul_left ..),
      hc.of_dvd_left (dvd_mul_left ..)⟩,ha.sq,ha.rough,Nat.pos_of_ne_zero
      (left_ne_zero_of_mul hu.ne'),?_⟩
  unfold times
  rw [mul_assoc]
  omega


theorem convex {b : Two} {p r u : ℕ}
    (hp : p ∈ rowP (allowed H i hw X κ v) b)
    (hu : u ∈ rowP (allowed H i hw X κ v) b)
    (hl : p ≤ r) (hr : r ≤ u) (h : r.Prime) (hc : r.Coprime (X*v)) :
    r ∈ rowP (allowed H i hw X κ v) b := by
  obtain ⟨h₁,h₂⟩ := at_row hp
  obtain ⟨h₃,h₄⟩ := at_row hu
  obtain ⟨pp,hp',_,hs,hg,hb,_⟩ := row_facts hp
  have hh := (row_facts hu).2.2.2.1
  have hmin (m : ℕ) (h₀ : 2 ≤ m) (hd : m ∣ b.2) : u ≤ m :=
    h₄ ▸ Nat.minFac_le_of_dvd h₀ (dvd_mul_of_dvd_left hd u)
  have hn : ¬r ∣ b.2 := by
    intro hd
    obtain rfl := le_antisymm hr (hmin r h.two_le hd)
    exact (h.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hh).symm) hd
  have hs' : Squarefree (b.2*r) := (Nat.squarefree_mul (h.coprime_iff_not_dvd.mpr hn).symm).mpr
    ⟨(Nat.squarefree_mul_iff.mp hs).2.1,(Nat.prime_iff.mp h).squarefree⟩
  have hg' : rough (MX48.cut H) (b.2*r) := by
    unfold rough at hg ⊢
    rw [Nat.primeFactors_mul hb.ne' pp.ne_zero,forall_mem_union] at hg
    rw [Nat.primeFactors_mul hb.ne' h.ne_zero,forall_mem_union,h.primeFactors]
    exact ⟨hg.1,by simpa using hp'.trans_le (Nat.cast_le.mpr hl)⟩
  obtain ⟨hx,hv⟩ := mem_filter.mp h₁
  have hb₁ : Axes H i X (b.2*p) := axis (mem_image_of_mem Prod.snd hx)
  have hcv : (b.2*p).Coprime v := (Nat.coprime_mul_iff_left.mp hv).2
  have hcb : b.2.Coprime (X*v) := (Nat.coprime_mul_iff_right.mpr ⟨hb₁.cop,hcv⟩).of_dvd_left
    (dvd_mul_right ..)
  have hm : (b.2*r).minFac = r := by
    apply le_antisymm (Nat.minFac_le_of_dvd h.two_le (dvd_mul_left ..))
    have hq := Nat.minFac_prime (show b.2*r ≠ 1 from
      (one_lt_mul_of_le_of_lt hb h.one_lt).ne')
    rcases hq.dvd_mul.mp (Nat.minFac_dvd _) with h₅|h₅
    · exact hr.trans (hmin _ hq.two_le h₅)
    exact ((Nat.dvd_prime h).mp h₅ |>.resolve_left hq.ne_one).ge
  refine mem_image.mpr ⟨attachP b r,mem_filter.mpr ⟨?_,?_⟩,hm⟩
  · exact between h₁ h₃ (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul_left _ hr) hg' hs'
      (Nat.coprime_mul_iff_left.mpr ⟨hcb,hc⟩)
  simp only [leftPair,attachP,pivot,hm,Nat.mul_div_cancel _ h.pos]
end MX54
