import Seven55
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

variable {e : Ax} {v p : ℕ} {x : Four}
abbrev Base := Two × Two
def pick (x : Four) := x.j.minFac
def freeze (x : Four) : Base := ((x.k,x.j/pick x),(x.u,x.v))
def join55 (c : Base) (p : ℕ) : Four := ⟨c.2.1,c.1.2*p,c.1.1,c.2.2⟩
def mass55 (c : Base) := times c.1 * times c.2
def live55 (H t v : ℕ) (e : Ax) :=
  (tile H e).filter fun x => Labels.lower H < x.prod ∧ x.prod ≤ t ∧ x.prod.Coprime v
def choices (s : Finset Four) (c : Base) := (s.filter (fun x => freeze x=c)).image pick
theorem undo55 (x : Four) : join55 (freeze x) (pick x) = x := by
  simp [join55,freeze,pick,Nat.div_mul_cancel (Nat.minFac_dvd _)]
theorem mass_eq (c : Base) (p : ℕ) : (join55 c p).prod = mass55 c*p := by
  simp only [join55,Four.prod,mass55,times];ring
theorem fact (x : Four) : mass55 (freeze x)*pick x = x.prod := by
  rw [←mass_eq,undo55]

variable {c : Base}
theorem at_choice (h : p ∈ choices (live55 H t v e) c) :
    join55 c p ∈ live55 H t v e ∧ (c.1.2*p).minFac = p := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨hm,rfl⟩ := mem_filter.mp hx
  refine ⟨by rwa [undo55],?_⟩
  change pick (join55 (freeze x) (pick x)) = _
  rw [undo55]

theorem data55 (h : p ∈ choices (live55 H t v e) c) :
    p.Prime ∧ cut H < (p:ℝ) ∧ p.Coprime v ∧ 0 < c.1.2 ∧
      0 < mass55 c ∧ mass55 c*p ≤ t := by
  obtain ⟨hx,hp⟩ := at_choice h
  obtain ⟨hg,hl,ht,hv⟩ := mem_filter.mp hx
  have hj : Rough (cut H) (c.1.2*p) := (mem_filter.mp (tile_mem.mp hg).2.2).2
  have ha := zero_lt_one.trans hj.1
  have hh : p.Prime := hp ▸ Nat.minFac_prime hj.1.ne'
  rw [mass_eq] at hl ht hv
  exact ⟨hh,hj.2 p (Nat.mem_primeFactors.mpr ⟨hh,dvd_mul_left ..,ha.ne'⟩),
    (Nat.coprime_mul_iff_left.mp hv).2,Nat.pos_of_ne_zero (left_ne_zero_of_mul ha.ne'),
    Nat.pos_of_ne_zero (left_ne_zero_of_mul (lt_of_le_of_lt (Nat.zero_le _) hl).ne'),ht⟩

theorem convex55 {r u : ℕ} (hp : p ∈ choices (live55 H t v e) c)
    (hu : u ∈ choices (live55 H t v e) c) (hl : p ≤ r) (hr : r ≤ u)
    (h : r.Prime) (hc : r.Coprime v) : r ∈ choices (live55 H t v e) c := by
  obtain ⟨h₁,_⟩ := at_choice hp
  obtain ⟨h₃,h₄⟩ := at_choice hu
  obtain ⟨pp,hp',_,hb,_,_⟩ := data55 hp
  have hmin (m : ℕ) (h₀ : 2 ≤ m) (hd : m ∣ c.1.2) : u ≤ m :=
    h₄ ▸ Nat.minFac_le_of_dvd h₀ (dvd_mul_of_dvd_left hd u)
  have hm : (c.1.2*r).minFac = r := by
    apply le_antisymm (Nat.minFac_le_of_dvd h.two_le (dvd_mul_left ..))
    have hq := Nat.minFac_prime (show c.1.2*r ≠ 1 from (one_lt_mul_of_le_of_lt hb h.one_lt).ne')
    rcases hq.dvd_mul.mp (Nat.minFac_dvd _) with h₅|h₅
    · exact hr.trans (hmin _ hq.two_le h₅)
    exact ((Nat.dvd_prime h).mp h₅ |>.resolve_left hq.ne_one).ge
  refine mem_image.mpr ⟨join55 c r,mem_filter.mpr ⟨?_,?_⟩,hm⟩
  · obtain ⟨ha,ha₁,_,ha₂⟩ := mem_filter.mp h₁
    obtain ⟨hc',_,hu₁,_⟩ := mem_filter.mp h₃
    rw [mass_eq] at ha₁ ha₂ hu₁
    refine mem_filter.mpr ⟨?_,?_⟩
    · obtain ⟨ab,k,j⟩ := tile_mem.mp ha
      have ja := mem_Ico.mp (mem_filter.mp j).1
      have jb := mem_Ico.mp (mem_filter.mp (tile_mem.mp hc').2.2).1
      refine tile_mem.mpr ⟨ab,k,mem_filter.mpr ⟨mem_Ico.mpr
        ⟨ja.1.trans (Nat.mul_le_mul_left _ hl),(Nat.mul_le_mul_left _ hr).trans_lt jb.2⟩,
        one_lt_mul_of_le_of_lt hb h.one_lt,?_⟩⟩
      have hg : rough (cut H) (c.1.2*p) := (mem_filter.mp j).2.2
      change rough (cut H) (c.1.2*r)
      unfold rough at hg ⊢
      rw [Nat.primeFactors_mul hb.ne' pp.ne_zero,forall_mem_union] at hg
      rw [Nat.primeFactors_mul hb.ne' h.ne_zero,forall_mem_union,h.primeFactors]
      exact ⟨hg.1,by simpa using hp'.trans_le (Nat.cast_le.mpr hl)⟩
    rw [mass_eq]
    exact ⟨ha₁.trans_le (Nat.mul_le_mul_left _ hl),(Nat.mul_le_mul_left _ hr).trans hu₁,
      Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mp ha₂).1,hc⟩⟩
  simp only [freeze,join55,pick,hm,Nat.mul_div_cancel _ h.pos]

end MX55
