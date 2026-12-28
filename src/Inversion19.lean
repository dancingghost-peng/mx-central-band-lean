import Slice19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open ArithmeticFunction

theorem best_good {a : ℕ} (ha : 0 < a) (level : ℕ) (b : ℕ) :
    ∃ g : ℕ, 0 < g ∧ ∀ v : ℕ, v ∣ g ↔ v ∣ a ∧ v ∣ b ∧ v.Coprime level := by
  let E := a.divisors.filter (fun v => v ∣ b ∧ v.Coprime level)
  have mem (v : ℕ) : v ∈ E ↔ v ∣ a ∧ v ∣ b ∧ v.Coprime level := by
    simp [E,Nat.mem_divisors,ha.ne']
  have h : E.Nonempty := ⟨1,(mem 1).mpr (by simp)⟩
  let g := E.max' h
  obtain ⟨hg,hb,hc⟩ := (mem g).mp (max'_mem _ _)
  refine ⟨g,Nat.pos_of_dvd_of_pos hg ha,?_⟩
  intro v
  constructor
  · intro hv
    exact ⟨hv.trans hg,hv.trans hb,hc.of_dvd_left hv⟩
  · rintro ⟨h1,h2,h3⟩
    have hu : Nat.lcm v g ∈ E := (mem _).mpr ⟨Nat.lcm_dvd h1 hg,Nat.lcm_dvd h2 hb,
      (h3.mul_left hc).of_dvd_left (Nat.lcm_dvd_mul v g)⟩
    have hp := Nat.pos_of_dvd_of_pos (Nat.lcm_dvd h1 hg) ha
    have he : Nat.lcm v g = g := le_antisymm (le_max' _ _ hu)
      (Nat.le_of_dvd hp (Nat.dvd_lcm_right v g))
    exact he ▸ Nat.dvd_lcm_left v g

def Div (level a : ℕ) := a.divisors.filter (fun v => v.Coprime level)

theorem inverse {level a b : ℕ} {L : ℕ → ℝ} (hf : Forward level L)
    (ha : 0 < a) (hb : 0 < b) :
    (L (a*b):ℂ) = ∑ v ∈ Div level a, if v ∣ b then
       (moebius v:ℂ)*((L (a/v):ℂ)*L (b/v)) else 0 := by
  obtain ⟨g,hg,hm⟩ := best_good ha level b
  obtain ⟨ga,gb,gc⟩ := (hm g).mp dvd_rfl
  let M := a/g
  let N := b/g
  have ea : M*g=a := Nat.div_mul_cancel ga
  have eb : N*g=b := Nat.div_mul_cancel gb
  have rel (k : ℕ) (hk : k ∣ g) :
      (L (M*k):ℂ)*L (N*k) = ∑ i ∈ k.divisors, (L ((M*i)*(N*i)):ℂ) := by
    have hk' := Nat.pos_of_dvd_of_pos hk hg
    have ep (j : ℕ) (hj : j*g > 0) : 0 < j*k :=
      Nat.mul_pos (Nat.pos_of_mul_pos_right hj) hk'
    rw [hf _ _ (ep M (by rwa [ea])) (ep N (by rwa [eb])),← sum_filter]
    have he : ((M*k).divisors.filter (fun e => e.Coprime level)).filter
        (fun e => e ∣ N*k) = k.divisors := by
      ext v
      simp only [mem_filter,Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨h1,_⟩,h2⟩,h3⟩
        have h4 : v*(g/k) ∣ g := (hm _).mpr ⟨by
          have h := Nat.mul_dvd_mul h1 (dvd_refl (g/k))
          rwa [mul_assoc,Nat.mul_div_cancel' hk,ea] at h,by
          have h := Nat.mul_dvd_mul h3 (dvd_refl (g/k))
          rwa [mul_assoc,Nat.mul_div_cancel' hk,eb] at h,h2.mul_left (gc.of_dvd_left (Nat.div_dvd_of_dvd hk))⟩
        have he' : v*(g/k) ∣ k*(g/k) := by rw [Nat.mul_div_cancel' hk]; exact h4
        exact ⟨(Nat.mul_dvd_mul_iff_right (Nat.div_pos (Nat.le_of_dvd hg hk) hk')).mp he',hk'.ne'⟩
      · rintro ⟨h,_⟩
        exact ⟨⟨⟨h.trans (dvd_mul_left _ _),(ep M (by rwa [ea])).ne'⟩,gc.of_dvd_left (h.trans hk)⟩,
          h.trans (dvd_mul_left _ _)⟩
    rw [he]
    have hr := (Nat.sum_divisorsAntidiagonal (n:=k)
      (fun _ i => (L ((M*i)*(N*i)):ℂ))).symm.trans
       (Nat.sum_divisorsAntidiagonal' (n:=k) (fun _ i => (L ((M*i)*(N*i)):ℂ)))
    apply Eq.trans _ hr
    apply sum_congr rfl
    intro v hv
    rw [Nat.mul_div_assoc _ (Nat.mem_divisors.mp hv).1,Nat.mul_div_assoc N (Nat.mem_divisors.mp hv).1]
  have hi := hecke_inverse (fun n => (L n:ℂ)) hg rel
  rw [ea,eb,Nat.sum_divisorsAntidiagonal
    (fun v i => (moebius v:ℂ)*((L (M*i):ℂ)*L (N*i)))] at hi
  rw [hi,← sum_filter]
  have eq : (Div level a).filter (fun v => v ∣ b) = g.divisors := by
    ext v
    simp only [Div,mem_filter,Nat.mem_divisors,hm]
    have ea' : a ≠ 0 := ha.ne'
    have eg' : g ≠ 0 := hg.ne'
    tauto
  rw [eq]
  apply sum_congr rfl
  intro v hv
  have e := (Nat.mem_divisors.mp hv).1
  rw [← Nat.mul_div_assoc _ e,← Nat.mul_div_assoc N e,ea,eb]
end MX19
