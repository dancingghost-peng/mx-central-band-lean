import Literature82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

variable {Y : ℝ}
theorem downward {d m : ℕ} (hm : m ∈ supportedDiv X Y) (hd : d ∣ m) :
    d ∈ supportedDiv X Y := by
  obtain ⟨hp,j,hj⟩ := div_ok X Y m hm
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hp,
    (Nat.le_of_dvd hp hd).trans (mem_Icc.mp (mem_filter.mp hm).1).2⟩,j,hd.trans hj⟩

theorem divisor_charge (X : ℕ) (Y : ℝ) :
    ∑ m ∈ supportedDiv X Y, tau m ≤ ((supportedDiv X Y).card:ℝ)^2 := by
  let J := supportedDiv X Y
  let D := J.sigma (fun m => m.divisors)
  let f : (Σ _m : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2,x.1/x.2)
  have he (x) (hx : x ∈ D) : f x ∈ J ×ˢ J ∧ (f x).1*(f x).2 = x.1 := by
    obtain ⟨hm,hd⟩ := mem_sigma.mp hx
    have hh := (Nat.mem_divisors.mp hd).1
    exact ⟨mem_product.mpr ⟨downward hm hh,downward hm (Nat.div_dvd_of_dvd hh)⟩,
      Nat.mul_div_cancel' hh⟩
  have hh : D.card ≤ (J ×ˢ J).card := by
    apply card_le_card_of_injOn f (fun x hx => (he x hx).1)
    rintro ⟨m,d⟩ hx ⟨n,e⟩ hy h
    have hmn : m=n := (he _ hx).2.symm.trans
      ((congrArg (fun a : ℕ × ℕ => a.1*a.2) h).trans (he _ hy).2)
    have hde : d=e := congrArg Prod.fst h
    subst n;subst e;rfl
  rw [card_product,←sq] at hh
  have hu : (D.card:ℝ) ≤ ((J.card^2:ℕ):ℝ) := Nat.cast_le.mpr hh
  simpa only [D,card_sigma,Nat.cast_sum,Nat.cast_pow,tau,J] using hu

end MX82

