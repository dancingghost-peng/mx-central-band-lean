import Rank68
open Finset Filter MeasureTheory Real
noncomputable section
namespace MX68
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX49 MX58 MX67
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {N j x y : ℕ} {L η ξ Z : ℝ} {sg : ℤ} {s : Seeds32}

variable {a : Sources31} {ε K : ℝ}
local notation "Slot" => MX19.Estimate.Spec.Disc

open MX66
variable {H B W : ℕ}

def fixedE : ℝ := 19200*dust
theorem ep : 0 < fixedE := by unfold fixedE dust;norm_num
theorem eqDust : Estimate.allowance fixedE = dust := by
  unfold Estimate.allowance fixedE
  ring

theorem money (hk : 1 ≤ K) (hs : Slow H)
    (hK : K ≤ speed H) (hZ : 2*Z ≤ speed H) (hb : 0 < B)
    (hn : 0 < N) (n : N ≤ H^8) : Funds N K fixedE (B*speed H^16) Z := by
  have hu : 1 ≤ speed H := by linarith [hs.tiny]
  have hk' := zero_le_one.trans hk
  have hb' : (1:ℝ) ≤ B := by exact_mod_cast hb
  have ha (v : ℕ) (hv : v ≤ 16) : speed H^v ≤ (B:ℝ)*speed H^16 :=
    (pow_le_pow_right₀ hu hv).trans (le_mul_of_one_le_left (by positivity) hb')
  refine ⟨hK.trans (by simpa using ha 1 (by decide)),?_,?_⟩
  · intro d hd
    have he : (d:ℝ) ≤ (H:ℝ)^8 := by exact_mod_cast (Nat.le_of_dvd hn hd).trans n
    have de := rpow_le_rpow (by positivity) he (show 0 ≤ dust by unfold dust;norm_num)
    have v : ((H:ℝ)^8)^dust = speed H^8 := by
      unfold speed
      rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_mul_natCast (by positivity)]
      unfold dust
      rw [mul_comm]
    rw [v] at de
    rw [Estimate.Spec.price,eqDust]
    apply (mul_le_mul hK de (by positivity) (by positivity)).trans
    rw [← pow_succ']
    exact ha _ (by decide)
  · have ht := hs.divisor N (n.trans (Nat.pow_le_pow_right hs.pos (by decide)))
    exact (mul_le_mul hZ ht (by positivity) (by positivity)).trans
      (by simpa only [sq] using ha 2 (by decide))

theorem shells (B₀ : Base32 s) :
    ∀ᶠ H : ℕ in atTop, ∀ (N B W : ℕ), 0 < B → Squarefree N → N ≤ H^8 →
    ∀ (sg : ℤ), sg=1 ∨ sg= -1 → ∀ (a₀ : Ordinary s sg) (ξ : ℝ),
      Nonempty (OnShell a₀ W N (B*speed H^16) dust ξ) := by
  obtain ⟨K,b⟩ := B₀.originals.sources.uniform31 ep
  obtain ⟨Z,hz⟩ := B₀.zeta
  have ht := (tendsto_rpow_atTop (show 0 < dust by unfold dust;norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [slow,ht.eventually (eventually_ge_atTop K),
    ht.eventually (eventually_ge_atTop (2*Z))] with H h hK hZ
  intro N B W hb sf hn sg hs a₀ ξ
  have hp := Nat.pos_of_ne_zero sf.ne_zero
  have pay (M : ℕ) (e : M ∣ N) := money b.hk h hK hZ hb
    (Nat.pos_of_dvd_of_pos e hp) ((Nat.le_of_dvd hp e).trans hn)
  rw [←eqDust]
  exact ⟨arrange B₀ a₀ b sf hz hs pay W ξ⟩

theorem actual_level (g : Scene) (o : g.Coarse H) (i : g.I)
    (w : Finset ℕ) (hw : w ⊆ (g.selected i).mask) :
    (g.selected i).levelN w ≤ H^8 := by
  let v := g.selected i
  have e := g.limits o i
  have hb : v.B ≤ H := by exact_mod_cast e.B.trans (o.big.tiny_le (by decide))
  have hw' : MX66.factor w ∣ v.R := prod_primes_dvd v.R
    (fun _ hp => (prime_of_mask hw hp).1.prime)
    (fun _ hp => (prime_of_mask hw hp).2.1)
  exact (Nat.mul_le_mul hb (Nat.mul_le_mul
    ((Nat.le_of_dvd v.posR hw').trans e.R) e.P)).trans (by ring_nf;try exact le_rfl)

def Paid (H : ℕ) (g : Scene) : Prop :=
  ∀ i : g.I, ∀ w ⊆ (g.selected i).mask, ∀ (b : Bool) (j : Dy ((g.selected i).cut H)),
    MX67S.Price H (g.selected i) w b j

theorem actual (R : References42) (r : Ready42 s) :
    ∀ᶠ H : ℕ in atTop, ∀ (g : Scene), g.Coarse H → MX67S.All R r H g → Paid H g := by
  filter_upwards [shells (R.base42 r)] with H h
  intro g co al i w hw b j
  let l := g.selected i
  have sf := MX66P.all_squarefree g i w hw
  obtain ⟨p⟩ := h (l.levelN w) l.B (MX66.factor w*l.P) l.hb sf (actual_level g co i w hw)
    (l.sg b) (sign l b) (ofRef R r (sign l b)) (l.ξ (MX66.base j))
  exact MX67.shell_price R r (R.base42 r) al i w hw b j p

end MX68
