import Merge73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

variable {l u R Z W : ℕ}

def once (v p : ℕ) := p.Prime ∧ p ∣ v ∧ ¬ p^2 ∣ v

def goodV (X l u R Z : ℕ) :=
  (Icc l u).filter (fun v => X.Coprime v ∧ ∃ p ∈ Icc R Z, once v p)

def allowed (X l u R Z : ℕ) :=
  (Icc (l/Z) (u/R)).filter (fun d => 0 < d ∧ X.Coprime d)

def primes (X d R Z : ℕ) :=
  (Icc R Z).filter (fun p => p.Prime ∧ ¬ p ∣ d ∧ ¬p ∣ X)

def index (X l u R Z : ℕ) :=
  (allowed X l u R Z).biUnion (fun d => (primes X d R Z).image (fun p => d*p))

theorem gp (hl : 0 < l) : ∀ v ∈ goodV X l u R Z, 0 < v :=
  fun _ hv => hl.trans_le (mem_Icc.mp (mem_filter.mp hv).1).1

theorem grow {S : Finset ℕ} (hs : S ⊆ P) (hk : S.card ≤ 2*k)
    (hz : ∀ p ∈ P, p.Prime ∧ p ≤ W) (hw : 1 ≤ W) :
    0 < (∏ p ∈ S, p) ∧ (∏ p ∈ S, p) ≤ W^(2*k) := by
  refine ⟨prod_pos fun p h => (hz p (hs h)).1.pos,?_⟩
  apply le_trans (b:=∏ _p ∈ S, W)
  · exact prod_le_prod' fun p h => (hz p (hs h)).2
  rw [prod_const]
  exact Nat.pow_le_pow_right hw hk

theorem unpeel (hl : 0 < l) (hr : 0 < R) (hv : v ∈ goodV X l u R Z)
    (hy : 0 < j) (hY : j ≤ W) (hc : X.Coprime j)
    (hp : ∀ p ∈ Icc R Z, p.Prime → ¬p ∣ j) :
    v*j ∈ index X l (u*W) R Z := by
  obtain ⟨hb,hv',p,hp',ha,hb',hn⟩ := mem_filter.mp hv
  obtain ⟨g,hg⟩ := hb'
  let d := g*j
  have he : v*j=d*p := by rw [hg];unfold d;ring
  have h1 := (mem_Icc.mp hp').1
  have h2 := (mem_Icc.mp hp').2
  have h3 : l ≤ d*p := by rw [←he];exact (mem_Icc.mp hb).1.trans (Nat.le_mul_of_pos_right _ hy)
  have h4 : d*p ≤ u*W := by rw [←he];exact Nat.mul_le_mul (mem_Icc.mp hb).2 hY
  have h5 := ha.pos
  have h6 : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (by omega : d*p ≠ 0))
  have h7 : X.Coprime (d*p) := he ▸ Nat.coprime_mul_iff_right.mpr ⟨hv',hc⟩
  obtain ⟨h8,h9⟩ := Nat.coprime_mul_iff_right.mp h7
  refine mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,h6,h8⟩,
    mem_image.mpr ⟨p,mem_filter.mpr ⟨hp',ha,?_,(ha.coprime_iff_not_dvd.mp h9.symm)⟩,he.symm⟩⟩
  · exact (Nat.div_le_div_right (h3.trans (Nat.mul_le_mul_left d h2))).trans (Nat.mul_div_cancel _ (h5.trans_le h2)).le
  · exact (Nat.le_div_iff_mul_le hr).mpr ((Nat.mul_le_mul_left d h1).trans h4)
  intro hd
  rcases ha.dvd_mul.mp hd with hg'|hh
  · exact hn (by rw [hg,sq];exact mul_dvd_mul_left p hg')
  exact hp p hp' ha hh

theorem supp (hl : 0 < l) (hr : 0 < R) (hw : 1 ≤ W) (hwr : W < R)
    (hz : ∀ p ∈ P, p.Prime ∧ p ≤ W ∧ ¬p ∣ X) :
    mods (goodV X l u R Z) P k ⊆ index X l (u*W^(2*k)) R Z := by
  intro w h
  obtain ⟨v,hv,S,hs,hk,rfl⟩ := repr h
  obtain ⟨a,b⟩ := grow hs hk (fun p h => ⟨(hz p h).1,(hz p h).2.1⟩) hw
  apply unpeel hl hr hv a b
  · by_contra hh
    obtain ⟨p,hp,hd,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact (hz p (hs ((detect (fun p h => (hz p h).1) hs hp).mp hg))).2.2 hd
  intro p hp h d
  exact (hwr.trans_le (mem_Icc.mp hp).1).not_ge
    (hz p (hs ((detect (fun p h => (hz p h).1) hs h).mp d))).2.1
end MX73
