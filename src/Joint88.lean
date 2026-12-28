import Exit88
open Finset Filter Real
noncomputable section
namespace MX88
open MX MX19 MX48 MX19.Estimate.Spec
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 22000
variable {H X t n q r i u : ℕ} {B : ℝ}
variable {a x : Vec r}


open MX87 (read)

/-- All central rows are recorded before sorting, with their original labels. -/
def rows (H X t r : ℕ) (B : ℝ) :=
  (remSet H r B).sigma fun a => (cube (axes H a)).filter
    (fun x => window H t (mul x) ∧ (mul x).Coprime X)

abbrev Point (r : ℕ) := Σ _ : Vec r, Vec r
def forget (p : Point r) := p.2

theorem label {p : Point r} (hp : p ∈ rows H X t r B) : dy (forget p) = p.1 := by
  ext i
  exact (ra (mem_filter.mp (mem_sigma.mp hp).2).1 i).2.2

theorem inject : Set.InjOn (forget (r:=r)) ↑(rows H X t r B) := by
  rintro ⟨a,x⟩ ha ⟨b,y⟩ hb he
  have h : a=b := (label ha).symm.trans ((congrArg dy he).trans (label hb))
  change x=y at he
  subst b
  subst y
  rfl

theorem fullFiber (e : Env H X t B) (r m : ℕ) :
    ((rows H X t r B).filter fun p => X-mul (forget p)=m).card ≤ (2^24)^r := by
  let D := (rows H X t r B).filter fun p => X-mul (forget p)=m
  change D.card ≤ _
  by_cases hn : D.Nonempty
  · have whole (p : Point r) (h : p ∈ D) :
        mul (forget p) = X-m ∧ 0 < X-m ∧ X-m ≤ H ∧ rough (cut H) (X-m) := by
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      obtain ⟨hc,hw,_⟩ := mem_filter.mp (mem_sigma.mp ha).2
      obtain ⟨hp,hr,_⟩ := props hc
      have ht := hw.2
      have hx := e.hx
      have hu := e.ht
      unfold forget at hb ⊢
      have he : mul p.2 = X-m := by omega
      exact ⟨he,by omega,by omega,he ▸ hr⟩
    obtain ⟨p,hp⟩ := hn
    obtain ⟨_,hl,hu,hr⟩ := whole p hp
    have hdiv := MX53.few e.sm.bigR hl (hu.trans (Nat.le_self_pow (by decide) H)) hr
    have hC : (X-m).divisors.card ≤ 2^24 := by unfold MX53.B at hdiv;exact_mod_cast hdiv
    have hi : Set.InjOn (forget (r:=r)) ↑D := inject.mono
      (show (↑D : Set (Point r)) ⊆ ↑(rows H X t r B) from fun _ h => (mem_filter.mp h).1)
    rw [←card_image_of_injOn hi]
    have he : D.image forget = (D.image forget).filter (fun x => mul x=X-m) := by
      symm
      apply filter_true_of_mem
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (whole u hu).1
    exact (congrArg card he).le.trans ((divisors _ hl).trans (Nat.pow_le_pow_left hC _))
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact Nat.zero_le _

theorem keptRows (H X t q r : ℕ) (B : ℝ) :
    (∑ a ∈ remSet H r B, charge H X t a q) =
      ∑ p ∈ rows H X t r B, residue X q (mul (forget p)) := by
  rw [rows,sum_sigma]
  apply sum_congr rfl
  intro a _
  rw [sum_filter]
  unfold charge evals
  apply sum_congr rfl
  intro x _
  simp only [forget,hit,MX83.interval83,window]
  split_ifs <;> grind

/-- The same table works simultaneously for every modulus. -/
theorem joint (e : Env H X t B) (hr : r ≤ 7) :
    ∃ F : MX87.Table H B, ∀ q,
    (∑ x ∈ words H r, hit H X t q (mul x)) =
      (∑ i : MX87.Index H, read X t q (F i)) +
      ∑ p ∈ rows H X t r B, residue X q (mul (forget p)) := by
  obtain ⟨F,h⟩ := arrange (U:=farSet H r B) e hr (filter_subset _ _)
    (fun _ ha => (mem_filter.mp ha).2)
  refine ⟨F,fun q => ?_⟩
  rw [decompose (e.ht.trans (Nat.div_le_self ..)),cutup e,h q,keptRows]
end MX88
#print axioms MX88.fullFiber
#print axioms MX88.joint
