import Shape88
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


def farSet (H r : ℕ) (B : ℝ) := (tags H r).filter (Noncentral H B)
def remSet (H r : ℕ) (B : ℝ) :=
  ((tags H r).filter fun a => ¬Noncentral H B a).filter fun a => ∃ x, Active H a x
def nearSet (H r : ℕ) (B : ℝ) := (tags H r).filter fun a => ∃ x, Cold H B a x

theorem order_tag (h : a ∈ remSet H r B) : ∃ σ : Equiv.Perm (Fin r),
    a ∘ σ ∈ nearSet H r B ∧ ∀ X t q, charge H X t a q = charge H X t (a ∘ σ) q := by
  obtain ⟨ha,x,hx⟩ := mem_filter.mp h
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  let σ := Tuple.sort x
  have eq (g : ℕ → ℝ) : evals (axes H a) g = evals (axes H (a ∘ σ)) g := perm _ _ σ
  refine ⟨σ,?_,fun X t q => eq _⟩
  refine mem_filter.mpr ⟨cmem.mpr (fun i => cmem.mp ha (σ i)),x ∘ σ,⟨⟨?_,?_⟩,
     Tuple.monotone_sort x,?_⟩⟩
  · exact cmem.mpr fun i => cmem.mp hx.1 (σ i)
  · have he : mul (x ∘ σ) = mul x := Equiv.prod_comp σ x
    rw [he];exact hx.2
  · rintro ⟨l,b,c,S,T,s,v,he,hw⟩
    exact hc ⟨l,b,c,S,T,s,v,fun g => (eq g).trans (he g),hw⟩

theorem order_count (H r : ℕ) (B : ℝ) :
    (remSet H r B).card ≤ Fintype.card (Equiv.Perm (Fin r))*(nearSet H r B).card := by
  let I := (univ : Finset (Equiv.Perm (Fin r))) ×ˢ nearSet H r B
  have hsub : remSet H r B ⊆ I.image (fun y => y.2 ∘ y.1.symm) := by
    intro a h
    obtain ⟨σ,hσ,_⟩ := order_tag h
    exact mem_image.mpr ⟨(σ,a ∘ σ),mem_product.mpr ⟨mem_univ _,hσ⟩,by ext i;simp⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp [I]))

theorem cutup (e : Env H X t B) (r q : ℕ) :
    (∑ a ∈ tags H r, charge H X t a q) =
    (∑ a ∈ farSet H r B, charge H X t a q) + ∑ a ∈ remSet H r B, charge H X t a q := by
  unfold farSet remSet
  rw [← sum_filter_add_sum_filter_not (tags H r) (Noncentral H B) (fun a => charge H X t a q)]
  congr 1
  symm
  apply sum_subset (filter_subset ..)
  intro a ha h
  have he : ¬∃ x, Active H a x := fun p => h (mem_filter.mpr ⟨ha,p⟩)
  apply sum_eq_zero
  intro x hx
  unfold hit MX83.interval83
  exact if_neg fun p => he ⟨x,hx,p.1,p.2.trans e.ht⟩

def asFive (a : Vec 5) : MX87.Five := (a 0,a 1,a 2,a 3,a 4)

theorem five (e : Env H X t B) :
    ((nearSet H 5 B).card:ℝ) ≤ MX75.logCost * logScale H * (2*wide H B+1)^4 := by
  have hi : Function.Injective asFive := by
    intro x y h
    simp only [asFive,Prod.mk.injEq] at h
    ext i;fin_cases i <;> simp_all
  rw [←card_image_of_injective _ hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (MX75.number e.room) (by positivity : 0 ≤ (2*wide H B+1)^4))
  apply MX87.tags5 _ _ (wide_pos e)
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨hv,x,hx⟩ := mem_filter.mp ha
  have ht := cmem.mp hv 4
  exact ⟨by rw [MX75.bins,card_range]; exact mem_range.mp ht, shape5 e hx⟩

theorem six (e : Env H X t B) :
    ((nearSet H 6 B).card:ℝ) ≤ (2*wide H B+1)^6 := by
  apply MX87.tags6 _ (t:=logScale H/(6*log 2)) (wide_pos e)
  intro a ha
  obtain ⟨_,x,h⟩ := mem_filter.mp ha
  exact shape6 e h

theorem seven (e : Env H X t B) : remSet H 7 B = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a h
  obtain ⟨_,h',_⟩ := order_tag h
  obtain ⟨_,x,hx⟩ := mem_filter.mp h'
  exact shape7 e hx

def root (H X t r : ℕ) (B : ℝ) :=
  normQ (moduli H X B) (fun q => MX86.test H X t q (MX48.F (cut H)^r))
def farFee (H r : ℕ) :=
   MX87.constant * (H:ℝ)/logScale H^10 + 5*MX53.B^r * MX55.size H 18

theorem reduce (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX79.SW) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t r : ℕ}, Env H X t B → r ≤ 7 →
      root H X t r B ≤ farFee H r + ∑ a ∈ remSet H r B, normQ (moduli H X B) (charge H X t a) := by
  filter_upwards [far_sum base arith refs ls sw B,MX50.divs] with H hf hd
  intro X t r e hr
  let Q := moduli H X B
  have ha := hf e hr (farSet H r B) (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  have hb := nc Q (remSet H r B) (charge H X t)
  have he := keepQ e.room hd e.hx e.hX e.ht (MX55.small_moduli H X B) r
  refine he.trans ?_
  unfold farFee
  rw [add_right_comm]
  apply add_le_add_left
  apply le_trans _ (add_le_add ha hb)
  unfold normQ
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro q _
  dsimp only
  rw [cutup e]
  exact abs_add_le _ _

theorem small (e : Env H X t B) (hr : 4 ≤ r)
    (bt : MX87.Brun87) {Z : ℕ} (hz : 1 < Z) (hl : 1 ≤ log Z) (hm : log H ≤ Z) :
    (∑ a ∈ remSet H (r+1) B, normQ (moduli H X B) (charge H X t a)) ≤
     ((remSet H (r+1) B).card:ℝ)*onePrice H Z r := by
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro a h
  obtain ⟨σ,hv,he⟩ := order_tag h
  obtain ⟨_,x,hc⟩ := mem_filter.mp hv
  have he' : charge H X t a = charge H X t (a ∘ σ) := funext (he X t)
  rw [he']
  exact central_cost e hr hc.live hc.mono bt hz hl hm
end MX88
