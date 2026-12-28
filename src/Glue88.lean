import Move88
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


open MX87 (Entry read Triple value)
def Noncentral (H : ℕ) (B : ℝ) (a : Vec r) : Prop :=
  ∃ (l b c : ℕ) (S T : Finset Triple), Span H S b ∧ Span H T c ∧
    (∀ g : ℕ → ℝ, evals (axes H a) g =
     ∑ p ∈ ray H l, ∑ m ∈ S, ∑ k ∈ T, g (form p (value k) (value m))) ∧
    ∃ j ∈ ray H l, ∃ w ∈ S, ∃ y ∈ T, live H j (value y) (value w) ∧
      ok H B j (value y) (value w)

theorem packet (e : Env H X t B) (h : Noncentral H B a) :
    ∃ (I : Finset (ℕ × ℕ)) (f : ℕ × ℕ → Option (Entry H B)),
      I.card = 9 ∧ ∀ q, charge H X t a q = ∑ i ∈ I, read X t q (f i) := by
  obtain ⟨l,b,c,S,T,s,v,eq,j,hj,m,hm,k,hk,live₀,ok₀⟩ := h
  have part (i d : ℕ) : ∃ y : Option (Entry H B), ∀ q,
      block H X t l (parts S i) (parts T d) q = read X t q y := by
    by_cases p : ∃ p ∈ ray H l, ∃ m ∈ parts S i, ∃ k ∈ parts T d, live H p (value k) (value m)
    · obtain ⟨p,hp,w,hw,y,hy,hl⟩ := p
      rcases shift e s v hj hp hm (mem_filter.mp hw).1 hk (mem_filter.mp hy).1 live₀ hl ok₀ with g|g
      · obtain ⟨A,hA⟩ := assemble e.room s v hp hw hy hl g
        exact ⟨some A,hA X t⟩
      have hh : live H p (value w) (value y) := by
        unfold live form at hl ⊢
        rwa [show value w*(p*value y) = value y*(p*value w) by ring]
      obtain ⟨A,hA⟩ := assemble e.room v s hp hy hw hh g
      exact ⟨some A,fun q => swap.trans (hA X t q)⟩
    refine ⟨none,fun q => sum_eq_zero fun j hj => sum_eq_zero fun m hm => sum_eq_zero fun k hk => ?_⟩
    unfold hit MX83.interval83
    exact if_neg fun hh => p ⟨j,hj,m,hm,k,hk,hh.1,hh.2.trans e.ht⟩
  choose f hf using part
  refine ⟨grid3 b ×ˢ grid3 c,fun z => f z.1 z.2,?_,?_⟩
  · simp [grid3,Nat.card_Ico]
  intro q
  rw [charge,eq,sum_product]
  change block H X t l S T q = _
  rw [subdivide s v]
  exact sum_congr rfl fun i _ => sum_congr rfl fun d _ => hf i d q

theorem arrange {U : Finset (Vec r)} (e : Env H X t B)
    (hr : r ≤ 7) (sub : U ⊆ tags H r) (h : ∀ a ∈ U, Noncentral H B a) :
    ∃ F : MX87.Table H B, ∀ q, (∑ a ∈ U, charge H X t a q) =
      ∑ i : MX87.Index H, read X t q (F i) := by
  choose I f hi using fun a : U => packet e (h a a.2)
  let D := (univ : Finset U).sigma I
  have hc : D.card ≤ Fintype.card (MX87.Index H) := by
    have hu := card_le_card sub
    simp only [tags,cube,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,MX75.bins,card_range] at hu
    have hz := hu.trans (Nat.pow_le_pow_right (by omega) hr)
    simp only [D,card_sigma,fun a => (hi a).1,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,
      MX87.Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    omega
  let ι : D ↪ MX87.Index H := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe];exact hc))
  let g := fun x : D => f x.val.1 x.val.2
  let F : MX87.Table H B := Function.extend ι g (fun _ => none)
  have he (x : D) : F (ι x) = g x := ι.injective.extend_apply g _ x
  refine ⟨F,fun q => ?_⟩
  calc
    _ = ∑ a : U, ∑ i ∈ I a, read X t q (f a i) := by
      rw [←sum_attach U (fun x => charge H X t x q)]
      exact sum_congr rfl fun a _ => (hi a).2 q
    _ = ∑ x ∈ D, read X t q (f x.1 x.2) := by rw [show D = univ.sigma I from rfl,sum_sigma]
    _ = ∑ x ∈ univ.image ι, read X t q (F x) := by
      rw [sum_image ι.injective.injOn,←sum_attach D (fun x => read X t q (f x.1 x.2))]
      simp only [he]
      rfl
    _ = _ := by
      refine sum_subset (subset_univ _) ?_
      intro x _ h
      have hx : ¬∃ i, ι i=x := by simpa using h
      simp [F,hx,MX87.read]

theorem far_sum (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX79.SW) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t r : ℕ}, Env H X t B → r ≤ 7 → ∀ U : Finset (Vec r),
      U ⊆ tags H r → (∀ a ∈ U, Noncentral H B a) →
      normQ (moduli H X B) (fun q => ∑ a ∈ U, charge H X t a q) ≤
       MX87.constant * (H:ℝ)/logScale H^10 := by
  filter_upwards [MX87.table base arith refs ls sw B] with H ht
  intro X t r e hr U hu h
  obtain ⟨F,hF⟩ := arrange e hr hu h
  simp_rw [hF]
  exact (nc _ univ (fun i q => read X t q (F i))).trans (ht e.hx e.hX e.ht F)
theorem keepQ {Q : Finset ℕ} (a : MX53.Room H) (hd : MX50.Divs H)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H) (r : ℕ) :
    normQ Q (fun q => MX86.test H X t q (MX48.F (cut H)^r)) ≤
      normQ Q (fun q => ∑ b ∈ tags H r, charge H X t b q) + 5 * MX53.B^r * MX55.size H 18 := by
  let D := (words H r).filter fun x => window H t (mul x) ∧ ¬ (mul x).Coprime X
  have hh := a.big
  have info {x : Vec r} (h : x ∈ D) :
      0 < mul x ∧ mul x ≤ H/2 ∧ rough (cut H) (mul x) ∧ ¬ (mul x).Coprime X := by
    obtain ⟨l,⟨_,u⟩,p⟩ := mem_filter.mp h
    have v := props (word_axis l).2
    exact ⟨v.1,u.trans ht,v.2.1,p⟩
  have hs : D.image mul ⊆ MX55.bad1 H X := by
    intro n h
    obtain ⟨x,h',rfl⟩ := mem_image.mp h
    obtain ⟨l,u,z,y⟩ := info h'
    obtain ⟨p,pr,pd,px⟩ := Nat.Prime.not_coprime_iff_dvd.mp y
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨px,by omega⟩,
      z p (Nat.mem_primeFactors.mpr ⟨pr,pd,l.ne'⟩)⟩,MX55.has_multiple l (by omega) pd⟩
  have hb := zero_lt_one.trans_le MX53.bp
  have card : (D.card:ℝ) ≤ MX50.T H*(H/cut H)*MX53.B^r := by
    have ct := (Nat.cast_le.mpr (card_le_card hs)).trans (MX55.shared_count a hd hX)
    apply le_trans _ (mul_le_mul_of_nonneg_right ct (by positivity : 0 ≤ MX53.B^r))
    rw [←mul_one (D.card:ℝ),←nsmul_eq_mul,←sum_const,
      ←sum_fiberwise_of_maps_to (g:=mul) (t:=D.image mul) (fun x h => mem_image_of_mem _ h),
      ←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro n hn
    obtain ⟨x,h,rfl⟩ := mem_image.mp hn
    obtain ⟨l,u,z,_⟩ := info h
    rw [sum_const,nsmul_eq_mul,mul_one]
    apply (Nat.cast_le.mpr (divisors D l)).trans
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (MX53.few (by exact_mod_cast hh) l
      ((show mul x ≤ H by omega).trans (Nat.le_self_pow (by decide) H)) z) _
  have hl := a.pos
  have hT := MX54.tlarge a
  have ht' : 0 < MX50.T H := zero_lt_one.trans_le hT
  have tax : (∑ x ∈ D, normQ Q (fun q => residue X q (mul x))) ≤
      5 * MX53.B^r * MX55.size H 18 := by
    have htau (x : Vec r) : ((X-mul x).divisors.card:ℝ) ≤ MX50.T H := by
      apply hd
      exact (show X-mul x ≤ H^2 by nlinarith [Nat.sub_le X (mul x)]).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    have phi : Grid.mainCost Q ≤ 4*MX50.T H := (MX55.sum_phi a hq).trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ a.oneL (by decide : 2≤400)).trans a.drift) (by norm_num))
    have hc : 0 < cut H := by
      have : 0 < H := by omega
      unfold cut; positivity
    have hm : (H:ℝ)/cut H*(MX50.T H)^2 ≤ MX55.size H 18 := by
      rw [MX55.size,div_mul_eq_mul_div,div_le_div_iff₀ hc (by positivity),mul_assoc]
      exact mul_le_mul_of_nonneg_left (MX55.gain a) (by positivity)
    calc
      _ ≤ ∑ _x ∈ D, 5*MX50.T H := by
        apply sum_le_sum
        intro x h
        have u := (info h).2.1
        exact (residue_sum Q (by omega : mul x < X)).trans
          ((add_le_add (htau x) phi).trans (by linarith))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ 5*MX50.T H)).trans ?_
        apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 5*MX53.B^r))
        apply le_of_eq;ring
  refine le_trans ?_ (add_le_add (le_refl (normQ Q (fun q => ∑ b ∈ tags H r, charge H X t b q)))
    ((nc Q D (fun x q => residue X q (mul x))).trans tax))
  unfold normQ
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro q _
  dsimp only
  rw [origin r (by omega : t≤H),←decompose (by omega : t≤H)]
  have he : (∑ x ∈ words H r, raw H X t q (mul x)) =
      (∑ x ∈ words H r, hit H X t q (mul x)) + ∑ x ∈ D, residue X q (mul x) := by
    unfold D
    rw [sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [raw,hit,window,MX83.interval83]
    by_cases w : Labels.lower H < mul x ∧ mul x ≤ t <;> by_cases c : (mul x).Coprime X <;> simp [w,c]
  rw [he]
  exact abs_add_le _ _
end MX88
