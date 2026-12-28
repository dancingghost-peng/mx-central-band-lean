import Words88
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

def ray (H l : ℕ) := roughAxis H (2^l) (2*2^l)

theorem in_ray : n ∈ ray H i ↔ 1 < n ∧ rough (cut H) n ∧ Nat.log 2 n = i := by
  rw [ray,roughAxis,mem_filter,mem_Ico]
  constructor
  · rintro ⟨⟨hl,hr⟩,hp,h⟩
    exact ⟨hp,h,Nat.log_eq_of_pow_le_of_lt_pow hl (by rw [pow_succ,mul_comm];exact hr)⟩
  rintro ⟨hp,h,rfl⟩
  refine ⟨⟨Nat.pow_log_le_self _ (by omega),?_⟩,hp,h⟩
  rw [mul_comm,←pow_succ]
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem ra (hx : x ∈ cube (axes H a)) (i : Fin r) :
    1 < x i ∧ rough (cut H) (x i) ∧ Nat.log 2 (x i) = a i :=
  in_ray.mp (cmem.mp hx i)

theorem props (hx : x ∈ cube (axes H a)) :
    0 < mul x ∧ rough (cut H) (mul x) ∧ ∀ i, x i ≤ mul x := by
  have hp : 0 < mul x := prod_pos fun i _ => lt_trans Nat.zero_lt_one (ra hx i).1
  refine ⟨hp,?_,fun i => Nat.le_of_dvd hp (dvd_prod_of_mem _ (mem_univ i))⟩
  intro p h
  obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp h
  obtain ⟨i,_,hi⟩ := (pr.prime.dvd_finsetProd_iff x).mp pd
  exact (ra hx i).2.1 p (Nat.mem_primeFactors.mpr ⟨pr,hi,by have := (ra hx i).1;omega⟩)

theorem divisors (S : Finset (Vec r)) (hn : 0<n) :
    (S.filter fun x => mul x=n).card ≤ n.divisors.card^r := by
  have sub : (S.filter fun x => mul x=n) ⊆ cube (fun _ : Fin r => n.divisors) := by
    intro x h
    exact cmem.mpr fun i => Nat.mem_divisors.mpr ⟨by
      rw [←(mem_filter.mp h).2]
      exact dvd_prod_of_mem _ (mem_univ i),hn.ne'⟩
  apply (card_le_card sub).trans
  simp [cube,Fintype.card_piFinset]

theorem word_axis (h : x ∈ words H r) :
    dy x ∈ tags H r ∧ x ∈ cube (axes H (dy x)) := by
  have ha (i : Fin r) := bmem.mp (cmem.mp h i)
  exact ⟨cmem.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (ha i).2.1)),
    cmem.mpr fun i => in_ray.mpr ⟨(ha i).1,(ha i).2.2,rfl⟩⟩

theorem decompose (ht : t ≤ H) (r : ℕ) :
    (∑ x ∈ words H r, hit H X t q (mul x)) = ∑ a ∈ tags H r, charge H X t a q := by
  rw [←sum_fiberwise_of_maps_to (s:=words H r) (t:=tags H r) (g:=dy) (fun _ h => (word_axis h).1)]
  apply sum_congr rfl
  intro a _
  apply sum_subset
  · intro x h
    rw [←(mem_filter.mp h).2]
    exact (word_axis (mem_filter.mp h).1).2
  intro x h hn
  have hh : ¬mul x ≤ t := by
    intro hu
    apply hn
    exact mem_filter.mpr ⟨cmem.mpr fun i => bmem.mpr ⟨(ra h i).1,((props h).2.2 i).trans
      (hu.trans ht),(ra h i).2.1⟩,funext fun i => (ra h i).2.2⟩
  simp [hit,MX83.interval83,hh]

theorem nc (Q : Finset ℕ) {ι : Type} (S : Finset ι) (f : ι → ℕ → ℝ) :
    normQ Q (fun q => ∑ i ∈ S, f i q) ≤ ∑ i ∈ S, normQ Q (f i) := by
  unfold normQ
  rw [sum_comm (s:=S)]
  exact sum_le_sum fun q _ => abs_sum_le_sum_abs _ _

theorem replaceQ {Q : Finset ℕ} (a : MX53.Room H) (hd : MX50.Divs H)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H) (r : ℕ) :
    normQ Q (fun q => MX86.test H X t q (MX48.F (cut H)^r)) ≤
      (∑ b ∈ tags H r, normQ Q (charge H X t b)) + 5 * MX53.B^r * MX55.size H 18 := by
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
  refine le_trans ?_ (add_le_add (nc Q (tags H r) (charge H X t))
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
