import Bundles88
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


open MX87 (Triple value width87)
structure Env (H X t : ℕ) (B : ℝ) : Prop where
  room : MX53.Room H
  sm : MX49.Small H B
  sm' : MX49.Small H (|B|+500)
  hx : H ≤ X
  hX : X < 2*H
  ht : t ≤ H/2

def z (n u : ℕ) := log u/log n
theorem minz (a : MX53.Room H) (h : 1 < u) (hr : rough (cut H) u)
    (hn : 1 < n) (hu : n ≤ H) : 13/100 ≤ z n u := by
  have hH : 1 < (H:ℝ) := by exact_mod_cast a.big
  have p := Nat.minFac_prime (by omega : u≠1)
  have d := Nat.minFac_dvd u
  have hp := hr _ (Nat.mem_primeFactors.mpr ⟨p,d,by omega⟩)
  have hh := log_lt_log (by unfold cut;have := zero_lt_one.trans hH;positivity) hp
  rw [cut,log_rpow (zero_lt_one.trans hH)] at hh
  have hx : (1:ℝ) < n := by exact_mod_cast hn
  rw [z,le_div_iff₀ (log_pos hx)]
  have hv := log_le_log (by positivity) (by exact_mod_cast hu : (n:ℝ)≤H)
  have hw := log_le_log (by have := p.pos;positivity)
    (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < u) d : (u.minFac:ℝ)≤u)
  linarith

variable {S T : Finset Triple} {b c l j k m p d e : ℕ}

def form (j k m : ℕ) := k*(j*m)
def live (H j k m : ℕ) := window H (H/2) (form j k m)
def ok (H : ℕ) (B : ℝ) (j k m : ℕ) :=
  let n := form j k m
  MX87margin.usable (width87 H n (|B|+70)) (z n j) (z n k)

theorem den (hj : 1 < j) (hk : 1 < k) (hm : 1 < m) :
    1 < form j k m ∧ log (form j k m) = log j + log k + log m ∧
    z (form j k m) j + z (form j k m) k + z (form j k m) m = 1 := by
  have h := one_lt_mul_of_lt_of_le hk (one_lt_mul_of_lt_of_le hj hm.le).le
  have hl := log_pos (by exact_mod_cast h : (1:ℝ)< form j k m)
  have he : log (form j k m) = log j + log k + log m := by
    unfold form;push_cast
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    ring
  refine ⟨h,he,?_⟩
  unfold z
  rw [←add_div,←add_div,←he,div_self hl.ne']

def permitted (H : ℕ) (B : ℝ) (j k m : ℕ) :=
  let n := form j k m
  MX87.usable (width87 H n B) (z n j) (z n k)

theorem shift (a : Env H X t B) {m₁ m₂ k₁ k₂ : Triple}
    (s : Span H S b) (v : Span H T c)
    (j₁ : j ∈ ray H l) (j₂ : p ∈ ray H l)
    (u₁ : m₁ ∈ S) (u₂ : m₂ ∈ S) (v₁ : k₁ ∈ T) (v₂ : k₂ ∈ T)
    (h : live H j (value k₁) (value m₁)) (h' : live H p (value k₂) (value m₂))
    (h₀ : ok H B j (value k₁) (value m₁)) :
    permitted H B p (value k₂) (value m₂) ∨ permitted H B p (value m₂) (value k₂) := by
  obtain ⟨am,_,lm,um⟩ := s.mem _ u₁
  obtain ⟨bm,_,rm,vm⟩ := s.mem _ u₂
  obtain ⟨ak,_,lk,uk⟩ := v.mem _ v₁
  obtain ⟨bk,_,rk,vk⟩ := v.mem _ v₂
  obtain ⟨aj,ar,_⟩ := in_ray.mp j₁
  obtain ⟨bj,_,_⟩ := in_ray.mp j₂
  obtain ⟨hn,en,tn⟩ := den aj ak am
  obtain ⟨hN,eN,tN⟩ := den bj bk bm
  let n := form j (value k₁) (value m₁)
  let N := form p (value k₂) (value m₂)
  have ln := log_pos (by exact_mod_cast hn : (1:ℝ)<n)
  have lN := log_pos (by exact_mod_cast hN : (1:ℝ)<N)
  have hmin := minz a.room aj ar hn (h.2.trans (Nat.div_le_self ..))
  have jdiff := close (w:=1) (upper j₁).1 (by simpa using (upper j₁).2) (upper j₂).1
    (by simpa using (upper j₂).2)
  have kdiff := close (w:=3) lk uk rk vk
  have mdiff := close (w:=3) lm um rm vm
  push_cast at jdiff kdiff mdiff
  rw [abs_le] at jdiff kdiff mdiff
  have hl₂ := log_pos (by norm_num : (1:ℝ)<2)
  have dl : |log n-log N| ≤ 7*log 2 := by
    unfold n N;rw [en,eN,abs_le];constructor <;> linarith
  have lk' : 0 ≤ z n (value k₁) := div_nonneg (log_nonneg (by exact_mod_cast ak.le)) ln.le
  have lm' : 0 ≤ z n (value m₁) := div_nonneg (log_nonneg (by exact_mod_cast am.le)) ln.le
  have he : form p (value m₂) (value k₂) = N := by unfold N form;ring
  unfold permitted
  rw [he]
  apply MX87.transfer a.sm a.room h'.1 h'.2 dl ln (MX87.broad a.sm' a.room h.1 h.2).2 h₀ hmin lk' lm' tn tN
  all_goals
    change |z n _ * log n - z N _ * log N| ≤ _
    rw [z,z,div_mul_cancel₀ _ ln.ne',div_mul_cancel₀ _ lN.ne',abs_le]
    constructor <;> linarith

theorem part_mem {w : Triple} (s : Span H S b) (h : w ∈ parts S i) :
    value w ∈ ray H i := in_ray.mpr ⟨(s.mem _ (mem_filter.mp h).1).1,
      (s.mem _ (mem_filter.mp h).1).2.1,(mem_filter.mp h).2⟩

theorem assemble (a : MX53.Room H) (s : Span H S b) (v : Span H T c)
    {w y : Triple} (hj : j ∈ ray H l) (hm : w ∈ parts S i) (hk : y ∈ parts T d)
    (hp : live H j (value y) (value w)) (hg : permitted H B j (value y) (value w)) :
    ∃ A : MX87.Entry H B, ∀ X t q, block H X t l (parts S i) (parts T d) q =
      MX87.actual H X t q A.e A.S A.T := by
  let x : Four := ⟨value w,j,value y,1⟩
  let E := MX87.tag l d i
  have he : x.prod = form j (value y) (value w) := by simp [x,Four.prod,form,mul_assoc]
  obtain ⟨jp,jr,jl⟩ := in_ray.mp hj
  obtain ⟨kp,_,kl⟩ := in_ray.mp (part_mem v hk)
  obtain ⟨mp,_,ml⟩ := in_ray.mp (part_mem s hm)
  have pt : MX87.Point H x E := by
    have p := MX87.locate (H:=H) (x:=x) rfl (he.symm ▸ hp.1) (he.symm ▸ hp.2)
    simpa only [x,jl,kl,ml,E] using p
  have hz : 13/100 ≤ MX48.slope x x.j := by
    change 13/100 ≤ z x.prod j
    rw [he]
    exact minz a jp jr (den jp kp mp).1 (hp.2.trans (Nat.div_le_self ..))
  have h' : MX87.usable (MX87.width87 H x.prod B) (MX48.slope x x.j) (MX48.slope x x.k) := by
    change MX87.usable _ (z x.prod j) (z x.prod (value y))
    rw [he];exact hg
  have hs : (parts S i).image value ⊆ MX83.mAxis H E := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    simpa [MX83.mAxis,MX77.m0,E,MX87.tag,MX48.low,MX48.row,ray] using part_mem s hz
  have ht : (parts T d).image value ⊆ MX87B.binK H E false := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    have hv := part_mem v hz
    obtain ⟨h1,h2⟩ := upper hv
    have eq : MX83.kStart E=2^d := by simp [MX83.kStart,E,MX87.tag,MX48.low,MX48.row]
    rw [MX87B.binK,MX87B.avail,eq]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨h1,by omega⟩,(mem_filter.mp hv).2⟩,
      decide_eq_false (not_le.mpr h2)⟩
  refine ⟨⟨E,x,_,_,pt,hz,h',hs,ht⟩,?_⟩
  intro X t q
  have eq : MX83.jAxis H E = ray H l := by simp [MX83.jAxis,ray,E,MX87.tag,MX48.low,MX48.row]
  unfold MX87.actual block
  dsimp only
  rw [eq];rfl
end MX88
