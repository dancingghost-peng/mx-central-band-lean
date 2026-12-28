import Glue88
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


def Active (H : ℕ) (a x : Vec r) := x ∈ cube (axes H a) ∧ window H (H/2) (mul x)

theorem rough_mul {x : Vec r} (h : ∀ i, rough (cut H) (x i)) :
    rough (cut H) (mul x) := by
  intro p hp
  obtain ⟨pr,pd,hn⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨i,_,hi⟩ := (pr.prime.dvd_finsetProd_iff x).mp pd
  have hn' : x i ≠ 0 := by
    intro he;apply hn;exact prod_eq_zero (mem_univ i) he
  exact h i _ (Nat.mem_primeFactors.mpr ⟨pr,hi,hn'⟩)

def rest {r : ℕ} (a : Vec (r+1)) : Vec r := fun i => a i.succ
def leftover (H : ℕ) (a : Vec (r+1)) := cube (axes H (rest a))
def selected (H X t : ℕ) (a : Vec (r+1)) (y : Vec r) :=
  (ray H (a 0)).filter fun p => window H t (mul y*p) ∧ (mul y*p).Coprime X
def lim (r : ℕ) : ℕ := (2^24)^(r+1)

variable {a x : Vec (r+1)}

theorem first (e : Env H X t B) (hr : 4 ≤ r) (h : Active H a x) (ho : Monotone x) :
    1 < (2:ℕ)^a 0 ∧ cut H < 2*((2^a 0:ℕ):ℝ) ∧
    ∀ p ∈ ray H (a 0), p.Prime := by
  have hx : x 0 ∈ ray H (a 0) := cmem.mp h.1 _
  have lb := upper hx
  obtain ⟨hm,hg,_⟩ := in_ray.mp hx
  have hd := hg (x 0).minFac (Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩)
  have hv := hd.trans_le (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < x 0) (Nat.minFac_dvd _) : ((x 0).minFac:ℝ) ≤ x 0)
  have hl : 1 < (2:ℕ)^a 0 := by
    have : 0 < (2:ℕ)^a 0 := by positivity
    omega
  have hp : (2^a 0)^5 ≤ H := by
    have hu : (2^a 0)^(r+1) ≤ mul x := by
      simpa [mul] using (prod_le_prod' (s:=univ) (f:=fun _ => (2:ℕ)^a 0)
        (g:=x) (fun i _ => lb.1.trans (ho (Fin.zero_le i))))
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans
      (hu.trans (h.2.2.trans (Nat.div_le_self ..)))
  have hlog : Real.logb H (2^a 0:ℕ) ≤ 24/100 := by
    have hh := log_pos e.sm.bigR
    have ha := log_le_log (by positivity) (by exact_mod_cast hp : (((2^a 0:ℕ):ℝ))^5 ≤ H)
    rw [log_pow] at ha
    rw [Real.logb,div_le_iff₀ hh]
    push_cast at ha ⊢
    linarith
  refine ⟨hl,hv.trans (by exact_mod_cast lb.2),?_⟩
  intro p h
  exact MX87.prime_axis e.sm hlog (by positivity) (in_ray.mp h).1 (upper h).2 (in_ray.mp h).2.1

variable (enc : Vec r → ℕ) (inj : Function.Injective enc)
def decode (enc : Vec r → ℕ) := Function.invFun enc

include inj in
theorem uncode (i : ℕ) (h : i ∈ (leftover H a).image enc) :
    decode enc i ∈ leftover H a ∧ enc (decode enc i) = i := by
  obtain ⟨y,hx,rfl⟩ := mem_image.mp h
  rw [decode,Function.leftInverse_invFun inj y]
  exact ⟨hx,rfl⟩

def central (enc : Vec r → ℕ) (e : Env H X t B) (hr : 4 ≤ r)
    (h : Active H a x) (ho : Monotone x) : MX87.Central H X where
  I := (leftover H a).image enc
  J := fun _ => 2^a 0
  b := fun i => mul (decode enc i)
  P := fun i => selected H X t a (decode enc i)
  prime := fun _ _ => ⟨(first e hr h ho).1,(first e hr h ho).2.1⟩
  valid := by
    intro i _ p hp
    obtain ⟨hu,⟨_,hv⟩,cw⟩ := mem_filter.mp hp
    have := e.hx
    have := e.ht
    have := e.room.big
    exact ⟨mem_Ico.mpr (upper hu),(first e hr h ho).2.2 _ hu,by omega,cw⟩

variable (e : Env H X t B) (hr : 4 ≤ r) (h : Active H a x) (ho : Monotone x)
include inj in
theorem identify (Q : Finset ℕ) :
    (central enc e hr h ho).cost Q = normQ Q (charge H X t a) := by
  unfold MX87.Central.cost normQ
  apply sum_congr rfl
  intro q _
  change |∑ i ∈ (leftover H a).image enc, ∑ p ∈ selected H X t a (decode enc i),
      residue X q (mul (decode enc i)*p)| = _
  rw [sum_image inj.injOn,charge,head]
  unfold evals
  conv_rhs => arg 1;rw [sum_comm]
  apply congrArg abs
  apply sum_congr rfl
  intro y _
  rw [decode,Function.leftInverse_invFun inj y,selected,sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [hit,MX83.interval83,window,mul_comm p (mul y)]
  split_ifs <;> grind

include inj in
theorem place : Nonempty (MX87.Placement (central enc e hr h ho) ({()} : Finset Unit) r) := by
  refine ⟨⟨fun _ => (),decode enc,fun _ => 2^a 0,fun _ i => 2^a i.succ,?_,?_,?_⟩⟩
  · intro i hi
    refine ⟨mem_singleton_self _,rfl,fun j => ?_⟩
    have hv := (uncode enc inj i (a:=a) (H:=H) hi).1
    have h₁ : decode enc i j ∈ ray H (a j.succ) := cmem.mp hv _
    obtain ⟨hp,hg,_⟩ := in_ray.mp h₁
    have hu : 2*2^a j.succ ≤ H := by
      have hx := (props h.1).2.2 j.succ
      have ll := (upper (show x j.succ ∈ ray H (a j.succ) from cmem.mp h.1 _)).1
      have := h.2.2
      omega
    have hm := (upper h₁).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hg⟩,hp,
      by exact_mod_cast hm.le⟩
  · intro i hi j hj h'
    have ei := (uncode enc inj i (a:=a) (H:=H) hi).2
    have ej := (uncode enc inj j (a:=a) (H:=H) hj).2
    exact ei.symm.trans ((congrArg enc (Prod.mk.inj h').2).trans ej)
  · intro _ _
    have hv : (∏ i, (2:ℕ)^a i) ≤ mul x :=
      prod_le_prod' fun i _ => (upper (show x i ∈ ray H (a i) from cmem.mp h.1 _)).1
    rw [Fin.prod_univ_succ] at hv
    exact hv.trans (h.2.2.trans (Nat.div_le_self ..))


include inj in
theorem fibers (m : ℕ) (hm : m ∈ Icc 1 (2*H)) :
    (central enc e hr h ho).fiberCount m ≤ lim r := by
  let A := central enc e hr h ho
  let D := A.axis.filter fun u => A.shift u=m
  let f := fun u : Σ _ : ℕ, ℕ => (Fin.cons u.2 (decode enc u.1) : Vec (r+1))
  have info (u : Σ _ : ℕ, ℕ) (hu : u ∈ D) :
      f u ∈ words H (r+1) ∧ mul (f u) = X-m ∧ 0 < X-m ∧ X-m ≤ H := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hu
    obtain ⟨hi,hp⟩ := mem_sigma.mp ha
    have hv := (uncode enc inj u.1 (a:=a) (H:=H) hi).1
    obtain ⟨hl,hw,_⟩ := mem_filter.mp (show u.2 ∈ selected H X t a (decode enc u.1) from hp)
    have hx : f u ∈ cube (axes H a) := by
      apply cmem.mpr
      intro j
      cases j using Fin.cases with
      | zero => simpa [f,axes,ray] using hl
      | succ j => simpa [f,axes,rest] using cmem.mp hv j
    have he : mul (f u) = mul (decode enc u.1)*u.2 := by
      simp [mul,Fin.prod_univ_succ,f,mul_comm]
    change X-mul (decode enc u.1)*u.2 = m at hb
    rw [←he] at hb hw
    have ht := hw.2
    have hX := e.hx
    have hh := e.ht
    have h₁ := props hx
    exact ⟨cmem.mpr (fun i => bmem.mpr ⟨(ra hx i).1,by have := h₁.2.2 i;omega,
      (ra hx i).2.1⟩),by omega,by have := h₁.1;omega,by omega⟩
  have hi : Set.InjOn f ↑D := by
    rintro ⟨i,p⟩ h₁ ⟨j,q⟩ h₂ he
    have ei := (uncode enc inj i (a:=a) (H:=H) (mem_sigma.mp (mem_filter.mp h₁).1).1).2
    have ej := (uncode enc inj j (a:=a) (H:=H) (mem_sigma.mp (mem_filter.mp h₂).1).1).2
    have ep : p=q := by simpa [f] using congrFun he 0
    have ey : decode enc i = decode enc j := by
      ext k
      simpa [f] using congrFun he k.succ
    have : i=j := ei.symm.trans ((congrArg enc ey).trans ej)
    rw [this,ep]
  change D.card ≤ _
  by_cases hn : D.Nonempty
  · obtain ⟨u,hu⟩ := hn
    obtain ⟨hw,he,hh,hl⟩ := info u hu
    have hrough := (props (word_axis hw).2).2.1
    rw [he] at hrough
    have hdiv := MX53.few e.sm.bigR hh (hl.trans (Nat.le_self_pow (by decide) H)) hrough
    have hC : (X-m).divisors.card ≤ 2^24 := by unfold MX53.B at hdiv;exact_mod_cast hdiv
    have sub : D.image f ⊆ (words H (r+1)).filter (fun x => mul x=X-m) := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨(info u hu).1,(info u hu).2.1⟩
    rw [←card_image_of_injOn hi]
    exact (card_le_card sub).trans ((divisors _ hh).trans (Nat.pow_le_pow_left hC _))
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact Nat.zero_le _

def onePrice (H Z r : ℕ) := MX87.mass87 H r * MX87.pay87 H Z +
   (lim r:ℝ)*MX87.charge87 H*MX87.loss87 H

theorem central_cost (e : Env H X t B) (hr : 4 ≤ r) (h : Active H a x) (ho : Monotone x)
    (bt : MX87.Brun87) {Z : ℕ} (hz : 1 < Z) (hl : 1 ≤ log Z) (hm : log H ≤ Z) :
    normQ (moduli H X B) (charge H X t a) ≤ onePrice H Z r := by
  obtain ⟨enc,hi⟩ := Countable.exists_injective_nat (Vec r)
  obtain ⟨f⟩ := place enc hi e hr h ho
  have s : MX49.Small H 1 := by
    refine ⟨e.sm.big,e.sm.tiny,e.sm.loss,?_⟩
    linarith [e.sm.loss,log_nonneg e.room.oneL]
  rw [←identify enc hi e hr h ho]
  have hh := MX87.aggregate bt e.room s e.hX.le (MX55.small_moduli H X B) hz hl hm
    (fibers enc hi e hr h ho) f (show (({()} : Finset Unit).card:ℝ) ≤ 1 by simp)
  simpa only [one_mul,onePrice] using hh
end MX88
