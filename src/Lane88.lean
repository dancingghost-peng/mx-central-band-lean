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


set_option linter.unusedSimpArgs false
open MX87 (value Triple)
theorem zp {u v n : ℕ} (h : 0<u) (h' : 0<v) : z n (u*v) = z n u + z n v := by
  rw [z,z,z,Nat.cast_mul,log_mul (by positivity) (by positivity),add_div]

theorem expand5 (s : Fin 5 → Finset ℕ) (g : ℕ → ℝ) :
    evals s g = ∑ x0 ∈ s 0, ∑ x1 ∈ s 1, ∑ x2 ∈ s 2, ∑ x3 ∈ s 3, ∑ x4 ∈ s 4, g (x0*x1*x2*x3*x4) := by
  rw [head]
  apply sum_congr rfl
  intro x0 _
  rw [head]
  apply sum_congr rfl
  intro x1 _
  rw [head]
  apply sum_congr rfl
  intro x2 _
  rw [head]
  apply sum_congr rfl
  intro x3 _
  rw [head]
  apply sum_congr rfl
  intro x4 _
  rw [zeroth]
  simp only [mul_one,mul_assoc]

theorem calc5 (x : Vec 5) : mul x = x 0*x 1*x 2*x 3*x 4 := by
  unfold mul
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

def σlane5_0 : Equiv.Perm (Fin 5) :=
  ⟨![0,1,2,3,4],![0,1,2,3,4],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

theorem lane5_0 {a x : Vec 5} (hx : x ∈ cube (axes H a))
    (hp : window H (H/2) (mul x))
    (hg : MX87margin.usable (MX87.width87 H (mul x) (|B|+70)) (z (mul x) (x 0)) (z (mul x) (x 4))) :
    Noncentral H B a := by
  have hm (i : Fin 5) : x i ∈ ray H (a i) := cmem.mp hx _
  have he : form (x 0) (value (⟨x 4,1,1⟩ : Triple)) (value (⟨x 1,x 2,x 3⟩ : Triple)) = mul x := by
    rw [calc5]
    simp only [form,value]
    ring
  refine ⟨a 0,_,_,tri (ray H (a 1)) (ray H (a 2)) (ray H (a 3)),mono (ray H (a 4)),three H (a 1) (a 2) (a 3),one H (a 4),?_,
    x 0,hm _,⟨x 1,x 2,x 3⟩,?_,⟨x 4,1,1⟩,?_,?_,?_⟩
  · intro g
    rw [perm _ _ σlane5_0,expand5]
    simp only [mono,pair,tri,sum_product,sum_singleton]
    apply sum_congr rfl
    intro y0 _
    apply sum_congr rfl
    intro y1 _
    apply sum_congr rfl
    intro y2 _
    apply sum_congr rfl
    intro y3 _
    apply sum_congr rfl
    intro y4 _
    simp only [value,form]
    congr 1
    ring
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,hm _⟩
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,trivial,trivial⟩
  · unfold live;rw [he];exact hp
  · unfold ok
    rw [he]
    have po (i : Fin 5) : 0 < x i := lt_trans Nat.zero_lt_one (ra hx i).1
    simp only [value,mul_one]

    exact hg

def σlane5_1 : Equiv.Perm (Fin 5) :=
  ⟨![2,0,1,3,4],![1,2,0,3,4],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

theorem lane5_1 {a x : Vec 5} (hx : x ∈ cube (axes H a))
    (hp : window H (H/2) (mul x))
    (hg : MX87margin.usable (MX87.width87 H (mul x) (|B|+70)) (z (mul x) (x 2)) (z (mul x) (x 4))) :
    Noncentral H B a := by
  have hm (i : Fin 5) : x i ∈ ray H (a i) := cmem.mp hx _
  have he : form (x 2) (value (⟨x 4,1,1⟩ : Triple)) (value (⟨x 0,x 1,x 3⟩ : Triple)) = mul x := by
    rw [calc5]
    simp only [form,value]
    ring
  refine ⟨a 2,_,_,tri (ray H (a 0)) (ray H (a 1)) (ray H (a 3)),mono (ray H (a 4)),three H (a 0) (a 1) (a 3),one H (a 4),?_,
    x 2,hm _,⟨x 0,x 1,x 3⟩,?_,⟨x 4,1,1⟩,?_,?_,?_⟩
  · intro g
    rw [perm _ _ σlane5_1,expand5]
    simp only [mono,pair,tri,sum_product,sum_singleton]
    apply sum_congr rfl
    intro y0 _
    apply sum_congr rfl
    intro y1 _
    apply sum_congr rfl
    intro y2 _
    apply sum_congr rfl
    intro y3 _
    apply sum_congr rfl
    intro y4 _
    simp only [value,form]
    congr 1
    ring
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,hm _⟩
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,trivial,trivial⟩
  · unfold live;rw [he];exact hp
  · unfold ok
    rw [he]
    have po (i : Fin 5) : 0 < x i := lt_trans Nat.zero_lt_one (ra hx i).1
    simp only [value,mul_one]

    exact hg

def σlane5_2 : Equiv.Perm (Fin 5) :=
  ⟨![1,2,3,0,4],![3,0,1,2,4],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

theorem lane5_2 {a x : Vec 5} (hx : x ∈ cube (axes H a))
    (hp : window H (H/2) (mul x))
    (hg : MX87margin.usable (MX87.width87 H (mul x) (|B|+70)) (z (mul x) (x 1)) (z (mul x) (x 0)+z (mul x) (x 4))) :
    Noncentral H B a := by
  have hm (i : Fin 5) : x i ∈ ray H (a i) := cmem.mp hx _
  have he : form (x 1) (value (⟨x 0,x 4,1⟩ : Triple)) (value (⟨x 2,x 3,1⟩ : Triple)) = mul x := by
    rw [calc5]
    simp only [form,value]
    ring
  refine ⟨a 1,_,_,pair (ray H (a 2)) (ray H (a 3)),pair (ray H (a 0)) (ray H (a 4)),two H (a 2) (a 3),two H (a 0) (a 4),?_,
    x 1,hm _,⟨x 2,x 3,1⟩,?_,⟨x 0,x 4,1⟩,?_,?_,?_⟩
  · intro g
    rw [perm _ _ σlane5_2,expand5]
    simp only [mono,pair,tri,sum_product,sum_singleton]
    apply sum_congr rfl
    intro y0 _
    apply sum_congr rfl
    intro y1 _
    apply sum_congr rfl
    intro y2 _
    apply sum_congr rfl
    intro y3 _
    apply sum_congr rfl
    intro y4 _
    simp only [value,form]
    congr 1
    ring
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,trivial⟩
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,trivial⟩
  · unfold live;rw [he];exact hp
  · unfold ok
    rw [he]
    have po (i : Fin 5) : 0 < x i := lt_trans Nat.zero_lt_one (ra hx i).1
    simp only [value,mul_one]
    rw [zp (po _) (po _)]
    exact hg

def σlane5_3 : Equiv.Perm (Fin 5) :=
  ⟨![1,0,4,2,3],![1,0,3,4,2],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

theorem lane5_3 {a x : Vec 5} (hx : x ∈ cube (axes H a))
    (hp : window H (H/2) (mul x))
    (hg : MX87margin.usable (MX87.width87 H (mul x) (|B|+70)) (z (mul x) (x 1)) (z (mul x) (x 2)+z (mul x) (x 3))) :
    Noncentral H B a := by
  have hm (i : Fin 5) : x i ∈ ray H (a i) := cmem.mp hx _
  have he : form (x 1) (value (⟨x 2,x 3,1⟩ : Triple)) (value (⟨x 0,x 4,1⟩ : Triple)) = mul x := by
    rw [calc5]
    simp only [form,value]
    ring
  refine ⟨a 1,_,_,pair (ray H (a 0)) (ray H (a 4)),pair (ray H (a 2)) (ray H (a 3)),two H (a 0) (a 4),two H (a 2) (a 3),?_,
    x 1,hm _,⟨x 0,x 4,1⟩,?_,⟨x 2,x 3,1⟩,?_,?_,?_⟩
  · intro g
    rw [perm _ _ σlane5_3,expand5]
    simp only [mono,pair,tri,sum_product,sum_singleton]
    apply sum_congr rfl
    intro y0 _
    apply sum_congr rfl
    intro y1 _
    apply sum_congr rfl
    intro y2 _
    apply sum_congr rfl
    intro y3 _
    apply sum_congr rfl
    intro y4 _
    simp only [value,form]
    congr 1
    ring
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,trivial⟩
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,trivial⟩
  · unfold live;rw [he];exact hp
  · unfold ok
    rw [he]
    have po (i : Fin 5) : 0 < x i := lt_trans Nat.zero_lt_one (ra hx i).1
    simp only [value,mul_one]
    rw [zp (po _) (po _)]
    exact hg

def σlane5_4 : Equiv.Perm (Fin 5) :=
  ⟨![0,4,1,2,3],![0,2,3,4,1],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

theorem lane5_4 {a x : Vec 5} (hx : x ∈ cube (axes H a))
    (hp : window H (H/2) (mul x))
    (hg : MX87margin.usable (MX87.width87 H (mul x) (|B|+70)) (z (mul x) (x 0)) (z (mul x) (x 1)+z (mul x) (x 2)+z (mul x) (x 3))) :
    Noncentral H B a := by
  have hm (i : Fin 5) : x i ∈ ray H (a i) := cmem.mp hx _
  have he : form (x 0) (value (⟨x 1,x 2,x 3⟩ : Triple)) (value (⟨x 4,1,1⟩ : Triple)) = mul x := by
    rw [calc5]
    simp only [form,value]
    ring
  refine ⟨a 0,_,_,mono (ray H (a 4)),tri (ray H (a 1)) (ray H (a 2)) (ray H (a 3)),one H (a 4),three H (a 1) (a 2) (a 3),?_,
    x 0,hm _,⟨x 4,1,1⟩,?_,⟨x 1,x 2,x 3⟩,?_,?_,?_⟩
  · intro g
    rw [perm _ _ σlane5_4,expand5]
    simp only [mono,pair,tri,sum_product,sum_singleton]
    apply sum_congr rfl
    intro y0 _
    apply sum_congr rfl
    intro y1 _
    apply sum_congr rfl
    intro y2 _
    apply sum_congr rfl
    intro y3 _
    apply sum_congr rfl
    intro y4 _
    simp only [value,form]
    congr 1
    ring
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,trivial,trivial⟩
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,hm _⟩
  · unfold live;rw [he];exact hp
  · unfold ok
    rw [he]
    have po (i : Fin 5) : 0 < x i := lt_trans Nat.zero_lt_one (ra hx i).1
    simp only [value,mul_one]
    rw [zp (Nat.mul_pos (po _) (po _)) (po _),zp (po _) (po _)]
    exact hg

theorem expand6 (s : Fin 6 → Finset ℕ) (g : ℕ → ℝ) :
    evals s g = ∑ x0 ∈ s 0, ∑ x1 ∈ s 1, ∑ x2 ∈ s 2, ∑ x3 ∈ s 3, ∑ x4 ∈ s 4, ∑ x5 ∈ s 5, g (x0*x1*x2*x3*x4*x5) := by
  rw [head]
  apply sum_congr rfl
  intro x0 _
  rw [head]
  apply sum_congr rfl
  intro x1 _
  rw [head]
  apply sum_congr rfl
  intro x2 _
  rw [head]
  apply sum_congr rfl
  intro x3 _
  rw [head]
  apply sum_congr rfl
  intro x4 _
  rw [head]
  apply sum_congr rfl
  intro x5 _
  rw [zeroth]
  simp only [mul_one,mul_assoc]

theorem calc6 (x : Vec 6) : mul x = x 0*x 1*x 2*x 3*x 4*x 5 := by
  unfold mul
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

def σlane6_0 : Equiv.Perm (Fin 6) :=
  ⟨![0,1,2,3,4,5],![0,1,2,3,4,5],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

theorem lane6_0 {a x : Vec 6} (hx : x ∈ cube (axes H a))
    (hp : window H (H/2) (mul x))
    (hg : MX87margin.usable (MX87.width87 H (mul x) (|B|+70)) (z (mul x) (x 0)) (z (mul x) (x 4)+z (mul x) (x 5))) :
    Noncentral H B a := by
  have hm (i : Fin 6) : x i ∈ ray H (a i) := cmem.mp hx _
  have he : form (x 0) (value (⟨x 4,x 5,1⟩ : Triple)) (value (⟨x 1,x 2,x 3⟩ : Triple)) = mul x := by
    rw [calc6]
    simp only [form,value]
    ring
  refine ⟨a 0,_,_,tri (ray H (a 1)) (ray H (a 2)) (ray H (a 3)),pair (ray H (a 4)) (ray H (a 5)),three H (a 1) (a 2) (a 3),two H (a 4) (a 5),?_,
    x 0,hm _,⟨x 1,x 2,x 3⟩,?_,⟨x 4,x 5,1⟩,?_,?_,?_⟩
  · intro g
    rw [perm _ _ σlane6_0,expand6]
    simp only [mono,pair,tri,sum_product,sum_singleton]
    apply sum_congr rfl
    intro y0 _
    apply sum_congr rfl
    intro y1 _
    apply sum_congr rfl
    intro y2 _
    apply sum_congr rfl
    intro y3 _
    apply sum_congr rfl
    intro y4 _
    apply sum_congr rfl
    intro y5 _
    simp only [value,form]
    congr 1
    ring
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,hm _⟩
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,trivial⟩
  · unfold live;rw [he];exact hp
  · unfold ok
    rw [he]
    have po (i : Fin 6) : 0 < x i := lt_trans Nat.zero_lt_one (ra hx i).1
    simp only [value,mul_one]
    rw [zp (po _) (po _)]
    exact hg

def σlane6_1 : Equiv.Perm (Fin 6) :=
  ⟨![1,0,3,4,2,5],![1,0,4,2,3,5],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

theorem lane6_1 {a x : Vec 6} (hx : x ∈ cube (axes H a))
    (hp : window H (H/2) (mul x))
    (hg : MX87margin.usable (MX87.width87 H (mul x) (|B|+70)) (z (mul x) (x 1)) (z (mul x) (x 2)+z (mul x) (x 5))) :
    Noncentral H B a := by
  have hm (i : Fin 6) : x i ∈ ray H (a i) := cmem.mp hx _
  have he : form (x 1) (value (⟨x 2,x 5,1⟩ : Triple)) (value (⟨x 0,x 3,x 4⟩ : Triple)) = mul x := by
    rw [calc6]
    simp only [form,value]
    ring
  refine ⟨a 1,_,_,tri (ray H (a 0)) (ray H (a 3)) (ray H (a 4)),pair (ray H (a 2)) (ray H (a 5)),three H (a 0) (a 3) (a 4),two H (a 2) (a 5),?_,
    x 1,hm _,⟨x 0,x 3,x 4⟩,?_,⟨x 2,x 5,1⟩,?_,?_,?_⟩
  · intro g
    rw [perm _ _ σlane6_1,expand6]
    simp only [mono,pair,tri,sum_product,sum_singleton]
    apply sum_congr rfl
    intro y0 _
    apply sum_congr rfl
    intro y1 _
    apply sum_congr rfl
    intro y2 _
    apply sum_congr rfl
    intro y3 _
    apply sum_congr rfl
    intro y4 _
    apply sum_congr rfl
    intro y5 _
    simp only [value,form]
    congr 1
    ring
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,hm _⟩
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,trivial⟩
  · unfold live;rw [he];exact hp
  · unfold ok
    rw [he]
    have po (i : Fin 6) : 0 < x i := lt_trans Nat.zero_lt_one (ra hx i).1
    simp only [value,mul_one]
    rw [zp (po _) (po _)]
    exact hg

def σlane6_2 : Equiv.Perm (Fin 6) :=
  ⟨![2,0,1,5,3,4],![1,2,0,4,5,3],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

theorem lane6_2 {a x : Vec 6} (hx : x ∈ cube (axes H a))
    (hp : window H (H/2) (mul x))
    (hg : MX87margin.usable (MX87.width87 H (mul x) (|B|+70)) (z (mul x) (x 2)) (z (mul x) (x 3)+z (mul x) (x 4))) :
    Noncentral H B a := by
  have hm (i : Fin 6) : x i ∈ ray H (a i) := cmem.mp hx _
  have he : form (x 2) (value (⟨x 3,x 4,1⟩ : Triple)) (value (⟨x 0,x 1,x 5⟩ : Triple)) = mul x := by
    rw [calc6]
    simp only [form,value]
    ring
  refine ⟨a 2,_,_,tri (ray H (a 0)) (ray H (a 1)) (ray H (a 5)),pair (ray H (a 3)) (ray H (a 4)),three H (a 0) (a 1) (a 5),two H (a 3) (a 4),?_,
    x 2,hm _,⟨x 0,x 1,x 5⟩,?_,⟨x 3,x 4,1⟩,?_,?_,?_⟩
  · intro g
    rw [perm _ _ σlane6_2,expand6]
    simp only [mono,pair,tri,sum_product,sum_singleton]
    apply sum_congr rfl
    intro y0 _
    apply sum_congr rfl
    intro y1 _
    apply sum_congr rfl
    intro y2 _
    apply sum_congr rfl
    intro y3 _
    apply sum_congr rfl
    intro y4 _
    apply sum_congr rfl
    intro y5 _
    simp only [value,form]
    congr 1
    ring
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,hm _⟩
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,trivial⟩
  · unfold live;rw [he];exact hp
  · unfold ok
    rw [he]
    have po (i : Fin 6) : 0 < x i := lt_trans Nat.zero_lt_one (ra hx i).1
    simp only [value,mul_one]
    rw [zp (po _) (po _)]
    exact hg

def σlane6_3 : Equiv.Perm (Fin 6) :=
  ⟨![0,4,5,1,2,3],![0,3,4,5,1,2],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

theorem lane6_3 {a x : Vec 6} (hx : x ∈ cube (axes H a))
    (hp : window H (H/2) (mul x))
    (hg : MX87margin.usable (MX87.width87 H (mul x) (|B|+70)) (z (mul x) (x 0)) (z (mul x) (x 1)+z (mul x) (x 2)+z (mul x) (x 3))) :
    Noncentral H B a := by
  have hm (i : Fin 6) : x i ∈ ray H (a i) := cmem.mp hx _
  have he : form (x 0) (value (⟨x 1,x 2,x 3⟩ : Triple)) (value (⟨x 4,x 5,1⟩ : Triple)) = mul x := by
    rw [calc6]
    simp only [form,value]
    ring
  refine ⟨a 0,_,_,pair (ray H (a 4)) (ray H (a 5)),tri (ray H (a 1)) (ray H (a 2)) (ray H (a 3)),two H (a 4) (a 5),three H (a 1) (a 2) (a 3),?_,
    x 0,hm _,⟨x 4,x 5,1⟩,?_,⟨x 1,x 2,x 3⟩,?_,?_,?_⟩
  · intro g
    rw [perm _ _ σlane6_3,expand6]
    simp only [mono,pair,tri,sum_product,sum_singleton]
    apply sum_congr rfl
    intro y0 _
    apply sum_congr rfl
    intro y1 _
    apply sum_congr rfl
    intro y2 _
    apply sum_congr rfl
    intro y3 _
    apply sum_congr rfl
    intro y4 _
    apply sum_congr rfl
    intro y5 _
    simp only [value,form]
    congr 1
    ring
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,trivial⟩
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,hm _⟩
  · unfold live;rw [he];exact hp
  · unfold ok
    rw [he]
    have po (i : Fin 6) : 0 < x i := lt_trans Nat.zero_lt_one (ra hx i).1
    simp only [value,mul_one]
    rw [zp (Nat.mul_pos (po _) (po _)) (po _),zp (po _) (po _)]
    exact hg

theorem expand7 (s : Fin 7 → Finset ℕ) (g : ℕ → ℝ) :
    evals s g = ∑ x0 ∈ s 0, ∑ x1 ∈ s 1, ∑ x2 ∈ s 2, ∑ x3 ∈ s 3, ∑ x4 ∈ s 4, ∑ x5 ∈ s 5, ∑ x6 ∈ s 6, g (x0*x1*x2*x3*x4*x5*x6) := by
  rw [head]
  apply sum_congr rfl
  intro x0 _
  rw [head]
  apply sum_congr rfl
  intro x1 _
  rw [head]
  apply sum_congr rfl
  intro x2 _
  rw [head]
  apply sum_congr rfl
  intro x3 _
  rw [head]
  apply sum_congr rfl
  intro x4 _
  rw [head]
  apply sum_congr rfl
  intro x5 _
  rw [head]
  apply sum_congr rfl
  intro x6 _
  rw [zeroth]
  simp only [mul_one,mul_assoc]

theorem calc7 (x : Vec 7) : mul x = x 0*x 1*x 2*x 3*x 4*x 5*x 6 := by
  unfold mul
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

def σlane7_0 : Equiv.Perm (Fin 7) :=
  ⟨![0,4,5,6,1,2,3],![0,4,5,6,1,2,3],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩

theorem lane7_0 {a x : Vec 7} (hx : x ∈ cube (axes H a))
    (hp : window H (H/2) (mul x))
    (hg : MX87margin.usable (MX87.width87 H (mul x) (|B|+70)) (z (mul x) (x 0)) (z (mul x) (x 1)+z (mul x) (x 2)+z (mul x) (x 3))) :
    Noncentral H B a := by
  have hm (i : Fin 7) : x i ∈ ray H (a i) := cmem.mp hx _
  have he : form (x 0) (value (⟨x 1,x 2,x 3⟩ : Triple)) (value (⟨x 4,x 5,x 6⟩ : Triple)) = mul x := by
    rw [calc7]
    simp only [form,value]
    ring
  refine ⟨a 0,_,_,tri (ray H (a 4)) (ray H (a 5)) (ray H (a 6)),tri (ray H (a 1)) (ray H (a 2)) (ray H (a 3)),three H (a 4) (a 5) (a 6),three H (a 1) (a 2) (a 3),?_,
    x 0,hm _,⟨x 4,x 5,x 6⟩,?_,⟨x 1,x 2,x 3⟩,?_,?_,?_⟩
  · intro g
    rw [perm _ _ σlane7_0,expand7]
    simp only [mono,pair,tri,sum_product,sum_singleton]
    apply sum_congr rfl
    intro y0 _
    apply sum_congr rfl
    intro y1 _
    apply sum_congr rfl
    intro y2 _
    apply sum_congr rfl
    intro y3 _
    apply sum_congr rfl
    intro y4 _
    apply sum_congr rfl
    intro y5 _
    apply sum_congr rfl
    intro y6 _
    simp only [value,form]
    congr 1
    ring
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,hm _⟩
  · simp only [mono,pair,tri,mem_product,mem_singleton];exact ⟨hm _,hm _,hm _⟩
  · unfold live;rw [he];exact hp
  · unfold ok
    rw [he]
    have po (i : Fin 7) : 0 < x i := lt_trans Nat.zero_lt_one (ra hx i).1
    simp only [value,mul_one]
    rw [zp (Nat.mul_pos (po _) (po _)) (po _),zp (po _) (po _)]
    exact hg

end MX88
