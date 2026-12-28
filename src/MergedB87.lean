import Projection86
/- Drafts 84 and 85, generalized to arbitrary independent subsets of the
   two product axes. All proofs below are re-elaborated. Only the complete
   rough J interval is kept in the character sum. -/
open Finset
noncomputable section
namespace MX87B
open MX MX83 MX19 MX48 Real MX49
structure Picks where
  outer : Finset ℕ
  inner : Finset ℕ
def binM (H : ℕ) (e : Ax) (l : Picks) := (mAxis H e).filter (· ∈ l.outer)
def avail (H : ℕ) (e : Ax) := roughAxis H (kStart e) (4*kStart e)
def binK (H : ℕ) (e : Ax) (δ : Bool) :=
  (avail H e).filter fun k => decide (2*kStart e ≤ k) = δ
def slice (H : ℕ) (e : Ax) (δ : Bool) (l : Picks) :=
  (binK H e δ).filter (· ∈ l.inner)
theorem klim {H n : ℕ} {e : Ax} (hn : n ∈ avail H e) :
    0 < n ∧ kStart e ≤ n ∧ n < 4*kStart e ∧ rough (cut H) n := by
  obtain ⟨h,a,b⟩ := mem_filter.mp hn
  exact ⟨by omega,(mem_Ico.mp h).1,(mem_Ico.mp h).2,b⟩
theorem insideK {H n : ℕ} {e : Ax} (r : Bool) (hn : n ∈ binK H e r) :
    kBase e r ≤ n ∧ n < 2*kBase e r := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hn
  obtain ⟨_,hl,hr,_⟩ := klim ha
  cases r
  · exact ⟨hl,lt_of_not_ge (of_decide_eq_false hb)⟩
  · exact ⟨of_decide_eq_true hb,by simp only [kBase,if_true];omega⟩
structure Setup87 (H : ℕ) (_t : ℕ) (_B : ℝ) (e : Ax) (_y : Four) : Prop where
  prime : ∀ j ∈ jAxis H e, Nat.Prime j

open MX77 (m0)
structure Lengths87 (H : ℕ) (e : Ax) (r : Bool) (d : ℕ) (z b v : ℝ) : Prop where
  big : 4 ≤ H
  tiny : logb H 2 ≤ ε
  q : 1/2-2*ε ≤ logb H (Qs d).n ∧ logb H (Qs d).n ≤ 1/2+2*ε
  box : MXB72.BBox 0 z b v
  Jl : z-2*ε ≤ logb H (jBase e)
  Jh : logb H (jBase e) ≤ z
  Kl : b-4*ε ≤ logb H (kBase e r)
  Kh : logb H (kBase e r) ≤ b+ε
  Ml : v-2*ε ≤ logb H (m0 e)
  Mh : logb H (m0 e) ≤ v
  mq : m0 e ≤ (Qs d).n
  rate : logScale H^400 ≤ (↑(kBase e r*jBase e):ℝ)/(Qs d).n

def layerCost (H X t q : ℕ) (e : Ax) (δ : Bool) (l : Picks) :=
  -(1:ℝ)/4 * ∑ p ∈ jAxis H e, ∑ m ∈ binM H e l,
    ∑ n ∈ slice H e δ l, interval83 H X t q (n*(p*m))


end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

def encode (z : ℕ × ℕ × ℕ) : Four := ⟨z.2.1,z.1,z.2.2,1⟩

theorem encode_inj : Function.Injective encode :=
  Function.LeftInverse.injective (g:=fun x => (x.j,x.u,x.k)) (fun _ => rfl)

def support (H X : ℕ) (e : Ax) (δ : Bool) (l : Picks) :=
  (((jAxis H e ×ˢ binM H e l ×ˢ slice H e δ l).image encode).filter
    (fun x => x.prod.Coprime X))

theorem supp_iff :
    x ∈ support H X e δ l ↔
      x.u ∈ binM H e l ∧ x.j ∈ jAxis H e ∧ x.k ∈ slice H e δ l ∧ x.v=1 ∧
      x.u.Coprime X ∧ x.j.Coprime X ∧ x.k.Coprime X := by
  rw [support,mem_filter]
  constructor
  · rintro ⟨ha,hx⟩
    obtain ⟨⟨p,m,n⟩,h,rfl⟩ := mem_image.mp ha
    simp only [mem_product] at h
    simp only [Four.prod,encode,mul_one,Nat.coprime_mul_iff_left] at hx
    exact ⟨h.2.1,h.1,h.2.2,rfl,hx.2,hx.1.2,hx.1.1⟩
  rintro ⟨hm,hp,hn,hv,h₁,h₂,h₃⟩
  exact ⟨mem_image.mpr ⟨(x.j,x.u,x.k),mem_product.mpr ⟨hp,mem_product.mpr ⟨hm,hn⟩⟩,
    by cases x; simp_all only [encode]⟩,
    by rw [Four.prod,hv,mul_one,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
       exact ⟨⟨h₃,h₂⟩,h₁⟩⟩

theorem kp (e : Ax) (δ : Bool) : 0<kBase e δ := by
  unfold kBase kStart low MX48.row
  split <;> positivity
theorem jp (e : Ax) : 0<jBase e := by unfold jBase low MX48.row;positivity
theorem mp (e : Ax) : 0<m0 e := by unfold m0 low MX48.row;positivity

def grid (H X : ℕ) (e : Ax) (δ : Bool) (l : Picks) (hw : 0<W) : Grid where
  all := support H X e δ l
  labels := {0}
  label := fun _ => 0
  base := fun _ => ⟨m0 e,jBase e,kBase e δ,1⟩
  W := W
  hw := hw
  member := fun _ _ => mem_singleton_self _
  span := by
    intro x hx
    obtain ⟨hm,hp,hn,hv,_⟩ := supp_iff.mp hx
    exact ⟨⟨mp e,mem_Ico.mp (mem_filter.mp (mem_filter.mp hm).1).1⟩,
      ⟨jp e,mem_Ico.mp (mem_filter.mp hp).1⟩,
      ⟨kp e δ,insideK δ (mem_filter.mp hn).1⟩,by change Inside 1 x.v;rw [hv];exact ⟨by decide,le_rfl,by decide⟩⟩

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

theorem permutation (x : Four) (X t q H : ℕ) :
    (if x.prod.Coprime X then
      if Labels.lower H < x.prod ∧ x.prod ≤ t then
        if 1≤x.prod ∧ x.prod ≤ t then -(1:ℝ)/4*residue X q x.prod else 0
      else 0 else 0) = -(1:ℝ)/4*interval83 H X t q x.prod := by
  unfold interval83
  split_ifs <;> first | rfl | omega | ring

theorem active84 (H X t q : ℕ) (e : Ax) (δ : Bool) (l : Picks) (hw : 0<W) :
    layerCost H X t q e δ l =
      signedRows ((grid H X e δ l hw).active (Labels.lower H) t) X q t := by
  rw [signedRows,Grid.active]
  change _ = ∑ x ∈ (support H X e δ l).filter _, _
  rw [sum_filter,support,sum_filter,sum_image encode_inj.injOn]
  simp_rw [permutation _ X t q H]
  rw [←mul_sum,sum_product,layerCost]
  apply congrArg (fun s : ℝ => -(1:ℝ)/4 * s)
  apply sum_congr rfl
  intro p _
  rw [sum_product]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  simp only [encode,Four.prod,mul_one]
  rw [mul_assoc]

theorem full_label (H X : ℕ) (e : Ax) (δ : Bool) (l : Picks) (hw : 0<W) :
    Labelled (grid H X e δ l hw) := by
  intro x hx y hy _
  obtain ⟨hm,_,_,hv,hu,_⟩ := supp_iff.mp hx
  obtain ⟨_,hp,hn,_,_,hj,hk⟩ := supp_iff.mp hy
  exact ⟨supp_iff.mpr ⟨hm,hp,hn,hv,hu,hj,hk⟩,rfl⟩

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

open MX50 (width)
theorem point (hx : x ∈ support H X e δ l)
    (hs : size3 e δ ≤ H) :
    0 < x.prod ∧ x.prod ≤ 8*H ∧ rough (cut H) x.prod := by
  obtain ⟨hm,hp,hn,hv,_⟩ := supp_iff.mp hx
  have hm' : x.u<2*m0 e := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hm).1).1).2
  have hp' : x.j<2*jBase e := (mem_Ico.mp (mem_filter.mp hp).1).2
  have hn₀ := (mem_filter.mp hn).1
  have hn' := (insideK δ hn₀).2
  obtain ⟨hk,_,_,hr⟩ := klim (mem_filter.mp hn₀).1
  have h₁ := (mem_filter.mp (mem_filter.mp hm).1).2.1
  have h₂ := (mem_filter.mp hp).2.1
  rw [Four.prod,hv,mul_one]
  refine ⟨by positivity,?_, MX53.rough_prod
    (MX53.rough_prod hr (mem_filter.mp hp).2.2) (mem_filter.mp (mem_filter.mp hm).1).2.2⟩
  exact (Nat.mul_le_mul (Nat.mul_le_mul hn'.le hp'.le) hm'.le).trans
    ((show 2*kBase e δ*(2*jBase e)*(2*m0 e) = 8*size3 e δ by unfold size3;ring).le.trans
      (Nat.mul_le_mul_left _ hs))

theorem fibre84 (a : MX53.Room H) (hs : size3 e δ ≤ H)
    (hn : n ∈ (support H X e δ l).image Four.prod) :
    (((support H X e δ l).filter (fun x => x.prod=n)).card:ℝ) ≤ MX53.B^3 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hu,hr⟩ := point hx hs
  have hh : 10 ≤ H := by exact_mod_cast (MX54.high_room a).2.1
  have h3 : x.prod ≤ H^3 := hu.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right H (by nlinarith))
  have h := MX53.few (by exact_mod_cast (show 1 < H from a.big)) hp h3 hr
  apply (Nat.cast_le.mpr (MX55.fiber_three _ hp)).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) h _

theorem cap84 (a : MX53.Room H) (hs : size3 e δ ≤ H) (X : ℕ) (l : Picks) (hw : 0<W) :
    ((grid H X e δ l hw).cap:ℝ) ≤ MX53.B^3 := by
  apply (Nat.le_floor_iff (by have := MX53.bp; positivity : 0 ≤ MX53.B^3)).mp
  apply Finset.sup_le
  intro n hn
  exact Nat.le_floor (fibre84 a hs (X:=X) (l:=l) hn)

theorem endpoint (a : MX53.Room H) (hs : size3 e δ ≤ H) (l : Picks) (hw : 0 < width H)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H) :
    (grid H X e δ l hw).endpoint Q X t ≤ 40*MX53.B^3*size H 18 := by
  let g := grid H X e δ l hw
  have hw' : (g.width t:ℝ) ≤ 32*size H (2*18+4) := by
    change (↑(2*(15*t/width H+1)):ℝ) ≤ _
    push_cast
    exact MX55.width_le a ht
  have hb := MX53.bp
  unfold Grid.endpoint
  apply (mul_le_mul (div_le_div_of_nonneg_right (cap84 a hs X l hw) (by norm_num : (0:ℝ) ≤ 4))
    (MX55.short_bound a hx hX hq hw') (by unfold Grid.mainCost;positivity) (by positivity)).trans
  exact le_of_eq (by ring)

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

open MX50 (width)
def total (C : Finset Four) (Q : Finset ℕ) (X t : ℕ) :=
  ∑ q ∈ Q, |signedRows C X q t|

theorem from_layer (a : MX53.Room H) (hs : size3 e δ ≤ H) (l : Picks) (hw : 0 < width H)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H)
    (hf : ∀ κ ∈ (grid H X e δ l hw).good (Labels.lower H) t,
      total ((grid H X e δ l hw).cell κ) Q X t ≤ size H 191) :
    (∑ q ∈ Q, |layerCost H X t q e δ l|) ≤
      (logScale H)^161 * size H 191 + 40*MX53.B^3*size H 18 := by
  have hpos := a.pos
  let g := grid H X e δ l hw
  let I := g.good (Labels.lower H) t
  have hv : (I.card:ℝ) ≤ logScale H^161 := by
    have ht' : I.card ≤ g.labels.card*(2*g.W)^4 := (card_le_card (filter_subset _ g.keys)).trans g.count
    apply le_trans (Nat.cast_le.mpr ht')
    change ((({0} : Finset ℕ).card * (2*width H)^4 : ℕ):ℝ) ≤ _
    rw [card_singleton,one_mul]
    push_cast
    exact MX53.fine a
  have hh : t < X := by have := a.big;omega
  apply le_trans (b:=(∑ q ∈ Q, ((∑ k ∈ I, |signedRows (g.cell k) X q t|) +
      |signedRows (g.fringe (Labels.lower H) t) X q t|)))
  · apply sum_le_sum
    intro q _
    rw [active84 H X t q e δ l hw,Grid.split]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_sum_le_sum_abs _ _) _)
  rw [sum_add_distrib,sum_comm]
  apply add_le_add _ ((g.endpoint_le Q (Labels.lower H) hh).trans (endpoint a hs l hw hx hX ht hq))
  apply le_trans (b:=∑ _k ∈ I, size H 191) (sum_le_sum hf)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hv (by unfold size;positivity)


end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

abbrev cell (H X : ℕ) (e : Ax) (δ : Bool) (l : Picks) (hw : 0<W) (κ : Key) :=
  (grid H X e δ l hw).cell κ

theorem cell_iff :
    x ∈ cell H X e δ l hw κ ↔
    x ∈ support H X e δ l ∧ 0=κ.1 ∧
    digit W (m0 e) x.u = κ.2.1.1 ∧ digit W (jBase e) x.j = κ.2.1.2 ∧
    digit W (kBase e δ) x.k = κ.2.2.1 ∧ digit W 1 x.v = κ.2.2.2 := by
  rw [cell,Grid.cell,mem_filter]
  rcases κ with ⟨k,⟨a,b⟩,c,d⟩
  simp only [Grid.key,grid,Prod.mk.injEq,and_assoc]

theorem swap84 (hx : x ∈ cell H X e δ l hw κ) (hy : y ∈ cell H X e δ l hw κ) :
    (⟨x.u,y.j,x.k,x.v⟩ : Four) ∈ cell H X e δ l hw κ := by
  obtain ⟨ha,hb,hc,_,hd,he⟩ := cell_iff.mp hx
  obtain ⟨hm,_,hn,hv,hu,_,hk⟩ := supp_iff.mp ha
  obtain ⟨hf,_,_,hg,_⟩ := cell_iff.mp hy
  obtain ⟨_,hp,_,_,_,hj,_⟩ := supp_iff.mp hf
  exact cell_iff.mpr ⟨supp_iff.mpr ⟨hm,hp,hn,hv,hu,hj,hk⟩,hb,hc,hg,hd,he⟩

theorem independent84 (H X : ℕ) (e : Ax) (δ : Bool) (l : Picks) (hw : 0<W) (κ : Key) :
    Independent (cell H X e δ l hw κ) := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  exact mem_image.mpr ⟨_,swap84 hx hy,rfl⟩

theorem live {z : Two} (hz : z ∈ (cell H X e δ l hw κ).image inn) :
    z.1 ∈ binK H e δ ∧ z.2 ∈ jAxis H e ∧ (times z).Coprime X := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨_,hp,hn,_,_,hj,hk⟩ := supp_iff.mp (cell_iff.mp hx).1
  exact ⟨(mem_filter.mp hn).1,hp,Nat.coprime_mul_iff_left.mpr ⟨hk,hj⟩⟩

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

open MX48 (Scale)
def ms (e : Ax) : Scale := ⟨m0 e,mp e⟩
def ks (e : Ax) (δ : Bool) : Scale := ⟨kBase e δ,kp e δ⟩
def ns (e : Ax) (δ : Bool) : Scale := ⟨kBase e δ*jBase e,Nat.mul_pos (kp e δ) (jp e)⟩

theorem small_side {z : Two} (hz : z ∈ (cell H X e δ l hw κ).image out) :
    z = (times z,1) ∧ times z ∈ binM H e l := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hm,_,_,hv,_⟩ := supp_iff.mp (cell_iff.mp hx).1
  simp only [times,out,hv,mul_one,hm,and_self]

theorem m_inside (hm : m ∈ Mset (cell H X e δ l hw κ)) :
    Inside (m0 e) m := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
  exact ⟨mp _,mem_Ico.mp (mem_filter.mp (mem_filter.mp (small_side hz).2).1).1⟩

theorem m_span (hm : m ∈ Mset (cell H X e δ l hw κ)) :
    m ∈ (ms e).span ∧ (ms e).val m = 1 := by
  obtain ⟨_,ha,hb⟩ := m_inside hm
  exact Scale.inside ⟨ha,by change m≤4*m0 e;omega⟩

theorem inner_span {z : Two} (hz : z ∈ (cell H X e δ l hw κ).image inn) :
    (times z ∈ (ns e δ).span ∧ (ns e δ).val (times z) = 1) ∧
    (z.1 ∈ (ks e δ).span ∧ (ks e δ).val z.1 = 1) := by
  obtain ⟨hn,hp,_⟩ := live hz
  have h₁ : Inside (kBase e δ) z.1 := ⟨kp _ _,insideK δ hn⟩
  have h₂ : Inside (jBase e) z.2 := ⟨jp _,mem_Ico.mp (mem_filter.mp hp).1⟩
  exact ⟨Scale.inside (MX48.product_span h₁ h₂),Scale.inside ⟨h₁.2.1,
    h₁.2.2.le.trans (Nat.mul_le_mul_right _ (by decide : 2≤4))⟩⟩

theorem beta_one (H X : ℕ) (e : Ax) (δ : Bool) (l : Picks) (hw : 0<W) (κ : Key) (m : ℕ) :
    beta (cell H X e δ l hw κ) m ≤ 1 := by
  unfold beta
  have hi : (((cell H X e δ l hw κ).image out).filter fun o => times o=m)
      ⊆ {(m,1)} := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_filter.mp hz
    exact mem_singleton.mpr ((small_side ha).1.trans (by rw [hb]))
  exact_mod_cast (card_le_card hi).trans_eq (card_singleton _)

theorem beta_cost (h : MX53.Room H) (X : ℕ) (e : Ax) (δ : Bool) (l : Picks)
    (hw : 0<W) (κ : Key) :
    beta2 (cell H X e δ l hw κ) ≤ (m0 e:ℝ)*logScale H := by
  let A := Mset (cell H X e δ l hw κ)
  have ha : A ⊆ Ico (m0 e) (2*m0 e) := fun _ hh => mem_Ico.mpr (m_inside hh).2
  have hh := card_le_card ha
  rw [Nat.card_Ico] at hh
  apply le_trans (b:=∑ _m ∈ A, (1:ℝ)^2)
  · exact sum_le_sum fun m _ =>
      pow_le_pow_left₀ (by unfold beta; positivity) (beta_one H X e δ l hw κ m) 2
  rw [sum_const,nsmul_eq_mul,one_pow,mul_one]
  exact (Nat.cast_le.mpr (by omega : A.card ≤ m0 e)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h.oneL)

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}
open MX48 (Scale qspan)
def cover (H X : ℕ) (e : Ax) (δ : Bool) (l : Picks) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (d : ℕ) :
    Cover (cell H X e δ l hw κ) (band Q d) where
  qs := (Qs d).span.erase 1
  ms := (ms e).span
  ψ₀ := (Qs d).val
  ψ := (ms e).val
  qsub := fun _ h => (qspan hq h).1
  msub := fun _ h => (m_span h).1
  qhi := fun _ h => (qspan hq h).2.ge
  mhi := fun _ h => (m_span h).2.ge
  qlo := fun _ _ => ContDiffBump.nonneg _
  mlo := fun _ _ => ContDiffBump.nonneg _
theorem smooth (hq : ∀ q ∈ Q, 1 < q) :
    Smooth (cover H X e δ l hw κ hq d) (ms e).test := by
  refine ⟨?_,fun _ => rfl,?_,?_⟩
  · intro q h
    obtain ⟨hne,hq'⟩ := mem_erase.mp h
    have := (mem_Icc.mp hq').1
    have : 0 < (Qs d).n := (Qs d).pos
    omega
  · intro m hm
    apply Scale.vanishes
    change m ∉ Icc (((ms e).n+1)/2) (5*(ms e).n) at hm
    rw [mem_Icc] at hm
    rcases (show 2*m ≤ (ms e).n ∨ 5*(ms e).n < m by omega) with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  · intro m hm
    change Complex.ofReal ((ms e).bump m) = 0
    rw [Scale.vanishes _ _ (Or.inl (by
      have : (m:ℝ) < 0 := by exact_mod_cast hm
      linarith [Nat.cast_nonneg (α:=ℝ) (ms e).n])),Complex.ofReal_zero]

def outer {h : Cover (cell H X e δ l hw κ) (band Q d)} (R : ℕ) : Window h R where
  T := ((records h R).image Rec.r) ×ˢ (ns e δ).span ×ˢ (ks e δ).span
  W := fun t => (ns e δ).val t.2.1 * (ks e δ).val t.2.2
  B := MX48.mult (cell H X e δ l hw κ)
  incl := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have hy := (mem_sigma.mp (mem_sigma.mp (mem_filter.mp hx).1).2).2
    obtain ⟨ha,hb⟩ := mem_product.mp hy
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_product.mpr
      ⟨(inner_span (mem_filter.mp ha).1).1.1,(inner_span (mem_filter.mp hb).1).2.1⟩⟩
  pos := fun _ _ => mul_nonneg (ContDiffBump.nonneg _) (ContDiffBump.nonneg _)
  major := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have hy := (mem_sigma.mp (mem_sigma.mp (mem_filter.mp hx).1).2).2
    obtain ⟨ha,hb⟩ := mem_product.mp hy
    change 1 ≤ (ns e δ).val (times x.2.2.1) * (ks e δ).val x.2.2.2.1
    rw [(inner_span (mem_filter.mp ha).1).1.2,(inner_span (mem_filter.mp hb).1).2.2,one_mul]
  mult := fun n => by exact_mod_cast MX48.mult_bound _ n

def radius (H : ℕ) (e : Ax) (δ : Bool) (d : ℕ) :=
  ⌊((ns e δ).n:ℝ)/((Qs d).n*logScale H^400)⌋₊
def charge (H X : ℕ) (e : Ax) (δ : Bool) (l : Picks) (hw : 0<W) (κ : Key)
    (hq : ∀ q ∈ Q,1<q) (d : ℕ) :=
  chargeWindow (ms e).test X (outer (h:=cover H X e δ l hw κ hq d) (radius H e δ d))

theorem energy_le (hq : ∀ q ∈ Q, 1 < q) (hc : ∀ q∈Q, X.Coprime q) :
    energy (cell H X e δ l hw κ) X (band Q d) ≤ charge H X e δ l hw κ hq d := by
  let c := cover H X e δ l hw κ hq d
  have hq' : ∀ q∈band Q d, 1<q ∧ X.Coprime q := fun q ht =>
    ⟨hq q (mem_filter.mp ht).1,hc q (mem_filter.mp ht).1⟩
  apply (enlarge c hq').trans
  have hp := smooth (d:=d) (κ:=κ) (hw:=hw) (H:=H) (X:=X) (e:=e) (δ:=δ) (l:=l) hq
  have he := congrArg Complex.re (poisson_first c _ hp X)
  rw [Complex.ofReal_re] at he
  rw [he]
  exact (charge_le c _ X (radius H e δ d) hp).trans
    (window_le _ _ (outer (h:=c) (radius H e δ d)) (independent84 H X e δ l hw κ))

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

theorem live_large {z : Two} (hz : z ∈ (cell H X e δ l hw κ).image inn) :
    1 < times z ∧ (times z).Coprime X ∧ rough (cut H) (times z) := by
  obtain ⟨hn,hp,hx⟩ := live hz
  obtain ⟨ha,_,_,hb⟩ := klim (mem_filter.mp hn).1
  have hc := (mem_filter.mp hp).2.1
  exact ⟨hc.trans_le (Nat.le_mul_of_pos_left _ ha),hx,
    MX53.rough_prod hb (mem_filter.mp hp).2.2⟩

theorem few_inner (hr : MX53.Room H) (hs : size3 e δ ≤ H)
    {z : Two} (hz : z ∈ (cell H X e δ l hw κ).image inn) :
    MX53.tau (times z) ≤ MX53.B := by
  obtain ⟨ha,_,hb⟩ := live_large hz
  have hc : (ns e δ).n ≤ H := (Nat.le_mul_of_pos_left _ (mp e)).trans hs
  have hm := (mem_Icc.mp (inner_span hz).1.1).2.trans (Nat.mul_le_mul_left _ hc)
  have hh : 10 ≤ H := by exact_mod_cast (MX54.high_room hr).2.1
  have h₃ : times z ≤ H^3 := hm.trans (by rw [pow_succ];exact Nat.mul_le_mul_right H (by nlinarith))
  exact MX53.few (by exact_mod_cast (show 1 < H from hr.big)) (Nat.zero_lt_one.trans ha) h₃ hb

theorem mult_bound (hr : MX53.Room H) (hs : size3 e δ ≤ H)
    (X : ℕ) (l : Picks) (hw : 0<W) (κ : Key) :
    (MX48.mult (cell H X e δ l hw κ):ℝ) ≤ MX53.B := by
  apply Nat.le_floor_iff (zero_le_one.trans MX53.bp) |>.mp
  apply Finset.sup_le
  intro n hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
  have h := (live_large ha).1
  apply Nat.le_floor
  exact (Nat.cast_le.mpr ((MX50.pairs _ (times a)).resolve_right (by omega))).trans
    (few_inner hr hs ha)

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

def kept (C : Finset Four) (v : ℕ) := (C.image inn).filter fun z => (times z).Coprime v
def column (A : Finset Two) (n : ℕ) := (A.filter fun z => z.1=n).image Prod.snd
theorem column_iff {A : Finset Two} : p ∈ column A n ↔ (n,p) ∈ A := by
  simp [column]

theorem facts (hy : Setup87 H t B e y)
    (hp : p ∈ column (kept (cell H X e δ l hw κ) v) n) :
    p.Prime ∧ cut H < (p:ℝ) ∧ p.Coprime (X*v) ∧ p < 2*jBase e ∧
      digit W (jBase e) p = κ.2.1.2 := by
  obtain ⟨he,hv⟩ := mem_filter.mp (column_iff.mp hp)
  obtain ⟨_,hj,hx⟩ := live he
  have ha := hy.prime _ hj
  have hb := mem_filter.mp hj
  refine ⟨ha,hb.2.2 _ (by rw [ha.primeFactors];exact mem_singleton_self _),
    Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_left.mp hx).2,
      (Nat.coprime_mul_iff_left.mp hv).2⟩,(mem_Ico.mp hb.1).2,?_⟩
  obtain ⟨x,hx,h⟩ := mem_image.mp he
  have : x.j=p := congrArg Prod.snd h
  rw [←this]
  exact (cell_iff.mp hx).2.2.2.1

theorem convex84 (hy : Setup87 H t B e y)
    (hp : p ∈ column (kept (cell H X e δ l hw κ) v) n)
    (hu : u ∈ column (kept (cell H X e δ l hw κ) v) n)
    (hl : p ≤ r) (hr : r ≤ u) (h : r.Prime) (hc : r.Coprime (X*v)) :
    r ∈ column (kept (cell H X e δ l hw κ) v) n := by
  obtain ⟨he,hv⟩ := mem_filter.mp (column_iff.mp hp)
  have hf := facts hy hp
  have hg := facts hy hu
  have hj : r ∈ jAxis H e := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp (live he).2.1).1).1.trans hl,
      hr.trans_lt hg.2.2.2.1⟩,h.one_lt,?_⟩
    rw [h.primeFactors]
    intro s hs
    rw [mem_singleton.mp hs]
    exact hf.2.1.trans_le (Nat.cast_le.mpr hl)
  have hd : digit W (jBase e) r = κ.2.1.2 :=
    le_antisymm ((MX54.mono_digit hr).trans_eq hg.2.2.2.2)
      (hf.2.2.2.2.symm.trans_le (MX54.mono_digit hl))
  obtain ⟨hX,hv'⟩ := Nat.coprime_mul_iff_right.mp hc
  apply column_iff.mpr
  refine mem_filter.mpr ⟨?_,Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mp hv).1,hv'⟩⟩
  obtain ⟨x,hx,hx'⟩ := mem_image.mp he
  obtain ⟨ha,hb,hh,_,hk,hs⟩ := cell_iff.mp hx
  obtain ⟨hm,_,hn,ht,hb',_,hk'⟩ := supp_iff.mp ha
  have hh' : x.k=n := congrArg Prod.fst hx'
  exact mem_image.mpr ⟨⟨x.u,r,x.k,x.v⟩,cell_iff.mpr
    ⟨supp_iff.mpr ⟨hm,hj,hn,ht,hb',hX,hk'⟩,hb,hh,hd,hk,hs⟩,
    Prod.ext hh' rfl⟩

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

open MX54 (PrimeSW prim Ch)
theorem colsum84 (A : Finset Two) (n : ℕ) (χ : Ch d) :
    ∑ z ∈ A.filter (fun z => z.1=n), χ (times z) =
      χ n * ∑ p ∈ column A n, χ p := by
  rw [column,sum_image,mul_sum]
  · apply sum_congr rfl
    intro z hz
    rw [times,(mem_filter.mp hz).2,Nat.cast_mul,map_mul]
  intro x hx y hy he
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

theorem colbound (hy : Setup87 H t B e y) (sw : PrimeSW H) (a : MX53.Room H)
    (hE : 0 < X*v) (he : X*v ≤ 50*H^2) (hz : 2*jBase e ≤ 25*H)
    (hd : 2 ≤ d) (hu : (d:ℝ) ≤ (logScale H)^400)
    {χ : Ch d} (hχ : χ ∈ prim d) (n : ℕ) :
    ‖∑ z ∈ (kept (cell H X e δ l hw κ) v).filter (fun z => z.1=n), χ (times z)‖ ≤
      (2*(jBase e:ℝ))/(logScale H)^404 := by
  let S := column (kept (cell H X e δ l hw κ) v) n
  have hL := a.pos
  rw [colsum84,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  change ‖∑ p ∈ S, χ p‖ ≤ _
  by_cases hs : S.Nonempty
  · let r := S.min' hs
    let u := S.max' hs
    have hl : r ∈ S := min'_mem _ hs
    have hr : u ∈ S := max'_mem _ hs
    have hub : u ≤ 2*jBase e := (facts hy hr).2.2.2.1.le
    have hEq : S = (Icc r u).filter fun p => p.Prime ∧ p.Coprime (X*v) := by
      ext p
      rw [mem_filter,mem_Icc]
      exact ⟨fun h => ⟨⟨min'_le _ _ h,le_max' _ _ h⟩,(facts hy h).1,(facts hy h).2.2.1⟩,
        fun h => convex84 hy hl hr h.1.1 h.1.2 h.2.1 h.2.2⟩
    rw [hEq]
    apply (sw d hd hu χ hχ _ hE he r u (facts hy hl).2.1 (min'_le _ _ hr) (hub.trans hz)).trans
    exact div_le_div_of_nonneg_right (by exact_mod_cast hub) (by positivity)
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,norm_zero]
  positivity

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

open MX54 (PrimeSW prim Ch Local value)
theorem local84 (hy : Setup87 H t B e y) (sw : PrimeSW H) (a : MX53.Room H)
    (hE : 0 < X*v) (he : X*v ≤ 50*H^2) (hz : (ns e δ).n ≤ H) :
    Local (cell H X e δ l hw κ) v (5*(ns e δ).n) ((logScale H)^400) := by
  intro d hd hu χ hχ
  let A := kept (cell H X e δ l hw κ) v
  have hm (z : Two) (ht : z ∈ A) : z.1 ∈ range (2*kBase e δ) :=
    mem_range.mpr (insideK δ (live (mem_filter.mp ht).1).1).2
  have hj : jBase e ≤ H := (Nat.le_mul_of_pos_left _ (kp e δ)).trans hz
  rw [value,← sum_filter]
  change ‖∑ z ∈ A, χ (times z)‖ ≤ _
  rw [←sum_fiberwise_of_maps_to (g:=Prod.fst) hm]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun n _ => colbound (l:=l) (δ:=δ) (hw:=hw) (κ:=κ) hy sw a hE he
    (by omega) hd hu hχ n).trans
  rw [sum_const,card_range,nsmul_eq_mul,ns]
  simp only
  push_cast
  have hp := a.pos
  have hh : 1 ≤ logScale H^4 := one_le_pow₀ a.oneL
  rw [show logScale H ^404 = logScale H ^400 * logScale H ^4 by rw [←pow_add]]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (kBase e δ:ℝ)*jBase e)]

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

def ratio (H : ℕ) (e : Ax) (δ : Bool) (d : ℕ) := ((ns e δ).n:ℝ)/(Qs d).n
def price (H : ℕ) (e : Ax) (δ : Bool) (d : ℕ) := cap H (m0 e) (ns e δ).n (Qs d).n

theorem rpos (H : ℕ) (e : Ax) (δ : Bool) (d : ℕ) : 0≤ratio H e δ d := by
  unfold ratio;positivity

open MX53 (fee Room arithmetic)
theorem fee_le (a : Room H) (hh : logScale H ^400 ≤ ratio H e δ d)
    {R : ℕ} (hr : R ≤ radius H e δ d) : fee H R ≤ price H e δ d := by
  have hl := a.pos
  have hu : (R:ℝ) ≤ ratio H e δ d/logScale H^400 := by
    unfold ratio
    rw [div_div]
    exact (Nat.cast_le.mpr hr).trans (Nat.floor_le (by positivity))
  have ht : (2*(R:ℝ)+1)*logScale H ^400 ≤ 3*ratio H e δ d := by
    linarith [(le_div_iff₀ (pow_pos hl 400)).mp hu]
  have hb : 3*MX53.B^2 ≤ logScale H := by linarith [a.mul,sq_nonneg MX53.B]
  have hu := arithmetic a
  have hp := zero_le_one.trans MX53.bp
  unfold price cap fee
  change _ ≤ (H:ℝ)*ratio H e δ d / logScale H^390
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (logScale H)^10)
  calc
    _ ≤ (MX53.B*(2*(R:ℝ)+1)) * (MX53.B * ((H:ℝ)*(logScale H)^9)) * (logScale H)^390 * (logScale H)^10 := by gcongr
    _ = (H:ℝ)*(logScale H)^9 * MX53.B^2 * ((2*(R:ℝ)+1)*(logScale H)^400) := by ring
    _ ≤ (H:ℝ)*(logScale H)^9 * MX53.B^2 * (3*ratio H e δ d) := by gcongr
    _ = (H:ℝ)*ratio H e δ d*(logScale H)^9 * (3*MX53.B^2) := by ring
    _ ≤ (H:ℝ)*ratio H e δ d*(logScale H)^9 * logScale H := by have := rpos H e δ d;gcongr
    _ = _ := by ring


end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}
open MX53
variable {R : ℕ}
theorem paired_le (a : MX53.Room H) (hv : size3 e δ ≤ H) (hX : X < 2*H) (hw : 0 < W) (κ : Key)
    (hq : ∀ q ∈ Q, 1 < q) (R : ℕ) :
    ‖paired (cover H X e δ l hw κ hq d) (ms e).test X (fun q u v => near q R u v)‖ ≤ fee H R := by
  let C := cell H X e δ l hw κ
  let h := cover H X e δ l hw κ hq d
  let S := (C.image inn).image times
  have hc : ∀ n ∈ S, 1 < n ∧ n.Coprime X := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    exact ⟨(live_large ha).1,(live_large ha).2.1⟩
  have hs : S ⊆ (ns e δ).span := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    exact (inner_span ha).1.1
  have ha : h.qs ⊆ (Qs d).span := erase_subset _ _
  have hu := linear_total (ms e) (ns e δ) (Qs d) S h.qs hX hv hc hs ha
  have hb := zero_le_one.trans bp
  unfold paired fee
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hb) (by positivity))
  rw [mul_sum,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q hh
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (MX50.shape_le (Qs d) q)).trans
  exact one_mod (ms e) h (smooth hq)
    (fun _ he => Nat.zero_lt_one.trans (live_large he).1) (fun _ he => few_inner a hv he) X R hh


end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

theorem first84 (a:MX53.Room H) (hv:size3 e δ≤H) (hq:∀ q∈Q,1<q) (hc:∀ q∈Q,X.Coprime q)
    (hk : κ∈(grid H X e δ l hw).good (Labels.lower H) t)
    (hh : size H 191 < total (cell H X e δ l hw κ) (band Q d) X t) :
    4*price H e δ d < charge H X e δ l hw κ hq d := by
  by_contra! fail
  have hu := rect_cell (full_label H X e δ l hw) κ
  have hcell (x:Four) (he:x∈cell H X e δ l hw κ) : 1≤x.prod ∧ x.prod ≤t := by
    have := (mem_filter.mp hk).2 x he
    omega
  have hi := first_square hu hcell X (band Q d)
  apply hh.not_ge
  apply hi.trans
  apply le_trans _ (one_price a (M:=m0 e) (N:=(ns e δ).n) hv (Qs d).pos)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  have hp : 0≤energy (cell H X e δ l hw κ) X (band Q d) := by
    unfold energy; exact sum_nonneg fun _ _ => sq_nonneg _
  have hl := a.pos
  exact mul_le_mul (mul_le_mul (MX50.q_count Q d) (beta_cost a X e δ l hw κ)
    (by unfold beta2;positivity) (by positivity)) ((energy_le hq hc).trans fail) hp (by positivity)

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

def zfee (H X : ℕ) (e : Ax) (δ : Bool) (l : Picks) (hw : 0<W) (κ : Key)
    (hq : ∀ q ∈ Q,1<q) (d : ℕ) :=
  ‖zeroMode (cover H X e δ l hw κ hq d) (ms e).test‖
def cfee (H X : ℕ) (e : Ax) (δ : Bool) (l : Picks) (hw : 0<W) (κ : Key)
    (hq : ∀ q ∈ Q,1<q) (d : ℕ) :=
  ‖corrections (cover H X e δ l hw κ hq d) (ms e).test X‖
def dfee (H X : ℕ) (e : Ax) (δ : Bool) (l : Picks) (hw : 0<W) (κ : Key)
    (hq : ∀ q ∈ Q,1<q) (d : ℕ) :=
  let h := cover H X e δ l hw κ hq d
  let R := radius H e δ d
  let a := outer (h:=h) R
  Real.sqrt ((((records h R).image Rec.key).card:ℝ) *
    (a.B^2 * enlarged h (ms e).test X R a.T a.W))

theorem bill84 (a : MX53.Room H) (hv : size3 e δ ≤ H) (hX : X < 2*H)
    (hq : ∀ q ∈ Q,1<q) (hc : ∀ q∈Q,X.Coprime q) (hr : logScale H^400 ≤ ratio H e δ d)
    (hk : κ∈(grid H X e δ l hw).good (Labels.lower H) t)
    (hh : size H 191 < total (cell H X e δ l hw κ) (band Q d) X t) :
    3*price H e δ d < zfee H X e δ l hw κ hq d + cfee H X e δ l hw κ hq d + dfee H X e δ l hw κ hq d := by
  have hu := first84 a hv hq hc hk hh
  have hn := (paired_le (d:=d) (l:=l) a hv hX hw κ hq (radius H e δ d)).trans (fee_le a hr le_rfl)
  change 4*price H e δ d < zfee H X e δ l hw κ hq d + cfee H X e δ l hw κ hq d +
    (‖paired (cover H X e δ l hw κ hq d) (ms e).test X (fun q u v => near q (radius H e δ d) u v)‖ +
      dfee H X e δ l hw κ hq d) at hu
  linarith only [hu,hn]

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

open MX54 (LS PrimeSW Light Local pay_zero average log_room)
open MX50 (shape_le)
open MX53 (Room freq_bound)
theorem zero84 (ls : LS) (sw : PrimeSW H) (a : Room H) (hy : Setup87 H t B e y)
    (hs : size3 e δ ≤ H) (hrate : logScale H^400 ≤ ratio H e δ d)
    (hx : H ≤ X) (hX : X < 2*H) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    ‖zeroMode (cover H X e δ l hw κ hq d) (ms e).test‖ ≤ price H e δ d/2 := by
  let C := cell H X e δ l hw κ
  let s := cover H X e δ l hw κ hq d
  let m := (ms e).n
  let n := (ns e δ).n
  let q := (Qs d).n
  have hm : 0 < m := (ms e).pos
  have hn : 0 < n := (ns e δ).pos
  have hp : 0 < q := (Qs d).pos
  have hmn : m*n ≤ H := hs
  have hu : n ≤ H := (Nat.le_mul_of_pos_left _ hm).trans hmn
  have hρ : (logScale H)^400 ≤ (n:ℝ)/q := hrate
  have hq' : q ≤ n := by
    exact_mod_cast (one_le_div (by positivity : 0 < (q:ℝ))).mp ((one_le_pow₀ a.oneL).trans hρ)
  have hL := a.pos
  have ht : Light C (5*n) := fun t h =>
    ⟨mem_Icc.mpr ⟨(live_large h).1.le,
      (mem_Icc.mp (inner_span h).1.1).2⟩,few_inner a hs h⟩
  have hd (v : ℕ) (hv : v ∈ Icc 1 (5*q)) : Local C v (5*n) ((logScale H)^400) := by
    have hv' := mem_Icc.mp hv
    have hh := a.big
    apply local84 hy sw a (Nat.mul_pos (by omega : 0 < X) hv'.1) _ hu
    exact (Nat.mul_le_mul hX.le (show v ≤ 5*H by omega)).trans (by nlinarith)
  have hr (u : ℕ) (h : u ∈ s.qs) : 0 < u ∧ 5*q ≤ 10*u ∧ u ≤ 5*q := by
    have hh : u ∈ Icc ((q+1)/2) (5*q) := (mem_erase.mp h).2
    have := mem_Icc.mp hh
    omega
  apply le_trans (b:=10*(m:ℝ)/q * ∑ u ∈ s.qs, ∑ y ∈ units u, (err C u y)^2)
  · rw [zeroMode,mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro u h
    rw [norm_mul,norm_mul,Complex.norm_real]
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · apply (mul_le_of_le_one_left (norm_nonneg _) (show |s.ψ₀ u| ≤ 1 from
        (Real.norm_eq_abs _).symm.le.trans (by exact_mod_cast shape_le (Qs d) u))).trans
      apply (freq_bound (ms e) u).trans
      have hv := (hr u h).1
      have h₁ : (q:ℝ) ≤ 2*u := by exact_mod_cast (show q ≤ 2*u by have := hr u h;omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      change 5*(m:ℝ)*q ≤ _
      linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) m)]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro y _
    simp [norm_pow,Complex.norm_real,C]
  apply le_trans _ (pay_zero a (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hmn : (m:ℝ)*n ≤ H) hρ)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (average ls ht (by positivity) hd hr).trans
  push_cast
  exact mul_le_mul_of_nonneg_right (by simpa using log_room a (show 5*q ≤ 25*H by omega))
    (by positivity)

end MX87B
end
