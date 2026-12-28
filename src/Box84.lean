import Layer84

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

def encode (z : ℕ × ℕ × ℕ) : Four := ⟨z.2.1,z.1,z.2.2,1⟩

theorem encode_inj : Function.Injective encode :=
  Function.LeftInverse.injective (g:=fun x => (x.j,x.u,x.k)) (fun _ => rfl)

def support (H X : ℕ) (e : Ax) (δ : Bool) (l : ℕ) :=
  (((jAxis H e ×ˢ mAxis H e ×ˢ slice H e δ l).image encode).filter
    (fun x => x.prod.Coprime X))

theorem supp_iff :
    x ∈ support H X e δ l ↔
      x.u ∈ mAxis H e ∧ x.j ∈ jAxis H e ∧ x.k ∈ slice H e δ l ∧ x.v=1 ∧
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

def grid (H X : ℕ) (e : Ax) (δ : Bool) (l : ℕ) (hw : 0<W) : Grid where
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
    exact ⟨⟨mp e,mem_Ico.mp (mem_filter.mp hm).1⟩,
      ⟨jp e,mem_Ico.mp (mem_filter.mp hp).1⟩,
      ⟨kp e δ,half_inside δ (mem_filter.mp hn).1⟩,by change Inside 1 x.v;rw [hv];exact ⟨by decide,le_rfl,by decide⟩⟩

end MX84

