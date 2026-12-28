import Key81
import Join81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}
variable {x y x' y' : Trip} {z z' : Trip × Trip} {D : Finset (Trip × Trip)}

def valid (q d : ℕ) (a : Key) :=
  (a.2.1*left q d).Coprime (a.1*right q d)

theorem row_down (h : Row X N b q d S U x) : Row X N b (q.gcd d) (q.gcd d) S U x := by
  have a := h.rb.a
  have b' := h.rb.b'
  rw [usable_eq] at a b'
  refine ⟨⟨?_,?_,h.rb.red,h.rb.blue⟩,?_,h.nz,h.bd⟩
  · rw [usable_eq]
    exact mem_filter.mpr ⟨(mem_filter.mp a).1,(p_unit h.rb.a).of_dvd_right (Nat.gcd_dvd_left ..)⟩
  · rw [usable_eq]
    exact mem_filter.mpr ⟨(mem_filter.mp b').1,(p_unit h.rb.b').of_dvd_right (Nat.gcd_dvd_right ..)⟩
  · have e := congrArg (fun m : ℕ => (x.2.1:ZMod m) = x.1) (Nat.gcd_self (q.gcd d))
    exact e.mpr h.eq

theorem row_up (hq : 0<q) (hd : 0<d)
    (h : Row X N b (q.gcd d) (q.gcd d) S U x)
    (ha : (left q d).Coprime x.1) (hb : x.2.1.Coprime (right q d)) : Row X N b q d S U x := by
  obtain ⟨_,_,_,hq',hd',_⟩ := params hq hd
  have a := h.rb.a
  have b' := h.rb.b'
  rw [usable_eq] at a b'
  refine ⟨⟨?_,?_,h.rb.red,h.rb.blue⟩,?_,h.nz,h.bd⟩
  · rw [usable_eq]
    refine mem_filter.mpr ⟨(mem_filter.mp a).1,?_⟩
    exact hq'.symm ▸ ((mem_filter.mp a).2.mul_right ha.symm)
  · rw [usable_eq]
    refine mem_filter.mpr ⟨(mem_filter.mp b').1,?_⟩
    exact hd'.symm ▸ ((mem_filter.mp b').2.mul_right hb)
  · have e := congrArg (fun m : ℕ => (x.2.1:ZMod m) = x.1) (Nat.gcd_self (q.gcd d))
    exact e.mp h.eq

theorem rank_down (q d : ℕ) (z : Duo) : rank (q.gcd d) (q.gcd d) z = rank q d z := by
  simp only [rank,delta81,det,gap,Nat.gcd_self]

theorem common_support (hq : 0<q) (hd : 0<d) (X N b : ℕ) (S : Finset ℕ) (U : ℝ) :
    other X N b q d S U =
    (other X N b (q.gcd d) (q.gcd d) S U).filter (fun z => valid q d (rank (q.gcd d) (q.gcd d) z)) := by
  ext z
  have he : delta81 (q.gcd d) (q.gcd d) z.1 z.2 = delta81 q d z.1 z.2 :=
    congrArg (fun a : Key => a.2.2) (rank_down q d z)
  simp only [other,pairs,mem_filter,mem_product,row_iff,he,rank_down]
  constructor
  · rintro ⟨⟨l,r⟩,h⟩
    exact ⟨⟨⟨row_down l,row_down r⟩,h⟩,combined hq hd l.rb r.rb⟩
  rintro ⟨⟨⟨l,r⟩,h⟩,hv⟩
  obtain ⟨_,hp,hs,hr,ht⟩ := (MX65.coprime65 (opposing l.rb l.rb) (opposing l.rb r.rb)
    (opposing r.rb l.rb) (opposing r.rb r.rb)).mp hv
  exact ⟨⟨row_up hq hd l hp hr,row_up hq hd r hs ht⟩,h⟩

end MX81

