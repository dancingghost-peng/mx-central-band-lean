import Kept60
import Columns60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace Tape
variable (t : Tape H Q K f z ι)

variable [Nonempty t.Tag]

def send (s : MX59.Index) : Slot :=
  ⟨t.index s,direction (t.grid.d s.1).neg s.2.2.1⟩

theorem send_pack (p : t.Pt) (n : Bool) (i : Dy ((t.s p.1.1).cut H)) (l : ℕ) :
    t.send (t.pack p n i l) = ⟨enc p,direction n l⟩ := by
  rw [send,t.pack_index]
  simp only [pack,grid,cell,dec_enc];rfl

theorem send_inj : Set.InjOn t.send ↑t.kept := by
  intro a ha b hb he
  obtain ⟨p,n,i,l,hl,rfl⟩ := t.unpack_mem a ha
  obtain ⟨q,m,j,v,hv,rfl⟩ := t.unpack_mem b hb
  rw [t.send_pack,t.send_pack] at he
  have h := enc_inj (Sigma.mk.inj he).1
  subst q
  have e : direction n l=direction m v := eq_of_heq (Sigma.mk.inj he).2
  obtain ⟨h₁,h₂⟩ := sign_unique (mem_Icc.mp (mem_filter.mp hl).1).1
    (mem_Icc.mp (mem_filter.mp hv).1).1 e
  subst v;subst m
  have hj : i=j := Fin.ext ((mem_filter.mp hl).2.symm.trans (mem_filter.mp hv).2)
  rw [hj]

variable [Nonempty t.Pt]
theorem slot_bij : Set.BijOn t.send ↑t.kept ↑t.rows.slots := by
  refine ⟨?_,t.send_inj,?_⟩
  · intro s hs
    obtain ⟨p,n,i,l,hl,rfl⟩ := t.unpack_mem s hs
    rw [t.send_pack]
    apply mem_sigma.mpr
    refine ⟨mem_image_of_mem _ (mem_univ p),?_⟩
    simp only [rows,dec_enc]
    exact encode_freq n hl
  · rintro ⟨i,l⟩ h
    obtain ⟨hi,hl⟩ := mem_sigma.mp h
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    simp only [rows,dec_enc] at hl
    obtain ⟨n,b,a,ha,he⟩ := decode_freq (m:=(t.s p.1.1).cut H) hl
    exact ⟨t.pack p n b a,t.pack_mem p n b a ha,by rw [t.send_pack,he]⟩

end Tape

end MX60
