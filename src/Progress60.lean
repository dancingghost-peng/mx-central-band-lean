import Before60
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

namespace Scene
variable (s : Scene) {b : Tuple}

theorem gate_eq (a : s.Valid b) (tag : Bool × ℕ) (x : MX59.Pair) {k : ℕ}
    (hk : 0 < k) :
    let v := s.build a tag
    MX59.original k v.P v.B v.origin v.r v.V (v.points k) (v.raw x hk) =
      ∑ n ∈ s.prog b k, s.body b (v.recover x) k n := by
  intro v
  let f := fun n => s.body b (v.recover x) k n
  have he (t : ℤ) :
      (if IsCoprime (v.n k t) ((k*v.P:ℕ):ℤ) then v.raw x hk t else 0) = f (v.n k t) := by
    have h : v.raw x hk t=f (v.n k t) := s.raw_eq a tag x hk t
    split
    · exact h
    · rename_i hn
      rw [←h,Lane.raw,dif_neg hn]
  change (∑ t ∈ v.points k, if IsCoprime (v.n k t) ((k*v.P:ℕ):ℤ)
    then v.raw x hk t else 0) = ∑ n ∈ s.prog b k, f n
  simp_rw [he]
  apply sum_bij_ne_zero (fun t _ _ => v.n k t)
  · intro t _ ht
    exact mem_filter.mpr ⟨s.body_support ht,(s.crt_equiv a tag k _).mpr ⟨t,rfl⟩⟩
  · intro t _ _ u _ _ h
    have := v.hr
    have := v.hV
    have := v.hb
    exact mul_left_cancel₀ (by positivity : v.r*(v.V:ℤ)*v.B ≠ 0)
      (add_left_cancel (show (k:ℤ)*v.origin+v.r*v.V*v.B*t =
        (k:ℤ)*v.origin+v.r*v.V*v.B*u from h))
  · intro n hn hf
    obtain ⟨t,ht⟩ := (s.crt_equiv a tag k n).mp (mem_filter.mp hn).2
    change n = v.n k t at ht
    subst n
    refine ⟨t,?_,hf,rfl⟩
    by_contra hu
    apply hf
    rw [←he]
    split
    · rename_i hn
      have hh := v.sample x hk t hn
      have hz := v.outside x k (((k*v.P:ℕ):ℝ)/v.C) hu
      rcases hh with h|⟨u,w,z,_,hF,hG⟩
      · exact h.1
      rw [hF]
      have hnz : (𝐞 (u.realPart-w.realPart):ℂ) ≠ 0 := by
        intro h
        have hm := Circle.norm_coe (𝐞 (u.realPart-w.realPart))
        rw [h,norm_zero] at hm
        norm_num at hm
      exact mul_eq_zero_of_left ((mul_eq_zero.mp (hG.symm.trans hz)).resolve_right hnz) _
    · rfl
  · intros; rfl

theorem part_eq (a : s.Valid b) (tag : Bool × ℕ) (x : MX59.Pair) :
    let v := s.build a tag
    (∑ k : ↥v.good, v.part x k) = s.cross b (v.recover x) := by
  intro v
  have he : v.good = s.ks b := by ext k;rw [ks,mem_filter];exact s.units a tag k
  unfold cross
  rw [←he]
  conv_rhs => rw [←sum_coe_sort]
  apply sum_congr rfl
  intro k _
  exact congrArg (fun z : ℂ => b.coeff*(s.K.val k.val:ℂ)*z)
    (s.gate_eq a tag x (v.basic (mem_filter.mp k.property).1).1)

theorem piece_eq (a : s.Valid b) (tag : Bool × ℕ) :
    (s.build a tag).total = ∑ x ∈ (s.support b).filter (fun x => b.stamp x = tag),
      s.cross b x := by
  let v := s.build a tag
  have he : (s.support b).filter (fun x => b.stamp x=tag) = v.shellSet := by
    ext x
    simp only [support,Lane.shellSet,mem_filter,and_assoc]
    rfl
  rw [he]
  apply sum_bij (fun x _ => v.recover x)
  · exact fun _ hx => v.pair_bij.1 hx
  · intro x hx y hy h; exact v.pair_bij.2.1 hx hy h
  · intro x hx
    exact ⟨_,(v.write_pair hx).1,(v.write_pair hx).2⟩
  · exact fun x _ => s.part_eq a tag x
end Scene

end MX60
