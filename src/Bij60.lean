import Cell60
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



theorem clean_id (b : t.Tag) (h : b.2.2.2.val = ∅) : t.clean b = b := by
  rcases b with ⟨i,n,j,w⟩
  have e : (⟨∅,mem_powerset.mpr (empty_subset _)⟩ : ↥((t.s i).mask.powerset)) = w :=
    Subtype.ext h.symm
  unfold clean reset
  dsimp only
  rw [e]

theorem tag_inj (a b : t.Tag) (he : t.clean a=t.clean b)
    (hw : a.2.2.2.val=b.2.2.2.val) : a=b := by
  obtain ⟨i,n,j,w⟩ := a
  obtain ⟨i',n',j',w'⟩ := b
  have e : i=i' := congrArg Sigma.fst he
  subst i'
  have e' := (Sigma.mk.inj he).2
  have u := eq_of_heq e'
  have ev : w=w' := Subtype.ext hw
  have en : n=n' := congrArg Prod.fst u
  have ej : j=j' := congrArg (fun x => x.2.1) u
  subst n';subst j';subst w';rfl

variable [Nonempty t.Tag]
theorem parse_inj : Set.InjOn t.parse ↑t.omitSet := by
  intro a ha b hb he
  obtain ⟨p,x,l,k,rfl⟩ := t.split_cell a (mem_filter.mp ha).1
  obtain ⟨q,y,m,v,rfl⟩ := t.split_cell b (mem_filter.mp hb).1
  rw [t.parse_cell,t.parse_cell] at he
  have eg := (Sigma.mk.inj he).1
  have ew : p.2.2.2.val=q.2.2.2.val := eq_of_heq (Sigma.mk.inj he).2
  have eb := t.tag_inj p q (enc_inj (Sigma.mk.inj eg).1) ew
  subst q
  exact congrArg (fun z : MX59.Pair × ℕ × ℕ => (⟨enc p,z⟩ : MX59.Index))
    (eq_of_heq (Sigma.mk.inj eg).2)

theorem parse_bij : Set.BijOn t.parse ↑t.omitSet
    ↑(t.reps.sigma fun i => (t.bad i).powerset) := by
  refine ⟨?_,t.parse_inj,?_⟩
  · intro s hs
    obtain ⟨hc,hb⟩ := mem_filter.mp hs
    obtain ⟨b,x,l,k,rfl⟩ := t.split_cell s hc
    rw [t.bad_cell] at hb
    obtain ⟨hx,hl,hk,ha,hw⟩ := (t.live_iff b x l k).mp hc
    rw [t.parse_cell]
    have hh := t.bad_cell (t.clean b) x l k
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hh.symm ▸ hb⟩,?_⟩,?_⟩
    · exact (t.live_iff (t.clean b) x l k).mpr ⟨hx,hl,hk,ha,empty_subset _⟩
    · exact congrArg (fun a : t.Tag => a.2.2.2.val) (t.tag_cell (t.clean b) x l _)
    · exact mem_powerset.mpr (by rw [hh];exact hw)
  · rintro ⟨s,w⟩ hs
    obtain ⟨hr,hw⟩ := mem_sigma.mp hs
    obtain ⟨ho,he⟩ := mem_filter.mp hr
    obtain ⟨hc,hb⟩ := mem_filter.mp ho
    obtain ⟨b,x,l,k,rfl⟩ := t.split_cell s hc
    dsimp only at he hb hw
    have eh : b.2.2.2.val = ∅ :=
      (congrArg (fun a : t.Tag => a.2.2.2.val) (t.tag_cell b x l _)).symm.trans he
    obtain ⟨hx,hl,hk,ha,-⟩ := (t.live_iff b x l k).mp hc
    rw [t.bad_cell] at hb hw
    have hs := mem_powerset.mp hw
    let b' := t.reset b w (hs.trans (filter_subset _ _))
    refine ⟨t.cell b' x l (k*(t.s b'.1).P),mem_filter.mpr ⟨(t.live_iff b' x l k).mpr
      ⟨hx,hl,hk,ha,hs⟩,by rw [t.bad_cell];exact hb⟩,?_⟩
    rw [t.parse_cell]
    change (⟨t.cell (t.clean b) x l (k*(t.s b.1).P),w⟩ : Σ _ : MX59.Index, Finset ℕ) = _
    rw [t.clean_id b eh]
end Tape

end MX60
