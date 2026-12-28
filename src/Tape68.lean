import Table68

section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

structure SpectraP68 (H : ℕ) (s : Lane) extends MX67S.LocalSize H s where
  projected : ∀ w ⊆ s.mask, ∀ (n : Bool) (i : Dy (s.cut H)), MX67S.Price H s w n i

namespace Lane
variable (s : Lane) {H : ℕ}
def boxP68 (a : SpectraP68 H s) (hh : 0 < H) (n : Bool) (i : Dy (s.cut H))
    {w : Finset ℕ} (hw : w ⊆ s.mask) : BoxP68 H eps where
  N := s.levelN w
  B := s.B
  W := factor w*s.P
  P := s.P
  A := s.A
  K := s.K
  Z := s.Z
  F := MX66.base i
  L := a.L
  η := a.η
  sg := s.sg n
  D := s.labels
  S := band (s.cut H) i
  C := s.mods
  a := s.a
  b := s.e
  j := s.j
  U := s.U
  z := ⌈s.Z⌉₊
  E := s.E
  projected := a.projected _ hw n i
  size := ⟨s.level hw,s.label_band,band_ok _ _,a.one,a.aux,a.dn _ hw,a.da,a.dd,
    fun l hl => a.ds l (mem_filter.mp hl).1,a.ep,a.dz,
    (Real.rpow_le_rpow (band_ok (s.cut H) i).1.le (top_base (s.cut_pos hh) i) a.ep.le).trans a.df⟩
  cost := a.cost
  low := by
    have h := s.xi_pos (by norm_num : (0:ℝ) < 1/2)
    apply le_trans _ a.low
    exact inv_anti₀ (by positivity : 0 < s.ξ (1/2)^2)
      (pow_le_pow_left₀ h.le (s.xi_mono (base_half i)) 2)
  high := (mul_le_mul_of_nonneg_left (s.xi_mono (top_base (s.cut_pos hh) i)) (by positivity :
    0 ≤ 80*π)).trans a.high
  sign := by unfold sg;cases n <;> cases s.flip <;> simp [direction]
  pl := s.plane
  out := fun _ hc hp hd => s.miss hc hp hd
end Lane

end MX66
end
end

section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

namespace Lane
variable (s : Lane) {H : ℕ} {Q K f z : ℝ}
def blockP68 (a : Physical H s) (r : SpectraP68 H s) (n : Bool) (i : Dy (s.cut H))
    {w : Finset ℕ} (hw : w ⊆ s.mask) : BlockP68 H eps where
  r := s.boxP68 r a.big n i hw
  neg := n
  p := s.p
  Y := s.Y
  σ := s.σ
  u := s.u
  L := window H
  low := (fees a.big).2.1
  pos := s.posY
  freq := by
    change s.Y*MX66.base i/s.C ≤ _
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (top_base (s.cut_pos a.big) i) s.posY.le) s.posC.le).trans a.width
  jet := by
    intro x hx
    have v := a.jet x hx
    have h := (fees a.big).1
    exact ⟨(fees a.big).2.1,v.ha,v.hb,v.hd,v.hw,v.hu.trans h,v.hv.trans h,v.hs.trans h,v.ht.trans h⟩

theorem boundsP68 (a : Physical H s) (r : SpectraP68 H s) (d : Lengths H Q K f z s)
    (hq : 0 < Q) (hk : 0 < K) (n : Bool) (i : Dy (s.cut H))
    {w : Finset ℕ} (hw : w ⊆ s.mask) :
    BoundsP68 (s.blockP68 a r n i hw) (T H) ((H:ℝ)^z) K Q s.g := by
  have hh := a.big
  refine ⟨T_one hh,by positivity,hk,hq,by exact_mod_cast s.hg,
    (fees hh).2.2,d.hB,d.hZ,d.hY,?_,d.hP,by exact_mod_cast d.hu,?_,?_,
    d.hleft,d.hright,d.hbox,d.hA,d.hcY⟩
  · have h : s.P ≤ s.levelN w := Nat.le_of_dvd (s.level hw).hn
      ((s.level hw).base.trans (dvd_mul_left ..))
    change s.C/(s.levelN w:ℝ) ≤ Q
    have hp : 0 < (s.levelN w:ℝ) := by exact_mod_cast (s.level hw).hn
    rw [C,div_le_iff₀ hp]
    gcongr
    exact d.hK
  · change (⌈s.Z⌉₊:ℝ) ≤ 4*s.Z
    have hz : 1/2 ≤ s.Z := base_half _
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ s.Z)]
  · have he := d.hbase
    rw [s.j₁,Nat.cast_mul] at he
    exact he
end Lane

end MX66
end
end

-- From Tape60
section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

structure TapeP68 (H : ℕ) (Q K f z : ℝ) (ι : Type) [Fintype ι] where
  s : ι → Lane
  phys : ∀ i, Physical H (s i)
  spec : ∀ i, SpectraP68 H (s i)
  len : ∀ i, Lengths H Q K f z (s i)
  hh : 0 < H
  hp : 0 < Q
  hk : 0 < K
  axis : Q*K=(H:ℝ)^(1+f-z)
  room : Range59 f z
  upper : f ≤ 12/100
  lower : (H:ℝ)^(26/100:ℝ) ≤ K
  zmax : z ≤ 1
  tags : ((∑ i, (s i).width H : ℕ):ℝ) ≤ T H*((H:ℝ)^z)^2

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace TapeP68
variable (t : TapeP68 H Q K f z ι)

abbrev Tag := Σ i : ι, Bool × Dy ((t.s i).cut H) × ↥((t.s i).mask.powerset)
abbrev Line := Σ i : ι, ↥((t.s i).E)
abbrev Pt := Σ a : t.Line, ↥((t.s a.1).good)

def bin (b : t.Tag) := (t.s b.1).blockP68 (t.phys b.1) (t.spec b.1) b.2.1 b.2.2.1
  (mem_powerset.mp b.2.2.2.property)
def sign (b : t.Tag) : ℂ := (-1:ℂ)^b.2.2.2.val.card*(t.s b.1).coeff
def point (p : t.Pt) := (t.s p.1.1).row (t.phys p.1.1) p.1.2.property p.2.property
def wt (p : t.Pt) := (t.s p.1.1).coeff * (((t.s p.1.1).K.val p.2.val):ℂ)
def sum := ∑ p : t.Pt, t.wt p * (t.point p).uncut

theorem number : (Fintype.card t.Tag:ℝ) ≤ T H*((H:ℝ)^z)^2 := by
  simpa [Tag,Fintype.card_sigma,Fintype.card_prod,Lane.width,Dy] using t.tags

theorem weight (p : t.Pt) : ‖t.wt p‖ ≤ 1 := by
  rw [wt,norm_mul]
  exact mul_le_one₀ (t.s p.1.1).wt (norm_nonneg _) (MX50.shape_le _ _)

theorem wtBin (b : t.Tag) : ‖t.sign b‖ ≤ 1 := by
  simpa [sign,norm_mul,norm_pow] using (t.s b.1).wt

theorem line_count :
    (Fintype.card t.Line:ℝ) ≤ (T H)^3*((H:ℝ)^z)^2*((H:ℝ)^f)^2 := by
  have h : (Fintype.card ι:ℝ) ≤ T H*((H:ℝ)^z)^2 := by
    apply le_trans _ t.tags
    have hu (i : ι) : 1 ≤ (t.s i).width H := by unfold Lane.width; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast (by simpa using sum_le_sum (s:=univ) (fun i _ => hu i) :
      Fintype.card ι ≤ ∑ i, (t.s i).width H)
  have he (i : ι) : ((t.s i).E.card:ℝ) ≤ (T H*(H:ℝ)^f)^2 := by
    have he : (t.s i).E.card ≤ (2*(t.s i).U+1)^2 := by
      apply le_trans (card_filter_le ..)
      rw [card_product,sq]
      exact Nat.mul_le_mul ((card_le_card (erase_subset ..)).trans (card_range _).le)
        ((card_le_card (erase_subset ..)).trans (card_range _).le)
    have hf : (2:ℝ)*(t.s i).U+1 ≤ T H*(H:ℝ)^f := by
      have : (1:ℝ) ≤ (t.s i).U := by exact_mod_cast (t.len i).hu
      linarith [(t.len i).small]
    apply le_trans (Nat.cast_le.mpr he)
    push_cast
    gcongr
  rw [Fintype.card_sigma,Nat.cast_sum]
  simp only [Fintype.card_coe]
  apply (sum_le_sum (s:=univ) (fun i _ => he i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
  exact le_of_eq (by ring)

variable [Nonempty t.Tag]
def grid : GridP68 H Q K f z where
  I := univ.image (enc (ι:=t.Tag))
  d := fun i => t.bin (dec i)
  w := fun i => t.sign (dec i)
  g := fun i => (t.s (dec (ι:=t.Tag) i).1).g
  hp := t.hp
  hk := t.hk
  axis := t.axis
  room := t.room
  count := (Nat.cast_le.mpr card_image_le).trans (by rw [card_univ];exact t.number)
  coeff := fun _ _ => t.wtBin _
  small := by
    intro i _
    let b : t.Tag := dec i
    change ((t.s b.1).U:ℝ) ≤ _
    have := (t.len b.1).small
    unfold T at this
    linarith [Nat.cast_nonneg (α:=ℝ) (t.s b.1).U]
  lengths := fun i _ => (t.s (dec (ι:=t.Tag) i).1).boundsP68 (t.phys _) (t.spec _) (t.len _)
    t.hp t.hk _ _ _
end TapeP68

end MX66
end
end

-- From Cell60
section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace TapeP68
variable (t : TapeP68 H Q K f z ι)

variable [Nonempty t.Tag]

abbrev cell (b : t.Tag) (x : MX59.Pair) (l c : ℕ) : MX59.Index := ⟨enc b,x,l,c⟩
abbrev reset (b : t.Tag) (w : Finset ℕ) (h : w ⊆ (t.s b.1).mask) : t.Tag :=
  ⟨b.1,b.2.1,b.2.2.1,w,mem_powerset.mpr h⟩
abbrev clean (b : t.Tag) : t.Tag := t.reset b ∅ (empty_subset _)

theorem cell_iff (b : t.Tag) (x : MX59.Pair) (l c : ℕ) :
    t.cell b x l c ∈ t.grid.cells ↔
    x ∈ (t.s b.1).E ∧ l ∈ band ((t.s b.1).cut H) b.2.2.1.val ∧
      c ∈ (t.s b.1).mods ∧ 0 < c ∧ factor b.2.2.2.val*(t.s b.1).P ∣ c ∧
      c.Coprime (t.s b.1).B := by
  have h : enc b ∈ t.grid.I := mem_image_of_mem _ (mem_univ b)
  unfold cell
  rw [GridP68.cells,mem_sigma, and_iff_right h]
  change (x,l,c) ∈ (t.bin (dec (enc b))).cells ↔ _
  rw [dec_enc,BlockP68.cells,mem_product,mem_product,mem_filter]
  rfl

theorem live_iff (b : t.Tag) (x : MX59.Pair) (l k : ℕ) :
    t.cell b x l (k*(t.s b.1).P) ∈ t.grid.cells ↔
    x ∈ (t.s b.1).E ∧ l ∈ band ((t.s b.1).cut H) b.2.2.1.val ∧
    k ∈ (t.s b.1).K.span ∧ k.Coprime (t.s b.1).B ∧
    b.2.2.2.val ⊆ hit (t.s b.1).R (t.s b.1).B k := by
  rw [t.cell_iff]
  have hp := (t.s b.1).hp
  rw [Nat.coprime_mul_iff_left,and_iff_left (t.s b.1).aux.symm,
    Nat.mul_dvd_mul_iff_right hp,factor_iff (mem_powerset.mp b.2.2.2.property)]
  constructor
  · rintro ⟨he,hl,hm,-,hs,hc⟩
    obtain ⟨k',h',e⟩ := mem_image.mp hm
    have := Nat.eq_of_mul_eq_mul_right hp e
    subst k'
    exact ⟨he,hl,h',hc,hs⟩
  · rintro ⟨he,hl,hk,hc,hs⟩
    exact ⟨he,hl,mem_image_of_mem _ hk,Nat.mul_pos ((t.s b.1).basic hk).1 hp,hs,hc⟩

theorem split_cell (s : MX59.Index) (h : s ∈ t.grid.cells) :
    ∃ (b : t.Tag) (x : MX59.Pair) (l k : ℕ), s = t.cell b x l (k*(t.s b.1).P) := by
  obtain ⟨i,x,l,c⟩ := s
  have hi : i ∈ univ.image (enc (ι:=t.Tag)) := (mem_sigma.mp h).1
  obtain ⟨b,_,rfl⟩ := mem_image.mp hi
  have hm := ((t.cell_iff b x l c).mp h).2.2.1
  obtain ⟨k,_,rfl⟩ := mem_image.mp hm
  exact ⟨b,x,l,k,rfl⟩

def tag (s : MX59.Index) : t.Tag := dec s.1
def bad (s : MX59.Index) : Finset ℕ :=
  let a := t.s (t.tag s).1
  hit a.R a.B (s.2.2.2/a.P)
def omitSet := t.grid.cells.filter fun s => (t.bad s).Nonempty
def reps := t.omitSet.filter fun s => (t.tag s).2.2.2.val = ∅
def parse (s : MX59.Index) : Σ _ : MX59.Index, Finset ℕ :=
  ⟨⟨enc (t.clean (t.tag s)),s.2⟩,(t.tag s).2.2.2.val⟩

@[simp] theorem tag_cell (b : t.Tag) (x : MX59.Pair) (l c : ℕ) :
    t.tag (t.cell b x l c) = b := dec_enc b

theorem bad_cell (b : t.Tag) (x : MX59.Pair) (l k : ℕ) :
    t.bad (t.cell b x l (k*(t.s b.1).P)) = hit (t.s b.1).R (t.s b.1).B k := by
  unfold bad
  rw [tag_cell];dsimp only [cell];rw [Nat.mul_div_cancel _ (t.s b.1).hp]

theorem parse_cell (b : t.Tag) (x : MX59.Pair) (l c : ℕ) :
    t.parse (t.cell b x l c) = ⟨t.cell (t.clean b) x l c,b.2.2.2.val⟩ := by
  exact congrArg (fun a : t.Tag => (⟨t.cell (t.clean a) x l c,a.2.2.2.val⟩ :
    Σ _ : MX59.Index, Finset ℕ)) (t.tag_cell b x l c)
end TapeP68

end MX66
end
end

-- From Bij60
section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace TapeP68
variable (t : TapeP68 H Q K f z ι)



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
end TapeP68

end MX66
end
end

-- From Sieve60
section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace TapeP68
variable (t : TapeP68 H Q K f z ι)

variable [Nonempty t.Tag]

def sieve : SieveP68 t.grid where
  omitSet := t.omitSet
  sub := filter_subset _ _
  reps := t.reps
  primes := t.bad
  hit := fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
  decode := t.parse
  bij := t.parse_bij
  same := by
    intro s hs
    obtain ⟨b,x,l,k,rfl⟩ := t.split_cell s (mem_filter.mp hs).1
    rw [t.parse_cell]
    simp only [GridP68.payload,grid,dec_enc]
    rfl
  signs := by
    intro s hs
    obtain ⟨b,x,l,k,rfl⟩ := t.split_cell s (mem_filter.mp hs).1
    rw [t.parse_cell]
    change t.sign (dec (enc b)) = (-1:ℂ)^b.2.2.2.val.card * t.sign (dec (enc (t.clean b)))
    rw [dec_enc,dec_enc]
    simp [sign]
end TapeP68

end MX66
end
end

-- From Kept60
section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace TapeP68
variable (t : TapeP68 H Q K f z ι)

variable [Nonempty t.Tag]

def kept := t.grid.cells \ t.omitSet

theorem kept_iff (b : t.Tag) (x : MX59.Pair) (l k : ℕ) :
    t.cell b x l (k*(t.s b.1).P) ∈ t.kept ↔
    x ∈ (t.s b.1).E ∧ l ∈ band ((t.s b.1).cut H) b.2.2.1.val ∧
    k ∈ (t.s b.1).good ∧ b.2.2.2.val = ∅ := by
  rw [kept,Finset.mem_sdiff,omitSet,mem_filter,t.bad_cell,t.live_iff]
  constructor
  · rintro ⟨h,hu⟩
    obtain ⟨hx,hl,hk,hg,hw⟩ := h
    have he := not_nonempty_iff_eq_empty.mp (fun he => hu ⟨⟨hx,hl,hk,hg,hw⟩,he⟩)
    refine ⟨hx,hl,mem_filter.mpr ⟨hk,hg,?_⟩,subset_empty.mp (he ▸ hw)⟩
    by_contra hn
    exact ((masked (t.s b.1).posR hg).mpr hn).ne_empty he
  · rintro ⟨hx,hl,hk,he⟩
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hk
    exact ⟨⟨hx,hl,ha,hb,by rw [he];exact empty_subset _⟩,
      fun h => (masked (t.s b.1).posR hb).mp h.2 hc⟩

def codeTag (p : t.Pt) (n : Bool) (i : Dy ((t.s p.1.1).cut H)) : t.Tag :=
  ⟨p.1.1,n,i,∅,mem_powerset.mpr (empty_subset _)⟩
def pack (p : t.Pt) (n : Bool) (i : Dy ((t.s p.1.1).cut H)) (l : ℕ) :=
  t.cell (t.codeTag p n i) p.1.2.val l (p.2.val*(t.s p.1.1).P)

theorem pack_mem (p : t.Pt) (n : Bool) (i : Dy ((t.s p.1.1).cut H)) (l : ℕ)
    (hl : l ∈ band ((t.s p.1.1).cut H) i) : t.pack p n i l ∈ t.kept :=
  (t.kept_iff (t.codeTag p n i) _ _ _).mpr ⟨p.1.2.property,hl,p.2.property,rfl⟩

theorem unpack_mem (s : MX59.Index) (hs : s ∈ t.kept) :
    ∃ (p : t.Pt) (n : Bool) (i : Dy ((t.s p.1.1).cut H)) (l : ℕ),
      l ∈ band ((t.s p.1.1).cut H) i ∧ s = t.pack p n i l := by
  obtain ⟨b,x,l,k,rfl⟩ := t.split_cell s (Finset.mem_sdiff.mp hs).1
  obtain ⟨hx,hl,hk,hw⟩ := (t.kept_iff b x l k).mp hs
  rcases b with ⟨a,n,i,⟨w,hw'⟩⟩
  change w = ∅ at hw
  subst w
  exact ⟨⟨⟨a,x,hx⟩,k,hk⟩,n,i,l,hl,rfl⟩

def numberOf (b : t.Tag) (x : MX59.Pair) (c : ℕ) : ℕ :=
  let i := b.1
  let k := c/(t.s i).P
  if h : x ∈ (t.s i).E ∧ k ∈ (t.s i).good then
    enc (ι:=t.Pt) ⟨⟨i,x,h.1⟩,k,h.2⟩ else 0
def index (s : MX59.Index) : ℕ := t.numberOf (t.tag s) s.2.1 s.2.2.2

theorem pack_index (p : t.Pt) (n : Bool) (i : Dy ((t.s p.1.1).cut H)) (l : ℕ) :
    t.index (t.pack p n i l) = enc p := by
  rcases p with ⟨⟨a,⟨x,hx⟩⟩,⟨k,hk⟩⟩
  rw [index,pack,tag_cell]
  simp only [numberOf,codeTag,cell,Nat.mul_div_cancel _ (t.s a).hp,
    hx,hk,and_self,dif_pos]
end TapeP68

end MX66
end
end

-- From Rows60
section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace TapeP68
variable (t : TapeP68 H Q K f z ι)

theorem points :
    (Fintype.card t.Pt:ℝ) ≤ (H:ℝ)^50 := by
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast t.hh
  have hp := zero_lt_one.trans_le hh
  have hk (y : t.Line) : ((t.s y.1).good.card:ℝ) ≤ (H:ℝ)^4 := by
    apply le_trans _ (t.len y.1).span
    have h : (t.s y.1).good.card ≤ 5*(t.s y.1).K.n := by
      apply le_trans (card_filter_le ..)
      rw [MX48.Scale.span,Nat.card_Icc]
      have := (t.s y.1).K.pos
      omega
    exact_mod_cast h
  rw [Fintype.card_sigma,Nat.cast_sum]
  simp only [Fintype.card_coe]
  apply (sum_le_sum (s:=univ) (fun y _ => hk y)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right t.line_count (by positivity)).trans
  have ht : T H ≤ (H:ℝ) := by
    unfold T;simpa using rpow_le_rpow_of_exponent_le hh (by unfold eps;norm_num : eps ≤ 1)
  have hz : (H:ℝ)^z ≤ H := by simpa using rpow_le_rpow_of_exponent_le hh t.zmax
  have hf : (H:ℝ)^f ≤ H := by
    simpa using rpow_le_rpow_of_exponent_le hh (show f ≤ 1 by linarith [t.upper])
  apply le_trans (b:=(H:ℝ)^3*(H:ℝ)^2*(H:ℝ)^2*(H:ℝ)^4)
  · gcongr
  rw [←pow_add,←pow_add,←pow_add]
  exact pow_le_pow_right₀ hh (by decide)

variable [Nonempty t.Pt]
def rows : Rows H where
  I := univ.image (enc (ι:=t.Pt))
  v := fun i => t.point (dec i)
  w := fun i => t.wt (dec i)
  weight := fun _ _ => (t.weight _).trans (one_le_pow₀ (by exact_mod_cast t.hh : 1 ≤ (H:ℝ)))
  card := (Nat.cast_le.mpr card_image_le).trans (by rw [card_univ];exact t.points)
  center := by
    intro i _
    change (0:ℤ) ∈ both ((t.s (dec (ι:=t.Pt) i).1.1).cut H)
    rw [both,mem_Icc];omega

theorem full_eq : t.rows.full = t.sum := by
  unfold Rows.full rows TapeP68.sum
  rw [sum_image enc_inj.injOn]
  simp only [dec_enc]

def key (i : ℕ) := enc (dec (ι:=t.Pt) i).1

theorem rows_mem {i : ℕ} (hi : i ∈ t.rows.I) : enc (dec (ι:=t.Pt) i) = i := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hi
  rw [dec_enc]

end TapeP68

end MX66
end
end

-- From Columns60
section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace TapeP68
variable (t : TapeP68 H Q K f z ι)

variable [Nonempty t.Pt]

theorem fibre_eq {y : t.Line} {i : ℕ} (hi : i ∈ t.rows.I.filter (fun i => t.key i=enc y)) :
    ∃ k : ↥((t.s y.1).good), i = enc (ι:=t.Pt) ⟨y,k⟩ := by
  obtain ⟨hm,h⟩ := mem_filter.mp hi
  have he : (dec (ι:=t.Pt) i).1 = y := enc_inj h
  subst y
  exact ⟨(dec (ι:=t.Pt) i).2,(t.rows_mem hm).symm⟩

def column (y : t.Line) :
    Column t.rows (t.rows.I.filter (fun i => t.key i=enc y)) Q (T H) where
  K := (t.s y.1).K.n
  P := (t.s y.1).P
  m := -((t.s y.1).A:ℤ)*(t.s y.1).D y.2
  hk := (t.s y.1).K.pos
  hp := (t.s y.1).hp
  nz := by
    rw [(t.s y.1).arg_abs y.2.property]
    exact Nat.mul_pos (t.s y.1).ha ((t.s y.1).lab_pos y.2.property)
  divs := by
    rw [(t.s y.1).arg_abs y.2.property]
    apply ((t.spec y.1).dd _ (mem_image_of_mem (t.s y.1).lab y.2.property)).trans
    exact (t.spec y.1).cost.trans (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast t.hh : 1 ≤ (H:ℝ)) (by unfold eps;norm_num))
  inj := by
    intro i hi j hj he
    obtain ⟨a,rfl⟩ := t.fibre_eq hi
    obtain ⟨b,rfl⟩ := t.fibre_eq hj
    simp only [rows,dec_enc] at he
    have h : a=b := Subtype.ext he
    rw [h]
  per := by
    intro i hi
    obtain ⟨a,rfl⟩ := t.fibre_eq hi
    simp only [rows,dec_enc];rfl
  arg := by
    intro i hi
    obtain ⟨a,rfl⟩ := t.fibre_eq hi
    simp only [rows,dec_enc];rfl
  range := by
    intro i hi
    obtain ⟨a,rfl⟩ := t.fibre_eq hi
    simp only [rows,dec_enc]
    exact ((t.s y.1).basic (mem_filter.mp a.property).1).2
  ampl := by
    intro i hi
    obtain ⟨a,rfl⟩ := t.fibre_eq hi
    simp only [rows,dec_enc]
    exact (mul_le_of_le_one_left (t.s y.1).posY.le
      (t.weight ⟨y,a⟩)).trans (t.len y.1).hY

theorem key_mem {i : ℕ} (hi : i ∈ t.rows.I.image t.key) : ∃ y : t.Line, i=enc y := by
  obtain ⟨n,_,rfl⟩ := mem_image.mp hi
  exact ⟨(dec (ι:=t.Pt) n).1,rfl⟩

def columns : Columns t.rows Q K f z where
  key := t.key
  data := by
    intro i hi
    let y := Classical.choose (t.key_mem hi)
    have he : i=enc y := Classical.choose_spec (t.key_mem hi)
    rw [he]
    exact t.column y
  count := by
    have hs : t.rows.I.image t.key ⊆ univ.image (enc (ι:=t.Line)) := by
      intro i hi
      obtain ⟨y,rfl⟩ := t.key_mem hi
      exact mem_image_of_mem _ (mem_univ y)
    apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le))
    rw [card_univ];exact t.line_count
  upper := t.upper
  lower := t.lower
end TapeP68

end MX66
end
end

-- From Slot60
section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace TapeP68
variable (t : TapeP68 H Q K f z ι)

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

end TapeP68

end MX66
end
end

-- From Link60
section
open Finset Filter
noncomputable section
namespace MX66
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace TapeP68
variable (t : TapeP68 H Q K f z ι)

variable [Nonempty t.Tag]

variable [Nonempty t.Pt]
def layout : LayoutP68 t.grid t.rows where
  sieve := t.sieve
  index := t.index
  toSlot := t.slot_bij
  localData := by
    intro s hs
    obtain ⟨p,n,i,l,_,rfl⟩ := t.unpack_mem _ hs
    simp only [t.pack_index]
    simp only [rows,grid,pack,dec_enc]
    let a := t.s p.1.1
    have hp := a.hp
    have hk := (a.basic (mem_filter.mp p.2.property).1).1
    refine ⟨(Nat.mul_div_cancel p.2.val hp).symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      a.argument p.1.2.property n,?_⟩
    change a.coeff*(a.K.val p.2.val:ℂ) =
      (-1:ℂ)^(∅ : Finset ℕ).card*a.coeff * (phi a.K a.P).f (log (p.2.val*a.P:ℕ))
    rw [phi_value a.K hp hk,card_empty,pow_zero,one_mul]
end TapeP68

theorem tape_boundP68 :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop, ∀ {Q K f z : ℝ}
      {ι : Type} [Fintype ι] (t : TapeP68 H Q K f z ι),
      ‖t.sum‖ ≤ C*(H:ℝ)^(-save)*reference Q K ((H:ℝ)^z) + D/(H:ℝ)^32 := by
  obtain ⟨C,D,hc,hd,h⟩ := full59P68
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [h] with H hh
  intro Q K f z ι _ t
  cases isEmpty_or_nonempty t.Pt with
  | inl he =>
    have := t.hp
    have := t.hk
    have := t.hh
    have hzero : t.sum=0 := by simp [TapeP68.sum]
    rw [hzero,norm_zero]
    unfold reference
    positivity
  | inr he =>
    let : Nonempty t.Pt := he
    let p := Classical.choice he
    let : Nonempty t.Tag := ⟨t.codeTag p false ⟨0,by omega⟩⟩
    rw [←t.full_eq]
    exact hh t.grid t.rows t.layout t.columns

end MX66
end
end

