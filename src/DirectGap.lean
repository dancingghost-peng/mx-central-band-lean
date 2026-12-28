import Final96
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MXRelease
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 44000
variable {n N i x y : ℕ} {sf : Squarefree n} {l : ℝ} {f : ℍ → ℂ} {s : Seeds32} {h : Bool} {sg : ℤ}
attribute [local irreducible] code32 origin32 key32
open MX90

open MX95

/-- Kim--Sarnak, Appendix 2, Proposition 2 and its spectral corollary,
restricted to the cuspidal spectrum actually used by this project. -/
def CuspGap : Prop := ∀ {n l f}, Squarefree n → Exceptional n l f → ZeroModes n f → 975/4096 ≤ l

theorem gap_of_fourth (a : MX95.Fourth) : CuspGap := fun sf h v =>
  ks_cusp a sf h v

/-- No ready spectral list and no full L² gap in this construction. -/
theorem regular_gap (a : CuspGap) (sf : Squarefree n) (r : Regular43 n l f)
    (d : f ≠ 0) (p : 0 < l) : 975/4096 ≤ l := by
  by_cases q : l < 1/4
  · have m : MemLp f 2 (area43 n) := regular38.lp sf (r.atCusps.mem sf) r.auto
    exact a sf (show Exceptional n l f from
      ⟨r.auto,m,r.cont,d,r.equation,p,q⟩) r.mean
  linarith

def discrete (d : Index95) (t : CuspGap) : Discrete39 where
  E := d.E
  ν := d.ν
  distinct := d.inj
  count n sf H := by
    rw [show d.E n false = (d.A n sf).block d.ν from funext (d.maass sf)]
    refine ((finite_window (d.A n sf) H).preimage d.inj.injOn).subset ?_
    exact fun i h => ⟨((d.A n sf).nonempty i).mp h.1,h.2⟩
  bound {n} sf i := by
    rw [d.maass sf]
    intro h
    obtain ⟨x,m,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (((d.A n sf).nonempty i).mp h)
    obtain ⟨g,_,v,j,p⟩ := (d.A n sf).regular m ne
    linarith [regular_gap t sf v j p]
  pde sf i := d.eqn sf i
  dense sf := by
    intro h k G g ε he
    exact d.approx sf g he

def surface (a : CuspGap) : Discrete39 :=
  discrete (numbered energies (v43 sturm)) a

/-- Produce the physical orthonormal basis before any trace formulas. -/
theorem build (a : CuspGap) (D : DeligneStatement) (K : Satake) :
    ∃ s : Seeds32, Ready42 s := by
  let B := (surface a).decomp.blocks
  let T := (B.modes reg38).chain regular38 reg38 B.first40
    (MX86.rootGood B (roots (rp D) K))
  exact ⟨T.build.seeds, B.ready42 T⟩

open MX96
/-- One physical family across all the quantifiers including the sieve loss. -/
theorem common (t : CuspGap) (D : DeligneStatement) (K : Satake)
    (f : BK14) (g : BK19) (j : CompactBessel) (u : DrReal) :
    ∃ s : Seeds32, Ready42 s ∧
      (∀ α : ℝ, 0 < α → ∃ C : ℝ, ∀ N, Squarefree N → ∀ h, Dr42 (fixedCols42 s N h) C α) ∧
      (∀ N, Squarefree N → Forward s N) ∧
      (∀ N, Squarefree N → ∀ sg, sg=1 ∨ sg= -1 → Reverse s N sg) := by
  obtain ⟨s,d⟩ := MXRelease.build t D K
  obtain ⟨C,c⟩ := dr u d (show 0 < MX19.Estimate.allowance 1 by unfold MX19.Estimate.allowance;norm_num)
  have q (N) (v : Squarefree N) (h) :=
    (fixedCols42 s N h).sieve v (c N v h)
  exact ⟨s,d,fun _ h => dr u d h,fun N v => pos f d v (q N v false),
    fun N v _ e => neg g j d v e (q N v)⟩

theorem articles (t : CuspGap) (D : DeligneStatement) (K : Satake)
    (f : BK14) (g : BK19) (j : CompactBessel) (u : DrReal)
    (w : Weil42) (l : Tail) : Articles := by
  obtain ⟨s,d,c,p,r⟩ := common t D K f g j u
  refine ⟨?_,fun N v => ⟨s,d,p N v⟩,fun N v sg e => ⟨s,d,r N v sg e⟩,w,pole l⟩
  intro α a
  obtain ⟨C,b⟩ := c α a
  exact ⟨C,fun N v h => ⟨s,d,fixedCols42 s N h,b N v h⟩⟩

theorem classical (D : DeligneStatement) (K : Satake) (t : CuspGap)
    (f : BK14) (g : BK19) (j : KI) (u : DrReal)
    (weil : Weil42) (zeta : Tail) : Articles :=
  MXRelease.articles t D K f g (fromKI j) u weil zeta

open MX48 MX53 MX89
/-- Explicitly conditional. No Articles, cusp tables, or bounds on central
boxes are required as input. The scalar identities are explicit hypotheses. -/
theorem mx_zero (D : DeligneStatement) (K : Satake) (t : CuspGap)
    (f : BK14) (g : BK19) (j : KI) (u : DrReal)
    (weil : Weil42) (zeta : Tail)
    (ls : Large) (w : Walfisz) (abl : MX83.Positive83) (bt : IntervalBT)
    (pv : PV) (hb : HB)
    {base b radius : ℝ} (hs : 0 < base) (hd : 0 < radius) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ radius → φ y = 1/2)
    (X : ℕ → ℕ) (shell : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (bounded : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX95.mx_zero (b:=b) D K (MXRelease.classical D K t f g j u weil zeta)
    ls w abl bt pv hb hs hd φ flat X shell mask bad bounded

end MXRelease

#print axioms MXRelease.mx_zero
#check MXRelease.mx_zero
