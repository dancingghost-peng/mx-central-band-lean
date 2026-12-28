import Rule55
open Real
namespace MX87
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 15000

/-- w is logarithmic and shrinks with H. The K group never contains J. -/
def usable (w z k : ℝ) : Prop :=
  1/2+w < z+k ∧ z<24/100 ∧
    (z+k < 53750/100000 ∨ (2*(z+k) ≤ 1+z ∧ (z+k)+3*z < 128/100))

theorem split {w z k : ℝ} (lw : 0 ≤ w) (lz : 13/100 ≤ z) (h : usable w z k) :
    z ≤ k ∧ 2*(z+k) ≤ 1+z ∧
    (MX55.routeB (z+k) ∨ MX55.routeT (z+k) z) := by
  rcases h with ⟨v,t,u|⟨u,a⟩⟩
  · refine ⟨by linarith,by linarith,Or.inl ⟨u,by linarith⟩⟩
  refine ⟨by linarith,u,?_⟩
  by_cases m : z+k < 53750/100000
  · exact Or.inl ⟨m,by linarith⟩
  exact Or.inr ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem block {w z k : ℝ} (h : ¬ usable w z k) :
    z+k ≤ 1/2+w ∨ 24/100 ≤ z ∨
    (53750/100000 ≤ z+k ∧ 1+z < 2*(z+k)) ∨
    (53750/100000 ≤ z+k ∧ 128/100 ≤ (z+k)+3*z) := by
  by_contra! a
  obtain ⟨a,b,c,d⟩ := a
  apply h
  exact ⟨a,b,or_iff_not_imp_left.mpr fun v => ⟨c (le_of_not_gt v), d (le_of_not_gt v)⟩⟩

theorem cover5 {a b c d e w : ℝ} (hw : 0 < w) (hδ : w < 1/100000)
    (sum : a+b+c+d+e = 1) (lo : 13/100 ≤ a)
    (h0 : a ≤ b) (h1 : b ≤ c) (h2 : c ≤ d) (h3 : d ≤ e) :
    usable w a (e) ∨
    usable w c (e) ∨
    usable w b (a+e) ∨
    usable w b (c+d) ∨
    usable w a (b+c+d) ∨
    (|a+e-1/2| ≤ w ∧ |c+e-1/2| ≤ w) := by
  by_contra hit
  simp only [not_or] at hit
  obtain ⟨u0,u1,u2,u3,u4,bad⟩ := hit
  have low : 1/2-w ≤ a+e := by
    by_contra! hg
    rcases block u0 with p0|p0|⟨p0,q0⟩|⟨p0,q0⟩
    · rcases block u2 with p2|p2|⟨p2,q2⟩|⟨p2,q2⟩
      · linarith
      · linarith
      · rcases block u3 with p3|p3|⟨p3,q3⟩|⟨p3,q3⟩
        · linarith
        · linarith
        · linarith
        · linarith
      · linarith
    · linarith
    · linarith
    · linarith
  have high : c+e ≤ 1/2+w := by
    by_contra! hg
    rcases block u1 with p1|p1|⟨p1,q1⟩|⟨p1,q1⟩
    · linarith
    · linarith
    · rcases block u0 with p0|p0|⟨p0,q0⟩|⟨p0,q0⟩
      · linarith
      · linarith
      · rcases block u4 with p4|p4|⟨p4,q4⟩|⟨p4,q4⟩
        · linarith
        · linarith
        · linarith
        · linarith
      · linarith
    · linarith
  apply bad
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem cover6 {a b c d e f w : ℝ} (hw : 0 < w) (hδ : w < 1/100000)
    (sum : a+b+c+d+e+f = 1) (lo : 13/100 ≤ a)
    (h0 : a ≤ b) (h1 : b ≤ c) (h2 : c ≤ d) (h3 : d ≤ e) (h4 : e ≤ f) :
    usable w a (e+f) ∨
    usable w b (c+f) ∨
    usable w c (d+e) ∨
    usable w a (b+c+d) ∨
    (|6*a-1| ≤ 24*w ∧ |6*f-1| ≤ 24*w) := by
  by_contra hit
  simp only [not_or] at hit
  obtain ⟨u0,u1,u2,u3,bad⟩ := hit
  have low : 1-24*w ≤ 6*a := by
    by_contra! hg
    rcases block u2 with p2|p2|⟨p2,q2⟩|⟨p2,q2⟩
    · rcases block u3 with p3|p3|⟨p3,q3⟩|⟨p3,q3⟩
      · linarith
      · linarith
      · rcases block u0 with p0|p0|⟨p0,q0⟩|⟨p0,q0⟩
        · rcases block u1 with p1|p1|⟨p1,q1⟩|⟨p1,q1⟩
          · linarith
          · linarith
          · linarith
          · linarith
        · linarith
        · linarith
        · linarith
      · linarith
    · linarith
    · linarith
    · linarith
  have high : 6*f ≤ 1+24*w := by
    by_contra! hg
    rcases block u2 with p2|p2|⟨p2,q2⟩|⟨p2,q2⟩
    · rcases block u3 with p3|p3|⟨p3,q3⟩|⟨p3,q3⟩
      · linarith
      · linarith
      · rcases block u0 with p0|p0|⟨p0,q0⟩|⟨p0,q0⟩
        · rcases block u1 with p1|p1|⟨p1,q1⟩|⟨p1,q1⟩
          · linarith
          · linarith
          · linarith
          · linarith
        · linarith
        · linarith
        · linarith
      · linarith
    · linarith
    · linarith
    · linarith
  apply bad
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem cover7 {a b c d e f g w : ℝ} (hw : 0 < w) (hδ : w < 1/100000)
    (sum : a+b+c+d+e+f+g = 1) (lo : 13/100 ≤ a)
    (h0 : a ≤ b) (h1 : b ≤ c) (h2 : c ≤ d) (h3 : d ≤ e) (h4 : e ≤ f) (h5 : f ≤ g) :
    usable w a (b+c+d) := by
  by_contra u0
  rcases block u0 with p0|p0|⟨p0,q0⟩|⟨p0,q0⟩
  · linarith
  · linarith
  · linarith
  · linarith

end MX87

